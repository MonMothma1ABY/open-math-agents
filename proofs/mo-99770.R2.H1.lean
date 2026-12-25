import OMAReductions.R_mo_99770_R2

-- Step mo-99770.R2.H1
-- Credit: @MonMothma1ABY
-- Brendan McKay, MathOverflow 99770. Formalization by @AkiRA-COM-FP.
-- The packing formulation is due to @erubboli (#366169).
open SimpleGraph Finset OMA.S_mo_99770
open scoped Classical

namespace GSide

lemma common {n : ℕ} (G : SimpleGraph (Fin n)) (hg : HasGirthAtLeastSix G)
    {a b : Fin n} (ab : a ≠ b) : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
  by_contra hxy
  let p : G.Walk a a := .cons hx.1 (.cons hx.2.symm (.cons hy.2 (.cons hy.1.symm .nil)))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [p, Walk.isPath_def, hxy, hx.2.ne.symm, hx.1.ne.symm, hy.2.ne, ab.symm, hy.1.ne.symm]
  simpa [p] using hg a p hp

end GSide

namespace GSide
lemma count {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Colorable 2) :
    ∃ S : Finset (Fin n), (∀ a ∈ S, G.neighborFinset a ⊆ Sᶜ) ∧
      G.edgeSet.ncard = ∑ a ∈ S, (G.neighborFinset a).card := by
  obtain ⟨s,t,h⟩ := IsBipartite.exists_isBipartiteWith hc
  have ht : G.IsBipartiteWith (s.toFinset : Set (Fin n)) (t.toFinset : Set (Fin n)) := by
    simpa only [Set.coe_toFinset] using h
  refine ⟨s.toFinset,?_,?_⟩
  · intro a ha b hb
    apply Finset.mem_compl.mpr
    intro bs
    have bt := h.mem_of_mem_adj (Set.mem_toFinset.mp ha) ((G.mem_neighborFinset a b).mp hb)
    exact Set.disjoint_left.mp h.disjoint (Set.mem_toFinset.mp bs) bt
  · simp only [G.card_neighborFinset_eq_degree, isBipartiteWith_sum_degrees_eq_card_edges ht]
    rw [Set.ncard_eq_toFinset_card']
    rfl

end GSide

theorem OMA.solution : OMA.R_mo_99770_R2.H1 := by
  intro n G hg hc
  obtain ⟨S,side,edges⟩ := GSide.count G hc
  exact ⟨S, fun a => G.neighborFinset a, side, fun _ _ _ _ h => GSide.common G hg h, edges⟩
