import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1
-- Credit: @MonMothma1ABY

namespace StepThree

theorem nonmatchingNeighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : G.IsRegularOfDegree 3)
    (m : V → V) (invol : Function.Involutive m) (mate : ∀ v, G.Adj v (m v)) :
    let N v := (G.neighborFinset v).erase (m v)
    (∀ v, (N v).card = 2) ∧ (∀ v w, w ∈ N v → v ∈ N w) ∧
      (∀ v, v ∉ N v) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hm := (G.mem_neighborFinset v (m v)).mpr (mate v)
    rw [Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree, regular.degree_eq]
  · intro v w hw
    obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp hw
    apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hadj).symm⟩
    intro h
    exact hne (by rw [h, invol w])
  · intro v hv
    exact G.notMem_neighborFinset_self v (Finset.mem_erase.mp hv).2

end StepThree

namespace StepThree

theorem orientEdges {V : Type} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (deg : ∀ v, (N v).card = 2)
    (hsymm : ∀ v w, w ∈ N v → v ∈ N w)
    (loopfree : ∀ v, v ∉ N v) (f : V → Finset V)
    (hf : Function.Injective f)
    (hinc : ∀ v, ∃ w ∈ N v, f v = {v, w}) :
    ∃ n : Equiv.Perm V, ∀ v, n v ∈ N v ∧ n (n v) ≠ v := by
  classical
  choose s hs edge using hinc
  have noBack (v : V) : s (s v) ≠ v := by
    intro back
    have shared : f v = f (s v) := calc
      f v = {v, s v} := edge v
      _ = {s v, v} := Finset.pair_comm _ _
      _ = {s v, s (s v)} := by rw [back]
      _ = f (s v) := (edge (s v)).symm
    have same : v = s v := hf shared
    apply loopfree v
    simpa only [← same] using hs v
  have hinj : Function.Injective s := by
    intro x y hxy
    by_contra hne
    have hx : x ∈ N (s x) := hsymm _ _ (hs x)
    have hy : y ∈ N (s x) := by rw [hxy]; exact hsymm _ _ (hs y)
    have hxz : x ≠ s (s x) := (noBack x).symm
    have hyz : y ≠ s (s x) := by rw [hxy]; exact (noBack y).symm
    have hsub : ({x, y, s (s x)} : Finset V) ⊆ N (s x) :=
      Finset.insert_subset hx (Finset.insert_subset hy
        (Finset.singleton_subset_iff.mpr (hs (s x))))
    have hcard : ({x, y, s (s x)} : Finset V).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨hne, hxz, hyz⟩
    have bound := Finset.card_le_card hsub
    rw [hcard, deg] at bound
    omega
  exact ⟨Equiv.ofBijective s ⟨hinj, Finite.surjective_of_injective hinj⟩,
    fun v => ⟨hs v, noBack v⟩⟩

end StepThree

namespace StepThree

/-- Choose a different unordered incident pair for every vertex with two neighbors. -/
theorem chooseEdges {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V)
    (deg : ∀ v, (N v).card = 2) (loopfree : ∀ v, v ∉ N v) :
    ∃ f : V → Finset V, Function.Injective f ∧ ∀ v, ∃ w ∈ N v, f v = {v, w} := by
  classical
  let E (v : V) : Finset (Finset V) := (N v).image fun w => {v, w}
  have edgeMem {v : V} {e : Finset V} :
      e ∈ E v ↔ ∃ w ∈ N v, ({v, w} : Finset V) = e := Finset.mem_image
  have degree (v : V) : (E v).card = 2 := by
    change ((N v).image (fun w => ({v, w} : Finset V))).card = 2
    rw [Finset.card_image_of_injOn, deg v]
    intro w hw z _ h
    have hwv : w ≠ v := by
      intro heq
      subst w
      exact loopfree v hw
    change ({v, w} : Finset V) = {v, z} at h
    have hz : w ∈ ({v, z} : Finset V) := by rw [← h]; simp
    simpa [hwv] using hz
  have hall (s : Finset V) : s.card ≤ (s.biUnion E).card := by
    have count : s.card * 2 ≤ (s.biUnion E).card * 2 := by
      apply Finset.card_mul_le_card_mul (fun v e => e ∈ E v)
      · intro v hv
        rw [← degree v]
        apply Finset.card_le_card
        intro e he
        exact (Finset.mem_bipartiteAbove _).2 ⟨Finset.mem_biUnion.mpr ⟨v, hv, he⟩, he⟩
      · intro e he
        obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.mp he
        obtain ⟨w, hw, heq⟩ := edgeMem.mp hev
        have hne : v ≠ w := by
          intro heq
          subst w
          exact loopfree v hw
        have hcard : e.card = 2 := by
          rw [← heq]
          simp [hne]
        rw [← hcard]
        apply Finset.card_le_card
        intro x hx
        have hex : e ∈ E x := ((Finset.mem_bipartiteBelow _).1 hx).2
        obtain ⟨y, _, rfl⟩ := edgeMem.mp hex
        simp
    omega
  obtain ⟨f, hf, hE⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective E).mp hall
  refine ⟨f, hf, fun v => ?_⟩
  obtain ⟨w, hw, h⟩ := edgeMem.mp (hE v)
  exact ⟨w, hw, h.symm⟩

end StepThree

theorem StepThree.cubicOrientation
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 3) (m : V → V) (invol : Function.Involutive m)
    (mate : ∀ v, G.Adj v (m v)) :
    ∃ n : Equiv.Perm V, ∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v := by
  classical
  let N v := (G.neighborFinset v).erase (m v)
  obtain ⟨deg, symm, loopfree⟩ := StepThree.nonmatchingNeighbors G regular m invol mate
  obtain ⟨f, hinj, hinc⟩ := StepThree.chooseEdges N deg loopfree
  obtain ⟨n, hn⟩ := StepThree.orientEdges N deg symm loopfree f hinj hinc
  refine ⟨n, fun v => ?_⟩
  obtain ⟨hma, hnb⟩ := hn v
  obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp hma
  exact ⟨(G.mem_neighborFinset v (n v)).mp hadj, hne, hnb⟩

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1.H2 :=
  StepThree.cubicOrientation
