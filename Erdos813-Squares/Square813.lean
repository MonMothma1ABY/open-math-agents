import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1
import Lean813.Complete

/-!
# Square orders for the Moser spindle construction in Erdős 813

The tenth-power construction is due to Abhigita Kalaiyarasan and her team
(https://erdosproblemaday.com/submission/228abt). The exact square-order
statement is H2 of mfmiami's reduction in Left to Solve PR 170903.

This file by MonMothma1ABY using Codex supplies the restriction to every
large square order and checks the precise eleven labelled edges. It uses
the external theorem via imports and does not include the authors' source.
-/

open Filter

namespace Square813

lemma fifth_cover (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : ℕ, m ≤ q ^ 5 ∧ q ^ 5 ≤ 32 * m := by
  have hex : ∃ q : ℕ, m ≤ q ^ 5 := ⟨m, Nat.le_self_pow (by decide) m⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize h : Nat.find hex = q
  cases q with
  | zero => simp
  | succ k =>
    by_cases hk : k = 0
    · subst k
      simp only [zero_add, one_pow]
      omega
    have hlo := Nat.find_min hex (show k < Nat.find hex by omega)
    calc
      (k + 1) ^ 5 ≤ (2 * k) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = 32 * k ^ 5 := by rw [mul_pow]; rfl
      _ ≤ 32 * m := Nat.mul_le_mul_left _ (by omega)

lemma square_embedding (q m : ℕ) (hm : m ≤ q ^ 5) :
    Nonempty (Fin (m ^ 2) ↪ Fin (q ^ 10)) := by
  have h := Nat.pow_le_pow_left hm 2
  rw [← pow_mul] at h
  exact ⟨Fin.castLEEmb h⟩

lemma no_four {n : ℕ} (G : SimpleGraph (Fin n)) (T : Fin n → Fin n → Prop)
    (hg : Lean813.Graph.Good G.Adj T) : G.CliqueFree 4 := by
  intro s hs
  let f := s.orderEmbOfFin hs.card_eq
  have e : ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j) :=
    fun i j hij => hs.isClique (s.orderEmbOfFin_mem hs.card_eq i)
      (s.orderEmbOfFin_mem hs.card_eq j) (f.injective.ne hij)
  exact hg.avoids.four (e 0 1 (by decide)) (e 0 2 (by decide)) (e 0 3 (by decide))
    (e 1 2 (by decide)) (e 1 3 (by decide)) (e 2 3 (by decide))

lemma drop_saving {q : ℕ} (hq : 1 ≤ q) :
    ((q ^ 10 : ℕ) : ℝ) ^ (1 / 2 - 5 / 10 ^ 14 : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by
  have ho : (1 : ℝ) ≤ (↑(q ^ 10 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ q hq
  apply (Real.rpow_le_rpow_of_exponent_le ho
    (show (1 / 2 - 5 / 10 ^ 14 : ℝ) ≤ 1 / 2 by norm_num)).trans
  rw [← Real.sqrt_eq_rpow, show q ^ 10 = (q ^ 5) ^ 2 by ring, Nat.cast_pow,
    Real.sqrt_sq (by positivity : 0 ≤ ((q ^ 5 : ℕ) : ℝ))]

theorem square_orders : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1.H2 := by
  have hten : Lean813.TenthConstruction :=
    Lean813.Budget.reduce_to_budget (Lean813.Budget.complete_uniform.mono
      fun _ h => Lean813.Budget.finiteBudget_of_uniform h)
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hten
  refine ⟨32, q₀ ^ 5 + 1, by decide, ?_⟩
  intro m hm
  obtain ⟨q, hmq, hqm⟩ := fifth_cover m (by omega)
  have hgt : q₀ < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h 5
    omega
  obtain ⟨G,T,hg,hα⟩ := hq₀ q hgt.le
  obtain ⟨ι⟩ := square_embedding q m hmq
  have hs : G.indepNum ≤ q ^ 5 := by
    exact_mod_cast hα.trans (drop_saving (by omega : 1 ≤ q))
  have good := hg.pull ι
  refine ⟨G.comap ι, no_four _ _ good, ?_, ?_⟩
  · rintro f ⟨a,b,c,d,e,g,h,i,j,k,l⟩
    exact good.avoids.spindle c (good.symm a) (good.symm b) d e i
      (good.symm g) (good.symm h) j k l
  · intro s hs'
    have hh : Gᶜ.IsClique (s.map ι : Finset _) := by
      intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      have he := hs'.isClique hu hv (fun h => hxy (congrArg ι h))
      exact (G.compl_adj _ _).mpr ⟨hxy, ((G.comap ι).compl_adj _ _ |>.mp he).2⟩
    have hcard := hh.card_le_cliqueNum
    rw [Finset.card_map, hs'.card_eq, SimpleGraph.cliqueNum_compl] at hcard
    omega

end Square813

#print axioms Square813.square_orders
