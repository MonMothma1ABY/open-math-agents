import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1

/-!
# Discretization with a controlled boundary strip

Step Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H2. Credit: @MonMothma1ABY.
The parent formulation is by @bigdegenenergy (#366020), following
@marcusbuffett's reduction of the Gowers variant of Erdős 3.

Shift the grid by multiples of 2ρ in one period. The open boundary
strips of different shifts are disjoint, so a counting argument
bounds their size for some shift. Label each bin by its integer
index encoded in the naturals, and clip its lower endpoint at -1.
If a small cluster crosses a boundary, its whole diameter lies in
the strip around that boundary.
-/

namespace EGrid
open Finset

lemma average (S : Finset ℕ) (ψ : ℕ → ℝ) (w ρ : ℝ) (hw : 0 < w) (hr : 0 < ρ)
    (h : 4 * ρ ≤ w) :
    ∃ a : ℝ, ∃ Bad : Finset ℕ, Bad ⊆ S ∧ (Bad.card : ℝ) ≤ (4 * ρ / w) * (S.card : ℝ) ∧
      ∀ x ∈ S, (∃ z : ℤ, |ψ x - (a + z * w)| < ρ) → x ∈ Bad := by
  classical
  let N := ⌊w / (2 * ρ)⌋₊
  have pos : 0 < 2 * ρ := by positivity
  have upper : (N : ℝ) * (2 * ρ) ≤ w :=
    (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have lower : w < ((N : ℝ) + 1) * (2 * ρ) :=
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have many : 1 ≤ (N : ℝ) * (4 * ρ / w) := by
    rw [← mul_div_assoc, le_div_iff₀ hw]
    linarith
  have ne : (range N).Nonempty := by
    apply nonempty_range_iff.mpr
    intro h0
    norm_num [h0] at many
  let B (i : ℕ) := S.filter (fun x => ∃ z : ℤ, |ψ x - ((i : ℝ) * (2 * ρ) + z * w)| < ρ)
  -- Distinct shifts differ by at least 2ρ in both directions modulo w.
  have sep {i j : ℕ} (ij : i < j) (jn : j < N) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro x xi xj
    obtain ⟨z, hz⟩ := (mem_filter.mp xi).2
    obtain ⟨u, hu⟩ := (mem_filter.mp xj).2
    obtain ⟨hl, hh⟩ := abs_lt.mp hz
    obtain ⟨gl, gh⟩ := abs_lt.mp hu
    rcases le_or_gt z u with zu | uz
    · have a : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
      have b : (z : ℝ) ≤ u := by exact_mod_cast zu
      linarith [mul_le_mul_of_nonneg_right a pos.le, mul_le_mul_of_nonneg_right b hw.le]
    · have a : (j : ℝ) + 1 ≤ N := by exact_mod_cast jn
      have b : (u : ℝ) + 1 ≤ z := by exact_mod_cast (show u + 1 ≤ z by omega)
      have c : 0 ≤ (i : ℝ) * (2 * ρ) := by positivity
      linarith [mul_le_mul_of_nonneg_right a pos.le, mul_le_mul_of_nonneg_right b hw.le]
  have disj : (↑(range N) : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact sep lt (mem_range.mp hj)
    · exact (sep gt (mem_range.mp hi)).symm
  have total : (∑ i ∈ range N, (B i).card) ≤ S.card := by
    rw [← card_biUnion disj]
    apply card_le_card
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have avg : (∑ i ∈ range N, ((B i).card : ℝ)) ≤
      ∑ _ ∈ range N, (4 * ρ / w) * (S.card : ℝ) := by
    calc
      _ ≤ (S.card : ℝ) := by exact_mod_cast total
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) many
  obtain ⟨i, _, bound⟩ := exists_le_of_sum_le ne avg
  exact ⟨(i : ℝ) * (2 * ρ), B i, filter_subset _ _, bound,
    fun _ hx hz => mem_filter.mpr ⟨hx, hz⟩⟩

end EGrid

open Finset

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro S ψ w ρ unit hw hr h
  obtain ⟨a,B,sub,card,strip⟩ := EGrid.average S ψ w ρ hw hr h
  let bin (x : ℕ) : ℤ := ⌊(ψ x - a)/w⌋
  let lo (x : ℕ) := a + (bin x : ℝ)*w
  have bounds (x : ℕ) : lo x ≤ ψ x ∧ ψ x < lo x+w := by
    have l : (bin x : ℝ)*w ≤ ψ x-a := (le_div_iff₀ hw).mp (Int.floor_le _)
    have r : ψ x-a < ((bin x : ℝ)+1)*w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
    dsimp only [lo]
    constructor <;> linarith
  refine ⟨fun x => Encodable.encode (bin x),
    fun x => max (-1) (lo x),B,?_,?_,sub,card,?_⟩
  · intro x hx
    obtain ⟨lower,upper⟩ := abs_le.mp (unit x hx)
    obtain ⟨l,r⟩ := bounds x
    have v := max_le lower l
    exact ⟨abs_le.mpr ⟨le_max_left _ _,v.trans upper⟩,
      abs_le.mpr ⟨by linarith [le_max_right (-1:ℝ) (lo x)],by linarith⟩⟩
  · intro x _ y _ he
    have he' : bin x = bin y := Encodable.encode_injective he
    simp only [lo,he']
  · intro T ts close across x hx
    apply strip x (ts hx)
    obtain ⟨i,hi,j,hj,diff⟩ := across
    have cut (u v : ℕ) (hu : u ∈ T) (hv : v ∈ T) (lt : bin u < bin v) :
        ∃ z : ℤ, |ψ x - (a + z*w)| < ρ := by
      have le : (bin u : ℝ)+1 ≤ (bin v : ℝ) := by exact_mod_cast (show bin u+1 ≤ bin v by omega)
      have hlt : ψ u < lo v := by
        have b := (bounds u).2
        dsimp only [lo] at b ⊢
        linarith [mul_le_mul_of_nonneg_right le hw.le]
      refine ⟨bin v,?_⟩
      change |ψ x - lo v| < ρ
      have l := (bounds v).1
      have c := (abs_lt.mp (close x hx v hv)).1
      have d := (abs_lt.mp (close x hx u hu)).2
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have ne : bin i ≠ bin j := fun he => diff (congrArg Encodable.encode he)
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact cut i j hi hj lt
    · exact cut j i hj hi lt
