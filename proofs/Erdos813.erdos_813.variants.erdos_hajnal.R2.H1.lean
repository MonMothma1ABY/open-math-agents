import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/211177
-- Shortened from the original proof by PhantasticUniverse.
open Filter Asymptotics Real

theorem OMA.solution :
    OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  rintro ⟨C, N, _, H⟩
  have root (k : ℕ) {a b : ℕ} (h : a ≤ C * b) :
      (a : ℝ) ^ (k : ℝ)⁻¹ ≤ (C : ℝ) ^ (k : ℝ)⁻¹ * (b : ℝ) ^ (k : ℝ)⁻¹ := by
    rw [← mul_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
  constructor
  · refine isBigO_iff.mpr ⟨(C : ℝ) ^ (1 / 3 : ℝ), eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    have r := root 3 (H n hn).1
    rw [Nat.cast_pow, pow_rpow_inv_natCast (by positivity) (by decide)] at r
    simpa [norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _), one_div] using r
  · refine isBigO_iff.mpr ⟨(C : ℝ) ^ (1 / 2 : ℝ), eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    have r := root 2 (H n hn).2
    rw [Nat.cast_pow, pow_rpow_inv_natCast (by positivity) (by decide)] at r
    simpa [norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _), one_div] using r
