import OMAReductions.R_oeis_a205322_R1

-- Reduction oeis-a205322.R1.H2.R1 of step oeis-a205322.R1.H2
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A205322

/-!
For odd n ≥ 7, restrict the parent multiplier j to 4r. The two numbers
12r·2^n ± 1 are then congruent to ±1 modulo 2^(n+2), in a range where
neither residue contains a proper prime power. Hence a positive uncentered correlation
of von Mangoldt weights gives actual primes, with no prime-power error.

Write X = ⌊2^n / 12⌋, L = Λ(12r·2^n - 1), R = Λ(12r·2^n + 1).
The two estimates below are sufficient conditions. They remain open.
-/

namespace OMA.R_oeis_a205322_R1_H2_R1

open Finset ArithmeticFunction

/-- A first moment bound on the two progressions together, ∑ (L + R) ≥ 2X. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n →
    0 ≤ ∑ r ∈ Icc 1 (2 ^ n / 12 : ℕ),
      (Λ (12 * r * 2 ^ n - 1) + Λ (12 * r * 2 ^ n + 1) - 2)

/-- A one-sided correlation bound, ∑ (L - 1)(R - 1) > -X. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n →
    0 < ∑ r ∈ Icc 1 (2 ^ n / 12 : ℕ),
      ((Λ (12 * r * 2 ^ n - 1) - 1) * (Λ (12 * r * 2 ^ n + 1) - 1) + 1)

/-- An odd power cannot acquire extra factors of two in its difference from ±1. -/
lemma odd_out {n k : ℕ} {p y : ℤ} (hk : Odd k) (hk0 : 0 < k)
    (hp : 1 < p) (hb : p ≤ 2 ^ n) (hy : y = 1 ∨ y = -1)
    (hd : (2 : ℤ) ^ (n + 2) ∣ p ^ k - y ^ k) : False := by
  have h2 := (pow_dvd_pow (2 : ℤ) (show 1 ≤ n + 2 by omega)).trans hd
  rw [pow_one] at h2
  have ho : ¬ (2 : ℤ) ∣ p := by
    intro he
    have hh := dvd_pow he hk0.ne'
    rcases hy with rfl | rfl
    · rw [one_pow] at h2
      omega
    · rw [hk.neg_one_pow] at h2
      omega
  have hpy : (2 : ℤ) ∣ p - y := by rcases hy with rfl | rfl <;> omega
  have hn : ¬ (2 : ℤ) ∣ (k : ℤ) := by obtain ⟨t, ht⟩ := hk; omega
  rw [← geom_sum₂_mul] at hd
  have h := Int.prime_two.pow_dvd_of_dvd_mul_left (n + 2)
    (not_dvd_geom_sum₂ Int.prime_two hpy ho hn) hd
  have hl := Int.le_of_dvd (by rcases hy with rfl | rfl <;> omega : 0 < p - y) h
  rw [pow_add] at hl
  norm_num at hl
  omega

/-- A square root in this range is too small to be ±1 modulo 2^(n+1). -/
lemma square_out {n : ℕ} {u : ℤ} (h1 : 1 < u) (hu : u ≤ (2 : ℤ)^n)
    (hd : (2 : ℤ)^(n+2) ∣ u^2 - 1 ∨ (2 : ℤ)^(n+2) ∣ u^2 + 1) : False := by
  have h4 : (4 : ℤ) ∣ 2^(n+2) := by
    rw [show (4 : ℤ) = 2^2 by norm_num]
    exact pow_dvd_pow (2 : ℤ) (by omega)
  have hod : Odd u := by
    rcases Int.even_or_odd u with he | ho
    · obtain ⟨t, ht⟩ := he
      have he4 : (4 : ℤ) ∣ u^2 := ⟨t^2, by rw [ht]; ring⟩
      rcases hd with h | h
      · have hh := dvd_trans h4 h
        omega
      · have hh := dvd_trans h4 h
        omega
    · exact ho
  rcases hd with h | h
  · have aux (a b : ℤ) (ha : 2 ∣ a) (ha4 : ¬4 ∣ a) (hab : 2^(n+2) ∣ a*b) :
        2^(n+1) ∣ b := by
      obtain ⟨r, rfl⟩ := ha
      have hr : ¬(2 : ℤ) ∣ r := by omega
      rw [pow_succ, mul_comm (2^(n+1) : ℤ) 2, mul_assoc] at hab
      exact Int.prime_two.pow_dvd_of_dvd_mul_left (n+1) hr
        ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hab)
    obtain ⟨t, ht⟩ := hod
    by_cases hp : (4 : ℤ) ∣ u+1
    · have hb := aux (u-1) (u+1) (by omega) (by omega)
        (by rwa [show (u-1)*(u+1) = u^2-1 by ring])
      have hle := Int.le_of_dvd (by omega : 0 < u+1) hb
      rw [pow_succ] at hle
      omega
    · have hb := aux (u+1) (u-1) (by omega) hp
        (by rwa [show (u+1)*(u-1) = u^2-1 by ring])
      have hle := Int.le_of_dvd (by omega : 0 < u-1) hb
      rw [pow_succ] at hle
      omega
  · have hs := Int.eight_dvd_sq_sub_one_of_odd hod
    have hp := dvd_trans h4 h
    omega


/-- In this box, nonzero von Mangoldt weight certifies primality. -/
lemma prime_of_weight {x n : ℕ} (hx : x < (2 ^ n + 1) ^ 2)
    (hd : (2 : ℤ) ^ (n + 2) ∣ (x : ℤ) - 1 ∨ (2 : ℤ) ^ (n + 2) ∣ (x : ℤ) + 1)
    (hw : Λ x ≠ 0) : Nat.Prime x := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp (vonMangoldt_ne_zero_iff.mp hw)
  by_cases he : k = 1
  · simpa [he] using hp
  push_cast at hd
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
  · rw [← two_mul, mul_comm 2 m, pow_mul] at hx hd
    have h1 := Nat.one_lt_pow (show m ≠ 0 by omega) hp.one_lt
    have hb : p ^ m ≤ 2 ^ n := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hx)
    exact (square_out (n := n) (u := (p : ℤ) ^ m) (by exact_mod_cast h1)
      (by exact_mod_cast hb) hd).elim
  · have hb : p ≤ 2 ^ n := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      ((Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)).trans_lt hx))
    have h1 : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
    have hle : (p : ℤ) ≤ 2 ^ n := by exact_mod_cast hb
    exfalso
    rcases hd with h | h
    · exact odd_out ho hk h1 hle (Or.inl rfl) (by simpa using h)
    · exact odd_out ho hk h1 hle (Or.inr rfl) (by simpa [ho.neg_one_pow] using h)

/-- The pointwise sum of the two summands is exactly the product L R. -/
theorem main : H1 → H2 → OMA.R_oeis_a205322_R1.H2 := by
  intro h₁ h₂ n hn ho
  by_cases hn7 : 7 ≤ n
  · have hs := add_pos_of_nonneg_of_pos (h₁ n hn7 ho) (h₂ n hn7 ho)
    rw [← sum_add_distrib] at hs
    obtain ⟨r, hr, hw⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
    have hp : Λ (12 * r * 2 ^ n - 1) * Λ (12 * r * 2 ^ n + 1) ≠ 0 := by
      convert hw using 1
      ring
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    have hle := (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp hr2
    have hbound : 12 * r * 2 ^ n ≤ (2 ^ n) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    have hb : 0 < (2 : ℕ) ^ n := by positivity
    have hc : 1 ≤ 12 * r * 2 ^ n := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hb
    have hd : (2 : ℤ) ^ (n + 2) ∣ ((12 * r * 2 ^ n : ℕ) : ℤ) := by
      refine ⟨3 * r, ?_⟩
      push_cast
      ring
    refine ⟨4 * r, by omega, by omega, ?_, ?_⟩ <;> rw [show 3 * (4 * r) = 12 * r by ring]
    · refine prime_of_weight (n := n) ?_ (Or.inr ?_) (left_ne_zero_of_mul hp)
      · exact (Nat.sub_le (12 * r * 2 ^ n) 1).trans_lt (by nlinarith)
      · rwa [Int.ofNat_sub hc, Nat.cast_one, sub_add_cancel]
    · refine prime_of_weight (n := n) ?_ (Or.inl ?_) (right_ne_zero_of_mul hp)
      · nlinarith
      · rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · obtain ⟨m, hm⟩ := ho
    have : n = 5 := by omega
    rw [this]
    exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩

end OMA.R_oeis_a205322_R1_H2_R1
