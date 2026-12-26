import OMAReductions.R_oeis_a205322_R1

-- Reduction oeis-a205322.R1.H1.R1 of step oeis-a205322.R1.H1
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A205322

/-!
For even n ≥ 4 we can use j = 2r. Indeed 2^n ≡ 4 modulo 6, so
6r ≤ 2^n forces 6r ≤ 2^n - 4. Both neighbors are strictly below
(2^n - 1)^2. This rules out the boundary square (2^n - 1)^2
and allows us to use the modulus 2^(n+1) throughout.

Write X = ⌊2^n / 6⌋, L = Λ(6r·2^n - 1), R = Λ(6r·2^n + 1).
The two estimates below are sufficient conditions. They remain open.
-/

namespace OMA.R_oeis_a205322_R1_H1_R1

open Finset ArithmeticFunction

/-- A first moment bound on the two progressions together, ∑ (L + R) ≥ 2X. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n →
    0 ≤ ∑ r ∈ Icc 1 (2 ^ n / 6 : ℕ),
      (Λ (6 * r * 2 ^ n - 1) + Λ (6 * r * 2 ^ n + 1) - 2)

/-- A one-sided correlation bound, ∑ (L - 1)(R - 1) > -X. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Even n →
    0 < ∑ r ∈ Icc 1 (2 ^ n / 6 : ℕ),
      ((Λ (6 * r * 2 ^ n - 1) - 1) * (Λ (6 * r * 2 ^ n + 1) - 1) + 1)

/-- An odd power cannot acquire extra factors of two in its difference from ±1. -/
lemma odd_out {n k : ℕ} {p y : ℤ} (hk : Odd k) (hk0 : 0 < k)
    (hp : 1 < p) (hb : p + 1 < 2 ^ n) (hy : y = 1 ∨ y = -1)
    (hd : (2 : ℤ) ^ (n + 1) ∣ p ^ k - y ^ k) : False := by
  have h2 := (pow_dvd_pow (2 : ℤ) (show 1 ≤ n + 1 by omega)).trans hd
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
  have h := Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1)
    (not_dvd_geom_sum₂ Int.prime_two hpy ho hn) hd
  have hl := Int.le_of_dvd (by rcases hy with rfl | rfl <;> omega : 0 < p - y) h
  rw [pow_succ] at hl
  omega

/-- A square root in this range is too small to be ±1 modulo 2^n. -/
lemma square_out {n : ℕ} {u : ℤ} (hn : 4 ≤ n) (h1 : 1 < u) (hu : u + 1 < (2 : ℤ)^n)
    (hd : (2 : ℤ)^(n+1) ∣ u^2 - 1 ∨ (2 : ℤ)^(n+1) ∣ u^2 + 1) : False := by
  have h4 : (4 : ℤ) ∣ 2^(n+1) := by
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
  · have aux (a b : ℤ) (ha : 2 ∣ a) (ha4 : ¬4 ∣ a) (hab : 2^(n+1) ∣ a*b) :
        2^n ∣ b := by
      obtain ⟨r, rfl⟩ := ha
      have hr : ¬(2 : ℤ) ∣ r := by omega
      rw [pow_succ, mul_comm (2^n : ℤ) 2, mul_assoc] at hab
      exact Int.prime_two.pow_dvd_of_dvd_mul_left n hr
        ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hab)
    obtain ⟨t, ht⟩ := hod
    by_cases hp : (4 : ℤ) ∣ u+1
    · have hb := aux (u-1) (u+1) (by omega) (by omega)
        (by rwa [show (u-1)*(u+1) = u^2-1 by ring])
      have hle := Int.le_of_dvd (by omega : 0 < u+1) hb
      omega
    · have hb := aux (u+1) (u-1) (by omega) hp
        (by rwa [show (u+1)*(u-1) = u^2-1 by ring])
      have hle := Int.le_of_dvd (by omega : 0 < u-1) hb
      omega
  · have hs := Int.eight_dvd_sq_sub_one_of_odd hod
    have hp := dvd_trans h4 h
    omega

/-- In this box, nonzero von Mangoldt weight certifies primality. -/
lemma prime_of_weight {x n : ℕ} (hn : 4 ≤ n) (hx : x < (2 ^ n - 1) ^ 2)
    (hd : (2 : ℤ) ^ (n + 1) ∣ (x : ℤ) - 1 ∨ (2 : ℤ) ^ (n + 1) ∣ (x : ℤ) + 1)
    (hw : Λ x ≠ 0) : Nat.Prime x := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp (vonMangoldt_ne_zero_iff.mp hw)
  by_cases he : k = 1
  · simpa [he] using hp
  push_cast at hd
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
  · rw [← two_mul, mul_comm 2 m, pow_mul] at hx hd
    have h1 := Nat.one_lt_pow (show m ≠ 0 by omega) hp.one_lt
    have hb : p ^ m + 1 < 2 ^ n := by
      have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hx
      omega
    exact (square_out (n := n) (u := (p : ℤ) ^ m) hn (by exact_mod_cast h1)
      (by exact_mod_cast hb) hd).elim
  · have hlt := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      ((Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)).trans_lt hx)
    have hb : p + 1 < 2 ^ n := by omega
    have h1 : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
    have hle : (p : ℤ) + 1 < 2 ^ n := by exact_mod_cast hb
    exfalso
    rcases hd with h | h
    · exact odd_out ho hk h1 hle (Or.inl rfl) (by simpa using h)
    · exact odd_out ho hk h1 hle (Or.inr rfl) (by simpa [ho.neg_one_pow] using h)

/-- The last eligible multiple of six lies four units below 2^n. -/
lemma gap {n r : ℕ} (hn : 4 ≤ n) (he : Even n) (hr : r * 6 ≤ 2 ^ n) :
    6 * r + 4 ≤ 2 ^ n := by
  have residue (k : ℕ) : ∃ t : ℕ, 2 ^ (2 * (k + 1)) = 6 * t + 4 := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨4 * t + 2, ?_⟩
      rw [show 2 * (k.succ + 1) = 2 * (k + 1) + 2 by omega, pow_add, ht]
      ring
  obtain ⟨k, hk⟩ := he
  obtain ⟨t, ht⟩ := residue (k - 1)
  rw [show 2 * (k - 1 + 1) = n by omega] at ht
  omega

theorem main : H1 → H2 → OMA.R_oeis_a205322_R1.H1 := by
  intro h₁ h₂ n hn he
  have hs := add_pos_of_nonneg_of_pos (h₁ n hn he) (h₂ n hn he)
  rw [← sum_add_distrib] at hs
  obtain ⟨r, hr, hw⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  have hp : Λ (6 * r * 2 ^ n - 1) * Λ (6 * r * 2 ^ n + 1) ≠ 0 := by
    convert hw using 1
    ring
  obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
  have hle := gap hn he ((Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp hr2)
  have hb : 0 < (2 : ℕ) ^ n := by positivity
  have hc : 1 ≤ 6 * r * 2 ^ n := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hb
  have hbound : 6 * r * 2 ^ n + 1 < (2 ^ n - 1) ^ 2 := by
    have hmul := Nat.mul_le_mul_right (2 ^ n) hle
    have hsquare : (2 ^ n - 1 + 1 : ℕ) ^ 2 = (2 ^ n) ^ 2 := by
      rw [Nat.sub_add_cancel hb]
    have hsub : (2 ^ n - 1 + 1 : ℕ) = 2 ^ n := Nat.sub_add_cancel hb
    nlinarith
  have hd : (2 : ℤ) ^ (n + 1) ∣ ((6 * r * 2 ^ n : ℕ) : ℤ) := by
    refine ⟨3 * r, ?_⟩
    push_cast
    ring
  refine ⟨2 * r, by omega, by omega, ?_, ?_⟩ <;> rw [show 3 * (2 * r) = 6 * r by ring]
  · refine prime_of_weight hn (by omega) (Or.inr ?_) (left_ne_zero_of_mul hp)
    rwa [Int.ofNat_sub hc, Nat.cast_one, sub_add_cancel]
  · refine prime_of_weight hn hbound (Or.inl ?_) (right_ne_zero_of_mul hp)
    rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

end OMA.R_oeis_a205322_R1_H1_R1
