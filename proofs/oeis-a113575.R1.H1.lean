import OMAReductions.R_oeis_a113575_R1

-- Step oeis-a113575.R1.H1 of @vmancier's reduction
-- Credit: @MonMothma1ABY

/-!
A palindrome with a short centre can carry its own primality certificate.

For e = n - 12 put t = 10^(e+1), D = 10^20 and P = t*(D*t+C)+1.
The 21-digit palindrome C lies between D+1 and t. We pick C so that
n divides P-1. For each row a small base b witnesses that the tenth
cyclotomic polynomial vanishes at b^((P-1)/10) modulo P.

Thus every prime divisor of P is 1 modulo t. The coefficient bounds
exclude even a product of two nontrivial factors of this form. This
avoids factoring the cofactor D*t+C or storing large prime tables.

To find a row, enumerate palindromic centres by varying the first 11
digits from 20000000000 upward. Remove factors 2 and 5 from n to get m.
Require C = -10^(n+9) mod m, sieve by small primes, then try small odd
bases. All data needed for verification are the three numbers n, C, b.
The kernel checks divisibility, the centre and the cyclotomic congruence
from scratch, independently of the search.
-/

namespace OMA.A113575Block

open OMA.S_oeis_a113575

/-- A factorization into two numbers congruent to 1 modulo t would force
the lower coefficient C to be at most D + 1. -/
private theorem prime_of_coefficient_gap {P t D C : ℕ}
    (hP : P = t * (D * t + C) + 1)
    (hD : 0 < D) (hgap : D + 1 < C) (hC : C < t)
    (hall : ∀ r : ℕ, r.Prime → r ∣ P → t ∣ r - 1) : P.Prime := by
  have ht : 0 < t := by omega
  have hP2 : 2 ≤ P := by
    rw [hP]
    exact Nat.succ_le_succ (show 0 < t * (D * t + C) by positivity)
  by_contra hcomp
  have hr := Nat.minFac_prime (show P ≠ 1 by omega)
  have hr1 := hr.one_lt
  have hlt := (Nat.not_prime_iff_minFac_lt hP2).mp hcomp
  obtain ⟨s, hs⟩ := Nat.minFac_dvd P
  have hs1 : 1 < s := by
    by_contra! hc
    have hle := Nat.mul_le_mul_left P.minFac hc
    rw [mul_one, ← hs] at hle
    exact hlt.not_ge hle
  have hd := hall _ hr (Nat.minFac_dvd P)
  have hrm : 1 ≡ P.minFac [MOD t] := (Nat.modEq_iff_dvd' hr1.le).mpr hd
  have hPm : 1 ≡ P [MOD t] := by
    rw [Nat.modEq_iff_dvd' (by omega), hP, Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  have hsm := hrm.mul_right s
  rw [one_mul, ← hs] at hsm
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' hs1.le).mp (hPm.trans hsm.symm)
  have hra : P.minFac = t * a + 1 := by omega
  have hsb : s = t * b + 1 := by omega
  have ha1 : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at hra
    omega
  have hb1 : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at hsb
    omega
  have he : D * t + C = a * b * t + a + b := by
    apply Nat.eq_of_mul_eq_mul_left ht
    apply Nat.add_right_cancel (m := 1)
    calc
      t * (D * t + C) + 1 = P := hP.symm
      _ = (t * a + 1) * (t * b + 1) := by rw [hs, hra, hsb]
      _ = t * (a * b * t + a + b) + 1 := by ring
  have hab : a * b ≤ D := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at hmul
    omega
  have hsum : a + b ≤ a * b + 1 := by nlinarith
  have := Nat.mul_le_mul_right t hab
  omega

/-- Two outer 1s and equal zero padding preserve the 21-digit palindrome. -/
lemma padded_palindrome (k C : ℕ) (hk : 0 < k)
    (hpal : (Nat.digits 10 C).Palindrome) (hlen : (Nat.digits 10 C).length = 21) :
    (Nat.digits 10 (10^k * (10^20 * 10^k + C) + 1)).Palindrome ∧
      (Nat.digits 10 (10^k * (10^20 * 10^k + C) + 1)).length = 2*k + 21 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let pad := List.replicate j (0 : ℕ)
  let L := [1] ++ pad ++ Nat.digits 10 C ++ pad ++ [1]
  have val : Nat.ofDigits 10 L = 10^(j+1) * (10^20 * 10^(j+1) + C) + 1 := by
    simp only [L, pad, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.ofDigits_replicate_zero,
      Nat.ofDigits_digits, List.length_append, List.length_singleton, List.length_replicate,
      hlen, pow_add]
    ring
  have ds : Nat.digits 10 (Nat.ofDigits 10 L) = L := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp only [L, pad, List.mem_append, List.mem_singleton, List.mem_replicate] at hd
      rcases hd with ((((rfl | ⟨_, rfl⟩) | h) | ⟨_, rfl⟩) | rfl)
      · decide
      · decide
      · exact Nat.digits_lt_base (by decide) h
      · decide
      · decide
    · intro h
      simp [L]
  rw [← val, ds]
  constructor
  · apply List.Palindrome.of_reverse_eq
    simp [L, pad, hpal.reverse_eq]
  · simp [L, pad, hlen]
    omega

/-- A single tenth cyclotomic congruence forces the whole power of ten
to divide the predecessor of every prime factor. -/
lemma order_test (e R b : ℕ) :
    let P := 10^(e+1) * R + 1
    let y := b ^ (10^e * R) % P
    (y^4 + y^2 + 1) % P = (y^3 + y) % P →
    ∀ q : ℕ, q.Prime → q ∣ P → 10^(e+1) ∣ q - 1 := by
  intro P y h q hq hqP
  let : Fact q.Prime := ⟨hq⟩
  have res (z : ℕ) : ((z % P : ℕ) : ZMod q) = (z : ZMod q) := by
    rw [← ZMod.natCast_mod (z % P) q, Nat.mod_mod_of_dvd _ hqP, ZMod.natCast_mod]
  have ht : (10 : ZMod q) ≠ 0 := by
    intro hz
    have hzP : (P : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqP
    simp [P, hz, pow_succ] at hzP
  let x := (b : ZMod q)^R
  let z := x^(10^e)
  have hyd : (y : ZMod q) = z := by
    dsimp only [y, z, x]
    rw [res, Nat.cast_pow, mul_comm, pow_mul]
  have hf := congrArg (fun u : ℕ => (u : ZMod q)) h
  change (((_ % P : ℕ)) : ZMod q) = (((_ % P : ℕ)) : ZMod q) at hf
  rw [res, res] at hf
  push_cast at hf
  rw [hyd] at hf
  have h5 : z^5 = -1 := by linear_combination (z+1)*hf
  have h10 : x^(10^(e+1)) = 1 := by
    rw [pow_succ, pow_mul, show 10 = 5*2 by decide, pow_mul]
    change (z^5)^2 = 1
    rw [h5]
    norm_num
  have ho : orderOf x = 10^(e+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) h10
    intro p hp hd
    have hd10 := hp.dvd_of_dvd_pow hd
    rw [show 10 = 2 * 5 by decide] at hd10
    rcases hp.dvd_mul.mp hd10 with h2 | h5'
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst p
      rw [pow_succ, show 10^e * 10 = 10^e * 5 * 2 by ring,
        Nat.mul_div_cancel _ (by decide : 0 < 2), pow_mul]
      intro h1
      change z^5 = 1 at h1
      apply ht
      linear_combination 5*h5 - 5*h1
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5'
      subst p
      rw [pow_succ, show 10^e * 10 = 10^e * 2 * 5 by ring,
        Nat.mul_div_cancel _ (by decide : 0 < 5), pow_mul]
      intro h1
      change z^2 = 1 at h1
      have hz : z = -1 := by
        rw [show 5 = 2*2+1 by decide, pow_succ, pow_mul, h1, one_pow, one_mul] at h5
        exact h5
      rw [hz] at hf
      apply ht
      linear_combination 2*hf
  have hx : x ≠ 0 := by
    intro hzero
    simp [hzero] at h10
  rw [← ho]
  exact ZMod.orderOf_dvd_card_sub_one hx

/-- The decimal exponentiation loop raises its input to the power 10^k. -/
private def tens (P u k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) u (fun _ z => z^10 % P) k

private lemma tens_spec (P u k : ℕ) : (tens P u k : ZMod P) = (u : ZMod P)^(10^k) := by
  induction k with
  | zero =>
    change (u : ZMod P) = (u : ZMod P)^(10^0)
    simp
  | succ k ih =>
    change (((tens P u k ^ 10 % P : ℕ)) : ZMod P) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, ← pow_mul, pow_succ]

-- The short binary loop adapts the one in our certificate in PR #372235,
-- following the modular exponentiation method used by @chaselario.
-- https://github.com/lefttosolve2/open-math-agents/pull/372235
/-- A 70-bit binary loop suffices for the centre. -/
private def bits (P b k j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ g r => (g (r/2)^2 * b^(r%2)) % P) k j

private lemma bits_spec (P b k j : ℕ) (hj : j < 2^k) :
    (bits P b k j : ZMod P) = (b : ZMod P)^j := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    change ((1 : ℕ) : ZMod P) = (b : ZMod P)^0
    simp
  | succ k ih =>
    change (((bits P b k (j/2)^2 * b^(j%2)) % P : ℕ) : ZMod P) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih (j/2) (by rw [pow_succ] at hj; omega), ← pow_mul, ← pow_add,
      show j/2 * 2 + j%2 = j by omega]

private def valid (n C b : ℕ) : Prop :=
  let e := n-12
  let t := 10^(e+1)
  let P := t * (10^20 * t + C) + 1
  let u := (tens P b (e+21) * bits P b 70 C) % P
  let y := tens P u e
  12 ≤ n ∧ 10^20 + 1 < C ∧ C < t ∧ C < 2^70 ∧
    (Nat.digits 10 C).reverse = Nat.digits 10 C ∧ (Nat.digits 10 C).length = 21 ∧
    (P-1) % n = 0 ∧ (y^4 + y^2 + 1) % P = (y^3 + y) % P

private lemma checked (n C b : ℕ) (h : valid n C b) : 0 < a n := by
  let e := n - 12
  let t := 10^(e+1)
  let R := 10^20 * t + C
  let P := t * R + 1
  let u := (tens P b (e+21) * bits P b 70 C) % P
  let y := tens P u e
  obtain ⟨hn, hgap, hC, hbits, hpal, hlen, hdvd, hy⟩ := h
  have hu : (u : ZMod P) = (b : ZMod P)^R := by
    dsimp only [u]
    rw [ZMod.natCast_mod, Nat.cast_mul, tens_spec, bits_spec _ _ _ _ hbits, ← pow_add]
    rw [show e+21 = 20+(e+1) by omega, pow_add 10]
  have heq : (y : ZMod P) = (b : ZMod P)^(10^e * R) := by
    dsimp only [y]
    rw [tens_spec, hu, ← pow_mul, mul_comm]
  have hphi := congrArg (fun r : ℕ => (r : ZMod P)) hy
  change (((y^4 + y^2 + 1) % P : ℕ) : ZMod P) = (((y^3 + y) % P : ℕ) : ZMod P) at hphi
  rw [ZMod.natCast_mod, ZMod.natCast_mod] at hphi
  push_cast at hphi
  rw [heq] at hphi
  have hp : P.Prime := by
    refine prime_of_coefficient_gap (t := t) (D := 10^20) (C := C)
      rfl (by decide) hgap hC (order_test e R b ?_)
    change (((b ^ (10^e * R) % P)^4 + (b ^ (10^e * R) % P)^2 + 1) % P) =
      (((b ^ (10^e * R) % P)^3 + b ^ (10^e * R) % P) % P)
    apply (ZMod.natCast_eq_natCast_iff _ _ P).mp
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_one, Nat.cast_add, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow]
    exact hphi
  obtain ⟨hpalP, hlenP⟩ := padded_palindrome (e+1) C (by omega)
    (List.Palindrome.of_reverse_eq hpal) hlen
  rw [show 2*(e+1)+21 = 2*n-1 by omega] at hlenP
  unfold a
  exact (Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ (Nat.digits 10 p).Palindrome ∧
    (Nat.digits 10 p).length = 2*n-1 ∧ n ∣ p-1})
    ⟨P, hp, hpalP, hlenP, Nat.dvd_of_mod_eq_zero hdvd⟩).1.pos

/-- Contiguous blocks let the checker verify the rows independently. -/
private def block (lo hi : ℕ) : Prop := ∀ n : ℕ, lo ≤ n → n ≤ hi → 0 < a n

private lemma row (n C b : ℕ) (h : valid n C b) : block n n := by
  intro m h₁ h₂
  rw [Nat.le_antisymm h₂ h₁]
  exact checked n C b h

private lemma glue {lo mid hi : ℕ} (h : block lo mid) (g : block (mid+1) hi) :
    block lo hi := by
  intro n hn hn'
  by_cases hle : n ≤ mid
  · exact h n hn hle
  · exact g n (by omega) hn'

set_option maxRecDepth 8192 in
private theorem cases51to60 : block 51 60 :=
  (glue
    (glue
      (glue
        (row 51 200000022353220000002 7 (by unfold valid; decide +kernel))
        (row 52 200000020252020000002 29 (by unfold valid; decide +kernel)))
      (glue
        (row 53 200000047454740000002 19 (by unfold valid; decide +kernel))
        (glue
          (row 54 200000005939500000002 13 (by unfold valid; decide +kernel))
          (row 55 200000015838510000002 23 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 56 200000007585700000002 3 (by unfold valid; decide +kernel))
        (row 57 200000064131460000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 58 200000023868320000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 59 200000019353910000002 11 (by unfold valid; decide +kernel))
          (row 60 200000006181600000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases61to70 : block 61 70 :=
  (glue
    (glue
      (glue
        (row 61 200000020333020000002 11 (by unfold valid; decide +kernel))
        (row 62 200000014090410000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 63 200000003646300000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 64 200000001555100000002 13 (by unfold valid; decide +kernel))
          (row 65 200000016525610000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 66 200000007050700000002 7 (by unfold valid; decide +kernel))
        (row 67 200000005898500000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 68 200000013383310000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 69 200000014282410000002 19 (by unfold valid; decide +kernel))
          (row 70 200000001222100000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases71to80 : block 71 80 :=
  (glue
    (glue
      (glue
        (row 71 200000102010201000002 11 (by unfold valid; decide +kernel))
        (row 72 200000015757510000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 73 200000191262191000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 74 200000016626610000002 23 (by unfold valid; decide +kernel))
          (row 75 200000002474200000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 76 200000085141580000002 7 (by unfold valid; decide +kernel))
        (row 77 200000046141640000002 15 (by unfold valid; decide +kernel)))
      (glue
        (row 78 200000066121660000002 19 (by unfold valid; decide +kernel))
        (glue
          (row 79 200000043414340000002 17 (by unfold valid; decide +kernel))
          (row 80 200000000737000000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases81to90 : block 81 90 :=
  (glue
    (glue
      (glue
        (row 81 200002000000000200002 7 (by unfold valid; decide +kernel))
        (row 82 200000109020901000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 83 200000047333740000002 23 (by unfold valid; decide +kernel))
        (glue
          (row 84 200000003343300000002 17 (by unfold valid; decide +kernel))
          (row 85 200000059262950000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 86 200000017585710000002 11 (by unfold valid; decide +kernel))
        (row 87 200000004626400000002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 88 200000005717500000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 89 200000237757732000002 13 (by unfold valid; decide +kernel))
          (row 90 200000002414200000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases91to100 : block 91 100 :=
  (glue
    (glue
      (glue
        (row 91 200000014070410000002 3 (by unfold valid; decide +kernel))
        (row 92 200000044787440000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 93 200000094989490000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 94 200000028959820000002 11 (by unfold valid; decide +kernel))
          (row 95 200000043383340000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 96 200000001050100000002 11 (by unfold valid; decide +kernel))
        (row 97 200000046414640000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 98 200000005313500000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 99 200000003979300000002 7 (by unfold valid; decide +kernel))
          (row 100 200000000010000000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases101to110 : block 101 110 :=
  (glue
    (glue
      (glue
        (row 101 200000081959180000002 3 (by unfold valid; decide +kernel))
        (row 102 200000112404211000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 103 200000436404634000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 104 200000005282500000002 7 (by unfold valid; decide +kernel))
          (row 105 200000016626610000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 106 200000106848601000002 7 (by unfold valid; decide +kernel))
        (row 107 200000203868302000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 108 200000022797220000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 109 200000144565441000002 7 (by unfold valid; decide +kernel))
          (row 110 200000022696220000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases111to120 : block 111 120 :=
  (glue
    (glue
      (glue
        (row 111 200000061575160000002 17 (by unfold valid; decide +kernel))
        (row 112 200000002141200000002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 113 200000276626672000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 114 200000147232741000002 7 (by unfold valid; decide +kernel))
          (row 115 200000017565710000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 116 200000023828320000002 7 (by unfold valid; decide +kernel))
        (row 117 200000063535360000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 118 200000079404970000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 119 200000025777520000002 3 (by unfold valid; decide +kernel))
          (row 120 200000013929310000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases121to130 : block 121 130 :=
  (glue
    (glue
      (glue
        (row 121 200000032949230000002 3 (by unfold valid; decide +kernel))
        (row 122 200000018070810000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 123 200000033979330000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 124 200000015353510000002 15 (by unfold valid; decide +kernel))
          (row 125 200000002777200000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 126 200000028020820000002 11 (by unfold valid; decide +kernel))
        (row 127 200000424191424000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 128 200000001494100000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 129 200000128858821000002 17 (by unfold valid; decide +kernel))
          (row 130 200000012707210000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases131to140 : block 131 140 :=
  (glue
    (glue
      (glue
        (row 131 200000191616191000002 3 (by unfold valid; decide +kernel))
        (row 132 200000025020520000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 133 200000038444830000002 23 (by unfold valid; decide +kernel))
        (glue
          (row 134 200000219808912000002 7 (by unfold valid; decide +kernel))
          (row 135 200000004878400000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 136 200000235686532000002 7 (by unfold valid; decide +kernel))
        (row 137 200000350555053000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 138 200000403212304000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 139 200000358383853000002 19 (by unfold valid; decide +kernel))
          (row 140 200000016959610000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases141to150 : block 141 150 :=
  (glue
    (glue
      (glue
        (row 141 200000065303560000002 41 (by unfold valid; decide +kernel))
        (row 142 200000200939002000002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 143 200000318575813000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 144 200000006181600000002 7 (by unfold valid; decide +kernel))
          (row 145 200000017838710000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 146 200000225434522000002 13 (by unfold valid; decide +kernel))
        (row 147 200000456151654000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 148 200000048898840000002 19 (by unfold valid; decide +kernel))
        (glue
          (row 149 200000879161978000002 3 (by unfold valid; decide +kernel))
          (row 150 200000003727300000002 17 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases151to160 : block 151 160 :=
  (glue
    (glue
      (glue
        (row 151 200001523343325100002 3 (by unfold valid; decide +kernel))
        (row 152 200000027010720000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 153 200000110747011000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 154 200000017939710000002 17 (by unfold valid; decide +kernel))
          (row 155 200000118767811000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 156 200000009343900000002 7 (by unfold valid; decide +kernel))
        (row 157 200000502656205000002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 158 200000171959171000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 159 200000198535891000002 11 (by unfold valid; decide +kernel))
          (row 160 200000000050000000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases161to170 : block 161 170 :=
  (glue
    (glue
      (glue
        (row 161 200000030838030000002 13 (by unfold valid; decide +kernel))
        (row 162 200006887999788600002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 163 200000071232170000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 164 200000055131550000002 7 (by unfold valid; decide +kernel))
          (row 165 200000257585752000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 166 200000523414325000002 13 (by unfold valid; decide +kernel))
        (row 167 200000010989010000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 168 200000069565960000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 169 200000967888769000002 3 (by unfold valid; decide +kernel))
          (row 170 200000036181630000002 31 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases171to180 : block 171 180 :=
  (glue
    (glue
      (glue
        (row 171 200000145272541000002 7 (by unfold valid; decide +kernel))
        (row 172 200000084070480000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 173 200000884585488000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 174 200000390313093000002 13 (by unfold valid; decide +kernel))
          (row 175 200000099070990000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 176 200000022212220000002 17 (by unfold valid; decide +kernel))
        (row 177 200000864787468000002 41 (by unfold valid; decide +kernel)))
      (glue
        (row 178 200000073030370000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 179 200000764070467000002 3 (by unfold valid; decide +kernel))
          (row 180 200000045121540000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases181to190 : block 181 190 :=
  (glue
    (glue
      (glue
        (row 181 200001065767560100002 3 (by unfold valid; decide +kernel))
        (row 182 200000036313630000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 183 200000131525131000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 184 200000009797900000002 3 (by unfold valid; decide +kernel))
          (row 185 200000205767502000002 17 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 186 200000159181951000002 7 (by unfold valid; decide +kernel))
        (row 187 200000243161342000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 188 200000086898680000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 189 200000102898201000002 13 (by unfold valid; decide +kernel))
          (row 190 200000007494700000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases191to200 : block 191 200 :=
  (glue
    (glue
      (glue
        (row 191 200000330949033000002 19 (by unfold valid; decide +kernel))
        (row 192 200000005777500000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 193 200000768353867000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 194 200000099242990000002 15 (by unfold valid; decide +kernel))
          (row 195 200000055353550000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 196 200000044969440000002 11 (by unfold valid; decide +kernel))
        (row 197 200000702191207000002 15 (by unfold valid; decide +kernel)))
      (glue
        (row 198 200000157878751000002 29 (by unfold valid; decide +kernel))
        (glue
          (row 199 200000746858647000002 7 (by unfold valid; decide +kernel))
          (row 200 200000003353300000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases201to210 : block 201 210 :=
  (glue
    (glue
      (glue
        (row 201 200000240040042000002 7 (by unfold valid; decide +kernel))
        (row 202 200000045343540000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 203 200000655666556000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 204 200000014858410000002 13 (by unfold valid; decide +kernel))
          (row 205 200000123454321000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 206 200000471868174000002 7 (by unfold valid; decide +kernel))
        (row 207 200000837616738000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 208 200000021808120000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 209 200000116919611000002 3 (by unfold valid; decide +kernel))
          (row 210 200000048151840000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases211to220 : block 211 220 :=
  (glue
    (glue
      (glue
        (row 211 200003076777670300002 3 (by unfold valid; decide +kernel))
        (row 212 200000902121209000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 213 200000422090224000002 21 (by unfold valid; decide +kernel))
        (glue
          (row 214 200000077595770000002 3 (by unfold valid; decide +kernel))
          (row 215 200000513181315000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 216 200000015919510000002 11 (by unfold valid; decide +kernel))
        (row 217 200000596636695000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 218 200000299444992000002 41 (by unfold valid; decide +kernel))
        (glue
          (row 219 200000705454507000002 13 (by unfold valid; decide +kernel))
          (row 220 200000000575000000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases221to230 : block 221 230 :=
  (glue
    (glue
      (glue
        (row 221 200002529878925200002 3 (by unfold valid; decide +kernel))
        (row 222 200000053060350000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 223 200000350040053000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 224 200000018202810000002 11 (by unfold valid; decide +kernel))
          (row 225 200000000535000000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 226 200000856737658000002 11 (by unfold valid; decide +kernel))
        (row 227 200001452989254100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 228 200000193242391000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 229 200000085818580000002 11 (by unfold valid; decide +kernel))
          (row 230 200000013272310000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases231to240 : block 231 240 :=
  (glue
    (glue
      (glue
        (row 231 200000745494547000002 17 (by unfold valid; decide +kernel))
        (row 232 200000024868420000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 233 200000618040816000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 234 200000889323988000002 11 (by unfold valid; decide +kernel))
          (row 235 200000038232830000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 236 200000052626250000002 7 (by unfold valid; decide +kernel))
        (row 237 200001415717514100002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 238 200000612949216000002 29 (by unfold valid; decide +kernel))
        (glue
          (row 239 200000337707733000002 17 (by unfold valid; decide +kernel))
          (row 240 200000020090020000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases241to250 : block 241 250 :=
  (glue
    (glue
      (glue
        (row 241 200001231999132100002 3 (by unfold valid; decide +kernel))
        (row 242 200000026484620000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 243 200003899999998300002 11 (by unfold valid; decide +kernel))
        (glue
          (row 244 200000137262731000002 7 (by unfold valid; decide +kernel))
          (row 245 200000048868840000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 246 200000381646183000002 13 (by unfold valid; decide +kernel))
        (row 247 200001679888976100002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 248 200000036050630000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 249 200000068474860000002 41 (by unfold valid; decide +kernel))
          (row 250 200000003292300000002 35 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases251to260 : block 251 260 :=
  (glue
    (glue
      (glue
        (row 251 200000380565083000002 7 (by unfold valid; decide +kernel))
        (row 252 200000552070255000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 253 200000466959664000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 254 200000696787696000002 19 (by unfold valid; decide +kernel))
          (row 255 200000177454771000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 256 200000004828400000002 7 (by unfold valid; decide +kernel))
        (row 257 200000228262822000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 258 200000325848523000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 259 200001688111886100002 23 (by unfold valid; decide +kernel))
          (row 260 200000074646470000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases261to270 : block 261 270 :=
  (glue
    (glue
      (glue
        (row 261 200002109151901200002 13 (by unfold valid; decide +kernel))
        (row 262 200000862818268000002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 263 200000049050940000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 264 200000100434001000002 13 (by unfold valid; decide +kernel))
          (row 265 200000378797873000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 266 200000514464415000002 11 (by unfold valid; decide +kernel))
        (row 267 200000434696434000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 268 200000097404790000002 29 (by unfold valid; decide +kernel))
        (glue
          (row 269 200002222555222200002 23 (by unfold valid; decide +kernel))
          (row 270 200000024838420000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases271to280 : block 271 280 :=
  (glue
    (glue
      (glue
        (row 271 200000668898866000002 3 (by unfold valid; decide +kernel))
        (row 272 200000072323270000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 273 200000155090551000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 274 200000502959205000002 11 (by unfold valid; decide +kernel))
          (row 275 200000023777320000002 23 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 276 200000708616807000002 19 (by unfold valid; decide +kernel))
        (row 277 200002873141378200002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 278 200000990565099000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 279 200003005474500300002 7 (by unfold valid; decide +kernel))
          (row 280 200000050606050000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases281to290 : block 281 290 :=
  (glue
    (glue
      (glue
        (row 281 200002315373513200002 7 (by unfold valid; decide +kernel))
        (row 282 200000605333506000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 283 200002863303368200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 284 200000348010843000002 13 (by unfold valid; decide +kernel))
          (row 285 200000166020661000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 286 200001999393999100002 3 (by unfold valid; decide +kernel))
        (row 287 200002737797737200002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 288 200000016575610000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 289 200001948444849100002 3 (by unfold valid; decide +kernel))
          (row 290 200000035808530000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases291to300 : block 291 300 :=
  (glue
    (glue
      (glue
        (row 291 200000175707571000002 19 (by unfold valid; decide +kernel))
        (row 292 200000007585700000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 293 200002741727147200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 294 200001044010440100002 11 (by unfold valid; decide +kernel))
          (row 295 200000038949830000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 296 200000019989910000002 13 (by unfold valid; decide +kernel))
        (row 297 200002874484478200002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 298 200000310222013000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 299 200001428010824100002 17 (by unfold valid; decide +kernel))
          (row 300 200000006313600000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases301to310 : block 301 310 :=
  (glue
    (glue
      (glue
        (row 301 200008421979124800002 11 (by unfold valid; decide +kernel))
        (row 302 200001642282246100002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 303 200000335393533000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 304 200000059858950000002 7 (by unfold valid; decide +kernel))
          (row 305 200000080252080000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 306 200000577434775000002 7 (by unfold valid; decide +kernel))
        (row 307 200001482292284100002 41 (by unfold valid; decide +kernel)))
      (glue
        (row 308 200000075131570000002 15 (by unfold valid; decide +kernel))
        (glue
          (row 309 200003400797004300002 7 (by unfold valid; decide +kernel))
          (row 310 200000005858500000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases311to320 : block 311 320 :=
  (glue
    (glue
      (glue
        (row 311 200002324949423200002 3 (by unfold valid; decide +kernel))
        (row 312 200000076323670000002 53 (by unfold valid; decide +kernel)))
      (glue
        (row 313 200002563555365200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 314 200000718333817000002 7 (by unfold valid; decide +kernel))
          (row 315 200000354646453000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 316 200000272060272000002 19 (by unfold valid; decide +kernel))
        (row 317 200000180020081000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 318 200000221303122000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 319 200000150767051000002 13 (by unfold valid; decide +kernel))
          (row 320 200000005444500000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases321to330 : block 321 330 :=
  (glue
    (glue
      (glue
        (row 321 200000126535621000002 13 (by unfold valid; decide +kernel))
        (row 322 200000479181974000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 323 200000693515396000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 324 200008679898976800002 7 (by unfold valid; decide +kernel))
          (row 325 200000108373801000002 17 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 326 200000505707505000002 23 (by unfold valid; decide +kernel))
        (row 327 200000425393524000002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 328 200000366727663000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 329 200005534535435500002 3 (by unfold valid; decide +kernel))
          (row 330 200000048979840000002 29 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases331to340 : block 331 340 :=
  (glue
    (glue
      (glue
        (row 331 200002474838474200002 7 (by unfold valid; decide +kernel))
        (row 332 200000016999610000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 333 200000056090650000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 334 200000000373000000002 11 (by unfold valid; decide +kernel))
          (row 335 200000077616770000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 336 200000001575100000002 11 (by unfold valid; decide +kernel))
        (row 337 200008707272707800002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 338 200003715030517300002 3 (by unfold valid; decide +kernel))
        (glue
          (row 339 200002195585591200002 19 (by unfold valid; decide +kernel))
          (row 340 200000113757311000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases341to350 : block 341 350 :=
  (glue
    (glue
      (glue
        (row 341 200000414272414000002 3 (by unfold valid; decide +kernel))
        (row 342 200000009949900000002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 343 200000770696077000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 344 200000698646896000002 3 (by unfold valid; decide +kernel))
          (row 345 200000084808480000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 346 200000539868935000002 3 (by unfold valid; decide +kernel))
        (row 347 200000359949953000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 348 200000005777500000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 349 200000011363110000002 7 (by unfold valid; decide +kernel))
          (row 350 200000050909050000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases351to360 : block 351 360 :=
  (glue
    (glue
      (glue
        (row 351 200001647949746100002 11 (by unfold valid; decide +kernel))
        (row 352 200000032474230000002 31 (by unfold valid; decide +kernel)))
      (glue
        (row 353 200000141070141000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 354 200003428666824300002 17 (by unfold valid; decide +kernel))
          (row 355 200000503949305000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 356 200000107343701000002 3 (by unfold valid; decide +kernel))
        (row 357 200001314010413100002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 358 200000069919960000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 359 200001105050501100002 11 (by unfold valid; decide +kernel))
          (row 360 200000021646120000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases361to370 : block 361 370 :=
  (glue
    (glue
      (glue
        (row 361 200010277373772010002 3 (by unfold valid; decide +kernel))
        (row 362 200001049202940100002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 363 200000385929583000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 364 200000214656412000002 11 (by unfold valid; decide +kernel))
          (row 365 200000022212220000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 366 200000847161748000002 17 (by unfold valid; decide +kernel))
        (row 367 200002634464436200002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 368 200000048959840000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 369 200000100191001000002 7 (by unfold valid; decide +kernel))
          (row 370 200000047111740000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases371to380 : block 371 380 :=
  (glue
    (glue
      (glue
        (row 371 200000465505564000002 11 (by unfold valid; decide +kernel))
        (row 372 200000236777632000002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 373 200007933111339700002 3 (by unfold valid; decide +kernel))
        (glue
          (row 374 200002349686943200002 3 (by unfold valid; decide +kernel))
          (row 375 200000003898300000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 376 200000214858412000002 3 (by unfold valid; decide +kernel))
        (row 377 200000706393607000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 378 200000610575016000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 379 200000727696727000002 15 (by unfold valid; decide +kernel))
          (row 380 200000167484761000002 15 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases381to390 : block 381 390 :=
  (glue
    (glue
      (glue
        (row 381 200002466292664200002 17 (by unfold valid; decide +kernel))
        (row 382 200000533151335000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 383 200000365535563000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 384 200000013272310000002 11 (by unfold valid; decide +kernel))
          (row 385 200000050292050000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 386 200001122898221100002 19 (by unfold valid; decide +kernel))
        (row 387 200001192050291100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 388 200001630999036100002 15 (by unfold valid; decide +kernel))
        (glue
          (row 389 200000269040962000002 3 (by unfold valid; decide +kernel))
          (row 390 200000127737721000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases391to400 : block 391 400 :=
  (glue
    (glue
      (glue
        (row 391 200000571464175000002 19 (by unfold valid; decide +kernel))
        (row 392 200000139696931000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 393 200000889050988000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 394 200000823747328000002 3 (by unfold valid; decide +kernel))
          (row 395 200000015727510000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 396 200000032606230000002 7 (by unfold valid; decide +kernel))
        (row 397 200001346010643100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 398 200000964828469000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 399 200000225838522000002 31 (by unfold valid; decide +kernel))
          (row 400 200000000454000000002 17 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases401to410 : block 401 410 :=
  (glue
    (glue
      (glue
        (row 401 200002021393120200002 13 (by unfold valid; decide +kernel))
        (row 402 200001341868143100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 403 200000640969046000002 15 (by unfold valid; decide +kernel))
        (glue
          (row 404 200000481888184000002 3 (by unfold valid; decide +kernel))
          (row 405 200007599898995700002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 406 200000498484894000002 17 (by unfold valid; decide +kernel))
        (row 407 200000847434748000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 408 200000021292120000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 409 200002132454231200002 3 (by unfold valid; decide +kernel))
          (row 410 200000247363742000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases411to420 : block 411 420 :=
  (glue
    (glue
      (glue
        (row 411 200000058464850000002 7 (by unfold valid; decide +kernel))
        (row 412 200000048404840000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 413 200002191909191200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 414 200000127353721000002 7 (by unfold valid; decide +kernel))
          (row 415 200000142414241000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 416 200000004090400000002 3 (by unfold valid; decide +kernel))
        (row 417 200001421969124100002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 418 200004655282556400002 29 (by unfold valid; decide +kernel))
        (glue
          (row 419 200001411464114100002 11 (by unfold valid; decide +kernel))
          (row 420 200000028020820000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases421to430 : block 421 430 :=
  (glue
    (glue
      (glue
        (row 421 200006941060149600002 19 (by unfold valid; decide +kernel))
        (row 422 200004294303492400002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 423 200005936777639500002 11 (by unfold valid; decide +kernel))
        (glue
          (row 424 200000417929714000002 3 (by unfold valid; decide +kernel))
          (row 425 200000197282791000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 426 200002913898319200002 7 (by unfold valid; decide +kernel))
        (row 427 200001229808922100002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 428 200001027707720100002 29 (by unfold valid; decide +kernel))
        (glue
          (row 429 200001148090841100002 23 (by unfold valid; decide +kernel))
          (row 430 200001174191471100002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases431to440 : block 431 440 :=
  (glue
    (glue
      (glue
        (row 431 200000490464094000002 7 (by unfold valid; decide +kernel))
        (row 432 200000207292702000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 433 200001902010209100002 17 (by unfold valid; decide +kernel))
        (glue
          (row 434 200002995444599200002 11 (by unfold valid; decide +kernel))
          (row 435 200000200474002000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 436 200000388080883000002 11 (by unfold valid; decide +kernel))
        (row 437 200003730828037300002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 438 200001989313989100002 11 (by unfold valid; decide +kernel))
        (glue
          (row 439 200008349212943800002 3 (by unfold valid; decide +kernel))
          (row 440 200000086252680000002 19 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases441to450 : block 441 450 :=
  (glue
    (glue
      (glue
        (row 441 200006099595990600002 19 (by unfold valid; decide +kernel))
        (row 442 200000690010096000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 443 200000229858922000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 444 200000062030260000002 7 (by unfold valid; decide +kernel))
          (row 445 200001751525157100002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 446 200000931909139000002 3 (by unfold valid; decide +kernel))
        (row 447 200000169686961000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 448 200000020595020000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 449 200003208050802300002 13 (by unfold valid; decide +kernel))
          (row 450 200000036787630000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases451to460 : block 451 460 :=
  (glue
    (glue
      (glue
        (row 451 200008335252533800002 3 (by unfold valid; decide +kernel))
        (row 452 200000247696742000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 453 200004566595665400002 7 (by unfold valid; decide +kernel))
        (glue
          (row 454 200000599121995000002 7 (by unfold valid; decide +kernel))
          (row 455 200003200838002300002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 456 200000056969650000002 11 (by unfold valid; decide +kernel))
        (row 457 200000305949503000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 458 200000851111158000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 459 200002624030426200002 11 (by unfold valid; decide +kernel))
          (row 460 200000196575691000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases461to470 : block 461 470 :=
  (glue
    (glue
      (glue
        (row 461 200000427393724000002 15 (by unfold valid; decide +kernel))
        (row 462 200000579292975000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 463 200004084989480400002 11 (by unfold valid; decide +kernel))
        (glue
          (row 464 200001223808322100002 3 (by unfold valid; decide +kernel))
          (row 465 200000105151501000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 466 200000711383117000002 3 (by unfold valid; decide +kernel))
        (row 467 200002522424225200002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 468 200000031050130000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 469 200003649959946300002 13 (by unfold valid; decide +kernel))
          (row 470 200000077676770000002 15 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases471to480 : block 471 480 :=
  (glue
    (glue
      (glue
        (row 471 200000821858128000002 31 (by unfold valid; decide +kernel))
        (row 472 200000485595584000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 473 200001287808782100002 13 (by unfold valid; decide +kernel))
        (glue
          (row 474 200001213050312100002 13 (by unfold valid; decide +kernel))
          (row 475 200000061797160000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 476 200000205606502000002 11 (by unfold valid; decide +kernel))
        (row 477 200001162929261100002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 478 200005901505109500002 17 (by unfold valid; decide +kernel))
        (glue
          (row 479 200002400595004200002 17 (by unfold valid; decide +kernel))
          (row 480 200000012727210000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases481to490 : block 481 490 :=
  (glue
    (glue
      (glue
        (row 481 200001256999652100002 17 (by unfold valid; decide +kernel))
        (row 482 200007365505563700002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 483 200007998616899700002 11 (by unfold valid; decide +kernel))
        (glue
          (row 484 200000318848813000002 3 (by unfold valid; decide +kernel))
          (row 485 200000430222034000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 486 200019966878669910002 13 (by unfold valid; decide +kernel))
        (row 487 200007354141453700002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 488 200000674777476000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 489 200002896515698200002 37 (by unfold valid; decide +kernel))
          (row 490 200000532272235000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases491to500 : block 491 500 :=
  (glue
    (glue
      (glue
        (row 491 200004765515567400002 17 (by unfold valid; decide +kernel))
        (row 492 200000964020469000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 493 200000660343066000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 494 200000921242129000002 3 (by unfold valid; decide +kernel))
          (row 495 200000716282617000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 496 200000792484297000002 7 (by unfold valid; decide +kernel))
        (row 497 200003962999269300002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 498 200001310555013100002 13 (by unfold valid; decide +kernel))
        (glue
          (row 499 200000371181173000002 3 (by unfold valid; decide +kernel))
          (row 500 200000002474200000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases501to510 : block 501 510 :=
  (glue
    (glue
      (glue
        (row 501 200004659151956400002 7 (by unfold valid; decide +kernel))
        (row 502 200001650020056100002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 503 200014893626398410002 7 (by unfold valid; decide +kernel))
        (glue
          (row 504 200000075727570000002 13 (by unfold valid; decide +kernel))
          (row 505 200000123676321000002 17 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 506 200002943202349200002 7 (by unfold valid; decide +kernel))
        (row 507 200005217757712500002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 508 200000721959127000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 509 200007474333474700002 3 (by unfold valid; decide +kernel))
          (row 510 200000145767541000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases511to520 : block 511 520 :=
  (glue
    (glue
      (glue
        (row 511 200001589111985100002 19 (by unfold valid; decide +kernel))
        (row 512 200000016989610000002 21 (by unfold valid; decide +kernel)))
      (glue
        (row 513 200000834010438000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 514 200006936262639600002 11 (by unfold valid; decide +kernel))
          (row 515 200000631101136000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 516 200000294424492000002 7 (by unfold valid; decide +kernel))
        (row 517 200007166202661700002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 518 200000105757501000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 519 200006760434067600002 7 (by unfold valid; decide +kernel))
          (row 520 200000001131100000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases521to530 : block 521 530 :=
  (glue
    (glue
      (glue
        (row 521 200001828939828100002 17 (by unfold valid; decide +kernel))
        (row 522 200000226929622000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 523 200003721747127300002 3 (by unfold valid; decide +kernel))
        (glue
          (row 524 200001006050600100002 19 (by unfold valid; decide +kernel))
          (row 525 200000206969602000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 526 200000103414301000002 3 (by unfold valid; decide +kernel))
        (row 527 200004539464935400002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 528 200000008030800000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 529 200000094828490000002 3 (by unfold valid; decide +kernel))
          (row 530 200000059828950000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases531to540 : block 531 540 :=
  (glue
    (glue
      (glue
        (row 531 200006576505675600002 41 (by unfold valid; decide +kernel))
        (row 532 200001154828451100002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 533 200007634262436700002 7 (by unfold valid; decide +kernel))
        (glue
          (row 534 200001043858340100002 7 (by unfold valid; decide +kernel))
          (row 535 200000634444436000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 536 200000327545723000002 7 (by unfold valid; decide +kernel))
        (row 537 200000705757507000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 538 200001017121710100002 11 (by unfold valid; decide +kernel))
        (glue
          (row 539 200011339606933110002 19 (by unfold valid; decide +kernel))
          (row 540 200000117535711000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases541to550 : block 541 550 :=
  (glue
    (glue
      (glue
        (row 541 200000903787309000002 11 (by unfold valid; decide +kernel))
        (row 542 200000433393334000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 543 200001361303163100002 7 (by unfold valid; decide +kernel))
        (glue
          (row 544 200000033787330000002 7 (by unfold valid; decide +kernel))
          (row 545 200000501383105000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 546 200005810888018500002 11 (by unfold valid; decide +kernel))
        (row 547 200013108575801310002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 548 200004720747027400002 3 (by unfold valid; decide +kernel))
        (glue
          (row 549 200000044474440000002 7 (by unfold valid; decide +kernel))
          (row 550 200000026858620000002 19 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases551to560 : block 551 560 :=
  (glue
    (glue
      (glue
        (row 551 200004827767728400002 3 (by unfold valid; decide +kernel))
        (row 552 200000108424801000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 553 200004217262712400002 3 (by unfold valid; decide +kernel))
        (glue
          (row 554 200001773767377100002 3 (by unfold valid; decide +kernel))
          (row 555 200000252292252000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 556 200000822818228000002 3 (by unfold valid; decide +kernel))
        (row 557 200004075959570400002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 558 200000260474062000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 559 200003297848792300002 11 (by unfold valid; decide +kernel))
          (row 560 200000045848540000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases561to570 : block 561 570 :=
  (glue
    (glue
      (glue
        (row 561 200004781393187400002 7 (by unfold valid; decide +kernel))
        (row 562 200002370292073200002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 563 200012365727563210002 11 (by unfold valid; decide +kernel))
        (glue
          (row 564 200000420262024000002 19 (by unfold valid; decide +kernel))
          (row 565 200000361494163000002 17 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 566 200003075686570300002 3 (by unfold valid; decide +kernel))
        (row 567 200035967898769530002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 568 200000195838591000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 569 200000300575003000002 7 (by unfold valid; decide +kernel))
          (row 570 200000034242430000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases571to580 : block 571 580 :=
  (glue
    (glue
      (glue
        (row 571 200001799949997100002 3 (by unfold valid; decide +kernel))
        (row 572 200000062424260000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 573 200000155747551000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 574 200004758989857400002 3 (by unfold valid; decide +kernel))
          (row 575 200001577393775100002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 576 200000029333920000002 13 (by unfold valid; decide +kernel))
        (row 577 200003260424062300002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 578 200001155080551100002 3 (by unfold valid; decide +kernel))
        (glue
          (row 579 200005026767620500002 7 (by unfold valid; decide +kernel))
          (row 580 200000546292645000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases581to590 : block 581 590 :=
  (glue
    (glue
      (glue
        (row 581 200001005202500100002 11 (by unfold valid; decide +kernel))
        (row 582 200000773909377000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 583 200012985686589210002 17 (by unfold valid; decide +kernel))
        (glue
          (row 584 200002319727913200002 17 (by unfold valid; decide +kernel))
          (row 585 200000088404880000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 586 200012899474998210002 11 (by unfold valid; decide +kernel))
        (row 587 200004432878234400002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 588 200000107666701000002 11 (by unfold valid; decide +kernel))
        (glue
          (row 589 200026790868097620002 7 (by unfold valid; decide +kernel))
          (row 590 200000621919126000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases591to600 : block 591 600 :=
  (glue
    (glue
      (glue
        (row 591 200000286353682000002 13 (by unfold valid; decide +kernel))
        (row 592 200000146111641000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 593 200001165464561100002 11 (by unfold valid; decide +kernel))
        (glue
          (row 594 200000239030932000002 13 (by unfold valid; decide +kernel))
          (row 595 200003797090797300002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 596 200000086474680000002 7 (by unfold valid; decide +kernel))
        (row 597 200002139838931200002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 598 200005609949906500002 3 (by unfold valid; decide +kernel))
        (glue
          (row 599 200010272797272010002 3 (by unfold valid; decide +kernel))
          (row 600 200000002999200000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases601to610 : block 601 610 :=
  (glue
    (glue
      (glue
        (row 601 200012123242321210002 3 (by unfold valid; decide +kernel))
        (row 602 200003340707043300002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 603 200003408181804300002 11 (by unfold valid; decide +kernel))
        (glue
          (row 604 200001245353542100002 3 (by unfold valid; decide +kernel))
          (row 605 200001790505097100002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 606 200000147565741000002 7 (by unfold valid; decide +kernel))
        (row 607 200005280535082500002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 608 200000147949741000002 29 (by unfold valid; decide +kernel))
        (glue
          (row 609 200001157303751100002 17 (by unfold valid; decide +kernel))
          (row 610 200001266868662100002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases611to620 : block 611 620 :=
  (glue
    (glue
      (glue
        (row 611 200014181656181410002 3 (by unfold valid; decide +kernel))
        (row 612 200000532929235000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 613 200004846363648400002 3 (by unfold valid; decide +kernel))
        (glue
          (row 614 200015979474979510002 3 (by unfold valid; decide +kernel))
          (row 615 200000626282626000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 616 200000924949429000002 17 (by unfold valid; decide +kernel))
        (row 617 200008176707671800002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 618 200001004414400100002 7 (by unfold valid; decide +kernel))
        (glue
          (row 619 200004011929110400002 3 (by unfold valid; decide +kernel))
          (row 620 200000408707804000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases621to630 : block 621 630 :=
  (glue
    (glue
      (glue
        (row 621 200000945868549000002 7 (by unfold valid; decide +kernel))
        (row 622 200001603020306100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 623 200000434757434000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 624 200000179090971000002 31 (by unfold valid; decide +kernel))
          (row 625 200000008888800000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 626 200002521060125200002 3 (by unfold valid; decide +kernel))
        (row 627 200003614171416300002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 628 200001078444870100002 3 (by unfold valid; decide +kernel))
        (glue
          (row 629 200003624787426300002 19 (by unfold valid; decide +kernel))
          (row 630 200000279787972000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases631to640 : block 631 640 :=
  (glue
    (glue
      (glue
        (row 631 200006045383540600002 3 (by unfold valid; decide +kernel))
        (row 632 200000659696956000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 633 200019359040953910002 11 (by unfold valid; decide +kernel))
        (glue
          (row 634 200001112181211100002 3 (by unfold valid; decide +kernel))
          (row 635 200004312272213400002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 636 200000822727228000002 13 (by unfold valid; decide +kernel))
        (row 637 200000024818420000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 638 200012215717512210002 13 (by unfold valid; decide +kernel))
        (glue
          (row 639 200002574454475200002 13 (by unfold valid; decide +kernel))
          (row 640 200000006383600000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases641to650 : block 641 650 :=
  (glue
    (glue
      (glue
        (row 641 200000063262360000002 11 (by unfold valid; decide +kernel))
        (row 642 200000999484999000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 643 200016829646928610002 3 (by unfold valid; decide +kernel))
        (glue
          (row 644 200000424474424000002 3 (by unfold valid; decide +kernel))
          (row 645 200001031555130100002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 646 200000586777685000002 7 (by unfold valid; decide +kernel))
        (row 647 200014454404454410002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 648 200029699474996920002 7 (by unfold valid; decide +kernel))
        (glue
          (row 649 200017738919837710002 13 (by unfold valid; decide +kernel))
          (row 650 200000010161010000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases651to660 : block 651 660 :=
  (glue
    (glue
      (glue
        (row 651 200001959424959100002 11 (by unfold valid; decide +kernel))
        (row 652 200000214777412000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 653 200000847989748000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 654 200000656474656000002 7 (by unfold valid; decide +kernel))
          (row 655 200002581717185200002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 656 200000033575330000002 7 (by unfold valid; decide +kernel))
        (row 657 200004014787410400002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 658 200002272666272200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 659 200010810141018010002 3 (by unfold valid; decide +kernel))
          (row 660 200000249292942000002 17 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases661to670 : block 661 670 :=
  (glue
    (glue
      (glue
        (row 661 200011770444077110002 11 (by unfold valid; decide +kernel))
        (row 662 200000151212151000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 663 200006264232462600002 23 (by unfold valid; decide +kernel))
        (glue
          (row 664 200000129424921000002 7 (by unfold valid; decide +kernel))
          (row 665 200001164616461100002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 666 200000082434280000002 7 (by unfold valid; decide +kernel))
        (row 667 200000131343131000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 668 200000165686561000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 669 200003607101706300002 11 (by unfold valid; decide +kernel))
          (row 670 200000066686660000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases671to680 : block 671 680 :=
  (glue
    (glue
      (glue
        (row 671 200003053171350300002 13 (by unfold valid; decide +kernel))
        (row 672 200000229848922000002 31 (by unfold valid; decide +kernel)))
      (glue
        (row 673 200040045222540040002 15 (by unfold valid; decide +kernel))
        (glue
          (row 674 200009134525431900002 7 (by unfold valid; decide +kernel))
          (row 675 200000027373720000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 676 200000568111865000002 3 (by unfold valid; decide +kernel))
        (row 677 200012210353012210002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 678 200001999020999100002 7 (by unfold valid; decide +kernel))
        (glue
          (row 679 200001019292910100002 3 (by unfold valid; decide +kernel))
          (row 680 200000016939610000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases681to690 : block 681 690 :=
  (glue
    (glue
      (glue
        (row 681 200006969262969600002 13 (by unfold valid; decide +kernel))
        (row 682 200000936434639000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 683 200020293767392020002 7 (by unfold valid; decide +kernel))
        (glue
          (row 684 200001356919653100002 17 (by unfold valid; decide +kernel))
          (row 685 200000019111910000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 686 200008200434002800002 29 (by unfold valid; decide +kernel))
        (row 687 200001501242105100002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 688 200001498818894100002 13 (by unfold valid; decide +kernel))
        (glue
          (row 689 200000511525115000002 3 (by unfold valid; decide +kernel))
          (row 690 200000039757930000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases691to700 : block 691 700 :=
  (glue
    (glue
      (glue
        (row 691 200006161939161600002 17 (by unfold valid; decide +kernel))
        (row 692 200008388020883800002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 693 200004204020402400002 19 (by unfold valid; decide +kernel))
        (glue
          (row 694 200000870080078000002 3 (by unfold valid; decide +kernel))
          (row 695 200000070494070000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 696 200000219313912000002 7 (by unfold valid; decide +kernel))
        (row 697 200017703434307710002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 698 200000667303766000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 699 200012163767361210002 23 (by unfold valid; decide +kernel))
          (row 700 200000028878820000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases701to710 : block 701 710 :=
  (glue
    (glue
      (glue
        (row 701 200006331717133600002 3 (by unfold valid; decide +kernel))
        (row 702 200001620616026100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 703 200003652575256300002 17 (by unfold valid; decide +kernel))
        (glue
          (row 704 200000021727120000002 17 (by unfold valid; decide +kernel))
          (row 705 200002474747474200002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 706 200000517545715000002 17 (by unfold valid; decide +kernel))
        (row 707 200003635232536300002 15 (by unfold valid; decide +kernel)))
      (glue
        (row 708 200002443545344200002 7 (by unfold valid; decide +kernel))
        (glue
          (row 709 200001155494551100002 3 (by unfold valid; decide +kernel))
          (row 710 200000384949483000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases711to720 : block 711 720 :=
  (glue
    (glue
      (glue
        (row 711 200002439868934200002 13 (by unfold valid; decide +kernel))
        (row 712 200003057545750300002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 713 200004252959252400002 17 (by unfold valid; decide +kernel))
        (glue
          (row 714 200003426535624300002 33 (by unfold valid; decide +kernel))
          (row 715 200002452696254200002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 716 200003130474031300002 3 (by unfold valid; decide +kernel))
        (row 717 200006475101574600002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 718 200011751868157110002 7 (by unfold valid; decide +kernel))
        (glue
          (row 719 200003521070125300002 3 (by unfold valid; decide +kernel))
          (row 720 200000070737070000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases721to730 : block 721 730 :=
  (glue
    (glue
      (glue
        (row 721 200006424959424600002 13 (by unfold valid; decide +kernel))
        (row 722 200026025383520620002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 723 200005835292538500002 11 (by unfold valid; decide +kernel))
        (glue
          (row 724 200000917333719000002 17 (by unfold valid; decide +kernel))
          (row 725 200000321232123000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 726 200000568545865000002 7 (by unfold valid; decide +kernel))
        (row 727 200010437737734010002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 728 200000053232350000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 729 200018689696986810002 7 (by unfold valid; decide +kernel))
          (row 730 200000601969106000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases731to740 : block 731 740 :=
  (glue
    (glue
      (glue
        (row 731 200007945737549700002 21 (by unfold valid; decide +kernel))
        (row 732 200000403404304000002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 733 200000190252091000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 734 200004716212617400002 3 (by unfold valid; decide +kernel))
          (row 735 200000020999020000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 736 200000081575180000002 15 (by unfold valid; decide +kernel))
        (row 737 200000613626316000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 738 200001322393223100002 11 (by unfold valid; decide +kernel))
        (glue
          (row 739 200013617787716310002 7 (by unfold valid; decide +kernel))
          (row 740 200000645838546000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases741to750 : block 741 750 :=
  (glue
    (glue
      (glue
        (row 741 200002885525588200002 7 (by unfold valid; decide +kernel))
        (row 742 200008142515241800002 15 (by unfold valid; decide +kernel)))
      (glue
        (row 743 200007577979775700002 3 (by unfold valid; decide +kernel))
        (glue
          (row 744 200000096010690000002 7 (by unfold valid; decide +kernel))
          (row 745 200001249515942100002 17 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 746 200011916434619110002 11 (by unfold valid; decide +kernel))
        (row 747 200005746383647500002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 748 200002196292691200002 31 (by unfold valid; decide +kernel))
        (glue
          (row 749 200002677363776200002 3 (by unfold valid; decide +kernel))
          (row 750 200000045424540000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases751to760 : block 751 760 :=
  (glue
    (glue
      (glue
        (row 751 200000514767415000002 13 (by unfold valid; decide +kernel))
        (row 752 200000614010416000002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 753 200002937040739200002 13 (by unfold valid; decide +kernel))
        (glue
          (row 754 200012112131211210002 11 (by unfold valid; decide +kernel))
          (row 755 200000701535107000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 756 200002633030336200002 13 (by unfold valid; decide +kernel))
        (row 757 200005622676226500002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 758 200002262484262200002 7 (by unfold valid; decide +kernel))
        (glue
          (row 759 200000133161331000002 41 (by unfold valid; decide +kernel))
          (row 760 200000138404831000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases761to770 : block 761 770 :=
  (glue
    (glue
      (glue
        (row 761 200021110373011120002 15 (by unfold valid; decide +kernel))
        (row 762 200001035232530100002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 763 200001603545306100002 41 (by unfold valid; decide +kernel))
        (glue
          (row 764 200003589989985300002 13 (by unfold valid; decide +kernel))
          (row 765 200001599595995100002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 766 200005024373420500002 15 (by unfold valid; decide +kernel))
        (row 767 200003985494589300002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 768 200000019626910000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 769 200004157787751400002 19 (by unfold valid; decide +kernel))
          (row 770 200001205939502100002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases771to780 : block 771 780 :=
  (glue
    (glue
      (glue
        (row 771 200008253949352800002 7 (by unfold valid; decide +kernel))
        (row 772 200001112888211100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 773 200000013666310000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 774 200000308333803000002 7 (by unfold valid; decide +kernel))
          (row 775 200000193999391000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 776 200002022818220200002 3 (by unfold valid; decide +kernel))
        (row 777 200001191757191100002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 778 200001776242677100002 3 (by unfold valid; decide +kernel))
        (glue
          (row 779 200006536666635600002 7 (by unfold valid; decide +kernel))
          (row 780 200000127737721000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases781to790 : block 781 790 :=
  (glue
    (glue
      (glue
        (row 781 200001904909409100002 19 (by unfold valid; decide +kernel))
        (row 782 200002812242218200002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 783 200011849444948110002 11 (by unfold valid; decide +kernel))
        (glue
          (row 784 200000995000599000002 19 (by unfold valid; decide +kernel))
          (row 785 200000046818640000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 786 200007996464699700002 11 (by unfold valid; decide +kernel))
        (row 787 200007176818671700002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 788 200005039424930500002 3 (by unfold valid; decide +kernel))
        (glue
          (row 789 200003864757468300002 23 (by unfold valid; decide +kernel))
          (row 790 200000333898333000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases791to800 : block 791 800 :=
  (glue
    (glue
      (glue
        (row 791 200005354828453500002 11 (by unfold valid; decide +kernel))
        (row 792 200000397434793000002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 793 200004256696652400002 47 (by unfold valid; decide +kernel))
        (glue
          (row 794 200010556717655010002 7 (by unfold valid; decide +kernel))
          (row 795 200001010696010100002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 796 200002378525873200002 7 (by unfold valid; decide +kernel))
        (row 797 200036619797916630002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 798 200001609656906100002 11 (by unfold valid; decide +kernel))
        (glue
          (row 799 200004616838616400002 3 (by unfold valid; decide +kernel))
          (row 800 200000001737100000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases801to810 : block 801 810 :=
  (glue
    (glue
      (glue
        (row 801 200010343252343010002 11 (by unfold valid; decide +kernel))
        (row 802 200000225898522000002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 803 200004899838998400002 7 (by unfold valid; decide +kernel))
        (glue
          (row 804 200000545111545000002 7 (by unfold valid; decide +kernel))
          (row 805 200002508848805200002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 806 200000059565950000002 3 (by unfold valid; decide +kernel))
        (row 807 200000222151222000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 808 200000481585184000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 809 200031032868230130002 7 (by unfold valid; decide +kernel))
          (row 810 200018984979489810002 17 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases811to820 : block 811 820 :=
  (glue
    (glue
      (glue
        (row 811 200009427818724900002 7 (by unfold valid; decide +kernel))
        (row 812 200001160313061100002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 813 200000551747155000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 814 200001122454221100002 31 (by unfold valid; decide +kernel))
          (row 815 200000401565104000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 816 200000613080316000002 11 (by unfold valid; decide +kernel))
        (row 817 200023659606956320002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 818 200005742595247500002 7 (by unfold valid; decide +kernel))
        (glue
          (row 819 200000138808831000002 11 (by unfold valid; decide +kernel))
          (row 820 200000085828580000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases821to830 : block 821 830 :=
  (glue
    (glue
      (glue
        (row 821 200000194646491000002 3 (by unfold valid; decide +kernel))
        (row 822 200003597727795300002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 823 200000344424443000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 824 200003285565582300002 7 (by unfold valid; decide +kernel))
          (row 825 200000015343510000002 31 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 826 200004082828280400002 11 (by unfold valid; decide +kernel))
        (row 827 200001970909079100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 828 200001007555700100002 11 (by unfold valid; decide +kernel))
        (glue
          (row 829 200001796747697100002 11 (by unfold valid; decide +kernel))
          (row 830 200000042595240000002 41 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases831to840 : block 831 840 :=
  (glue
    (glue
      (glue
        (row 831 200027934353439720002 17 (by unfold valid; decide +kernel))
        (row 832 200000442989244000002 41 (by unfold valid; decide +kernel)))
      (glue
        (row 833 200005167494761500002 13 (by unfold valid; decide +kernel))
        (glue
          (row 834 200006778626877600002 17 (by unfold valid; decide +kernel))
          (row 835 200000421575124000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 836 200004567909765400002 3 (by unfold valid; decide +kernel))
        (row 837 200007636545636700002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 838 200002359444953200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 839 200000575252575000002 11 (by unfold valid; decide +kernel))
          (row 840 200000155060551000002 13 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases841to850 : block 841 850 :=
  (glue
    (glue
      (glue
        (row 841 200003121474121300002 3 (by unfold valid; decide +kernel))
        (row 842 200006532333235600002 15 (by unfold valid; decide +kernel)))
      (glue
        (row 843 200017765858567710002 13 (by unfold valid; decide +kernel))
        (glue
          (row 844 200005976181679500002 7 (by unfold valid; decide +kernel))
          (row 845 200002913383319200002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 846 200005381474183500002 7 (by unfold valid; decide +kernel))
        (row 847 200008514929415800002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 848 200001408000804100002 3 (by unfold valid; decide +kernel))
        (glue
          (row 849 200006142767241600002 7 (by unfold valid; decide +kernel))
          (row 850 200000007909700000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases851to860 : block 851 860 :=
  (glue
    (glue
      (glue
        (row 851 200003059828950300002 7 (by unfold valid; decide +kernel))
        (row 852 200001434232434100002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 853 200018187666781810002 3 (by unfold valid; decide +kernel))
        (glue
          (row 854 200011223757322110002 13 (by unfold valid; decide +kernel))
          (row 855 200001350454053100002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 856 200001746242647100002 3 (by unfold valid; decide +kernel))
        (row 857 200003379464973300002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 858 200006653747356600002 7 (by unfold valid; decide +kernel))
        (glue
          (row 859 200002321444123200002 13 (by unfold valid; decide +kernel))
          (row 860 200000182444281000002 19 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases861to870 : block 861 870 :=
  (glue
    (glue
      (glue
        (row 861 200002086767680200002 17 (by unfold valid; decide +kernel))
        (row 862 200013246777642310002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 863 200023145656541320002 3 (by unfold valid; decide +kernel))
        (glue
          (row 864 200000325191523000002 17 (by unfold valid; decide +kernel))
          (row 865 200001749434947100002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 866 200002392404293200002 11 (by unfold valid; decide +kernel))
        (row 867 200001078353870100002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 868 200000896343698000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 869 200008222070222800002 3 (by unfold valid; decide +kernel))
          (row 870 200001773616377100002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases871to880 : block 871 880 :=
  (glue
    (glue
      (glue
        (row 871 200009313000313900002 3 (by unfold valid; decide +kernel))
        (row 872 200002110161011200002 29 (by unfold valid; decide +kernel)))
      (glue
        (row 873 200007238090832700002 17 (by unfold valid; decide +kernel))
        (glue
          (row 874 200000544555445000002 13 (by unfold valid; decide +kernel))
          (row 875 200000000505000000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 876 200001473232374100002 17 (by unfold valid; decide +kernel))
        (row 877 200024213797312420002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 878 200006894212498600002 3 (by unfold valid; decide +kernel))
        (glue
          (row 879 200000128696821000002 7 (by unfold valid; decide +kernel))
          (row 880 200000188060881000002 17 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases881to890 : block 881 890 :=
  (glue
    (glue
      (glue
        (row 881 200014193868391410002 11 (by unfold valid; decide +kernel))
        (row 882 200000281909182000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 883 200033577090775330002 7 (by unfold valid; decide +kernel))
        (glue
          (row 884 200000105292501000002 7 (by unfold valid; decide +kernel))
          (row 885 200000231373132000002 7 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 886 200001973474379100002 11 (by unfold valid; decide +kernel))
        (row 887 200009759979957900002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 888 200000185696581000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 889 200004642767246400002 17 (by unfold valid; decide +kernel))
          (row 890 200000227919722000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases891to900 : block 891 900 :=
  (glue
    (glue
      (glue
        (row 891 200064956898659460002 7 (by unfold valid; decide +kernel))
        (row 892 200003882434288300002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 893 200006326060623600002 21 (by unfold valid; decide +kernel))
        (glue
          (row 894 200005958616859500002 23 (by unfold valid; decide +kernel))
          (row 895 200004064585460400002 41 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 896 200000231262132000002 11 (by unfold valid; decide +kernel))
        (row 897 200012207838702210002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 898 200002149939941200002 3 (by unfold valid; decide +kernel))
        (glue
          (row 899 200005203000302500002 3 (by unfold valid; decide +kernel))
          (row 900 200000070323070000002 7 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases901to910 : block 901 910 :=
  (glue
    (glue
      (glue
        (row 901 200013447303744310002 3 (by unfold valid; decide +kernel))
        (row 902 200007669656966700002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 903 200006574737475600002 23 (by unfold valid; decide +kernel))
        (glue
          (row 904 200001753717357100002 3 (by unfold valid; decide +kernel))
          (row 905 200001070343070100002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 906 200002957030759200002 11 (by unfold valid; decide +kernel))
        (row 907 200008236393632800002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 908 200000347676743000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 909 200000425252524000002 7 (by unfold valid; decide +kernel))
          (row 910 200000350888053000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases911to920 : block 911 920 :=
  (glue
    (glue
      (glue
        (row 911 200033049777940330002 7 (by unfold valid; decide +kernel))
        (row 912 200000639505936000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 913 200014055131550410002 3 (by unfold valid; decide +kernel))
        (glue
          (row 914 200000099656990000002 3 (by unfold valid; decide +kernel))
          (row 915 200000743747347000002 11 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 916 200011211868112110002 7 (by unfold valid; decide +kernel))
        (row 917 200000115494511000002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 918 200004051515150400002 13 (by unfold valid; decide +kernel))
        (glue
          (row 919 200016693747396610002 3 (by unfold valid; decide +kernel))
          (row 920 200000576313675000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases921to930 : block 921 930 :=
  (glue
    (glue
      (glue
        (row 921 200000097626790000002 13 (by unfold valid; decide +kernel))
        (row 922 200014133292331410002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 923 200018309686903810002 3 (by unfold valid; decide +kernel))
        (glue
          (row 924 200000334737433000002 23 (by unfold valid; decide +kernel))
          (row 925 200000024121420000002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 926 200001301141103100002 7 (by unfold valid; decide +kernel))
        (row 927 200011237525732110002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 928 200000763161367000002 7 (by unfold valid; decide +kernel))
        (glue
          (row 929 200001753383357100002 7 (by unfold valid; decide +kernel))
          (row 930 200000888151888000002 21 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases931to940 : block 931 940 :=
  (glue
    (glue
      (glue
        (row 931 200046968727869640002 13 (by unfold valid; decide +kernel))
        (row 932 200002849040948200002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 933 200006227141722600002 11 (by unfold valid; decide +kernel))
        (glue
          (row 934 200009633434336900002 3 (by unfold valid; decide +kernel))
          (row 935 200001123161321100002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 936 200000670050076000002 11 (by unfold valid; decide +kernel))
        (row 937 200006986141689600002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 938 200000676383676000002 17 (by unfold valid; decide +kernel))
        (glue
          (row 939 200003357808753300002 17 (by unfold valid; decide +kernel))
          (row 940 200000767585767000002 17 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases941to950 : block 941 950 :=
  (glue
    (glue
      (glue
        (row 941 200014781464187410002 3 (by unfold valid; decide +kernel))
        (row 942 200002446272644200002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 943 200039737151737930002 11 (by unfold valid; decide +kernel))
        (glue
          (row 944 200000202333202000002 3 (by unfold valid; decide +kernel))
          (row 945 200002976424679200002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 946 200001724393427100002 7 (by unfold valid; decide +kernel))
        (row 947 200006626474626600002 7 (by unfold valid; decide +kernel)))
      (glue
        (row 948 200000476363674000002 19 (by unfold valid; decide +kernel))
        (glue
          (row 949 200004060363060400002 3 (by unfold valid; decide +kernel))
          (row 950 200001068101860100002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases951to960 : block 951 960 :=
  (glue
    (glue
      (glue
        (row 951 200034840191048430002 19 (by unfold valid; decide +kernel))
        (row 952 200001090858090100002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 953 200018758090857810002 7 (by unfold valid; decide +kernel))
        (glue
          (row 954 200001137898731100002 11 (by unfold valid; decide +kernel))
          (row 955 200000947070749000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 956 200000313191313000002 7 (by unfold valid; decide +kernel))
        (row 957 200015727626727510002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 958 200002712979217200002 17 (by unfold valid; decide +kernel))
        (glue
          (row 959 200004086020680400002 3 (by unfold valid; decide +kernel))
          (row 960 200000032222230000002 11 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases961to970 : block 961 970 :=
  (glue
    (glue
      (glue
        (row 961 200008340484043800002 11 (by unfold valid; decide +kernel))
        (row 962 200001537545735100002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 963 200008237747732800002 37 (by unfold valid; decide +kernel))
        (glue
          (row 964 200000786767687000002 3 (by unfold valid; decide +kernel))
          (row 965 200006937686739600002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 966 200001342818243100002 11 (by unfold valid; decide +kernel))
        (row 967 200008355101553800002 3 (by unfold valid; decide +kernel)))
      (glue
        (row 968 200000347202743000002 3 (by unfold valid; decide +kernel))
        (glue
          (row 969 200011470101074110002 29 (by unfold valid; decide +kernel))
          (row 970 200000976303679000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases971to980 : block 971 980 :=
  (glue
    (glue
      (glue
        (row 971 200005746222647500002 3 (by unfold valid; decide +kernel))
        (row 972 200037895696598730002 17 (by unfold valid; decide +kernel)))
      (glue
        (row 973 200001945696549100002 3 (by unfold valid; decide +kernel))
        (glue
          (row 974 200005004323400500002 3 (by unfold valid; decide +kernel))
          (row 975 200000085959580000002 19 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 976 200000019323910000002 7 (by unfold valid; decide +kernel))
        (row 977 200017037040730710002 11 (by unfold valid; decide +kernel)))
      (glue
        (row 978 200000663343366000002 13 (by unfold valid; decide +kernel))
        (glue
          (row 979 200043953373359340002 7 (by unfold valid; decide +kernel))
          (row 980 200000740343047000002 3 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases981to990 : block 981 990 :=
  (glue
    (glue
      (glue
        (row 981 200010160555061010002 7 (by unfold valid; decide +kernel))
        (row 982 200018517686715810002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 983 200031083818380130002 3 (by unfold valid; decide +kernel))
        (glue
          (row 984 200000627808726000002 7 (by unfold valid; decide +kernel))
          (row 985 200006667686766600002 13 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 986 200006011424110600002 3 (by unfold valid; decide +kernel))
        (row 987 200001645383546100002 23 (by unfold valid; decide +kernel)))
      (glue
        (row 988 200010768111867010002 3 (by unfold valid; decide +kernel))
        (glue
          (row 989 200001152505251100002 17 (by unfold valid; decide +kernel))
          (row 990 200000762757267000002 21 (by unfold valid; decide +kernel))))))

set_option maxRecDepth 8192 in
private theorem cases991to1000 : block 991 1000 :=
  (glue
    (glue
      (glue
        (row 991 200002165666561200002 7 (by unfold valid; decide +kernel))
        (row 992 200000008252800000002 13 (by unfold valid; decide +kernel)))
      (glue
        (row 993 200003073545370300002 7 (by unfold valid; decide +kernel))
        (glue
          (row 994 200002756919657200002 3 (by unfold valid; decide +kernel))
          (row 995 200000332292233000002 3 (by unfold valid; decide +kernel)))))
    (glue
      (glue
        (row 996 200000047585740000002 17 (by unfold valid; decide +kernel))
        (row 997 200009269888962900002 19 (by unfold valid; decide +kernel)))
      (glue
        (row 998 200003743171347300002 13 (by unfold valid; decide +kernel))
        (glue
          (row 999 200003050393050300002 13 (by unfold valid; decide +kernel))
          (row 1000 200000026979620000002 3 (by unfold valid; decide +kernel))))))

private theorem complete : block 51 1000 :=
  (glue
    (glue
      (glue
        (glue
          (glue
            (glue
              cases51to60
              cases61to70)
            (glue
              cases71to80
              (glue
                cases81to90
                cases91to100)))
          (glue
            (glue
              cases101to110
              (glue
                cases111to120
                cases121to130))
            (glue
              cases131to140
              (glue
                cases141to150
                cases151to160))))
        (glue
          (glue
            (glue
              cases161to170
              (glue
                cases171to180
                cases181to190))
            (glue
              cases191to200
              (glue
                cases201to210
                cases211to220)))
          (glue
            (glue
              cases221to230
              (glue
                cases231to240
                cases241to250))
            (glue
              cases251to260
              (glue
                cases261to270
                cases271to280)))))
      (glue
        (glue
          (glue
            (glue
              cases281to290
              (glue
                cases291to300
                cases301to310))
            (glue
              cases311to320
              (glue
                cases321to330
                cases331to340)))
          (glue
            (glue
              cases341to350
              (glue
                cases351to360
                cases361to370))
            (glue
              cases371to380
              (glue
                cases381to390
                cases391to400))))
        (glue
          (glue
            (glue
              cases401to410
              (glue
                cases411to420
                cases421to430))
            (glue
              cases431to440
              (glue
                cases441to450
                cases451to460)))
          (glue
            (glue
              cases461to470
              (glue
                cases471to480
                cases481to490))
            (glue
              cases491to500
              (glue
                cases501to510
                cases511to520))))))
    (glue
      (glue
        (glue
          (glue
            (glue
              cases521to530
              (glue
                cases531to540
                cases541to550))
            (glue
              cases551to560
              (glue
                cases561to570
                cases571to580)))
          (glue
            (glue
              cases581to590
              (glue
                cases591to600
                cases601to610))
            (glue
              cases611to620
              (glue
                cases621to630
                cases631to640))))
        (glue
          (glue
            (glue
              cases641to650
              (glue
                cases651to660
                cases661to670))
            (glue
              cases671to680
              (glue
                cases681to690
                cases691to700)))
          (glue
            (glue
              cases701to710
              (glue
                cases711to720
                cases721to730))
            (glue
              cases731to740
              (glue
                cases741to750
                cases751to760)))))
      (glue
        (glue
          (glue
            (glue
              cases761to770
              (glue
                cases771to780
                cases781to790))
            (glue
              cases791to800
              (glue
                cases801to810
                cases811to820)))
          (glue
            (glue
              cases821to830
              (glue
                cases831to840
                cases841to850))
            (glue
              cases851to860
              (glue
                cases861to870
                cases871to880))))
        (glue
          (glue
            (glue
              cases881to890
              (glue
                cases891to900
                cases901to910))
            (glue
              cases911to920
              (glue
                cases921to930
                cases931to940)))
          (glue
            (glue
              cases941to950
              (glue
                cases951to960
                cases961to970))
            (glue
              cases971to980
              (glue
                cases981to990
                cases991to1000)))))))

end OMA.A113575Block

theorem OMA.solution : OMA.R_oeis_a113575_R1.H1 :=
  OMA.A113575Block.complete
