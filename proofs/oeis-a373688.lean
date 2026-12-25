import OMAStatements.S_oeis_a373688

/-!
# Every positive integer is a practical number plus two hexagonal numbers

Source: https://oeis.org/A373688
Credit: @MonMothma1ABY

Somu and Tran, On Sums of Practical Numbers and Polygonal Numbers,
J. Integer Sequences 27 (2024), Article 24.5.1, Sections 2 and 5,
Conjecture 14 for s = 6. https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf

After replacing the index by x + 1, the polynomial F(x) = 2x² + 3x + 1
has odd derivative. Choose a solution to F(x) + F(y) ≡ n modulo 8
with prescribed derivative ratio modulo 16. Lift to a power A of two
while preserving the ratio. The final 4 binary digits can then be
matched by short shifts of x and y by multiples of A, so the sum stays
strictly below n. A finite check covers the smaller scales.
-/

open OMA.S_oeis_a373688

/-- Subsets of the divisors of 2^k give every sum from zero through 2^(k+1) - 1. -/
private lemma binary_divisor_sum (k m : ℕ) (h : m < 2 * 2 ^ k) :
    ∃ S : Finset ℕ, S ⊆ (2 ^ k : ℕ).divisors ∧ (∑ d ∈ S, d) = m := by
  induction k generalizing m with
  | zero =>
    norm_num at h
    interval_cases m
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have he : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
    have hsub : (2 ^ k : ℕ).divisors ⊆ (2 ^ (k + 1) : ℕ).divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp hd).1.trans (pow_dvd_pow 2 (Nat.le_succ k)), by positivity⟩
    by_cases hl : m < 2 ^ (k + 1)
    · obtain ⟨S, hS, hsum⟩ := ih m (by rwa [← he])
      exact ⟨S, hS.trans hsub, hsum⟩
    obtain ⟨S, hS, hsum⟩ := ih (m - 2 ^ (k + 1)) (by rw [← he]; omega)
    have hnew : 2 ^ (k + 1) ∉ S := by
      intro hs
      have hp : 0 < (2 : ℕ) ^ k := by positivity
      have := Nat.le_of_dvd hp (Nat.mem_divisors.mp (hS hs)).1
      omega
    refine ⟨insert (2 ^ (k + 1)) S, Finset.insert_subset ?_ (hS.trans hsub), ?_⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by positivity⟩
    · rw [Finset.sum_insert hnew, hsum]
      omega

private lemma practical_two_pow_mul_odd (k t : ℕ) (ht : 0 < t)
    (h : t ≤ 2 * 2 ^ k) (ho : Odd t) : IsPractical (2 ^ k * t) := by
  refine ⟨by positivity, ?_⟩
  intro m _ hm
  by_cases h1 : t = 1
  · subst t
    simp only [mul_one] at hm ⊢
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    exact binary_divisor_sum k m (by omega)
  have hq : m / t ≤ 2 ^ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  obtain ⟨S, hS, hs⟩ := binary_divisor_sum k (m % t) ((Nat.mod_lt _ ht).trans_le h)
  obtain ⟨T, hT, ht'⟩ := binary_divisor_sum k (m / t) (by omega)
  have hcop : t.Coprime (2 ^ k) := (Nat.coprime_two_right.mpr ho).pow_right k
  have hdis : Disjoint S (T.image (t * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
    exact h1 (hcop.eq_one_of_dvd
      ((Nat.dvd_mul_right t e).trans (Nat.mem_divisors.mp (hS hd)).1))
  refine ⟨S ∪ T.image (t * ·), ?_, ?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by positivity⟩
    rcases Finset.mem_union.mp hd with hds | hdt
    · exact (Nat.mem_divisors.mp (hS hds)).1.trans (Nat.dvd_mul_right _ _)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hdt
      rw [mul_comm (2 ^ k) t]
      exact mul_dvd_mul_left t (Nat.mem_divisors.mp (hT he)).1
  · rw [Finset.sum_union hdis, hs, Finset.sum_image, ← Finset.mul_sum, ht']
    · exact Nat.mod_add_div m t
    · exact fun _ _ _ _ he => Nat.mul_left_cancel ht he

/-- Absorb even factors of t into the power of two, then use the odd case. -/
theorem practical_two_pow_mul (k t : ℕ) (ht : 0 < t) (h : t ≤ 2 * 2 ^ k) :
    IsPractical (2 ^ k * t) := by
  induction t using Nat.strong_induction_on generalizing k with
  | h t ih =>
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ho
    · rw [show 2 ^ k * (u + u) = 2 ^ (k + 1) * u by ring]
      exact ih u (by omega) (k + 1) (by omega) (by rw [pow_succ]; omega)
    · exact practical_two_pow_mul_odd k t ht h ho

/-- If every residue modulo m is represented by a sum s in [L,B],
then every B < n ≤ L + 2m² has 0 < n - s = mt with t ≤ 2m. -/
private theorem coverInterval (k L B W : ℕ)
    (hc : ∀ r : Fin (2 ^ k), ∃ x y : Fin W,
        L ≤ hexagonal x.val + hexagonal y.val ∧
        hexagonal x.val + hexagonal y.val ≤ B ∧
        (hexagonal x.val + hexagonal y.val) % (2 ^ k) = r.val)
    (n : ℕ) (hn : B < n) (hN : n ≤ L + 2 ^ k * (2 * 2 ^ k)) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + hexagonal x + hexagonal y := by
  have hm : 0 < (2 : ℕ) ^ k := by positivity
  obtain ⟨x, y, hl, hb, hr⟩ := hc ⟨n % 2 ^ k, Nat.mod_lt _ hm⟩
  let s := hexagonal x.val + hexagonal y.val
  change L ≤ s at hl
  change s ≤ B at hb
  change s % 2 ^ k = n % 2 ^ k at hr
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (hb.trans hn.le)).mp hr
  have htpos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have htle : t ≤ 2 * 2 ^ k := Nat.le_of_mul_le_mul_left
    (by rw [← ht]; omega) hm
  refine ⟨2 ^ k * t, x.val, y.val, practical_two_pow_mul k t htpos htle, ?_⟩
  rw [add_assoc]
  change n = 2 ^ k * t + s
  omega


set_option maxHeartbeats 2000000 in
private theorem hexagonal_finite (n : ℕ) (hn : 0 < n) (hN : n ≤ 8192) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + hexagonal x + hexagonal y := by
  by_cases h₁ : n ≤ 132
  · have base : ∀ i : Fin 132, ∃ x y : Fin 9, ∃ k : Fin 8,
        let s := hexagonal x.val + hexagonal y.val
        let m := (2 : ℕ) ^ k.val
        let t := (i.val + 1 - s) / m
        0 < t ∧ t ≤ 2 * m ∧ i.val + 1 = m * t + s := by
      decide +kernel
    obtain ⟨x,y,k,h⟩ := base ⟨n-1, by omega⟩
    dsimp only at h
    rw [show n - 1 + 1 = n by omega] at h
    let t := (n - (hexagonal x.val + hexagonal y.val)) / 2 ^ k.val
    change 0 < t ∧ t ≤ 2 * 2 ^ k.val ∧
        n = 2 ^ k.val * t + (hexagonal x.val + hexagonal y.val) at h
    refine ⟨_,x.val,y.val,practical_two_pow_mul k.val t h.1 h.2.1,?_⟩
    rw [add_assoc]
    exact h.2.2
  by_cases h₂ : n ≤ 306
  · exact coverInterval 4 0 132 7 (by decide +kernel) n (by omega) (by norm_num; omega)
  by_cases h₃ : n ≤ 996
  · exact coverInterval 5 0 306 10 (by decide +kernel) n (by omega) (by norm_num; omega)
  exact coverInterval 6 0 996 18 (by decide +kernel) n (by omega) hN

/-- The hexagonal number of index x+1 has an odd linear coefficient. -/
private def HexagonalShifted (x : ℕ) := 2 * x ^ 2 + 3 * x + 1

private lemma shift_value (x : ℕ) : hexagonal (x + 1) = HexagonalShifted x := by
  unfold hexagonal HexagonalShifted
  rw [show 2 * (x + 1) - 1 = 2 * x + 1 by omega]
  ring

/-- The ratio of the two linear coefficients is chosen to cover all 16
residues by short steps in the last lift. -/
private def HexagonalSlope (n : ℕ) := if n % 2 = 0 then 9 else 5

private lemma HexagonalSeed (n : ℕ) :
    ∃ x y : ℕ, x < 8 ∧ y < 8 ∧
      HexagonalShifted x + HexagonalShifted y ≡ n [MOD 8] ∧
      4 * x + 3 ≡ HexagonalSlope n * (4 * y + 3) [MOD 16] := by
  have base : ∀ i : Fin 8, ∃ x y : Fin 8,
      (HexagonalShifted x.val + HexagonalShifted y.val) % 8 = i.val ∧
      (4 * x.val + 3) % 16 = (HexagonalSlope i.val * (4 * y.val + 3)) % 16 := by
    decide +kernel
  obtain ⟨x,y,h,g⟩ := base ⟨n % 8, by omega⟩
  have he : HexagonalSlope (n % 8) = HexagonalSlope n := by
    unfold HexagonalSlope
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
  refine ⟨x,y,x.isLt,y.isLt,h,?_⟩
  change (4 * x.val + 3) % 16 = (HexagonalSlope (n % 8) * (4 * y.val + 3)) % 16 at g
  rw [he] at g
  exact g

/-- Lift by one binary digit, changing only y and keeping the HexagonalSlope ratio. -/
private lemma HexagonalLift_pair (n k : ℕ) (hk : 3 ≤ k) :
    ∃ x y : ℕ, x < 2 ^ k ∧ y < 2 ^ k ∧
      HexagonalShifted x + HexagonalShifted y ≡ n [MOD 2 ^ k] ∧
      4 * x + 3 ≡ HexagonalSlope n * (4 * y + 3) [MOD 16] := by
  induction k, hk using Nat.le_induction with
  | base => exact HexagonalSeed n
  | succ k hk ih =>
    obtain ⟨x,y,hx,hy,hs,hg⟩ := ih
    rw [pow_succ]
    let A := 2 ^ k
    have ha : 8 ∣ A := Nat.pow_dvd_pow 2 hk
    change x < A at hx
    change y < A at hy
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hs
    change (n : ℤ) - ↑(HexagonalShifted x + HexagonalShifted y) = (A : ℤ) * z at hz
    push_cast at hz
    rcases Int.even_or_odd z with ⟨w,hw⟩ | ⟨w,hw⟩
    · refine ⟨x,y,by omega,by omega,?_,hg⟩
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨w, ?_⟩
      change (n : ℤ) - ↑(HexagonalShifted x + HexagonalShifted y) = ↑(A * 2) * w
      push_cast
      rw [hz,hw]
      ring
    · refine ⟨x,y+A,by omega,by omega,?_,?_⟩
      · have hstep : HexagonalShifted (y + A) = HexagonalShifted y + A * (4*y + 3 + 2*A) := by
          unfold HexagonalShifted
          ring
        rw [hstep, Nat.modEq_iff_dvd]
        refine ⟨w - (2 * y + 1 + 1 * (A : ℤ)), ?_⟩
        change (n : ℤ) - ↑(HexagonalShifted x + (HexagonalShifted y + A * (4*y + 3 + 2*A))) =
          ↑(A * 2) * (w - (2 * y + 1 + 1 * (A : ℤ)))
        push_cast
        rw [hw] at hz
        linear_combination hz
      · have ht : 4 * y + 3 ≡ 4 * (y + A) + 3 [MOD 16] := by
          obtain ⟨b,hb⟩ := ha
          unfold Nat.ModEq
          omega
        exact hg.trans (ht.mul_left _)

/-- Each linear coefficient is odd and therefore invertible modulo 16. -/
private lemma HexagonalChoose_digit (y w : ℕ) :
    ∃ d : ℕ, d < 16 ∧ (4 * y + 3) * d ≡ w [MOD 16] := by
  have base : ∀ z : Fin 16, ∃ u : Fin 16, ((4*z.val+3)*u.val) % 16 = 1 := by
    decide +kernel
  obtain ⟨u, hu⟩ := base ⟨y % 16, by omega⟩
  have e : (4 * (y % 16) + 3) * u.val ≡ 1 [MOD 16] := hu
  have h := (((Nat.mod_modEq y 16).symm.mul_left 4).add_right 3).mul_right u.val
  refine ⟨u.val * w % 16, by omega, ?_⟩
  apply ((Nat.mod_modEq (u.val*w) 16).mul_left (4*y+3)).trans
  rw [← mul_assoc]
  simpa only [one_mul] using (h.trans e).mul_right w

private lemma HexagonalLast_digit {A x y r i j w : ℕ} (ha : 8 ∣ A)
    (hs : 4*x+3 ≡ r * (4*y+3) [MOD 16])
    (hd : (4*y+3)*(r*i+j) ≡ w [MOD 16]) :
    HexagonalShifted (x+A*i) + HexagonalShifted (y+A*j) ≡
      HexagonalShifted x + HexagonalShifted y + A*w [MOD A*16] := by
  have hlin : (4*x+3)*i + (4*y+3)*j ≡ w [MOD 16] := by
    apply ((hs.mul_right i).add_right ((4*y+3)*j)).trans
    rw [show r * (4*y+3)*i + (4*y+3)*j = (4*y+3)*(r*i+j) by ring]
    exact hd
  have hquad : 2*A*(i^2+j^2) ≡ 0 [MOD 16] := by
    obtain ⟨u,hu⟩ := ha
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨u*(i^2+j^2), by rw [hu]; ring⟩
  have h := (hlin.add hquad).mul_left' A
  rw [add_zero] at h
  convert (h.add_left (HexagonalShifted x + HexagonalShifted y)) using 1
  unfold HexagonalShifted
  ring

private lemma shift_bound (x A i : ℕ) (hx : x < A) :
    HexagonalShifted (x+A*i) ≤ 2 * (i+1)^2 * A^2 := by
  have h : x+A*i+1 ≤ (i+1)*A := by rw [add_mul,one_mul,mul_comm i]; omega
  calc
    _ ≤ 2 * (x+A*i+1)^2 := by unfold HexagonalShifted; nlinarith
    _ ≤ 2 * ((i+1)*A)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

/-- At scale A, both tested slopes give a square box small enough to leave
a positive multiple of 16A. -/
private lemma HexagonalShort_pair (n k : ℕ) (hk : 3 ≤ k)
    (hn : 128 * (2^k)^2 < n) :
    ∃ x y : ℕ, HexagonalShifted x + HexagonalShifted y < n ∧
      HexagonalShifted x + HexagonalShifted y ≡ n [MOD 2^k * 16] := by
  let A := 2^k
  obtain ⟨x,y,hx,hy,hxy,hs⟩ := HexagonalLift_pair n k hk
  have hbase : HexagonalShifted x + HexagonalShifted y ≤ n := by
    have h₁ : HexagonalShifted x ≤ 2*A^2 := by simpa using shift_bound x A 0 hx
    have h₂ : HexagonalShifted y ≤ 2*A^2 := by simpa using shift_bound y A 0 hy
    change 128 * A^2 < n at hn
    omega
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hbase).mp hxy
  have hw' : n = HexagonalShifted x + HexagonalShifted y + A*w := by dsimp [A]; omega
  obtain ⟨d,hd,hc⟩ := HexagonalChoose_digit y w
  have base : ∀ r : Fin 2, ∀ d : Fin 16, ∃ i j : Fin 5,
      (HexagonalSlope r.val * i.val + j.val) % 16 = d.val := by
    decide +kernel
  obtain ⟨i', j', hij'⟩ := base ⟨n % 2, by omega⟩ ⟨d, hd⟩
  let i := i'.val
  let j := j'.val
  have hij : HexagonalSlope n * i + j ≡ d [MOD 16] := by
    change (HexagonalSlope (n % 2) * i + j) % 16 = d at hij'
    rw [show HexagonalSlope (n % 2) = HexagonalSlope n by simp [HexagonalSlope]] at hij'
    exact hij'.trans (Nat.mod_eq_of_lt hd).symm
  have hbox : 2 * (i+1)^2 + 2 * (j+1)^2 ≤ 128 := by
    have h₁ := Nat.pow_le_pow_left (show i + 1 ≤ 5 from i'.isLt) 2
    have h₂ := Nat.pow_le_pow_left (show j + 1 ≤ 5 from j'.isLt) 2
    omega
  refine ⟨x+A*i, y+A*j, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hn
    have h := Nat.mul_le_mul_right (A^2) hbox
    rw [add_mul] at h
    exact (Nat.add_le_add (shift_bound x A i hx) (shift_bound y A j hy)).trans h
  · have h := HexagonalLast_digit (A := A) (i := i) (j := j) (w := w)
      (Nat.pow_dvd_pow 2 hk) hs ((hij.mul_left _).trans hc)
    rwa [← hw'] at h

private lemma HexagonalScale_exists (n : ℕ) (hn : 8192 < n) :
    ∃ k : ℕ, 3 ≤ k ∧ 128 * (2^k)^2 < n ∧ n ≤ 2 * (2^(k+4))^2 := by
  have hex : ∃ k : ℕ, n ≤ 2 * (2^(k+4))^2 := by
    refine ⟨n, ?_⟩
    have h := Nat.lt_two_pow_self (n := n + 4)
    have h' := Nat.le_self_pow (by decide : 2 ≠ 0) (2^(n+4))
    omega
  let k := Nat.find hex
  have hhi : n ≤ 2 * (2^(k+4))^2 := Nat.find_spec hex
  have hk : 3 ≤ k := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+4 ≤ 6 by omega)
    have h₂ := Nat.pow_le_pow_left h₁ 2
    omega
  refine ⟨k,hk,?_,hhi⟩
  have hlo := lt_of_not_ge (Nat.find_min hex (show k - 1 < Nat.find hex by change k-1 < k; omega))
  rw [show k - 1 + 4 = k + 3 by omega, pow_add] at hlo
  rw [show 128 * (2^k)^2 = 2 * (2^k * 2^3)^2 by ring]
  exact hlo

private theorem hexagonal_large (n : ℕ) (hn : 8192 < n) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + hexagonal x + hexagonal y := by
  obtain ⟨k,hk,hl,hu⟩ := HexagonalScale_exists n hn
  obtain ⟨x,y,hxy,he⟩ := HexagonalShort_pair n k hk hl
  have hp : 2^k * 16 = (2:ℕ)^(k+4) := by rw [pow_add]; rfl
  rw [hp] at he
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hxy.le).mp he
  have ht₀ : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have ht₁ : t ≤ 2 * 2^(k+4) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+4) by positivity)
    rw [← ht, show 2^(k+4) * (2 * 2^(k+4)) = 2 * (2^(k+4))^2 by ring]
    omega
  refine ⟨_,x+1,y+1,practical_two_pow_mul (k+4) t ht₀ ht₁,?_⟩
  rw [shift_value, shift_value]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a373688.main := by
  intro n hn
  rcases le_or_gt n 8192 with h | h
  · exact hexagonal_finite n hn h
  · exact hexagonal_large n h
