import OMAStatements.S_oeis_a375582

/-!
# Every positive integer is a practical number plus two decagonal numbers

Source: https://oeis.org/A375582
Credit: @MonMothma1ABY

Somu and Tran, On Sums of Practical Numbers and Polygonal Numbers,
J. Integer Sequences 27 (2024), Article 24.5.1, Sections 2 and 5,
Conjecture 14 for s = 10. https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf

After replacing the index by x + 1, the polynomial F(x) = 4x² + 5x + 1
has odd derivative. Choose a solution to F(x) + F(y) ≡ n modulo 16
with prescribed derivative ratio modulo 64. Lift to a power A of two
while preserving the ratio. The final 6 binary digits can then be
matched by short shifts of x and y by multiples of A, so the sum stays
strictly below n. A finite check covers the smaller scales.
-/

open OMA.S_oeis_a375582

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


private lemma practical_sum_zero {p : ℕ} (hp : IsPractical p) (m : ℕ) (hm : m ≤ p) :
    ∃ S : Finset ℕ, S ⊆ p.divisors ∧ (∑ d ∈ S, d) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact hp.2 m h hm

/-- Extend a practical number by a small factor. The unscaled summands
are all at most the remainder, hence smaller than the scaling factor. -/
private lemma practical_extend (p q : ℕ) (hp : IsPractical p) (hq : 0 < q)
    (hq' : q ≤ p + 1) : IsPractical (p * q) := by
  have hpq : 0 < p * q := Nat.mul_pos hp.1 hq
  refine ⟨hpq, ?_⟩
  intro m _ hm
  have hr : m % q < q := Nat.mod_lt _ hq
  have hdiv : m / q ≤ p := Nat.div_le_of_le_mul (by rwa [mul_comm])
  obtain ⟨S, hS, hs⟩ := practical_sum_zero hp (m % q) (by omega)
  obtain ⟨T, hT, ht⟩ := practical_sum_zero hp (m / q) hdiv
  have hdis : Disjoint S (T.image (q * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    have hepos := Nat.pos_of_mem_divisors (hT he)
    have hsum : q * e ≤ ∑ x ∈ S, x :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    have hle : q ≤ q * e := Nat.le_mul_of_pos_right _ hepos
    omega
  refine ⟨S ∪ T.image (q * ·), ?_, ?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hpq.ne'⟩
    rcases Finset.mem_union.mp hd with h | h
    · exact (Nat.mem_divisors.mp (hS h)).1.trans (Nat.dvd_mul_right _ _)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      rw [mul_comm p q]
      exact mul_dvd_mul_left q (Nat.mem_divisors.mp (hT he)).1
  · rw [Finset.sum_union hdis, hs, Finset.sum_image, ← Finset.mul_sum, ht]
    · exact Nat.mod_add_div m q
    · exact fun _ _ _ _ h => Nat.mul_left_cancel hq h

/-- Four additional practical numbers suffice for the small exceptions. -/
private def works (p k : ℕ) : Prop :=
  p = 18 ∨ p = 36 ∨ p = 42 ∨ p = 132 ∨
    0 < p ∧ p % 2 ^ k = 0 ∧ p ≤ 2 ^ k * (2 * 2 ^ k)

private instance (p k : ℕ) : Decidable (works p k) := by unfold works; infer_instance

private theorem works_sound (p k : ℕ) (h : works p k) : IsPractical p := by
  have h₆ : IsPractical 6 := practical_two_pow_mul 1 3 (by decide) (by decide)
  have h₁₂ : IsPractical 12 := practical_two_pow_mul 2 3 (by decide) (by decide)
  rcases h with rfl | rfl | rfl | rfl | ⟨hp,hd,hb⟩
  · exact practical_extend 6 3 h₆ (by decide) (by decide)
  · exact practical_extend 12 3 h₁₂ (by decide) (by decide)
  · exact practical_extend 6 7 h₆ (by decide) (by decide)
  · exact practical_extend 12 11 h₁₂ (by decide) (by decide)
  · obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero hd
    have ht : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,mul_zero] at hp
      omega
    exact practical_two_pow_mul k t ht (Nat.le_of_mul_le_mul_left hb (by positivity))

private def verifyRows (p : ℕ → ℕ → Bool) (stop : ℕ) : ℕ → List ℕ → Bool
  | i, [] => i == stop
  | i, x :: xs => p i x && verifyRows p stop (i + 1) xs

private theorem checkedRow (p : ℕ → ℕ → Bool) (stop i : ℕ) (xs : List ℕ)
    (h : verifyRows p stop i xs = true)
    (r : ℕ) (hi : i ≤ r) (hr : r < stop) : ∃ x, p r x = true := by
  induction xs generalizing i with
  | nil => simp [verifyRows] at h; omega
  | cons x xs ih =>
    simp only [verifyRows, Bool.and_eq_true] at h
    by_cases he : i = r
    · subst i
      exact ⟨x, h.1⟩
    · exact ih (i + 1) h.2 (by omega)

/-- Pack the exponent k and the indices x, y as 256k + 16x + y. -/
private def directCheck (n v : ℕ) : Bool :=
  decide (works (n - (decagonal (v / 16 % 16) + decagonal (v % 16))) (v / 256))

/-- Pack the two indices x, y as 64x + y. -/
private def residueCheck (m L B r v : ℕ) : Bool :=
  let s := decagonal (v / 64) + decagonal (v % 64)
  decide (L ≤ s ∧ s ≤ B ∧ s % m = r)

/-- A sum in [L,B] for each residue modulo m covers the interval B < n ≤ L + 2m². -/
private theorem coverInterval (k L B : ℕ) (rows : List ℕ)
    (hc : verifyRows (residueCheck (2 ^ k) L B) (2 ^ k) 0 rows = true)
    (n : ℕ) (hn : B < n) (hN : n ≤ L + 2 ^ k * (2 * 2 ^ k)) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + decagonal x + decagonal y := by
  have hm : 0 < (2 : ℕ) ^ k := by positivity
  obtain ⟨v, hv⟩ := checkedRow _ _ _ _ hc (n % 2 ^ k) (Nat.zero_le _) (Nat.mod_lt _ hm)
  let s := decagonal (v / 64) + decagonal (v % 64)
  have hs : L ≤ s ∧ s ≤ B ∧ s % 2 ^ k = n % 2 ^ k := of_decide_eq_true hv
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (hs.2.1.trans hn.le)).mp hs.2.2
  have htpos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have htle : t ≤ 2 * 2 ^ k := Nat.le_of_mul_le_mul_left
    (by rw [← ht]; omega) hm
  refine ⟨2 ^ k * t, v / 64, v % 64, practical_two_pow_mul k t htpos htle, ?_⟩
  rw [add_assoc]
  change n = 2 ^ k * t + s
  omega

private def rows0 : List ℕ :=
  [0, 256, 272, 512, 528, 256, 272, 768, 784, 785, 32, 512, 528, 529, 545, 1024, 1040, 256,
   272, 512, 528, 529, 545, 768, 784, 785, 1057, 512, 528, 529, 545, 1280, 1296, 1297, 801, 512,
   528, 529, 545, 768, 784, 256, 272, 273, 304, 544, 545, 1024, 1040, 1041, 801, 288, 289, 320,
   560, 768, 784, 785, 1057, 802, 818, 290, 560, 1536, 1552, 1553, 801, 1058, 304, 305, 321, 768,
   784, 785, 1569, 802, 818, 819, 306, 1024, 1040, 1041, 801, 1570, 1074, 1331, 835, 768, 784, 785,
   1057, 802, 818, 819, 321, 1280, 1296, 1297, 801, 1058, 1586, 1075, 835, 768, 784, 785, 1313, 802,
   818, 819, 1347, 1024, 1040, 1041, 801, 1314, 1074, 1587, 835, 768, 784, 785, 1057, 802, 818, 819,
   1091, 1792, 1808, 1809, 801, 512, 528, 529, 835, 1348, 338, 1824, 1825, 802, 818, 544, 545, 1024,
   1040, 1041, 816, 1826, 1074, 1331, 835, 546, 1108, 1056, 1057, 1841, 818, 819, 560, 1280, 1296, 1297,
   609, 1058, 1842, 1075, 835, 1604, 562, 1312, 1313, 1073, 833, 819, 1347, 1024, 1040, 1041, 340, 1314,
   1074, 1843, 835, 576, 577, 1056, 1057, 1329, 848, 1858, 1091, 1536, 1552, 1553, 355, 1058, 1330, 1075,
   835, 1348, 1620, 1568, 1569, 1073, 848, 1090, 1859, 1024, 1040, 1041, 579, 1570, 1074, 1331, 850, 1092,
   592, 1056, 1057, 1585, 626, 1346, 1091, 1280, 1296, 1297, 594, 1058, 1586, 1075, 865, 1860, 1364, 1312,
   1313, 1073, 641, 1090, 1347, 1024, 1040, 1041, 1381, 1314, 1074, 1587, 865, 1092, 1108, 1056, 1057, 1329,
   357, 1602, 1091, 2048, 2064, 2065, 609, 1058, 1330, 1075, 880, 1348, 1876, 2080, 2081, 1073, 596, 1090,
   1603, 1024, 1040, 1041, 1637, 2082, 1074, 1331, 880, 1092, 1108, 1056, 1057, 2097, 611, 1346, 1091, 1280,
   1296, 1297, 1125, 1058, 2098, 1075, 880, 1604, 1364, 1312, 1313, 1073, 387, 1090, 1347, 1024, 1040, 1041,
   1381, 1314, 1074, 2099, 658, 1092, 1108, 1056, 1057, 1329, 626, 2114, 1091, 1536, 1552, 1553, 1125, 1058,
   1330, 1075, 658, 1348, 1620, 1568, 1569, 1073, 1398, 1090, 2115, 1024, 1040, 1041, 1893, 1570, 1074, 1331,
   613, 1092, 1108, 1056, 1057, 1585, 1142, 1346, 1091, 1280, 1296, 1297, 1125, 1058, 1586, 1075, 628, 2116,
   1364, 1312, 1313, 1073, 1654, 1090, 1347, 1024, 1040, 1041, 1381, 1314, 1074, 1587, 673, 1092, 1108, 1056,
   1057, 1329, 1142, 1602, 1091, 1792, 1808, 1809, 1125, 1058, 1330, 1075, 643, 1348, 2132, 1824, 1825, 1073,
   1398, 1090, 1603, 1024, 1040, 1041, 1637, 1826, 1074, 1331, 673, 1092, 1108, 1056, 1057, 1841, 1142, 1346,
   1091, 1280, 1296, 1297, 1125, 1058, 1842, 1075, 1159, 1604, 1364, 1312, 1313, 1073, 1910, 1090, 1347, 1024,
   1040, 1041, 1381, 1314, 1074, 1843, 1415, 1092, 1108, 1056, 1057, 1329, 1142, 1858, 1091, 1536, 1552, 1553,
   1125, 1058, 1330, 1075, 1159, 1348, 1620, 1568, 1569, 1073, 1398, 1090, 1859, 1024, 1040, 1041, 2149, 1570,
   1074, 1331, 1671, 1092, 1108, 1056, 1057, 1585, 1142, 1346, 1091, 1280, 1296, 1297, 1125, 1058, 1586, 1075,
   1159, 1860, 1364, 1312, 1313, 1073, 1654, 1090, 1347, 1024, 1040, 1041, 1381, 1314, 1074, 1587, 1415, 1092,
   1108, 1056, 1057, 1329, 1142, 1602, 1091, 2304, 2320, 2321, 1125, 1058, 1330, 1075, 1159, 1348, 1876, 2336,
   2337, 1073, 1398, 1090, 1603, 1363, 675, 1380, 1637, 2338, 1074, 1331, 1927, 1092, 1108, 1109, 2352, 2353,
   1142, 1346, 1091, 1280, 1296, 1297, 1125, 1088, 2354, 1075, 1159, 1604, 1364, 1312, 1313, 1126, 2166, 1090,
   1347, 1619, 1432, 1892, 1381, 1314, 2369, 2355, 1415, 1092, 1108, 1109, 1328, 1329, 1142, 2370, 1091, 1536,
   1552, 1553, 1125, 1653, 1330, 1105, 1159, 1348, 1620, 1568, 1569, 1126, 1398, 1120, 2371, 1363, 1688, 1380,
   1893, 1570, 1345, 1331, 1671, 1092, 1108, 1109, 1584, 1585, 1142, 1346, 2386, 1280, 1296, 1297, 1125, 1397,
   1586, 2182, 1159, 2372, 1364, 1312, 1313, 1126, 1654, 1120, 1347, 2387, 1432, 1636, 1381, 1314, 1601, 1587,
   1415, 1122, 1108, 1109, 1328, 1329, 1142, 1602, 1362, 1792, 1808, 1809, 1125, 1909, 1330, 1414, 1159, 1348,
   2388, 1824, 1825, 1126, 1398, 1143, 1603, 1363, 1944, 1380, 1637, 1826, 1345, 1331, 2183, 1152, 2403, 1109,
   1840, 1841, 1142, 1346, 1618, 1280, 1296, 1297, 1125, 1397, 1842, 1670, 1159, 1604, 1364, 1312, 1313, 1126,
   1910, 1143, 1347, 1619, 1432, 2404, 1381, 1314, 1857, 1843, 1415, 1152, 1379, 1139, 1328, 1329, 1142, 1858,
   1362, 1536, 1552, 1553, 1125, 1653, 1330, 1414, 1159, 1348, 1620, 1568, 1569, 1126, 1398, 1143, 1859, 1363,
   1688, 1380, 2405, 1570, 1345, 1331, 1671, 1152, 1635, 1169, 1584, 1585, 1142, 1346, 1874, 1280, 1296, 1297,
   2420, 1397, 1586, 1926, 1159, 1860, 1364, 1312, 1313, 1126, 1654, 1143, 1347, 1875, 1432, 1636, 1381, 1314,
   1601, 1587, 1415, 1431, 1379, 1169, 1328, 1329, 1142, 1602, 1362, 2048, 2064, 2065, 1396, 2421, 1330, 1414,
   1159, 1348, 1876, 2080, 2081, 1156, 1398, 1143, 1603, 1363, 2200, 1380, 1637, 2082, 1345, 1331, 1927, 1687,
   1891, 1169, 2096, 2097, 1142, 1346, 1618, 1280, 1296, 1297, 1652, 1397, 2098, 1670, 1159, 1604, 1364, 1312,
   1313, 1186, 2422, 1143, 1347, 1619, 1432, 1892, 1381, 1314, 2113, 2099, 1415, 1431, 1379, 1448, 1328, 1329,
   2437, 2114, 1362, 1536, 1552, 1553, 1396, 1653, 1330, 1414, 1159, 1348, 1620, 1568, 1569, 1186, 1398, 1143,
   2115, 1363, 1688, 1380, 1893, 1570, 1345, 1331, 1671, 1943, 1635, 2216, 1584, 1585, 1413, 1346, 2130, 1280,
   1296, 1297, 1908, 1397, 1586, 2438, 1159, 2116, 1364, 1312, 1313, 1186, 1654, 1173, 1347, 2131, 1432, 1636,
   1381, 1314, 1601, 1587, 1415, 1431, 1379, 1448, 1328, 1329, 1669, 1602, 1362, 1792, 1808, 1809, 1396, 1909,
   1330, 1414, 1159, 1348, 2132, 1824, 1825, 1465, 1398, 1203]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked0 : verifyRows directCheck 911 1 rows0 = true := by
  decide +kernel

private def rows1 : List ℕ :=
  [0, 64, 65, 452, 453, 194, 518, 582, 260, 324, 128, 129, 713, 454, 778, 259, 323, 584,
   388, 389, 130, 257, 195, 519, 583, 387, 648, 192, 193, 517, 258, 322]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked1 : verifyRows (residueCheck 32 0 910) 32 0 rows1 = true := by
  decide +kernel

private def rows2 : List ℕ :=
  [843, 647, 908, 452, 453, 777, 518, 582, 512, 513, 325, 712, 713, 454, 778, 448, 449, 584,
   388, 389, 973, 714, 1038, 519, 583, 450, 648, 649, 390, 517, 455, 779]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked2 : verifyRows (residueCheck 32 162 2048) 32 0 rows2 = true := by
  decide +kernel

private def rows3 : List ℕ :=
  [0, 64, 65, 515, 453, 777, 715, 645, 386, 324, 128, 129, 910, 643, 778, 259, 520, 584,
   585, 389, 130, 320, 321, 519, 583, 387, 648, 192, 193, 580, 455, 322, 1040, 647, 1105, 452,
   650, 194, 518, 582, 260, 513, 325, 712, 713, 454, 975, 448, 323, 773, 388, 578, 256, 257,
   195, 708, 780, 450, 845, 838, 390, 517, 258, 385]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked3 : verifyRows (residueCheck 64 0 2210) 64 0 rows3 = true := by
  decide +kernel

private def rows4 : List ℕ :=
  [843, 1293, 908, 1098, 1028, 1092, 715, 1228, 1300, 970, 1365, 964, 910, 1037, 778, 905, 1024, 1025,
   1089, 1035, 973, 903, 1235, 1165, 906, 844, 1026, 1090, 1430, 1163, 1298, 779, 1040, 962, 1105, 909,
   902, 840, 841, 1039, 1103, 907, 1168, 1027, 965, 1100, 975, 842, 1560, 1167, 963, 972, 1170, 1155,
   1038, 1102, 780, 1033, 845, 1232, 1233, 974, 1495, 968]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked4 : verifyRows (residueCheck 64 860 8192) 64 0 rows4 = true := by
  decide +kernel

private def rows5 : List ℕ :=
  [0, 64, 65, 515, 453, 1092, 715, 834, 386, 324, 128, 129, 1753, 643, 778, 905, 1363, 584,
   1554, 1035, 130, 903, 2204, 519, 709, 387, 774, 192, 193, 769, 1424, 1220, 1040, 647, 1105, 1350,
   1493, 194, 644, 582, 1103, 576, 325, 712, 839, 454, 975, 448, 449, 836, 388, 578, 256, 257,
   195, 771, 780, 450, 1814, 901, 1233, 517, 258, 968, 843, 710, 1034, 704, 579, 777, 1684, 645,
   2143, 970, 451, 775, 910, 706, 904, 259, 520, 1025, 585, 389, 973, 320, 321, 960, 583, 1285,
   648, 1090, 2273, 580, 455, 322, 1883, 962, 2074, 452, 650, 840, 518, 897, 260, 513, 1294, 1027,
   713, 1100, 1944, 842, 323, 773, 514, 641, 2013, 1155, 1164, 708, 1623, 1033, 845, 838, 390, 832,
   384, 385]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked5 : verifyRows (residueCheck 128 0 9052) 128 0 rows5 = true := by
  decide +kernel

private def rows6 : List ℕ :=
  [0, 64, 65, 1161, 1028, 1281, 967, 1795, 1300, 1474, 128, 129, 2131, 2833, 1282, 905, 1363, 584,
   1680, 2122, 130, 3266, 2330, 1354, 709, 1994, 1223, 192, 193, 769, 1621, 1283, 1292, 647, 2452, 1555,
   1871, 194, 770, 2189, 1607, 2309, 1546, 3012, 2793, 2250, 1818, 2922, 2907, 1167, 2594, 1476, 256, 257,
   195, 771, 780, 2435, 2444, 2697, 1737, 974, 258, 968, 843, 710, 1664, 1665, 2533, 1234, 1684, 2630,
   3025, 2955, 3090, 2571, 1162, 1037, 1030, 259, 772, 1088, 585, 1224, 1477, 320, 321, 2142, 906, 1285,
   648, 1090, 3155, 1667, 1676, 322, 2387, 1608, 2200, 2752, 2123, 1927, 3228, 2378, 260, 1805, 1798, 2823,
   1091, 1100, 1944, 2449, 323, 773, 711, 2437, 2895, 1360, 1668, 1417, 2505, 2325, 2066, 1547, 1485, 832,
   384, 385, 969, 1293, 1286, 2311, 1690, 1092, 2062, 834, 386, 324, 2964, 2256, 1753, 2140, 3488, 2890,
   1867, 1813, 2184, 1681, 1225, 2400, 2834, 1669, 835, 387, 774, 649, 1430, 1163, 1928, 2402, 2135, 2112,
   1105, 2563, 1493, 1344, 1093, 1984, 1985, 907, 325, 712, 3297, 3589, 975, 448, 449, 836, 388, 1287,
   2769, 3849, 1038, 1559, 1032, 450, 2318, 2240, 1556, 2124, 3094, 1677, 1347, 1356, 1231, 1996, 3037, 2242,
   1810, 1622, 2521, 970, 451, 775, 1879, 1856, 1101, 1094, 1615, 1876, 837, 389, 1548, 2116, 1235, 1858,
   3293, 1348, 1152, 1153, 2651, 1226, 1298, 1929, 2765, 2758, 2704, 452, 650, 1486, 896, 897, 512, 513,
   1294, 1610, 713, 2896, 2070, 2244, 898, 1671, 514, 3272, 2391, 1155, 1164, 2063, 2001, 1033, 845, 838,
   390, 2313, 2716, 2370, 1095, 899, 908, 515, 453, 2573, 2440, 3591, 2773, 1553, 2838, 2067, 2257, 1541,
   1156, 1882, 2245, 1419, 2058, 1728, 1729, 1801, 2708, 1748, 2663, 2073, 900, 2776, 516, 1730, 1424, 2118,
   2639, 1939, 1357, 1350, 1997, 1990, 3102, 1039, 1481, 576, 577, 1169, 839, 454, 1227, 1157, 2781, 2459,
   3224, 578, 2643, 714, 1542, 1102, 2253, 1096, 1814, 901, 1611, 517, 2968, 2323, 2080, 2979, 1034, 1807,
   579, 777, 2314, 1732, 2143, 1616, 1365, 1862, 2005, 1494, 1408, 1409, 2119, 2884, 1428, 2516, 1351, 1754,
   1487, 960, 961, 2498, 3358, 1295, 2273, 580, 455, 2008, 2261, 962, 2578, 909, 902, 840, 518, 1543,
   1733, 1411, 1420, 1216, 1217, 2187, 2574, 1299, 1560, 1482, 640, 641, 2013, 1218, 1290, 3906, 1623, 1600,
   1097, 2130, 642, 1620, 581, 1362, 2923, 2002, 1412, 1602, 3289, 1880, 715, 1228, 2269, 1159, 2334, 964,
   2076, 643, 778, 1992, 1741, 1734, 1554, 1035, 1603, 903, 2204, 519, 3167, 1679, 1885, 2886, 2399, 2660,
   1550, 1220, 1040, 2049, 1948, 1413, 2068, 3329, 644, 582, 1103, 2199, 2050, 2177, 965, 1604, 2196, 1803,
   2403, 2569, 3098, 1870, 1170, 1864, 1920, 1921, 1749, 2719, 1940, 2051, 1233, 2817, 2464, 3331, 1221, 2695,
   1160, 704, 705, 2179, 2188, 645, 2647, 2624, 1617, 1421, 910, 706, 904, 1488, 520, 1025, 1932, 2626,
   973, 966, 2582, 2819, 583, 3144, 1026, 2382, 2777, 2376, 707, 779, 1883, 1545, 2074, 3036, 2249, 2636,
   3354, 2662, 1229, 1222, 1924, 1027, 1036, 1793, 2448, 842, 646, 2065, 2468, 1429, 2517, 2053, 1613, 708,
   2127, 1742, 2570, 1736, 1359, 1415, 1495, 1472]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem checked6 : verifyRows (residueCheck 512 0 15502) 512 0 rows6 = true := by
  decide +kernel

private theorem decagonal_finite (n : ℕ) (hn : 0 < n) (hN : n ≤ 524288) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + decagonal x + decagonal y := by
  by_cases h₁ : n ≤ 910
  · obtain ⟨v,hv⟩ := checkedRow _ _ _ _ checked0 n hn (by omega)
    have h : works (n - (decagonal (v / 16 % 16) + decagonal (v % 16))) (v / 256) :=
      of_decide_eq_true hv
    have hp := works_sound _ _ h
    have := hp.1
    exact ⟨_,v / 16 % 16,v % 16,hp,by omega⟩
  by_cases h₂ : n ≤ 2048
  · exact coverInterval 5 0 910 _ checked1 n (by omega) (by norm_num; omega)
  by_cases h₃ : n ≤ 2210
  · exact coverInterval 5 162 2048 _ checked2 n (by omega) (by norm_num; omega)
  by_cases h₄ : n ≤ 8192
  · exact coverInterval 6 0 2210 _ checked3 n (by omega) (by norm_num; omega)
  by_cases h₅ : n ≤ 9052
  · exact coverInterval 6 860 8192 _ checked4 n (by omega) (by norm_num; omega)
  by_cases h₆ : n ≤ 15502
  · exact coverInterval 7 0 9052 _ checked5 n (by omega) (by norm_num; omega)
  exact coverInterval 9 0 15502 _ checked6 n (by omega) hN

/-- The decagonal number of index x+1 has an odd linear coefficient. -/
private def DecagonalShifted (x : ℕ) := 4 * x ^ 2 + 5 * x + 1

private lemma shift_value (x : ℕ) : decagonal (x + 1) = DecagonalShifted x := by
  unfold decagonal DecagonalShifted
  rw [show 4 * (x + 1) - 3 = 4 * x + 1 by omega]
  ring

/-- The ratio of the two linear coefficients is chosen to cover all 64
residues by short steps in the last lift. -/
private def DecagonalSlope (n : ℕ) := if n % 2 = 0 then 17 else 9

private lemma DecagonalSeed (n : ℕ) :
    ∃ x y : ℕ, x < 16 ∧ y < 16 ∧
      DecagonalShifted x + DecagonalShifted y ≡ n [MOD 16] ∧
      8 * x + 5 ≡ DecagonalSlope n * (8 * y + 5) [MOD 64] := by
  have base : ∀ i : Fin 16, ∃ x y : Fin 16,
      (DecagonalShifted x.val + DecagonalShifted y.val) % 16 = i.val ∧
      (8 * x.val + 5) % 64 = (DecagonalSlope i.val * (8 * y.val + 5)) % 64 := by
    decide +kernel
  obtain ⟨x,y,h,g⟩ := base ⟨n % 16, by omega⟩
  have he : DecagonalSlope (n % 16) = DecagonalSlope n := by
    unfold DecagonalSlope
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]
  refine ⟨x,y,x.isLt,y.isLt,h,?_⟩
  change (8 * x.val + 5) % 64 = (DecagonalSlope (n % 16) * (8 * y.val + 5)) % 64 at g
  rw [he] at g
  exact g

/-- Lift by one binary digit, changing only y and keeping the DecagonalSlope ratio. -/
private lemma DecagonalLift_pair (n k : ℕ) (hk : 4 ≤ k) :
    ∃ x y : ℕ, x < 2 ^ k ∧ y < 2 ^ k ∧
      DecagonalShifted x + DecagonalShifted y ≡ n [MOD 2 ^ k] ∧
      8 * x + 5 ≡ DecagonalSlope n * (8 * y + 5) [MOD 64] := by
  induction k, hk using Nat.le_induction with
  | base => exact DecagonalSeed n
  | succ k hk ih =>
    obtain ⟨x,y,hx,hy,hs,hg⟩ := ih
    rw [pow_succ]
    let A := 2 ^ k
    have ha : 16 ∣ A := Nat.pow_dvd_pow 2 hk
    change x < A at hx
    change y < A at hy
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hs
    change (n : ℤ) - ↑(DecagonalShifted x + DecagonalShifted y) = (A : ℤ) * z at hz
    push_cast at hz
    rcases Int.even_or_odd z with ⟨w,hw⟩ | ⟨w,hw⟩
    · refine ⟨x,y,by omega,by omega,?_,hg⟩
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨w, ?_⟩
      change (n : ℤ) - ↑(DecagonalShifted x + DecagonalShifted y) = ↑(A * 2) * w
      push_cast
      rw [hz,hw]
      ring
    · refine ⟨x,y+A,by omega,by omega,?_,?_⟩
      · have hstep : DecagonalShifted (y + A) = DecagonalShifted y + A * (8*y + 5 + 4*A) := by
          unfold DecagonalShifted
          ring
        rw [hstep, Nat.modEq_iff_dvd]
        refine ⟨w - (4 * y + 2 + 2 * (A : ℤ)), ?_⟩
        change (n : ℤ) - ↑(DecagonalShifted x + (DecagonalShifted y + A * (8*y + 5 + 4*A))) =
          ↑(A * 2) * (w - (4 * y + 2 + 2 * (A : ℤ)))
        push_cast
        rw [hw] at hz
        linear_combination hz
      · have ht : 8 * y + 5 ≡ 8 * (y + A) + 5 [MOD 64] := by
          obtain ⟨b,hb⟩ := ha
          unfold Nat.ModEq
          omega
        exact hg.trans (ht.mul_left _)

/-- Each linear coefficient is odd and therefore invertible modulo 64. -/
private lemma DecagonalChoose_digit (y w : ℕ) :
    ∃ d : ℕ, d < 64 ∧ (8 * y + 5) * d ≡ w [MOD 64] := by
  have base : ∀ z : Fin 64, ∃ u : Fin 64, ((8*z.val+5)*u.val) % 64 = 1 := by
    decide +kernel
  obtain ⟨u, hu⟩ := base ⟨y % 64, by omega⟩
  have e : (8 * (y % 64) + 5) * u.val ≡ 1 [MOD 64] := hu
  have h := (((Nat.mod_modEq y 64).symm.mul_left 8).add_right 5).mul_right u.val
  refine ⟨u.val * w % 64, by omega, ?_⟩
  apply ((Nat.mod_modEq (u.val*w) 64).mul_left (8*y+5)).trans
  rw [← mul_assoc]
  simpa only [one_mul] using (h.trans e).mul_right w

private lemma DecagonalLast_digit {A x y r i j w : ℕ} (ha : 16 ∣ A)
    (hs : 8*x+5 ≡ r * (8*y+5) [MOD 64])
    (hd : (8*y+5)*(r*i+j) ≡ w [MOD 64]) :
    DecagonalShifted (x+A*i) + DecagonalShifted (y+A*j) ≡
      DecagonalShifted x + DecagonalShifted y + A*w [MOD A*64] := by
  have hlin : (8*x+5)*i + (8*y+5)*j ≡ w [MOD 64] := by
    apply ((hs.mul_right i).add_right ((8*y+5)*j)).trans
    rw [show r * (8*y+5)*i + (8*y+5)*j = (8*y+5)*(r*i+j) by ring]
    exact hd
  have hquad : 4*A*(i^2+j^2) ≡ 0 [MOD 64] := by
    obtain ⟨u,hu⟩ := ha
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨u*(i^2+j^2), by rw [hu]; ring⟩
  have h := (hlin.add hquad).mul_left' A
  rw [add_zero] at h
  convert (h.add_left (DecagonalShifted x + DecagonalShifted y)) using 1
  unfold DecagonalShifted
  ring

private lemma shift_bound (x A i : ℕ) (hx : x < A) :
    DecagonalShifted (x+A*i) ≤ 4 * (i+1)^2 * A^2 := by
  have h : x+A*i+1 ≤ (i+1)*A := by rw [add_mul,one_mul,mul_comm i]; omega
  calc
    _ ≤ 4 * (x+A*i+1)^2 := by unfold DecagonalShifted; nlinarith
    _ ≤ 4 * ((i+1)*A)^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

/-- At scale A, both tested slopes give a square box small enough to leave
a positive multiple of 64A. -/
private lemma DecagonalShort_pair (n k : ℕ) (hk : 4 ≤ k)
    (hn : 2048 * (2^k)^2 < n) :
    ∃ x y : ℕ, DecagonalShifted x + DecagonalShifted y < n ∧
      DecagonalShifted x + DecagonalShifted y ≡ n [MOD 2^k * 64] := by
  let A := 2^k
  obtain ⟨x,y,hx,hy,hxy,hs⟩ := DecagonalLift_pair n k hk
  have hbase : DecagonalShifted x + DecagonalShifted y ≤ n := by
    have h₁ : DecagonalShifted x ≤ 4*A^2 := by simpa using shift_bound x A 0 hx
    have h₂ : DecagonalShifted y ≤ 4*A^2 := by simpa using shift_bound y A 0 hy
    change 2048 * A^2 < n at hn
    omega
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hbase).mp hxy
  have hw' : n = DecagonalShifted x + DecagonalShifted y + A*w := by dsimp [A]; omega
  obtain ⟨d,hd,hc⟩ := DecagonalChoose_digit y w
  have base : ∀ r : Fin 2, ∀ d : Fin 64, ∃ i j : Fin 11,
      (DecagonalSlope r.val * i.val + j.val) % 64 = d.val := by
    decide +kernel
  obtain ⟨i', j', hij'⟩ := base ⟨n % 2, by omega⟩ ⟨d, hd⟩
  let i := i'.val
  let j := j'.val
  have hij : DecagonalSlope n * i + j ≡ d [MOD 64] := by
    change (DecagonalSlope (n % 2) * i + j) % 64 = d at hij'
    rw [show DecagonalSlope (n % 2) = DecagonalSlope n by simp [DecagonalSlope]] at hij'
    exact hij'.trans (Nat.mod_eq_of_lt hd).symm
  have hbox : 4 * (i+1)^2 + 4 * (j+1)^2 ≤ 2048 := by
    have h₁ := Nat.pow_le_pow_left (show i + 1 ≤ 11 from i'.isLt) 2
    have h₂ := Nat.pow_le_pow_left (show j + 1 ≤ 11 from j'.isLt) 2
    omega
  refine ⟨x+A*i, y+A*j, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hn
    have h := Nat.mul_le_mul_right (A^2) hbox
    rw [add_mul] at h
    exact (Nat.add_le_add (shift_bound x A i hx) (shift_bound y A j hy)).trans h
  · have h := DecagonalLast_digit (A := A) (i := i) (j := j) (w := w)
      (Nat.pow_dvd_pow 2 hk) hs ((hij.mul_left _).trans hc)
    rwa [← hw'] at h

private lemma DecagonalScale_exists (n : ℕ) (hn : 524288 < n) :
    ∃ k : ℕ, 4 ≤ k ∧ 2048 * (2^k)^2 < n ∧ n ≤ 2 * (2^(k+6))^2 := by
  have hex : ∃ k : ℕ, n ≤ 2 * (2^(k+6))^2 := by
    refine ⟨n, ?_⟩
    have h := Nat.lt_two_pow_self (n := n + 6)
    have h' := Nat.le_self_pow (by decide : 2 ≠ 0) (2^(n+6))
    omega
  let k := Nat.find hex
  have hhi : n ≤ 2 * (2^(k+6))^2 := Nat.find_spec hex
  have hk : 4 ≤ k := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+6 ≤ 9 by omega)
    have h₂ := Nat.pow_le_pow_left h₁ 2
    omega
  refine ⟨k,hk,?_,hhi⟩
  have hlo := lt_of_not_ge (Nat.find_min hex (show k - 1 < Nat.find hex by change k-1 < k; omega))
  rw [show k - 1 + 6 = k + 5 by omega, pow_add] at hlo
  rw [show 2048 * (2^k)^2 = 2 * (2^k * 2^5)^2 by ring]
  exact hlo

private theorem decagonal_large (n : ℕ) (hn : 524288 < n) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + decagonal x + decagonal y := by
  obtain ⟨k,hk,hl,hu⟩ := DecagonalScale_exists n hn
  obtain ⟨x,y,hxy,he⟩ := DecagonalShort_pair n k hk hl
  have hp : 2^k * 64 = (2:ℕ)^(k+6) := by rw [pow_add]; rfl
  rw [hp] at he
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hxy.le).mp he
  have ht₀ : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have ht₁ : t ≤ 2 * 2^(k+6) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+6) by positivity)
    rw [← ht, show 2^(k+6) * (2 * 2^(k+6)) = 2 * (2^(k+6))^2 by ring]
    omega
  refine ⟨_,x+1,y+1,practical_two_pow_mul (k+6) t ht₀ ht₁,?_⟩
  rw [shift_value, shift_value]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a375582.main := by
  intro n hn
  rcases le_or_gt n 524288 with h | h
  · exact decagonal_finite n hn h
  · exact decagonal_large n h
