import Mathlib

/-!
# Every positive integer is a practical number plus two pentagonal numbers

Source: https://oeis.org/A373687
Credit: @MonMothma1ABY

Somu and Tran, On Sums of Practical Numbers and Polygonal Numbers,
J. Integer Sequences 27 (2024), Article 24.5.1, Sections 2 and 5,
Conjecture 14 for s = 5. https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf

We prove the conjecture using practical multiples of powers of two.
The odd-index polynomial F(x) = 6x² + 5x + 1 has odd derivative. Choose
a solution to F(x) + F(y) ≡ n modulo 32 with prescribed derivative ratio
modulo 64. Lift to a power A of two while preserving the ratio. The final
six binary digits can then be matched by short shifts of x and y by
multiples of A, so the two pentagonal numbers have sum strictly below n.
A finite certificate for the smaller scales completes the proof.
-/

namespace OMA.S_oeis_a373687


/-- Each positive integer through p is a sum of distinct positive divisors of p. -/
def IsPractical (p : ℕ) : Prop :=
  0 < p ∧ ∀ m : ℕ, 0 < m → m ≤ p →
    ∃ S : Finset ℕ, S ⊆ p.divisors ∧ (∑ d ∈ S, d) = m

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


/-!
The base interval is covered using a small certificate of residue representatives.
For each modulus m we exhibit pentagonal sums s ≤ B in every residue class.
Any B < n ≤ 2m² then has n - s = mt with 1 ≤ t ≤ 2m.
Only the first 302 integers need individual witnesses.
-/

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

/-- Pack the exponent k and indices x, y as 256k + 16x + y. -/
private def directCheck (n v : ℕ) : Bool :=
  let m := 2 ^ (v / 256)
  let s := pentagonal (↑(v / 16 % 16) : ℤ) + pentagonal (↑(v % 16) : ℤ)
  let t := (n - s) / m
  decide (0 < t ∧ t ≤ 2 * m ∧ n = m * t + s)

/-- For each residue, pack the two indices x and y as 128x + y. -/
private def residueCheck (m B r v : ℕ) : Bool :=
  let s := pentagonal (↑(v / 128) : ℤ) + pentagonal (↑(v % 128) : ℤ)
  decide (s ≤ B ∧ s % m = r)

private theorem coverInterval (k B : ℕ) (rows : List ℕ)
    (hc : verifyRows (residueCheck (2 ^ k) B) (2 ^ k) 0 rows = true)
    (n : ℕ) (hn : B < n) (hN : n ≤ 2 ^ k * (2 * 2 ^ k)) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  have hm : 0 < (2 : ℕ) ^ k := by positivity
  obtain ⟨v, hv⟩ := checkedRow _ _ _ _ hc (n % 2 ^ k) (Nat.zero_le _) (Nat.mod_lt _ hm)
  let s := pentagonal (↑(v / 128) : ℤ) + pentagonal (↑(v % 128) : ℤ)
  have hs : s ≤ B ∧ s % 2 ^ k = n % 2 ^ k := of_decide_eq_true hv
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (hs.1.trans hn.le)).mp hs.2
  have htpos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have htle : t ≤ 2 * 2 ^ k := Nat.le_of_mul_le_mul_left
    (by rw [← ht]; exact (Nat.sub_le n s).trans hN) hm
  refine ⟨2 ^ k * t, v / 128, v % 128, practical_two_pow_mul k t htpos htle, ?_⟩
  rw [add_assoc]
  change n = 2 ^ k * t + s
  omega

private def rowsSmall : List ℕ :=
  [0, 256, 272, 512, 528, 256, 272, 768, 784, 785, 288, 512, 528, 529, 305,
   1024, 1040, 1041, 305, 512, 528, 529, 306, 768, 784, 785, 577, 512, 528, 529,
   833, 1280, 1296, 1297, 577, 816, 1312, 1313, 1089, 768, 784, 785, 577, 1328, 800,
   801, 833, 1024, 1040, 1041, 577, 816, 1056, 1057, 1345, 768, 784, 785, 1346, 1072,
   800, 801, 833, 1536, 1552, 1553, 834, 816, 1568, 1569, 1089, 768, 784, 785, 1090,
   1584, 800, 801, 833, 1024, 1040, 1041, 834, 816, 1056, 1057, 1601, 768, 784, 785,
   1602, 1072, 800, 801, 833, 1280, 1296, 1297, 834, 816, 1312, 1313, 1089, 768, 784,
   785, 1090, 1328, 800, 801, 833, 1024, 1040, 1041, 834, 816, 1056, 1057, 1345, 768,
   784, 785, 1346, 1072, 800, 801, 833, 1792, 1808, 1809, 834, 816, 1824, 1825, 1089,
   1075, 818, 1826, 1090, 1840, 1841, 832, 833, 1024, 1040, 1041, 834, 836, 1056, 1057,
   1857, 1843, 1364, 1058, 1858, 1072, 1073, 853, 1107, 1280, 1296, 1297, 1872, 836, 1312,
   1313, 1089, 1075, 1108, 1314, 1090, 1328, 1329, 853, 1875, 1024, 1040, 1041, 1104, 1105,
   1056, 1057, 1345, 1331, 1876, 1058, 1346, 1072, 1073, 853, 1107, 1536, 1552, 1553, 1360,
   1361, 1568, 1569, 1089, 1075, 1108, 1570, 1090, 1584, 1585, 869, 1363, 1024, 1040, 1041,
   1104, 1105, 1056, 1057, 1601, 1587, 1364, 1058, 1602, 1072, 1073, 870, 1107, 1280, 1296,
   1297, 1616, 1617, 1312, 1313, 1089, 1075, 1108, 1314, 1090, 1328, 1329, 913, 1619, 1024,
   1040, 1041, 1104, 1105, 1056, 1057, 1345, 1331, 1620, 1058, 1346, 1072, 1073, 665, 1107,
   2048, 2064, 2065, 1360, 1361, 2080, 2081, 1089, 1075, 1108, 2082, 1090, 2096, 2097, 930,
   1363, 1024, 1040, 1041, 1104, 1105, 1056, 1057, 2113, 2099, 1364, 1058, 2114, 1072, 1073,
   937, 1107, 1280, 1296, 1297, 2128, 2129, 1312, 1313, 1089, 1075, 1108, 1314, 1090, 1328,
   1329, 937]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem checkedSmall : verifyRows directCheck 303 1 rowsSmall = true := by
  decide +kernel

private def rows32 : List ℕ :=
  [0, 128, 129, 640, 641, 256, 257, 897, 642, 772, 258, 898, 384, 385, 1544,
   643, 1408, 386, 899, 768, 769, 1152, 512, 513, 387, 644, 1154, 514, 900, 1025,
   1539, 771]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem checked32 : verifyRows (residueCheck 32 302) 32 0 rows32 = true := by
  decide +kernel

private def rows128 : List ℕ :=
  [0, 128, 129, 1667, 2051, 256, 257, 3078, 1674, 2058, 258, 1156, 384, 385, 2052,
   1030, 1927, 386, 1281, 2946, 1801, 2433, 512, 513, 387, 2434, 1669, 514, 1932, 1283,
   2185, 1792, 1793, 2692, 515, 640, 641, 1417, 1928, 1284, 642, 2176, 1670, 1795, 516,
   2958, 1544, 643, 1408, 1409, 4484, 768, 769, 1410, 4103, 2437, 770, 644, 2186, 1159,
   1411, 1671, 2055, 771, 2825, 1418, 1797, 2569, 1286, 2573, 645, 897, 2190, 772, 1920,
   898, 2181, 3211, 2560, 1922, 2818, 1160, 899, 1413, 2056, 2320, 773, 1287, 2959, 2187,
   2439, 1930, 900, 1025, 1539, 2570, 1419, 1026, 2306, 1414, 2564, 1799, 774, 2696, 1027,
   901, 1161, 3462, 1673, 1288, 1677, 2183, 2440, 1804, 1028, 2308, 2833, 1152, 1153, 1664,
   1665, 902, 1154, 1800, 1666, 1926, 2571, 1029]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem checked128 : verifyRows (residueCheck 128 1842) 128 0 rows128 = true := by
  decide +kernel

private def rows1024 : List ℕ :=
  [0, 128, 129, 2704, 3083, 256, 257, 9476, 7703, 4740, 258, 8891, 384, 385, 7433,
   7597, 4636, 386, 3209, 4493, 5644, 2831, 512, 513, 387, 8077, 6664, 514, 3334, 3989,
   5394, 6431, 10049, 3482, 515, 640, 641, 8491, 3084, 3609, 642, 7061, 5016, 2578, 516,
   2958, 3210, 643, 8470, 5408, 13974, 768, 769, 10625, 4619, 7311, 770, 644, 6314, 4494,
   5769, 3458, 4116, 771, 8595, 4256, 5925, 2832, 3459, 3336, 645, 897, 6684, 772, 6305,
   898, 4890, 3211, 3460, 4744, 5269, 5788, 899, 4510, 5890, 5395, 773, 7968, 2959, 8094,
   5143, 3461, 900, 1025, 3337, 9359, 6786, 1026, 2579, 4864, 4865, 4243, 774, 6787, 1027,
   901, 6418, 3462, 8079, 8618, 6543, 3212, 3483, 6788, 1028, 3086, 2833, 1152, 1153, 5771,
   7453, 902, 1154, 4117, 3737, 4621, 3463, 1029, 7579, 1155, 5894, 10670, 4746, 5545, 2960,
   5915, 8735, 8499, 3584, 1156, 903, 9360, 6790, 1030, 5270, 1280, 1281, 6811, 3213, 5895,
   1282, 7705, 1157, 3339, 8080, 4891, 2580, 1283, 3087, 2707, 3588, 6419, 1031, 4747, 7560,
   4622, 5789, 1284, 1158, 4871, 6188, 5896, 7063, 3465, 4511, 13591, 1408, 1409, 5926, 9399,
   1285, 1410, 6559, 2961, 1032, 6315, 5648, 1159, 1411, 3590, 5773, 4872, 9751, 7725, 3611,
   6042, 1286, 4497, 1412, 9237, 3738, 3466, 7314, 8081, 3088, 6545, 6442, 7189, 3591, 1160,
   1536, 1413, 3865, 9602, 4992, 1287, 4873, 2708, 6016, 4994, 4245, 6670, 1539, 2835, 3341,
   5283, 4995, 1414, 3714, 6812, 3592, 3215, 1540, 5145, 1161, 2962, 4996, 1288, 6180, 8968,
   6020, 7852, 7064, 9605, 4874, 1541, 1415, 1664, 1665, 4498, 7680, 6912, 1666, 3089, 4119,
   3593, 6914, 6546, 3717, 1667, 7211, 1542, 1289, 6295, 3342, 4998, 3468, 6795, 1416, 1668,
   5019, 7190, 7684, 5775, 3718, 4875, 3612, 3216, 2709, 3739, 1543, 2836, 1669, 3594, 4246,
   7685, 6917, 1792, 1793, 5900, 1290, 8500, 1794, 1417, 6704, 7581, 9502, 6062, 1670, 1795,
   8232, 6796, 1544, 3469, 4499, 3090, 5000, 3343, 11264, 1796, 6024, 3840, 3841, 5030, 3595,
   3720, 3842, 1671, 7329, 5776, 4373, 1418, 1797, 3843, 4120, 9609, 3217, 1545, 8611, 7726,
   1920, 1921, 5120, 3844, 8474, 1922, 6687, 5122, 1798, 1672, 3721, 8863, 1923, 3470, 5123,
   5791, 3845, 6181, 2964, 5411, 6950, 4247, 1419, 3344, 5124, 1546, 6044, 1799, 8449, 5002,
   3091, 3740, 3846, 4752, 1673, 1925, 5902, 3867, 3722, 8451, 6548, 8332, 6147, 5538, 4640,
   8359, 2048, 2049, 3218, 1800, 9092, 1926, 6148, 5126, 4374, 3597, 1547, 5674, 2051, 4767,
   5003, 7066, 1674, 7456, 6027, 5526, 6922, 4121, 2052, 3723, 1927, 7077, 3345, 3848, 1801,
   5400, 2838, 3970, 7192, 2965, 4627, 2053, 4753, 8475, 3971, 7041, 6171, 10142, 3092, 7042,
   1548, 4248, 1928, 1675, 3972, 2176, 2177, 2054, 3849, 4879, 2178, 5158, 1802, 3219, 8974,
   8864, 7044, 2179, 8747, 5792, 5285, 6045, 12824, 7811, 8881, 8210, 2055, 1929, 7568, 3868,
   9096, 4375, 6152, 3974, 3346, 5904, 3850, 1676, 3995, 6182, 2181, 5005, 5527, 1803, 4754,
   5251, 6675, 6800, 2056, 6959, 3725, 4641, 3975, 2966, 6941, 1930, 2182, 2304, 2305, 3093,
   9366, 3473, 2306, 4768, 7047, 9734, 7607, 3851, 5253, 2307, 7457, 3220, 6309, 2057, 1677,
   2183, 4096, 1804, 6172, 2308, 8211, 4098, 8458, 5666, 5254, 6030, 1931, 7319, 4099, 3347,
   3726, 6698, 2309, 7078, 3600, 9261, 6801, 2184, 4100, 3977, 5802, 2058, 7861, 5255, 4881,
   5022, 9736, 6276, 2310, 4629, 7846, 4101, 2432, 2433, 1805, 13963, 6155, 2434, 6926, 12701,
   1932, 9892, 2185, 3094, 2435, 5256, 5159, 2311, 6031, 7570, 6056, 9737, 2059, 3727, 2436,
   5149, 5906, 7194, 3853, 7050, 8087, 6299, 6551, 3601, 5413, 9528, 4103, 2437, 4515, 2312,
   2186, 4642, 8977, 9217, 1806, 6279, 4882, 1933, 3979, 5133, 4769, 6927, 5378, 2438, 6318,
   6677, 2060, 6816, 3475, 5379, 2560, 2561, 5655, 4224, 2313, 2562, 6445, 6280, 3854, 3728,
   9001, 2187, 2439, 12177, 6310, 4227, 5667, 6157, 8502, 9142, 3095, 5907, 2564, 4105, 6572,
   3602, 3222, 1934, 11208, 5134, 6047, 8242, 2314, 2061, 2440, 2565, 7696, 6928, 3349, 5259,
   6426, 4883, 6552, 5403, 4124, 2188, 5794, 7069, 4757, 5009, 6437, 2566, 9223, 5150, 4230,
   7847, 3476, 5383, 3729, 2441, 6282, 2688, 2689, 2315, 6401, 8614, 2690, 8352, 5782, 7214,
   1935, 7053, 5135, 2062, 5160, 6403, 7942, 5287, 6826, 5384, 3603, 6174, 2189, 2692, 4643,
   6404, 5277, 2442, 7821, 7447, 3096, 5530, 2568, 3223, 6817, 4232, 2693, 2316, 6405, 3982,
   6159, 5010, 3350, 4352, 4353, 6034, 10132, 4505, 4354, 8122, 3730, 7054, 2694, 8089, 5504,
   4355, 2063, 2569, 2443, 5506, 4233, 11420, 2190, 3998, 6048, 2816, 2817, 9226, 7196, 4125,
   2818, 2695, 5386, 6407, 2317, 5783, 5508, 2819, 3604, 12076, 4632, 4252, 3983, 8464, 5151,
   2570, 3857, 2820, 4234, 5509, 5262, 8376, 2444, 2696, 4358, 6408, 5011, 6944, 9227, 4379,
   2821, 8340, 2064, 3224, 7298, 2191, 7179, 5137, 8704, 3351, 5531, 7299, 6175, 4359, 2318,
   7586, 2571, 9495, 2697, 4235, 6409, 3478, 5922, 4506, 5511, 12420, 7595, 5804, 3984, 2445,
   4644, 6554, 2944, 2945, 7301, 2823, 6680, 2946, 3858, 3605, 7056, 5415, 4898, 8709, 2947,
   5784, 2698, 4481, 6410, 7460, 2572, 2192, 8064, 4236, 2948, 6529, 6806, 2319, 4483, 5138,
   4361, 5658, 8341, 3732, 4886, 11915, 4253, 2949, 4484, 2446, 8216, 5513, 7449, 11011, 5389,
   7948, 3225, 2699, 5152, 3352, 7736, 4485, 2825, 2950, 5632, 5633, 6692, 2573, 3479, 4760,
   4237, 6932, 5532, 3859, 6945, 5796, 5635, 4486, 7334, 5514, 2193, 9003, 2951, 2320, 7575,
   5279, 5636, 3074, 8091, 6681, 2826, 2700, 2447, 6412, 3075, 5013, 4487, 7182, 5785, 4363,
   8228, 6447, 4112, 6807, 2952, 5923, 6429, 2574, 5265, 3986, 4238, 4887, 10021, 6574, 7849,
   5638, 8591, 3077, 4488, 4772, 5659, 2827, 6163, 8217, 7306, 4899, 6536, 8884, 2701, 2953,
   6413, 3860, 2321, 3078, 4254, 9028, 5289, 4610, 2448, 5416, 7183, 6050, 4761, 4489, 4611,
   10383, 4381, 9988, 5543, 8073, 2575, 4113, 3079, 4239, 4612, 2828, 3201, 2954, 11017, 5014,
   3202, 5912, 8592, 6038, 3987, 6682, 7857, 3203, 2702, 9777, 4365, 4490, 6556, 6808, 3080,
   6693, 7059, 3204, 9108, 5280, 6164, 4888, 9517, 4614, 2322, 6955, 7184, 2449, 2955, 6657,
   3205, 10384, 2829, 6658, 6430, 7702, 2576, 5760, 5761, 3081, 6659, 11161, 4491, 4114, 7588,
   8835, 3206, 7451, 3354, 5642, 4366, 2703, 6290, 5141, 12613, 5267, 9498, 9992, 4762, 5764,
   3608, 5518, 2956, 6661, 4616, 3207, 5015, 3082, 4773, 8984, 6039, 3328, 2830, 9383, 4382,
   3735, 3330, 7073, 8469, 2450, 5643, 4736, 4737, 3331, 6540, 2577, 4738, 3208, 4241, 4617,
   7462, 7828, 6575, 3332]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem checked1024 : verifyRows (residueCheck 1024 21464) 1024 0 rows1024 = true := by
  decide +kernel

/-- A finite cover by individual witnesses, then three power-of-two moduli. -/
theorem pentagonal_finite (n : ℕ) (hn : 0 < n) (hN : n ≤ 2097152) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  by_cases h₁ : n ≤ 302
  · obtain ⟨v, hv⟩ := checkedRow _ _ _ _ checkedSmall n hn (by omega)
    let m := 2 ^ (v / 256)
    let s := pentagonal (↑(v / 16 % 16) : ℤ) + pentagonal (↑(v % 16) : ℤ)
    let t := (n - s) / m
    have h : 0 < t ∧ t ≤ 2 * m ∧ n = m * t + s := of_decide_eq_true hv
    refine ⟨m * t, v / 16 % 16, v % 16, practical_two_pow_mul (v / 256) t h.1 h.2.1, ?_⟩
    rw [add_assoc]
    exact h.2.2
  by_cases h₂ : n ≤ 1842
  · exact coverInterval 5 302 _ checked32 n (by omega) (by norm_num; omega)
  by_cases h₃ : n ≤ 21464
  · exact coverInterval 7 1842 _ checked128 n (by omega) (by norm_num; omega)
  exact coverInterval 10 21464 _ checked1024 n (by omega) hN

/-- The pentagonal number of odd index 2x+1. -/
private def oddValue (x : ℕ) := 6 * x ^ 2 + 5 * x + 1

private lemma pent_odd (x : ℕ) :
    pentagonal (↑(2 * x + 1) : ℤ) = oddValue x := by
  unfold pentagonal oddValue
  push_cast
  rw [show (2 * (x : ℤ) + 1) * (3 * (2 * x + 1) - 1) =
    ((6 * x ^ 2 + 5 * x + 1 : ℕ) : ℤ) * 2 by push_cast; ring,
    Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0), Int.toNat_natCast]

/-- The ratio of the two linear coefficients is chosen to cover all 64
residues by short steps in the last lift. -/
private def slope (n : ℕ) := if n % 2 = 0 then 9 else 13

private lemma seed (n : ℕ) :
    ∃ x y : ℕ, x < 32 ∧ y < 32 ∧
      oddValue x + oddValue y ≡ n [MOD 32] ∧
      12 * x + 5 ≡ slope n * (12 * y + 5) [MOD 64] := by
  have base : ∀ i : Fin 32, ∃ x y : Fin 32,
      (oddValue x.val + oddValue y.val) % 32 = i.val ∧
      (12 * x.val + 5) % 64 = (slope i.val * (12 * y.val + 5)) % 64 := by
    decide +kernel
  obtain ⟨x,y,h,g⟩ := base ⟨n % 32, by omega⟩
  have he : slope (n % 32) = slope n := by
    unfold slope
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32)]
  refine ⟨x,y,x.isLt,y.isLt,h,?_⟩
  change (12 * x.val + 5) % 64 = (slope (n % 32) * (12 * y.val + 5)) % 64 at g
  rw [he] at g
  exact g

/-- Lift by one binary digit, changing only y and keeping the slope ratio. -/
private lemma lift_pair (n k : ℕ) (hk : 5 ≤ k) :
    ∃ x y : ℕ, x < 2 ^ k ∧ y < 2 ^ k ∧
      oddValue x + oddValue y ≡ n [MOD 2 ^ k] ∧
      12 * x + 5 ≡ slope n * (12 * y + 5) [MOD 64] := by
  induction k, hk using Nat.le_induction with
  | base => exact seed n
  | succ k hk ih =>
    obtain ⟨x,y,hx,hy,hs,hg⟩ := ih
    rw [pow_succ]
    let A := 2 ^ k
    have ha : 32 ∣ A := Nat.pow_dvd_pow 2 hk
    change x < A at hx
    change y < A at hy
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hs
    change (n : ℤ) - ↑(oddValue x + oddValue y) = (A : ℤ) * z at hz
    push_cast at hz
    rcases Int.even_or_odd z with ⟨w,hw⟩ | ⟨w,hw⟩
    · refine ⟨x,y,by omega,by omega,?_,hg⟩
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨w, ?_⟩
      change (n : ℤ) - ↑(oddValue x + oddValue y) = ↑(A * 2) * w
      push_cast
      rw [hz,hw]
      ring
    · refine ⟨x,y+A,by omega,by omega,?_,?_⟩
      · have hstep : oddValue (y + A) = oddValue y + A * (12*y + 5 + 6*A) := by
          unfold oddValue
          ring
        rw [hstep, Nat.modEq_iff_dvd]
        refine ⟨w - (6 * y + 2 + 3 * (A : ℤ)), ?_⟩
        change (n : ℤ) - ↑(oddValue x + (oddValue y + A * (12*y + 5 + 6*A))) =
          ↑(A * 2) * (w - (6 * y + 2 + 3 * (A : ℤ)))
        push_cast
        rw [hw] at hz
        linear_combination hz
      · have ht : 12 * y + 5 ≡ 12 * (y + A) + 5 [MOD 64] := by
          obtain ⟨b,hb⟩ := ha
          unfold Nat.ModEq
          omega
        exact hg.trans (ht.mul_left _)

/-- Each linear coefficient is odd and therefore invertible modulo 64. -/
private lemma choose_digit (y w : ℕ) :
    ∃ d : ℕ, d < 64 ∧ (12 * y + 5) * d ≡ w [MOD 64] := by
  have base : ∀ z : Fin 64, ∃ u : Fin 64, ((12*z.val+5)*u.val) % 64 = 1 := by
    decide +kernel
  obtain ⟨u, hu⟩ := base ⟨y % 64, by omega⟩
  have e : (12 * (y % 64) + 5) * u.val ≡ 1 [MOD 64] := hu
  have h := (((Nat.mod_modEq y 64).symm.mul_left 12).add_right 5).mul_right u.val
  refine ⟨u.val * w % 64, by omega, ?_⟩
  apply ((Nat.mod_modEq (u.val*w) 64).mul_left (12*y+5)).trans
  rw [← mul_assoc]
  simpa only [one_mul] using (h.trans e).mul_right w

private lemma last_digit {A x y r i j w : ℕ} (ha : 32 ∣ A)
    (hs : 12*x+5 ≡ r * (12*y+5) [MOD 64])
    (hd : (12*y+5)*(r*i+j) ≡ w [MOD 64]) :
    oddValue (x+A*i) + oddValue (y+A*j) ≡
      oddValue x + oddValue y + A*w [MOD A*64] := by
  have hlin : (12*x+5)*i + (12*y+5)*j ≡ w [MOD 64] := by
    apply ((hs.mul_right i).add_right ((12*y+5)*j)).trans
    rw [show r * (12*y+5)*i + (12*y+5)*j = (12*y+5)*(r*i+j) by ring]
    exact hd
  have hquad : 6*A*(i^2+j^2) ≡ 0 [MOD 64] := by
    obtain ⟨u,hu⟩ := ha
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨3*u*(i^2+j^2), by rw [hu]; ring⟩
  have h := (hlin.add hquad).mul_left' A
  rw [add_zero] at h
  convert (h.add_left (oddValue x + oddValue y)) using 1
  unfold oddValue
  ring

private lemma odd_bound (x A i : ℕ) (hx : x < A) :
    oddValue (x+A*i) ≤ 6 * (i+1)^2 * A^2 := by
  have h : x+A*i+1 ≤ (i+1)*A := by rw [add_mul,one_mul,mul_comm i]; omega
  calc
    _ ≤ 6 * (x+A*i+1)^2 := by unfold oddValue; nlinarith
    _ ≤ 6 * ((i+1)*A)^2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

/-- At scale A, both tested slopes give a square box small enough to leave
a positive multiple of 64A. -/
private lemma short_pair (n k : ℕ) (hk : 5 ≤ k)
    (hn : 2048 * (2^k)^2 < n) :
    ∃ x y : ℕ, oddValue x + oddValue y < n ∧
      oddValue x + oddValue y ≡ n [MOD 2^k * 64] := by
  let A := 2^k
  obtain ⟨x,y,hx,hy,hxy,hs⟩ := lift_pair n k hk
  have hbase : oddValue x + oddValue y ≤ n := by
    have h₁ : oddValue x ≤ 6*A^2 := by simpa using odd_bound x A 0 hx
    have h₂ : oddValue y ≤ 6*A^2 := by simpa using odd_bound y A 0 hy
    change 2048 * A^2 < n at hn
    omega
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hbase).mp hxy
  have hw' : n = oddValue x + oddValue y + A*w := by dsimp [A]; omega
  obtain ⟨d,hd,hc⟩ := choose_digit y w
  let i := d / slope n
  let j := d % slope n
  have hij : slope n * i + j = d := Nat.div_add_mod _ _
  have hbox : 6 * (i+1)^2 + 6 * (j+1)^2 ≤ 2048 := by
    dsimp [i, j, slope]
    split
    · have h₁ := Nat.pow_le_pow_left (show d / 9 + 1 ≤ 8 by omega) 2
      have h₂ := Nat.pow_le_pow_left (show d % 9 + 1 ≤ 9 by omega) 2
      omega
    · have h₁ := Nat.pow_le_pow_left (show d / 13 + 1 ≤ 5 by omega) 2
      have h₂ := Nat.pow_le_pow_left (show d % 13 + 1 ≤ 13 by omega) 2
      omega
  refine ⟨x+A*i, y+A*j, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hn
    have h := Nat.mul_le_mul_right (A^2) hbox
    rw [add_mul] at h
    exact (Nat.add_le_add (odd_bound x A i hx) (odd_bound y A j hy)).trans h
  · have h := last_digit (A := A) (i := i) (j := j) (w := w)
      (Nat.pow_dvd_pow 2 hk) hs (by rw [hij]; exact hc)
    rwa [← hw'] at h

private lemma scale_exists (n : ℕ) (hn : 2097152 < n) :
    ∃ k : ℕ, 5 ≤ k ∧ 2048 * (2^k)^2 < n ∧ n ≤ 2 * (2^(k+6))^2 := by
  have hex : ∃ k : ℕ, n ≤ 2 * (2^(k+6))^2 := by
    refine ⟨n, ?_⟩
    have h := Nat.lt_two_pow_self (n := n + 6)
    have h' := Nat.le_self_pow (by decide : 2 ≠ 0) (2^(n+6))
    omega
  let k := Nat.find hex
  have hhi : n ≤ 2 * (2^(k+6))^2 := Nat.find_spec hex
  have hk : 5 ≤ k := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+6 ≤ 10 by omega)
    have h₂ := Nat.pow_le_pow_left h₁ 2
    omega
  refine ⟨k,hk,?_,hhi⟩
  have hlo := lt_of_not_ge (Nat.find_min hex (show k - 1 < Nat.find hex by change k-1 < k; omega))
  rw [show k - 1 + 6 = k + 5 by omega, pow_add] at hlo
  rw [show 2048 * (2^k)^2 = 2 * (2^k * 2^5)^2 by ring]
  exact hlo

private theorem pentagonal_large (n : ℕ) (hn : 2097152 < n) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  obtain ⟨k,hk,hl,hu⟩ := scale_exists n hn
  obtain ⟨x,y,hxy,he⟩ := short_pair n k hk hl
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
  refine ⟨_,2*x+1,2*y+1,practical_two_pow_mul (k+6) t ht₀ ht₁,?_⟩
  rw [pent_odd, pent_odd]
  omega

/-- Natural indices select the ordinary pentagonal numbers from the generalized ones. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ p x y : ℕ, IsPractical p ∧
      n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  intro n hn
  rcases le_or_gt n 2097152 with h | h
  · exact pentagonal_finite n hn h
  · exact pentagonal_large n h

end OMA.S_oeis_a373687
