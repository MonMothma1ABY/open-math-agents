import Mathlib

/-!
# Every positive integer is a practical number plus two decagonal numbers

Source: https://oeis.org/A375582
Credit: @MonMothma1ABY

Case s = 10 of Conjecture 14 in Sai Teja Somu and Duc Van Khanh Tran,
On Sums of Practical Numbers and Polygonal Numbers, J. Integer Sequences
27 (2024), Article 24.5.1, Sections 2 and 5.
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf#page=11
Community proposal by @ilpoli.

The count is positive precisely when there is a representation. Both
decagonal indices can be zero and the summands may coincide.
-/

namespace OMA.S_oeis_a375582

/-- Each positive integer through p is a sum of distinct positive divisors of p. -/
def IsPractical (p : ℕ) : Prop :=
  0 < p ∧ ∀ m : ℕ, 0 < m → m ≤ p →
    ∃ S : Finset ℕ, S ⊆ p.divisors ∧ (∑ d ∈ S, d) = m

/-- The ordinary decagonal numbers, including zero. -/
def decagonal (x : ℕ) : ℕ := x * (4 * x - 3)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ p x y : ℕ, IsPractical p ∧
      n = p + decagonal x + decagonal y := by
  sorry

end OMA.S_oeis_a375582
