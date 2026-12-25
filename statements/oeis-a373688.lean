import Mathlib

/-!
# Every positive integer is a practical number plus two hexagonal numbers

Source: https://oeis.org/A373688
Credit: @MonMothma1ABY

Case s = 6 of Conjecture 14 in Sai Teja Somu and Duc Van Khanh Tran,
On Sums of Practical Numbers and Polygonal Numbers, J. Integer Sequences
27 (2024), Article 24.5.1, Sections 2 and 5.
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf#page=11
Community proposal by @ilpoli.

The count is positive precisely when there is a representation. Both
hexagonal indices can be zero and the summands may coincide.
-/

namespace OMA.S_oeis_a373688

/-- Each positive integer through p is a sum of distinct positive divisors of p. -/
def IsPractical (p : ℕ) : Prop :=
  0 < p ∧ ∀ m : ℕ, 0 < m → m ≤ p →
    ∃ S : Finset ℕ, S ⊆ p.divisors ∧ (∑ d ∈ S, d) = m

/-- The ordinary hexagonal numbers, including zero. -/
def hexagonal (x : ℕ) : ℕ := x * (2 * x - 1)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ p x y : ℕ, IsPractical p ∧
      n = p + hexagonal x + hexagonal y := by
  sorry

end OMA.S_oeis_a373688
