import Mathlib

/-!
# Every positive integer is a practical number plus two pentagonal numbers

Source: https://oeis.org/A373687
Credit: @MonMothma1ABY

Somu and Tran, On Sums of Practical Numbers and Polygonal Numbers,
J. Integer Sequences 27 (2024), Article 24.5.1, Sections 2 and 5,
Conjecture 14 for s = 5. https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf

Positivity of the number of representations is equivalent to existence.
Both polygonal indices may be zero and the two summands may coincide.
-/

namespace OMA.S_oeis_a373687

/-- Each positive integer through p is a sum of distinct positive divisors of p. -/
def IsPractical (p : ℕ) : Prop :=
  0 < p ∧ ∀ m : ℕ, 0 < m → m ≤ p →
    ∃ S : Finset ℕ, S ⊆ p.divisors ∧ (∑ d ∈ S, d) = m

/-- Natural indices select the ordinary pentagonal numbers from the generalized ones. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ p x y : ℕ, IsPractical p ∧
      n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  sorry

end OMA.S_oeis_a373687
