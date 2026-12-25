import Mathlib

/-!
# Multiset partitions of shapes (a, 2) and (a, 3)

The two families from the final question of Aleksandar Krstic,
https://doi.org/10.5281/zenodo.24662811, proposed here by @jacksundaynature.
See also Babson and Hersh, Section 5, https://arxiv.org/abs/math/0311265.

A block records the multiplicities of 1 and 2. The outside multiset
forgets the ordering of the blocks while retaining repeated blocks.
-/

-- Credit: @MonMothma1ABY

namespace OMA.S_multiset_partition_poset_a2_a3_wedge_of_top_spheres

/-- A partition between the two endpoints. The cardinality bounds exclude
the single block and the partition consisting entirely of singletons. -/
def properPart (a b : ℕ) (p : Multiset (ℕ × ℕ)) : Prop :=
  p.sum = (a, b) ∧ (0, 0) ∉ p ∧ 1 < p.card ∧ p.card < a + b

/-- Each group of blocks in p is merged into a single block of q. -/
def refines (p q : Multiset (ℕ × ℕ)) : Prop :=
  ∃ groups : Multiset (Multiset (ℕ × ℕ)),
    groups.join = p ∧ (∀ g ∈ groups, g ≠ 0) ∧ groups.map Multiset.sum = q

/-- The geometric realization in barycentric coordinates. All coordinates
off a finite chain of proper partitions vanish. There are only finitely
many possible vertices at fixed a and b, so the subspace topology here
is the usual topology on the realization of this finite complex. -/
def orderComplex (a b : ℕ) : Set (Multiset (ℕ × ℕ) → ℝ) :=
  {x | ∃ s : Finset (Multiset (ℕ × ℕ)),
    (∀ p ∈ s, properPart a b p) ∧
    (∀ p ∈ s, ∀ q ∈ s, refines p q ∨ refines q p) ∧
    (∀ p ∈ s, 0 ≤ x p) ∧ (∀ p ∉ s, x p = 0) ∧ ∑ p ∈ s, x p = 1}

/-- A finite wedge of m unit d-spheres in their product, with at most one
coordinate away from the common basepoint. For m = 0 the product is a point.
For positive d an infinite wedge has infinite rank in degree d, so cannot
be homotopy equivalent to a finite complex. -/
def sphereWedge (m d : ℕ) : Set (Fin m → EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | (∀ i, ‖x i‖ = 1) ∧
    ∀ i j, x i ≠ EuclideanSpace.single 0 1 →
      x j ≠ EuclideanSpace.single 0 1 → i = j}

/-- The number of spheres is allowed to depend on the shape. -/
def wedgeType (a b d : ℕ) : Prop :=
  ∃ m : ℕ, Nonempty (ContinuousMap.HomotopyEquiv
    (orderComplex a b) (sphereWedge m d))

theorem main :
    (∀ a : ℕ, 2 ≤ a → wedgeType a 2 (a - 1)) ∧
    (∀ a : ℕ, 3 ≤ a → wedgeType a 3 a) := by
  sorry

end OMA.S_multiset_partition_poset_a2_a3_wedge_of_top_spheres
