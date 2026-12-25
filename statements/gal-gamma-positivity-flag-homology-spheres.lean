import Mathlib

/-!
# Gamma-positivity for flag rational homology spheres

The rational version proposed by @bigdegenenergy at
https://lefttosolve.com/p/gal-gamma-positivity-flag-homology-spheres
uses Gal's definitions and Conjecture 2.1.7 (https://arxiv.org/abs/math/0501046).
The coefficient field here is ℚ throughout homology. The mod-two result in
https://arxiv.org/abs/2612.19833 (Theorem 1.2) uses a different field.

A finite flag complex is determined by its graph, after numbering the vertices.
Its faces are precisely the cliques, including the empty clique, and its dimension
is one less than the maximum clique size. Conversely every graph gives such a
complex. Face sizes, including in the augmented chains, are cardinalities.
-/

-- Credit: @MonMothma1ABY

namespace OMA.S_gal_gamma_positivity_flag_homology_spheres

open scoped Classical
open Polynomial

/-- Faces of the link of σ with k vertices. -/
noncomputable def linkLayer {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (G.cliqueFinset k).filter fun τ =>
    Disjoint σ τ ∧ G.IsClique (↑(σ ∪ τ) : Set (Fin n))

/-- Augmented boundary from faces of size k. All subsets index both axes,
with zero padding outside the relevant faces. A nonzero entry deletes one
vertex and its sign is determined by the number of preceding vertices.
For k = 1 this maps each vertex to the empty face with coefficient one.
For k = 0 the boundary is zero. -/
noncomputable def boundary {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Finset (Fin n)) (k : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ :=
  fun τ ρ =>
    if ρ ∈ linkLayer G σ k ∧ τ ⊆ ρ ∧ τ.card + 1 = k then
      ∑ v ∈ ρ \ τ, (-1 : ℚ) ^ (ρ.filter (fun u => u < v)).card
    else 0

/-- Reduced Betti numbers of the links, by rank-nullity at chain degree k−1.
The empty σ checks the whole complex. A facet contributes one in degree −1. -/
def rationalSphereLinks {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ σ : Finset (Fin n), G.IsClique (σ : Set (Fin n)) → ∀ k : ℕ,
    (linkLayer G σ k).card =
      (boundary G σ k).rank + (boundary G σ (k + 1)).rank +
        (if k + σ.card = d then 1 else 0)

/-- The coefficient of the k-th summand counts all k-vertex faces. -/
noncomputable def hPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    (↑(G.cliqueFinset k).card : ℤ[X]) * X ^ k * (1 - X) ^ (d - k)

/-- Each basis polynomial starts with X^i with coefficient one. Thus the
integer coefficients are unique and nonnegativity is expressed by a
natural-valued witness on the full index range 0 through ⌊d/2⌋. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = d → rationalSphereLinks G d →
      ∃ γ : ℕ → ℕ, hPolynomial G d =
        ∑ i ∈ Finset.range (d / 2 + 1),
          (↑(γ i) : ℤ[X]) * X ^ i * (1 + X) ^ (d - 2 * i) := by
  sorry

end OMA.S_gal_gamma_positivity_flag_homology_spheres
