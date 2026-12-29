-- corrects: mo-152194
import Mathlib

/-!
# A densest lattice packing exists in every dimension

Source: https://mathoverflow.net/questions/152194
Credit: @yhay81

For a lattice `L` in `ℝ^n` with generator matrix `B`, the source defines the center density
`δ(L) = ρ^n / |det B|`, where the packing radius `ρ` is half the minimal norm of a nonzero vector
of `L`, and lets `δ_n` be the supremum of `δ(L)` over all lattices in `ℝ^n`. It asks for a proof,
as elementary as possible and without a selection theorem, that some lattice has density `δ_n`.

The theorem states the fact whose proof is requested, for every `n ≥ 1`: the set of center
densities is bounded above (so that its supremum `δ_n` is a real number) and `δ_n` is the center
density of a lattice.

What the statement does not express: that a proof is the most elementary one, or that it avoids
Mahler's selection theorem. The source itself notes that the fact follows from Mahler's theorem.
The accompanying Lean proof does not use that theorem. It normalises the minimal norm to be at
least 1, bounds `|det B|` below by Minkowski's convex body theorem, shows that for nearly optimal
lattices the vectors of norm at most 2 span the space (otherwise compress along a direction
orthogonal to them), deduces that such lattices have generator matrices in one bounded set, and
minimises the continuous function `|det B|` on a compact set of matrices.

The former edition treated only dimension one, where every lattice has center density `1/2`.

Conventions: a lattice is a discrete `ℤ`-submodule of `EuclideanSpace ℝ (Fin n)` that spans the
space over `ℝ` (Mathlib's `IsZLattice`); `|det B|` is its covolume (`ZLattice.covolume`); the
minimal norm is written as an infimum, which is a minimum because `L` is discrete and `n ≥ 1`.
The case `n = 0`, where a lattice has no nonzero vector, is excluded.
-/

namespace OMA.S_mo_152194_c2

/-- The packing radius: half the minimal norm of a nonzero vector of `L`. -/
noncomputable def packingRadius {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (1 / 2) * sInf {r : ℝ | ∃ x ∈ L, x ≠ 0 ∧ r = ‖x‖}

/-- The center density `ρ^n / |det B|`. -/
noncomputable def centerDensity {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  packingRadius L ^ n / ZLattice.covolume L

/-- The set of center densities of all lattices in `ℝ^n`. -/
def latticeDensities (n : ℕ) : Set ℝ :=
  {d : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L),
    IsZLattice ℝ L ∧ d = centerDensity L}

theorem main : ∀ n : ℕ, 1 ≤ n →
    BddAbove (latticeDensities n) ∧
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ centerDensity L = sSup (latticeDensities n) := by
  sorry

end OMA.S_mo_152194_c2
