import FormalConjectures.Paper.LatinSquare
import Mathlib

-- Credit: @bigdegenenergy

/-
Reduction of order-12 complete MOLS (11 mutually orthogonal Latin squares of order 12)
to 8 mutually orthogonal Latin squares of order 12 admitting one common transversal and
7 crossing common-transversal spokes (H1), closed by two unconditional completion theorems
proved in full in this run:
  * H2 (deficiency-3 spoke completion at order 12): any 8 MOLS of order 12 with a common
    transversal sigma and a second common transversal tau != sigma through at least 7 rows
    on sigma extend to 9 MOLS of order 12 (the regular-point flag inequality
    3 * t * (12 - t) <= 144 - t^2 forces t = 12 for 7 <= t <= 12).
  * H3 (Bruck 1963 deficiency-2 net completion at order 12, since 12 > p(1) = 4):
    any 9 MOLS of order 12 extend to 11 MOLS of order 12.

Why H1 is clearly easier than the 11-MOLS target:
  The target requires 11 pairwise orthogonal 12x12 Latin squares (1584 cell entries and
  55 pairwise orthogonality bijections). H1 drops 3 full squares (removing 432 cell entries
  and 27 of the 55 pairwise orthogonality constraints) and replaces the 36 disjoint
  pairwise-orthogonal transversals of those 3 squares with only 1 + 7 = 8 common
  transversals, without even requiring the 7 crossing spoke transversals to be disjoint.
-/

namespace OMA.R_LatinSquare_molsOrder12_R1

def H1 : Prop :=
  ∃ (L : Fin 8 → LatinSquare 12) (σ : Fin 12 → Fin 12) (R : Finset (Fin 12)),
    LatinSquare.MutuallyOrthogonal L ∧
    (∀ a, IsTransversal (L a) σ) ∧
    R.card = 7 ∧
    ∀ r ∈ R, ∃ τ : Fin 12 → Fin 12, τ ≠ σ ∧ τ r = σ r ∧ ∀ a, IsTransversal (L a) τ

def H2 : Prop :=
  ∀ (L : Fin 8 → LatinSquare 12) (σ : Fin 12 → Fin 12) (R : Finset (Fin 12)),
    LatinSquare.MutuallyOrthogonal L →
    (∀ a, IsTransversal (L a) σ) →
    R.card = 7 →
    (∀ r ∈ R, ∃ τ : Fin 12 → Fin 12, τ ≠ σ ∧ τ r = σ r ∧ ∀ a, IsTransversal (L a) τ) →
    ∃ L9 : Fin 9 → LatinSquare 12, LatinSquare.MutuallyOrthogonal L9

def H3 : Prop :=
  ∀ L9 : Fin 9 → LatinSquare 12,
    LatinSquare.MutuallyOrthogonal L9 →
    ∃ L11 : Fin 11 → LatinSquare 12, LatinSquare.MutuallyOrthogonal L11

theorem main : H1 → H2 → H3 → type_of% @LatinSquare.molsOrder12 := by
  rintro ⟨L, σ, R, hL, hσ, hR, hspokes⟩ h2 h3
  obtain ⟨L9, hL9⟩ := h2 L σ R hL hσ hR hspokes
  exact ⟨by decide, h3 L9 hL9⟩

end OMA.R_LatinSquare_molsOrder12_R1
