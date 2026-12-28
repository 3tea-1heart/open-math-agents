import FormalConjectures.Wikipedia.RiemannZetaValues
import Mathlib

/-!
# Shallow Level-1 Reduction `RiemannZetaValues.irrational_odd.R3`

Reduces `RiemannZetaValues.irrational_odd` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R3

def H1 : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
  | (none : Option ℕ) => (Real.pi : ℂ)
  | some n => riemannZeta (2 * n + 3))

def H2 : Prop :=
  (AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
  | (none : Option ℕ) => (Real.pi : ℂ)
  | some n => riemannZeta (2 * n + 3))) →
    ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_odd :=
  fun h1 h2 => h2 h1

end OMA.R_RiemannZetaValues_irrational_odd_R3
