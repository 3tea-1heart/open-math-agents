import FormalConjectures.Wikipedia.RiemannZetaValues
import Mathlib

/-!
# Shallow Level-1 Reduction `RiemannZetaValues.irrational_seven.R2`

Reduces `RiemannZetaValues.irrational_seven` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_RiemannZetaValues_irrational_seven_R2

def H1 : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
  | (none : Option ℕ) => (Real.pi : ℂ)
  | some n => riemannZeta (2 * n + 3))

def H2 : Prop :=
  (AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
  | (none : Option ℕ) => (Real.pi : ℂ)
  | some n => riemannZeta (2 * n + 3))) →
    ∃ x : ℝ, Irrational x ∧ riemannZeta 7 = (x : ℂ)

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_seven :=
  fun h1 h2 => h2 h1

end OMA.R_RiemannZetaValues_irrational_seven_R2
