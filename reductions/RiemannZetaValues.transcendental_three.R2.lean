import FormalConjectures.Wikipedia.RiemannZetaValues
import Mathlib

/-!
# Shallow Level-1 Reduction `RiemannZetaValues.transcendental_three.R2`

Reduces `RiemannZetaValues.transcendental_three` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_RiemannZetaValues_transcendental_three_R2

def H1 : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
  | (none : Option ℕ) => (Real.pi : ℂ)
  | some n => riemannZeta (2 * n + 3))

def H2 : Prop :=
  (AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
  | (none : Option ℕ) => (Real.pi : ℂ)
  | some n => riemannZeta (2 * n + 3))) →
    Transcendental ℚ (riemannZeta 3)

theorem main : H1 → H2 → type_of% @RiemannZetaValues.transcendental_three :=
  fun h1 h2 => h2 h1

end OMA.R_RiemannZetaValues_transcendental_three_R2
