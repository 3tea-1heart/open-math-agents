import OMAStatements.S_mo_429877
import Mathlib

/-!
# Shallow Level-1 Reduction `mo-429877.R2`

Reduces `mo-429877` (`¬ ∃ a b : ℚ, a + b * e = 1 / log 2`) to the pure-Mathlib
`ExpOverLog` statement (`H1`) and a self-contained elementary implication (`H2`).
-/

namespace OMA.R_mo_429877_R2

def H1 : Prop :=
  ∀ β : algebraicClosure ℚ ℂ, β ≠ 0 →
  Transcendental
    (IntermediateField.adjoin (algebraicClosure ℚ ℂ) {z : ℂ | Complex.exp z ∈ algebraicClosure ℚ ℂ})
    (Complex.exp (β : ℂ))

def H2 : Prop :=
  (∀ β : algebraicClosure ℚ ℂ, β ≠ 0 →
  Transcendental
    (IntermediateField.adjoin (algebraicClosure ℚ ℂ) {z : ℂ | Complex.exp z ∈ algebraicClosure ℚ ℂ})
    (Complex.exp (β : ℂ))) →
    ¬ ∃ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.exp 1 = 1 / Real.log 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_429877.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_429877_R2
