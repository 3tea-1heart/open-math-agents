import OMAStatements.S_oeis_a019609
import Mathlib

/-!
# Shallow Level-1 Reduction `oeis-a019609.R1`

Reduces `oeis-a019609` (`Transcendental ℚ (Real.pi * Real.exp 1)`) to the pure-Mathlib
`ExpOverLog` statement (`H1`) and a self-contained elementary implication (`H2`).
-/

namespace OMA.R_oeis_a019609_R1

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
    Transcendental ℚ (Real.pi * Real.exp 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019609.main :=
  fun h1 h2 => h2 h1

end OMA.R_oeis_a019609_R1
