import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1

-- Reduction Erdos282.erdos_282.R1.H2.R1.H1.R3 of step Erdos282.erdos_282.R1.H2.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos282_erdos_282_R1_H2_R1_H1_R3

open Filter
open Finset

/-- Residue class `5`: `5` divides the split parameter. -/
def H1 : Prop :=
  ∀ a b : ℕ, a % 5 = 0 → 0 < a → a < b → Odd b → Nat.Coprime a b → Even a →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

/-- Complement of the residue class `5`. -/
def H2 : Prop :=
  ∀ a b : ℕ, a % 5 ≠ 0 → 0 < a → a < b → Odd b → Nat.Coprime a b → Even a →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

theorem main : H1 → H2 → OMA.R_Erdos282_erdos_282_R1_H2_R1.H1 := by
  intro h1 h2 a b
  by_cases hc : a % 5 = 0
  · exact h1 a b hc
  · exact h2 a b hc

end OMA.R_Erdos282_erdos_282_R1_H2_R1_H1_R3
