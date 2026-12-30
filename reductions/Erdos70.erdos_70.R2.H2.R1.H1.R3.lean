import OMAReductions.R_Erdos70_erdos_70_R2_H2_R1

-- Reduction Erdos70.erdos_70.R2.H2.R1.H1.R3 of step Erdos70.erdos_70.R2.H2.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos70_erdos_70_R2_H2_R1_H1_R3

open Filter
open Finset
open Ordinal
open Cardinal

/-- Residue class `5`: `5` divides the split parameter. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), n % 5 = 0 → Ordinal.omega0 * 2 + 1 < β →
    β.card ≤ Cardinal.aleph0 → 4 ≤ n → Even n →
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

/-- Complement of the residue class `5`. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), n % 5 ≠ 0 → Ordinal.omega0 * 2 + 1 < β →
    β.card ≤ Cardinal.aleph0 → 4 ≤ n → Even n →
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

theorem main : H1 → H2 → OMA.R_Erdos70_erdos_70_R2_H2_R1.H1 := by
  intro h1 h2 β n
  by_cases hc : n % 5 = 0
  · exact h1 β n hc
  · exact h2 β n hc

end OMA.R_Erdos70_erdos_70_R2_H2_R1_H1_R3
