import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1

-- Reduction Erdos1137.erdos_1137.R2.H2.R1.H2.R1.H1.R13 of step Erdos1137.erdos_1137.R2.H2.R1.H2.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H1_R13

open Filter
open Finset

/-- Residue class `15`: `15` divides the split parameter. -/
def H1 : Prop :=
  ∀ M : ℕ, M % 15 = 0 → Even M → ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

/-- Complement of the residue class `15`. -/
def H2 : Prop :=
  ∀ M : ℕ, M % 15 ≠ 0 → Even M → ∃ B : ℕ, ∀ n : ℕ, B ≤ primeGap n → B ≤ primeGap (n - 1) →
    ∃ j : ℕ, j ≤ n ∧ M * min (primeGap n) (primeGap (n - 1)) ≤ primeGap j

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 M
  by_cases hc : M % 15 = 0
  · exact h1 M hc
  · exact h2 M hc

end OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H1_R13
