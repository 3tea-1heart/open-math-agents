import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Filter
open Finset

/-- Residue class `3`: `3` divides the split parameter. -/
def H1 : Prop :=
  ∀ K : ℕ, K % 3 = 0 → 3 ≤ K → K ≤ 303 → Even K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- Complement of the residue class `3`. -/
def H2 : Prop :=
  ∀ K : ℕ, K % 3 ≠ 0 → 3 ≤ K → K ≤ 303 → Even K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K
  by_cases hc : K % 3 = 0
  · exact h1 K hc
  · exact h2 K hc

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R1
