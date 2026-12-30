import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R3

-- Reduction Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1 of step Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1

open Filter
open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (K : ℕ), K % 2 = 0 → K % 5 ≠ 0 → 3 ≤ K → K ≤ 303 → Even K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : ℕ), K % 2 ≠ 0 → K % 5 ≠ 0 → 3 ≤ K → K ≤ 303 → Even K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : K % 2 = 0
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1
