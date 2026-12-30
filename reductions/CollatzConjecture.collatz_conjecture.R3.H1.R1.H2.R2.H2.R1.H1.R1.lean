import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R2.H2.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R2.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2_H2_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 0 < d → d ≤ 300 → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 0 < d → d ≤ 300 → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2_H2_R1_H1_R1
