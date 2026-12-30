import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (u : ℕ), u % 2 = 0 → 300 < u → (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter
        (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u)).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (u : ℕ), u % 2 ≠ 0 → 300 < u → (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter
        (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u)).card

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u
  by_cases hc : u % 2 = 0
  · exact @h1 u hc
  · exact @h2 u hc

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1
