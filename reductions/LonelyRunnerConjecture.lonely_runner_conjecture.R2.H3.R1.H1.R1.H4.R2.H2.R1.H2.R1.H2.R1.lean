import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m a b c d : ℕ, 300 < m → m ≤ 600 → 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

def H2 : Prop :=
  ∀ m a b c d : ℕ, 600 < m → 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m a b c d hlo
  by_cases h : m ≤ 600
  · exact h1 m a b c d hlo h
  · exact h2 m a b c d (Nat.lt_of_not_ge h)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1_H2_R1
