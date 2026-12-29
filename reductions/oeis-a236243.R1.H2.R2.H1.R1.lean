import OMAReductions.R_oeis_a236243_R1_H2_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a236243_R1_H2_R2_H1_R1

open OMA.S_oeis_a236243

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA235598 a → ∀ s : ℕ, 4 ≤ s → s % 4 = 0 →
    (∃ n : ℕ, a n + 1 = s ^ 2) ∨
    ((∀ w : ℕ, w ^ 2 ≠ 2 * s ^ 2 + 1) ∧ ∃ n : ℕ, a n = s ^ 2 + 1)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA235598 a → ∀ s : ℕ, 4 ≤ s → s % 4 = 0 →
    (∃ n : ℕ, a n + 1 = s ^ 2) ∨
    ((∀ w : ℕ, w ^ 2 ≠ 2 * s ^ 2 + 1) ∧ ∃ n : ℕ, a n = s ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a236243_R1_H2_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236243_R1_H2_R2_H1_R1
