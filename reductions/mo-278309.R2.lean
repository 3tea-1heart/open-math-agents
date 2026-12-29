import OMAStatements.S_mo_278309

-- Reduction mo-278309.R2 of Gaussian primes in small boxes
-- Credit: @adavidzh

namespace OMA.R_mo_278309_R2
open OMA.S_mo_278309

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ a b : ℕ, n ≤ a ∧ (a : ℝ) ≤ n + (n : ℝ) ^ ε ∧ n ≤ b ∧ (b : ℝ) ≤ n + (n : ℝ) ^ ε ∧
        (a ^ 2 + b ^ 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ a b : ℕ, n ≤ a ∧ (a : ℝ) ≤ n + (n : ℝ) ^ ε ∧ n ≤ b ∧ (b : ℝ) ≤ n + (n : ℝ) ^ ε ∧
        (a ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_278309.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_mo_278309_R2
