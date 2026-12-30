import FormalConjectures.Wikipedia.LonelyRunnerConjecture

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R3 of Lonely runner conjecture
-- Credit: @adavidzh

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3
open LonelyRunnerConjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (speed : Fin n ↪ ℝ) (lonely : Fin n → ℝ → Prop) (lonely_def :
      ∀ r t, lonely r t ↔
        ∀ r2 : Fin n, r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / n) (r : Fin n), n % 2 = 0 → ∃ t ≥ 0, lonely r t

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (speed : Fin n ↪ ℝ) (lonely : Fin n → ℝ → Prop) (lonely_def :
      ∀ r t, lonely r t ↔
        ∀ r2 : Fin n, r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / n) (r : Fin n), n % 2 ≠ 0 → ∃ t ≥ 0, lonely r t

theorem main : H1 → H2 →
    type_of% @LonelyRunnerConjecture.lonely_runner_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n speed lonely lonely_def r
  by_cases hc : n % 2 = 0
  · exact @h1 n speed lonely lonely_def r hc
  · exact @h2 n speed lonely lonely_def r hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3
