import FormalConjectures.Other.Rule30

-- Reduction Rule30.centerColumn_not_eventually_periodic.R4 of Rule 30 Prize, Problem 1 (non-periodicity).
-- Credit: @adavidzh

namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R4
open Rule30

/-- First half. -/
def H1 : Prop :=
  ¬ ∃ (p : ℕ), p % 2 = 0 ∧ 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → centerColumn (t + p) = centerColumn t

/-- Second half. -/
def H2 : Prop :=
  ¬ ∃ (p : ℕ), p % 2 ≠ 0 ∧ 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → centerColumn (t + p) = centerColumn t

theorem main : H1 → H2 →
    type_of% @Rule30.centerColumn_not_eventually_periodic := by
  intro h1 h2 h
  dsimp only [H1, H2] at h1 h2
  rcases h with ⟨p, hrest⟩
  by_cases hc : p % 2 = 0
  · exact h1 ⟨p, hc, hrest⟩
  · exact h2 ⟨p, hc, hrest⟩

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R4
