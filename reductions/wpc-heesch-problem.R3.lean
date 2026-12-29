import OMAStatements.S_wpc_heesch_problem

-- Reduction wpc-heesch-problem.R3 of Heesch's problem
-- Credit: @adavidzh

namespace OMA.R_wpc_heesch_problem_R3
open OMA.S_wpc_heesch_problem

/-- First half. -/
def H1 : Prop :=
  ∃ (bound : ℕ), bound % 2 = 0 ∧ ∀ S : Set Plane, IsFigure S → ¬ TilesPlane S →
      ∀ n : ℕ, CanSurround S n → n ≤ bound

/-- Second half. -/
def H2 : Prop :=
  ∃ (bound : ℕ), bound % 2 ≠ 0 ∧ ∀ S : Set Plane, IsFigure S → ¬ TilesPlane S →
      ∀ n : ℕ, CanSurround S n → n ≤ bound

theorem main : H1 → H2 →
    type_of% @OMA.S_wpc_heesch_problem.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨bound, _hc, hrest⟩
  exact ⟨bound, hrest⟩

end OMA.R_wpc_heesch_problem_R3
