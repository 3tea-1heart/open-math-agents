import OMAStatements.S_wp_harborth_s_conjecture

-- Reduction wp-harborth-s-conjecture.R3 of Harborth's conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_harborth_s_conjecture_R3
open OMA.S_wp_harborth_s_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nonempty V → IsPlanar G →
      ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
        ∀ u v, G.Adj u v → ∃ n : ℕ, dist (pos u) (pos v) = (n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), ¬ Nonempty V → IsPlanar G →
      ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
        ∀ u v, G.Adj u v → ∃ n : ℕ, dist (pos u) (pos v) = (n : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_harborth_s_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_wp_harborth_s_conjecture_R3
