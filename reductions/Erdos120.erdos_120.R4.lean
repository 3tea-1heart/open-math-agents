import FormalConjectures.ErdosProblems.«120»

-- Reduction Erdos120.erdos_120.R4 of Erdős Problem 120
-- Credit: @adavidzh

namespace OMA.R_Erdos120_erdos_120_R4
open Erdos120
open Set MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℝ), A.Nonempty → A.Infinite → Erdos120For A

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℝ), ¬ A.Nonempty → A.Infinite → Erdos120For A

theorem main : H1 → H2 →
    type_of% @Erdos120.erdos_120 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos120_erdos_120_R4
