import FormalConjectures.ErdosProblems.«563»

-- Reduction Erdos563.erdos_563.R2 of Erdős Problem 563
-- Credit: @adavidzh

namespace OMA.R_Erdos563_erdos_563_R2
open Erdos563
open Filter
open scoped Classical in
open scoped Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (α : ℝ), α < 0 → 0 ≤ α → α < 1 / 2 →
      ∃ (c : ℝ), 0 < c ∧
        Tendsto (fun n : ℕ => (F n α : ℝ) / Real.log n) atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∀ (α : ℝ), ¬ (α < 0) → 0 ≤ α → α < 1 / 2 →
      ∃ (c : ℝ), 0 < c ∧
        Tendsto (fun n : ℕ => (F n α : ℝ) / Real.log n) atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @Erdos563.erdos_563 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro α
  by_cases hc : α < 0
  · exact @h1 α hc
  · exact @h2 α hc

end OMA.R_Erdos563_erdos_563_R2
