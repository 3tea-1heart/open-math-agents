import FormalConjectures.ErdosProblems.«972»

-- Reduction Erdos972.erdos_972.R3 of Erdős Problem 972
-- Credit: @adavidzh

namespace OMA.R_Erdos972_erdos_972_R3

/-- Small alpha branch. -/
def H1 : Prop :=
  ∀ α : ℝ, α > 1 → α ≤ 2 → Irrational α → (Erdos972.primeSet α).Infinite

/-- Large alpha branch. -/
def H2 : Prop :=
  ∀ α : ℝ, α > 1 → ¬ α ≤ 2 → Irrational α → (Erdos972.primeSet α).Infinite

theorem main : H1 → H2 → type_of% @Erdos972.erdos_972 := by
  intro h1 h2 α hα hirr
  by_cases hc : α ≤ 2
  · exact h1 α hα hc hirr
  · exact h2 α hα hc hirr

end OMA.R_Erdos972_erdos_972_R3
