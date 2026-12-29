import FormalConjectures.ErdosProblems.«159»

-- Reduction Erdos159.erdos_159.R5 of Erdős Problem 159
-- Credit: @adavidzh

namespace OMA.R_Erdos159_erdos_159_R5
open Erdos159

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ ∃ (_ : 0 < c) (C : ℝ), ∀ (n : ℕ), 1 ≤ n →
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2 - c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ ∃ (_ : 0 < c) (C : ℝ), ∀ (n : ℕ), 1 ≤ n →
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2 - c)

theorem main : H1 → H2 →
    type_of% @Erdos159.erdos_159 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_Erdos159_erdos_159_R5
