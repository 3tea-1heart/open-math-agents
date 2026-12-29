import FormalConjectures.ErdosProblems.«91»

-- Reduction Erdos91.erdos_91.R5 of Erdős Problem 91
-- Credit: @adavidzh

namespace OMA.R_Erdos91_erdos_91_R5
open Erdos91
open Finset EuclideanGeometry Filter


open Filter

/-- Even residues. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 2 = 0 → ¬ UniqueMinimizer n

/-- Odd residues. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 2 ≠ 0 → ¬ UniqueMinimizer n

theorem main : H1 → H2 →
    type_of% @Erdos91.erdos_91 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  filter_upwards [h1, h2] with n h1n h2n
  by_cases hc : n % 2 = 0
  · exact h1n hc
  · exact h2n hc

end OMA.R_Erdos91_erdos_91_R5
