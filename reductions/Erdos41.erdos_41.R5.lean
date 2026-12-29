import FormalConjectures.ErdosProblems.«41»

-- Reduction Erdos41.erdos_41.R5 of Erdős Problem 41
-- Credit: @adavidzh

namespace OMA.R_Erdos41_erdos_41_R5
open Erdos41
open Filter Set

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite), A.Nonempty → Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite), ¬ A.Nonempty → Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0

theorem main : H1 → H2 →
    type_of% @Erdos41.erdos_41 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A h_triple h_infinite
  by_cases hc : A.Nonempty
  · exact @h1 A h_triple h_infinite hc
  · exact @h2 A h_triple h_infinite hc

end OMA.R_Erdos41_erdos_41_R5
