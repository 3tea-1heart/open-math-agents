import FormalConjectures.ErdosProblems.«1004»

-- Reduction Erdos1004.erdos_1004.R3 of Erdős Problem 1004
-- Credit: @adavidzh

namespace OMA.R_Erdos1004_erdos_1004_R3

open Filter Real Nat

/-- Small c branch. -/
def H1 : Prop :=
  ∀ c : ℝ, c > (0 : ℝ) → c ≤ 1 → ∀ᶠ x in atTop, ∃ n ≤ x,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

/-- Large c branch. -/
def H2 : Prop :=
  ∀ c : ℝ, c > (0 : ℝ) → ¬ c ≤ 1 → ∀ᶠ x in atTop, ∃ n ≤ x,
    Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

theorem main : H1 → H2 → type_of% @Erdos1004.erdos_1004 := by
  intro h1 h2 c hc
  by_cases hcc : c ≤ 1
  · exact h1 c hc hcc
  · exact h2 c hc hcc

end OMA.R_Erdos1004_erdos_1004_R3
