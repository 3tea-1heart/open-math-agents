import FormalConjectures.ErdosProblems.«383»

-- Reduction Erdos383.erdos_383.R2 of Erdős Problem 383
-- Credit: @adavidzh

namespace OMA.R_Erdos383_erdos_383_R2

/-- Even k branch. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 0 →
    {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

/-- Odd k branch. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 ≠ 0 →
    {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

theorem main : H1 → H2 → type_of% @Erdos383.erdos_383 := by
  intro h1 h2 k
  by_cases hc : k % 2 = 0
  · exact h1 k hc
  · exact h2 k hc

end OMA.R_Erdos383_erdos_383_R2
