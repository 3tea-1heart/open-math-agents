import FormalConjectures.Wikipedia.DirichletDivisorProblem

-- Reduction DirichletDivisorProblem.dirichlet_divisor_problem.R2 of Dirichlet divisor problem
-- Credit: @adavidzh

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R2

open Filter Asymptotics Real

/-- Small epsilon branch. -/
def H1 : Prop :=
  ∀ ε : ℝ, ε > (0 : ℝ) → ε ≤ 1 →
    DirichletDivisorProblem.divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

/-- Large epsilon branch. -/
def H2 : Prop :=
  ∀ ε : ℝ, ε > (0 : ℝ) → ¬ ε ≤ 1 →
    DirichletDivisorProblem.divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 →
    type_of% @DirichletDivisorProblem.dirichlet_divisor_problem := by
  intro h1 h2 ε hε
  by_cases hc : ε ≤ 1
  · exact h1 ε hε hc
  · exact h2 ε hε hc

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R2
