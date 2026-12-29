import FormalConjectures.Wikipedia.ClassNumberProblem

-- Reduction ClassNumberProblem.class_number_problem.R2
-- Credit: @adavidzh

namespace OMA.R_ClassNumberProblem_class_number_problem_R2

/-- Even d branch. -/
def H1 : Prop :=
  Set.Infinite {d : ℤ | Squarefree d ∧ d > 1 ∧
    ClassNumberProblem.IsClassNumberOne d ∧ d % 2 = 0}

/-- Odd d branch. -/
def H2 : Prop :=
  Set.Infinite {d : ℤ | Squarefree d ∧ d > 1 ∧
    ClassNumberProblem.IsClassNumberOne d ∧ d % 2 ≠ 0}

theorem main : H1 → H2 →
    type_of% @ClassNumberProblem.class_number_problem := by
  intro h1 h2
  exact h1.mono (by intro d hd; exact ⟨hd.1, hd.2.1, hd.2.2.1⟩)

end OMA.R_ClassNumberProblem_class_number_problem_R2
