import FormalConjectures.GreensOpenProblems.«72»

-- Reduction Green72.green_72.R2 of Ben Green's Open Problem 72
-- Credit: @adavidzh

namespace OMA.R_Green72_green_72_R2

/-- Even N branch. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, N % 2 = 0 → ¬ Green72.NoKInLineFor 3 N

/-- Odd N branch. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, N % 2 ≠ 0 → ¬ Green72.NoKInLineFor 3 N

theorem main : H1 → H2 → type_of% @Green72.green_72 := by
  intro h1 h2
  filter_upwards [h1, h2] with N h1N h2N
  by_cases hc : N % 2 = 0
  · exact h1N hc
  · exact h2N hc

end OMA.R_Green72_green_72_R2
