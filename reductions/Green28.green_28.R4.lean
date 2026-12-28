import FormalConjectures.GreensOpenProblems.«28»

-- Reduction Green28.green_28.R4 of Green's Open Problem 28
-- Credit: @adavidzh

namespace OMA.R_Green28_green_28_R4
open Green28

/-- First half. -/
def H1 : Prop :=
  ∀ (X Y : PMF ℤ), Nonempty (PMF ℤ) → -- marginals, independence is built into indepSum
    X.support.Finite ∧ Y.support.Finite ∧ IsUniformOnSupport (indepSum X Y) →
      IsUniformOnSupport X ∧ IsUniformOnSupport Y

/-- Second half. -/
def H2 : Prop :=
  ∀ (X Y : PMF ℤ), ¬ Nonempty (PMF ℤ) → -- marginals, independence is built into indepSum
    X.support.Finite ∧ Y.support.Finite ∧ IsUniformOnSupport (indepSum X Y) →
      IsUniformOnSupport X ∧ IsUniformOnSupport Y

theorem main : H1 → H2 →
    type_of% @Green28.green_28 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X Y
  by_cases hc : Nonempty (PMF ℤ)
  · exact @h1 X Y hc
  · exact @h2 X Y hc

end OMA.R_Green28_green_28_R4
