import FormalConjectures.Wikipedia.PerfectNumbers

-- Reduction PerfectNumbers.infinitely_many_perfect.R2 of Infinitely many perfect numbers conjecture.
-- Credit: @adavidzh

namespace OMA.R_PerfectNumbers_infinitely_many_perfect_R2
open PerfectNumbers
open Nat

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (Perfect n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (Perfect n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @PerfectNumbers.infinitely_many_perfect := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_PerfectNumbers_infinitely_many_perfect_R2
