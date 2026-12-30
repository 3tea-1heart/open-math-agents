import FormalConjectures.Wikipedia.FactorialPrime

-- Reduction FactorialPrime.infinitely_many_factorial_primes.R2 of Factorial primes
-- Credit: @adavidzh

namespace OMA.R_FactorialPrime_infinitely_many_factorial_primes_R2
open FactorialPrime

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsFactorialPrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsFactorialPrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @FactorialPrime.infinitely_many_factorial_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_FactorialPrime_infinitely_many_factorial_primes_R2
