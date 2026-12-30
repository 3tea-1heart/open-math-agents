import FormalConjectures.Wikipedia.WilsonPrime

-- Reduction WilsonPrime.infinitely_many_wilson_primes.R4 of Wilson primes
-- Credit: @adavidzh

namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R4
open WilsonPrime

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsWilsonPrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsWilsonPrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @WilsonPrime.infinitely_many_wilson_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R4
