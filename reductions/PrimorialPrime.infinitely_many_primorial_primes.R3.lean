import FormalConjectures.Wikipedia.PrimorialPrime

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.R3 of Infinitude of primorial primes
-- Credit: @adavidzh

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R3
open PrimorialPrime

/-- First half. -/
def H1 : Prop :=
  { q : ℕ | (IsPrimorialPrime q) ∧ q % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { q : ℕ | (IsPrimorialPrime q) ∧ q % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @PrimorialPrime.infinitely_many_primorial_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R3
