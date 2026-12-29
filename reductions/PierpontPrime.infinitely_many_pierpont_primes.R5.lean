import FormalConjectures.Wikipedia.PierpontPrime

-- Reduction PierpontPrime.infinitely_many_pierpont_primes.R5 of Pierpont primes
-- Credit: @adavidzh

namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R5
open PierpontPrime

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsPierpontPrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsPierpontPrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @PierpontPrime.infinitely_many_pierpont_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R5
