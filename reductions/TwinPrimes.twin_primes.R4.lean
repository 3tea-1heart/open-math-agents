import FormalConjectures.Wikipedia.TwinPrimes

-- Reduction TwinPrimes.twin_primes.R4 of Twin prime conjecture
-- Credit: @adavidzh

namespace OMA.R_TwinPrimes_twin_primes_R4
open TwinPrimes

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (Prime p ∧ Prime (p + 2)) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (Prime p ∧ Prime (p + 2)) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @TwinPrimes.twin_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_TwinPrimes_twin_primes_R4
