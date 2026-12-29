import FormalConjectures.Wikipedia.ThabitNumber

-- Reduction ThabitNumber.infinitely_many_thabit_primes.R2 of Thabit numbers and Thabit primes — infinitely many thabit primes
-- Credit: @adavidzh

namespace OMA.R_ThabitNumber_infinitely_many_thabit_primes_R2
open ThabitNumber

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | ((thabitNumber n).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | ((thabitNumber n).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @ThabitNumber.infinitely_many_thabit_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_ThabitNumber_infinitely_many_thabit_primes_R2
