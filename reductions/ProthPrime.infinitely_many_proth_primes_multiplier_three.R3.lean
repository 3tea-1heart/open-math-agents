import FormalConjectures.Wikipedia.ProthPrime

-- Reduction ProthPrime.infinitely_many_proth_primes_multiplier_three.R3 of Proth primes — infinitely many proth primes multiplier three
-- Credit: @adavidzh

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R3
open ProthPrime

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (2 ≤ n ∧ (3 * 2 ^ n + 1).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (2 ≤ n ∧ (3 * 2 ^ n + 1).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @ProthPrime.infinitely_many_proth_primes_multiplier_three := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R3
