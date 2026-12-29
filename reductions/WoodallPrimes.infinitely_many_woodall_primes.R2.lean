import FormalConjectures.Wikipedia.WoodalPrimes

-- Reduction WoodallPrimes.infinitely_many_woodall_primes.R2 of WoodallPrimes
-- Credit: @adavidzh

namespace OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R2
open WoodallPrimes

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (1 < k ∧ (k * 2 ^ k - 1).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (1 < k ∧ (k * 2 ^ k - 1).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @WoodallPrimes.infinitely_many_woodall_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R2
