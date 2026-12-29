import FormalConjectures.Wikipedia.BalancedPrimes

-- Reduction BalancedPrimes.balanced_primes.R2 of Balanced prime conjecture — balanced primes
-- Credit: @adavidzh

namespace OMA.R_BalancedPrimes_balanced_primes_R2
open BalancedPrimes

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (Prime ((Nat.nth Prime n + Nat.nth Prime (n + 2)) / 2)) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (Prime ((Nat.nth Prime n + Nat.nth Prime (n + 2)) / 2)) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @BalancedPrimes.balanced_primes := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_BalancedPrimes_balanced_primes_R2
