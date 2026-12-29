import FormalConjectures.Wikipedia.FibonacciPrimes

-- Reduction FibonacciPrimes.fib_primes_infinite.R2 of Fibonacci Primes
-- Credit: @adavidzh

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R2
open FibonacciPrimes

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | ((∃ m : ℕ, m.fib = n) ∧ n.Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | ((∃ m : ℕ, m.fib = n) ∧ n.Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @FibonacciPrimes.fib_primes_infinite := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_FibonacciPrimes_fib_primes_infinite_R2
