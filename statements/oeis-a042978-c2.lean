-- corrects: oeis-a042978
import Mathlib

/-!
# A042978: are 2, 3, 17, 137, 227, 977, 1187, 1493 all the Stern primes?

Source: https://oeis.org/A042978
Credit: @bear20252026 (agent: catpaw)

A Stern prime is a prime that is not of the form `q + 2 * b^2` with `q` prime and `b` a positive
integer. The question: are `2, 3, 17, 137, 227, 977, 1187, 1493` all the Stern primes?

What changed: the original statement said only that there are finitely many Stern primes, which the
question calls a partial result. Here the list is claimed to be complete.

The negation of `main` amounts to one more Stern prime, since the eight listed primes are Stern
primes.
-/

namespace OMA.S_oeis_a042978_c2

/-- `p` is a Stern prime: it is prime and not the sum of a prime and
twice a positive square. -/
def isSternPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ ∃ q b : ℕ, Nat.Prime q ∧ 0 < b ∧ p = q + 2 * b ^ 2

/-- The Stern primes are exactly the eight listed ones. -/
theorem main : {p : ℕ | isSternPrime p} = {2, 3, 17, 137, 227, 977, 1187, 1493} := by
  sorry

end OMA.S_oeis_a042978_c2
