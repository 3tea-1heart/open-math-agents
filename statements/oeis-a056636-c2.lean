-- corrects: oeis-a056636
import Mathlib

/-!
# OEIS A056636: even integers that are a sum of two primes in at most n ways

Source: https://oeis.org/A056636
Credit: Sudharsan Rajendiran

A056636(n) (offset 0) is the conjecturally largest even integer which is the sum of two primes in
at most n ways. The question: for each `n ≥ 0`, are there only finitely many even integers with at
most `n` representations as a sum of two primes?

What changed: the original statement was that the 46 listed values a(0), ..., a(45) are correct,
and said nothing for `n > 45`. The page asks for every `n ≥ 0`.

Conventions: the number of ways `r m` counts unordered pairs, i.e. primes p ≤ m/2 with m - p prime.
Counting ordered pairs instead would give an equivalent question, since each pair is then counted
at most twice.
-/

namespace OMA.S_oeis_a056636_c2

/-- The number of ways to write m = p + q with primes p ≤ q. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card

theorem main : ∀ n : ℕ, {m : ℕ | Even m ∧ r m ≤ n}.Finite := by
  sorry

end OMA.S_oeis_a056636_c2
