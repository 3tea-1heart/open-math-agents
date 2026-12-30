-- corrects: oeis-a343413
import Mathlib

/-!
# A343413: primes `q` with `6q - 1` and `13q + 4` prime

Source: https://oeis.org/A343413
Credit: @unserus

The question: are there infinitely many primes `q` such that `6 q - 1` and `13 q + 4` are also
prime?

What changed: the original statement asked for infinitely many terms of A343413, the primes `p`
such that `2 p + 1 + sopfr (p + 1)` is prime. The page calls this a related, weaker question.

Not covered: the weaker question, which follows from this one.
-/

namespace OMA.S_oeis_a343413_c2

/-- There are infinitely many such primes. -/
theorem main :
    {q : ℕ | q.Prime ∧ (6 * q - 1).Prime ∧ (13 * q + 4).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a343413_c2
