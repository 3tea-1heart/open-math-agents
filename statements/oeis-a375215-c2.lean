-- corrects: oeis-a375215
import Mathlib

/-!
# A375215: infinitely many primes p with p^16 + 2^16 prime

Source: https://oeis.org/A375215
Credit: @jarrettbranch

The question: are there infinitely many primes `p` such that `p^16 + 2^16` is prime?
A375215 lists the primes `p^16 + 2^16`.

What changed: the original statement was a more general conjecture of the entry on
`p₁^n + p₂^n = p₃`, for all `n`: solutions exist only for powers of two, and then there are
infinitely many. It is stronger than the question, and its failure for another `n` would not answer
it.

## Not covered

The general conjecture on `p₁^n + p₂^n = p₃`.
-/

namespace OMA.S_oeis_a375215_c2

/-- Infinitely many primes `p` have `p^16 + 2^16` prime. -/
theorem main : {p : ℕ | p.Prime ∧ (p ^ 16 + 2 ^ 16).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a375215_c2
