-- corrects: oeis-a375217
import Mathlib

/-!
# A375217: infinitely many primes p with p^64 + 2^64 prime

Source: https://oeis.org/A375217
Credit: @jarrettbranch

The question: are there infinitely many primes `p` such that `p^64 + 2^64` is prime?
A375217 lists these `p`.

What changed: the original statement was a more general conjecture of the entry, on the primes
`p₁^n + p₂^n` for every power of two `n`. It contains the twin prime conjecture (`n = 1`), and its
failure for another `n` would not answer the question.

## Not covered

The general conjecture on `p₁^n + p₂^n = p₃`.
-/

namespace OMA.S_oeis_a375217_c2

/-- Infinitely many primes `p` have `p^64 + 2^64` prime. -/
theorem main : {p : ℕ | p.Prime ∧ (p ^ 64 + 2 ^ 64).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a375217_c2
