-- corrects: oeis-a253646
import Mathlib

/-!
# A253646: primes p such that p, ..., p^6 have no digit 0

Source: https://oeis.org/A253646
Credit: @warshanks

A number is zeroless if its decimal expansion contains no digit 0. The question: are there only
finitely many primes `p` such that `p^k` is zeroless for every `k = 1, ..., 6`?

What changed: the original statement joined this with the same claim for all integers instead of
primes (A253647). That claim is stronger, and an infinite family of composite numbers would have
refuted it without answering the question. Here only the primes are considered.

Positivity is part of the definition of `Zeroless`, because `Nat.digits 10 0` is the empty list. For
powers of primes it holds automatically.

## Not covered

The finiteness for all integers.
-/

namespace OMA.S_oeis_a253646_c2

/-- `m` is zeroless: positive, with no digit `0` in base 10. -/
def Zeroless (m : ℕ) : Prop := 0 < m ∧ 0 ∉ Nat.digits 10 m

/-- Only finitely many primes `p` have `p^k` zeroless for `k = 1, ..., 6`. -/
theorem main : {p : ℕ | p.Prime ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → Zeroless (p ^ k)}.Finite := by
  sorry

end OMA.S_oeis_a253646_c2
