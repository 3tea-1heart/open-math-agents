-- corrects: oeis-a053182
import Mathlib

/-!
# A053182: infinitely many primes `p` with `p ^ 2 + p + 1` prime

Source: https://oeis.org/A053182

The question: are there infinitely many primes `p` for which `p ^ 2 + p + 1` is also prime?

What changed: the original statement was the Bateman–Horn asymptotic for the number of these
primes, with its constant. The page asks only whether there are infinitely many. The asymptotic is
stronger, and refuting it would not answer the question.

The first terms are 2, 3, 5, 17, 41, 59, 71, 89, 101, 131.
-/

namespace OMA.S_oeis_a053182_c2

/-- The sequence is infinite. -/
theorem main : {p : ℕ | p.Prime ∧ (p ^ 2 + p + 1).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a053182_c2
