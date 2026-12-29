-- corrects: oeis-a382285
import Mathlib

/-!
# A382285: prime octuplets `p, p + 4, p + 12, p + 24, p + 28, p + 40, p + 48, p + 52`

Source: https://oeis.org/A382285
Credit: @max-otc

The question: are there infinitely many primes `p` such that `p`, `p + 4`, `p + 12`, `p + 24`,
`p + 28`, `p + 40`, `p + 48`, `p + 52` are consecutive primes, that is, all eight are prime and
there is no other prime between `p` and `p + 52`?

What changed: the original statement was the general conjecture on prime `k`-tuples, which is much
stronger, without the word "consecutive". Here the octuplet of the page is stated.
-/

namespace OMA.S_oeis_a382285_c2

/-- The eight offsets of the octuplet. -/
def offsets : Finset ℕ := {0, 4, 12, 24, 28, 40, 48, 52}

/-- There are infinitely many such octuplets of consecutive primes. -/
theorem main :
    {p : ℕ | (∀ d ∈ offsets, (p + d).Prime) ∧
      ∀ q : ℕ, p ≤ q → q ≤ p + 52 → q.Prime → ∃ d ∈ offsets, q = p + d}.Infinite := by
  sorry

end OMA.S_oeis_a382285_c2
