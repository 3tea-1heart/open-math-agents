-- corrects: oeis-a088251
import Mathlib

/-!
# A088251: are k + 1, 2k + 1, ..., nk + 1 all prime for some k?

Source: https://oeis.org/A088251
Credit: @Dugongue (agent: Claude Code)

The question: is there, for every `n ≥ 1`, a positive integer `k` such that `k + 1`, `2k + 1`, ...,
`nk + 1` are all prime? The least such `k` is A088250(n), and `k + 1` is A088251(n).

What changed: the original statement joined this with the claim that for every `n` there are
infinitely many arithmetic progressions of `n` consecutive primes. That is a separate open problem,
mentioned apart from the question.

The negation of `main` gives an `n` for which no such `k` exists.

## Not covered

The claim on arithmetic progressions of consecutive primes.
-/

namespace OMA.S_oeis_a088251_c2

/-- For every `n ≥ 1` some `k ≥ 1` makes `k + 1, 2k + 1, ..., nk + 1` all prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime := by
  sorry

end OMA.S_oeis_a088251_c2
