-- corrects: oeis-a182145
import Mathlib

/-!
# A182145: the most frequent XOR below 60 of two consecutive prime gaps

Source: https://oeis.org/A182145
Credit: @trnorga

Let `a(n)` be the bitwise XOR of the two consecutive prime gaps `p_{n+1} - p_n` and
`p_{n+2} - p_{n+1}`. The question: is 30 the most frequent value of `a` among the values below 60,
that is, for all sufficiently large `N`, does 30 occur strictly more often among the first `N`
terms than any other value below 60?

What changed: the original statement compared the frequencies for `n < 2126795281` only. That is
the finite count on which the conjecture is based, not the question for all large `N`.

## Conventions

* The source does not name a range for "most frequent". This is the asymptotic reading.
* `prime 0 = 2`, so `a 0` is the XOR of the gaps `3 - 2` and `5 - 3`. The offset does not change
  the terms that are counted.
* The negation of `main` says that for arbitrarily large `N` some other value below 60 occurs at
  least as often as 30. For small `N` this happens; only large `N` matter.
-/

namespace OMA.S_oeis_a182145_c2

/-- The `n`-th prime, counting from `prime 0 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- The `n`-th prime gap. -/
noncomputable def gap (n : ℕ) : ℕ := prime (n + 1) - prime n

/-- The XOR of the consecutive prime gaps `gap n` and `gap (n + 1)`. -/
noncomputable def a (n : ℕ) : ℕ := gap n ^^^ gap (n + 1)

/-- How often the value `v` occurs among the first `N` terms `a 0, ..., a (N - 1)`. -/
noncomputable def freq (N v : ℕ) : ℕ := ((Finset.range N).filter (fun n => a n = v)).card

/-- For all large `N`, the value 30 is strictly more frequent than every other value below 60. -/
theorem main : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ v : ℕ, v < 60 → v ≠ 30 → freq N v < freq N 30 := by
  sorry

end OMA.S_oeis_a182145_c2
