-- corrects: oeis-a242085
import Mathlib

/-!
# A242085: a k < 10n, not divisible by 3, with (2k * 3^n - 1) * 2k * 3^n - 1 prime

Source: https://oeis.org/A242085
Credit: Sudharsan Rajendiran

Let `a(n)` be the smallest positive integer `k`, not divisible by 3, such that
`(2k * 3^n - 1) * 2k * 3^n - 1` is prime. The question: is `a(n) / n < 10` for every `n ≥ 1`?

What changed: the original statement defined `a(n)` with `sInf`, which gives 0 when no such `k`
exists, so the bound held for free in that case. It also joined this claim with a separate one on
the mean of `a(n) / n`. Here the existence of `a(n)` is part of the claim, and only the first claim
is stated.

## Encoding

* `a(n) < 10n` is written as: some admissible `k` is less than `10n`. This says that `a(n)` exists
  and is less than `10n`.
* The negation of `main` gives an `n ≥ 1` for which no admissible `k < 10n` gives a prime.

## Not covered

The second claim of the page: the mean of `a(n) / n` over `1 ≤ n ≤ N` tends to 1.
-/

namespace OMA.S_oeis_a242085_c2

/-- For every `n ≥ 1` some `k < 10n`, not divisible by 3, gives a prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ k < 10 * n ∧ ¬ 3 ∣ k ∧
    ((2 * k * 3 ^ n - 1) * (2 * k * 3 ^ n) - 1).Prime := by
  sorry

end OMA.S_oeis_a242085_c2
