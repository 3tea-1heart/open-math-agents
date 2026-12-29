-- corrects: oeis-a180306
import Mathlib

/-!
# OEIS A180306: Frobenius number of the n consecutive primes from the n-th prime on

Source: https://oeis.org/A180306
Credit: Sudharsan Rajendiran

For `n ≥ 2`, `a n` is the largest integer `k` for which
`prime n * x 1 + prime (n + 1) * x 2 + ... + prime (2 n - 1) * x n = k` has no solution in
nonnegative integers. The question: is `a n` asymptotic to `3 * prime n`?

What changed: the original statement allowed all primes `≥ prime n` in the sums. The page allows
only the `n` primes `prime n, ..., prime (2 n - 1)`. For `n = 2`, 3 and 5 give `a 2 = 7`, while
with all primes `≥ 3` the value is 4.

Conventions: `prime n = Nat.nth Nat.Prime (n - 1)` (offset 1); the representable numbers form
`AddSubmonoid.closure` of the `n` primes; `a n` is the `sSup` of the non-representable numbers,
a finite set containing `1` when `n ≥ 2`. The value at `n ≤ 1` plays no role in the limit.
-/

namespace OMA.S_oeis_a180306_c2

/-- The `n`-th prime, `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A180306(n), for `n ≥ 2`: the Frobenius number of `prime n, ..., prime (2 n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | k ∉ AddSubmonoid.closure {q : ℕ | ∃ i : ℕ, n ≤ i ∧ i < 2 * n ∧ q = prime i}}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 3 * (prime n : ℝ)) := by
  sorry

end OMA.S_oeis_a180306_c2
