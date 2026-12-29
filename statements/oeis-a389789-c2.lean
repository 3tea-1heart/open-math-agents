-- corrects: oeis-a389789
import Mathlib

/-!
# A389789: odd numbers as a prime plus two consecutive primes

Source: https://oeis.org/A389789
Credit: @divmxnd0x

The question: is every odd integer greater than 10 the sum of a prime and two consecutive primes,
that is, `2 * n + 1 = p + q + q'` with `p`, `q` prime and `q'` the next prime after `q`, for all
`n > 4`?

What changed: the original statement also contained a second conjecture, on even numbers, which
the page does not ask. It is left out.

`prime k` is the `k`-th prime with `prime 1 = 2`, so `q` and `q'` are `prime k` and
`prime (k + 1)` with `k ≥ 1`.
-/

namespace OMA.S_oeis_a389789_c2

/-- The `k`-th prime, `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- Every odd integer greater than 10 is the sum of a prime and two consecutive primes. -/
theorem main :
    ∀ n : ℕ, 4 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ 2 * n + 1 = p + prime k + prime (k + 1) := by
  sorry

end OMA.S_oeis_a389789_c2
