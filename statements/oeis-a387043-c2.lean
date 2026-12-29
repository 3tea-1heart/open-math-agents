-- corrects: oeis-a387043
import Mathlib

/-!
# A387043: even numbers as a prime plus three consecutive primes

Source: https://oeis.org/A387043
Credit: @divmxnd0x

The question: is every even number `N ≥ 26` the sum of a prime and three consecutive primes, that
is, `N = p + p_k + p_(k+1) + p_(k+2)` with `p` prime and `k ≥ 1`?

What changed: the original statement also contained a second conjecture, on odd numbers, which the
page does not ask. It is left out.

`prime k` is the `k`-th prime with `prime 1 = 2`. The even numbers `N ≥ 26` are written `2 * n`
with `n > 12`.
-/

namespace OMA.S_oeis_a387043_c2

/-- The `k`-th prime, `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- Every even number from 26 on is the sum of a prime and three consecutive primes. -/
theorem main :
    ∀ n : ℕ, 12 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n = p + prime k + prime (k + 1) + prime (k + 2) := by
  sorry

end OMA.S_oeis_a387043_c2
