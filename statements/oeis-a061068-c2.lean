-- corrects: oeis-a061068
import Mathlib

/-!
# A061068: are there infinitely many primes of the form prime(k) + k?

Source: https://oeis.org/A061068
Credit: @luciusacarr

Let `prime(k)` be the `k`-th prime, with `prime(1) = 2`. The question: is `prime(k) + k` prime for
infinitely many `k ≥ 1`?

What changed: the original statement joined this with the claim that there are arbitrarily long runs
of consecutive `k` for which `prime(k) + k` is composite. The question calls a proof of that claim
alone a partial result. Here only the question is stated.

`prime(k) + k` increases with `k`, so infinitely many `k` give infinitely many primes of this form,
which is how `main` is written.

## Not covered

The claim on arbitrarily long runs of composite values.
-/

namespace OMA.S_oeis_a061068_c2

/-- A014688: `prime(k) + k` (meaningful for `k ≥ 1`). -/
noncomputable def b (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1) + k

/-- There are infinitely many primes of the form `prime(k) + k` with `k ≥ 1`. -/
theorem main : {q : ℕ | q.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ q = b k}.Infinite := by
  sorry

end OMA.S_oeis_a061068_c2
