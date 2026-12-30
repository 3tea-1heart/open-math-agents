-- corrects: oeis-a188268
import Mathlib

/-!
# A188268: p_k + p_{k+1} = p_{k+2} + p_{k-n} for some k, for every n

Source: https://oeis.org/A188268
Credit: @0jz

Let `p_i` be the `i`-th prime, with `p_1 = 2`. The question: is there, for every `n ≥ 1`, an index
`k > n` with `p_k + p_{k+1} = p_{k+2} + p_{k-n}`? The least such `k` is `a(n)`.

What changed: the original statement was Goldbach's conjecture, which the source mentions only as
motivation. Here the question on the primes `p_k` is stated.

## Conventions

* `p i = Nat.nth Nat.Prime (i - 1)`, so `p 1 = 2`. Since `k > n`, the index `k - n` is at least 1.
* For `n = 1` the least index is `k = 4`: `7 + 11 = 13 + 5`.
* The negation of `main` gives an `n ≥ 1` with no such `k`, that is, for which `a(n)` is not
  defined.
-/

namespace OMA.S_oeis_a188268_c2

/-- The `i`-th prime, counting from `p 1 = 2`. -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- For every `n ≥ 1` some `k > n` has `p_k + p_{k+1} = p_{k+2} + p_{k-n}`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, n < k ∧ p k + p (k + 1) = p (k + 2) + p (k - n) := by
  sorry

end OMA.S_oeis_a188268_c2
