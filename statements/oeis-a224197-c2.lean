-- corrects: oeis-a224197
import Mathlib

/-!
# A224197: bases b in which the digits a_1^k, ..., a_n^k give a prime

Source: https://oeis.org/A224197
Credit: Sudharsan Rajendiran

The question: let `k ≥ 1`, `n ≥ 2` and let `a_1 < a_2 < ... < a_n` be positive integers with `a_n`
prime. Are there infinitely many integers `b > a_n^k` such that
`a_1^k * b^(n-1) + a_2^k * b^(n-2) + ... + a_n^k` is prime?

What changed: the original statement took only `k = 2` and `a_j = p_j`, the `j`-th prime, and
joined this with two bounds on the least such `b`. The question is about every `k` and every such
sequence `a_1 < ... < a_n`, and does not ask for the bounds.

## Conventions

* The sequence is a function `a : ℕ → ℕ`, of which only the values `a 1, ..., a n` are used.
* The sum is the number whose digits in base `b` are `a_1^k, ..., a_n^k`, with `a_1^k` leading.
* The negation of `main` gives a choice of `k`, `n` and `a_1 < ... < a_n` with only finitely many
  such `b`.

## Not covered

The two bounds of the original file on the least `b` for `k = 2` and `a_j = p_j`:
`(n+1)^2 * (n+2)^2` and `p_{n+1} * p_{n+2}`.
-/

namespace OMA.S_oeis_a224197_c2

/-- The number `a_1^k * b^(n-1) + a_2^k * b^(n-2) + ... + a_n^k`. -/
def val (k n : ℕ) (a : ℕ → ℕ) (b : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, a j ^ k * b ^ (n - j)

/-- For `0 < a_1 < ... < a_n` with `a_n` prime, infinitely many `b > a_n^k` give a prime. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ a : ℕ → ℕ,
    0 < a 1 → (∀ i : ℕ, 1 ≤ i → i < n → a i < a (i + 1)) → (a n).Prime →
      Set.Infinite {b : ℕ | a n ^ k < b ∧ (val k n a b).Prime} := by
  sorry

end OMA.S_oeis_a224197_c2
