-- corrects: oeis-a181471
import Mathlib

/-!
# A181471: the number of k with k^2 - 1 of given largest prime divisor

Source: https://oeis.org/A181471
Credit: Sudharsan Rajendiran

Let `a(n)` be the number of integers `k ≥ 2` such that the largest prime divisor of `k^2 - 1` is the
`n`-th prime. The question: are `a(24), ..., a(33)` equal to 2371, 2734, 3360, 4022, 4637, 5575,
6424, 7268, 8351 and 9661?

What changed: the original statement had an effective abc conjecture as hypothesis. The source gives
that implication as known. The question asks for these values without the hypothesis.

## Conventions

* The `n`-th prime is `Nat.nth Nat.Prime (n - 1)`, so that `n = 24` is the prime 89 and `n = 33` the
  prime 137.
* For `k ≥ 2` the subtraction in `k^2 - 1` is exact.
* `Set.ncard` counts the `k`. The set is finite (Størmer); an infinite one would count as 0.
* The negation of `main` says that one of the ten values is different.
-/

namespace OMA.S_oeis_a181471_c2

/-- A181471(n): the number of `k ≥ 2` such that the largest prime divisor of `k^2 - 1` is the
n-th prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | 2 ≤ k ∧ Nat.nth Nat.Prime (n - 1) ∣ k ^ 2 - 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ k ^ 2 - 1 → q ≤ Nat.nth Nat.Prime (n - 1)}

/-- The ten values `a(24), ..., a(33)`. -/
theorem main :
    a 24 = 2371 ∧ a 25 = 2734 ∧ a 26 = 3360 ∧ a 27 = 4022 ∧ a 28 = 4637 ∧
      a 29 = 5575 ∧ a 30 = 6424 ∧ a 31 = 7268 ∧ a 32 = 8351 ∧ a 33 = 9661 := by
  sorry

end OMA.S_oeis_a181471_c2
