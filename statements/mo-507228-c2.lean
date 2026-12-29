-- corrects: mo-507228
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Sums of k positive integers whose lcm is a product of k consecutive integers

Source: https://mathoverflow.net/questions/507228

Let `S(k)` be the set of the sums `x_1 + ⋯ + x_k` of positive integers whose least common multiple
is a product of `k` consecutive positive integers. The proposer asks two questions, for every
`k > 2`:

1. Does every integer `n ≥ 2^k - 2` belong to `S(k)`?
2. Is there a positive integer `N(k)` such that `S(k)` is exactly the set of the integers
   `n ≥ N(k)`?

What changed: the original statement also contained a related question, with the product
`x_1 ⋯ x_k` in place of the least common multiple. A failure there would have refuted it without
answering the two questions.

For `k > 2` the subtraction `2^k - 2` in `ℕ` is the usual one.

## Not covered

The related question on products `x_1 ⋯ x_k`.
-/

open scoped BigOperators

namespace OMA.S_mo_507228_c2

/-- `n ∈ S(k)`: `n` is a sum of `k` positive integers whose least common multiple is
`r (r + 1) ⋯ (r + k - 1)` for some `r ≥ 1`. -/
def sumWithLcm (k n : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
    (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧ Finset.univ.lcm x = ∏ i : Fin k, (r + (i : ℕ))

/-- Both questions have the answer yes for every `k > 2`. -/
theorem main : ∀ k : ℕ, 2 < k →
    (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n) := by
  sorry

end OMA.S_mo_507228_c2
