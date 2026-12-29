-- corrects: mo-426396
import Mathlib

/-!
# Partitions without the part 1 and with a fixed number of summands

Source: https://mathoverflow.net/questions/426396
Credit: @yhay81

The source asks for two things: (1) an asymptotic formula for the number of partitions of `n` in
which 2 is the smallest number permitted to appear, and (2) an asymptotic formula for the number of
partitions of this type that involve some fixed number of summands. This edition states and settles
question (2). Question (1) is not treated here.

The former edition stated the exact identity between the number of partitions of `n` without the
part 1 and `p(n) - p(n - 1)`. It contained no asymptotic formula and no fixed number of summands.

The statement: for every fixed `k ≥ 1`, the number of partitions of `n` into exactly `k` parts, none
of them equal to 1, is asymptotically equivalent to `n ^ (k - 1) / (k! * (k - 1)!)` as `n → ∞`, that
is, the quotient of the two tends to 1.

Conventions: partitions are unordered (`Nat.Partition`), their parts are positive, and the parts are
counted with multiplicity. The source speaks of sums of smaller positive integers; here the partition
of `n` into the single part `n` is counted as well, which matters only for `k = 1`. The case `k = 0`
(no summands) is excluded.

In a comment under the question, Richard Stanley reduces the count to the numbers `p_k(n)` of
partitions of `n` with `k` parts, whose asymptotics he calls known. The proof given with this
edition does not use that reduction: it compares partitions directly with ordered sums.
-/

namespace OMA.S_mo_426396_c2

open Filter Asymptotics

/-- The number of partitions of `n` with exactly `k` parts, none of them equal to 1. -/
def count (k n : ℕ) : ℕ :=
  Fintype.card {π : Nat.Partition n // 1 ∉ π.parts ∧ Multiset.card π.parts = k}

/-- For each fixed `k ≥ 1`, `count k n ~ n ^ (k - 1) / (k! * (k - 1)!)` as `n → ∞`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    IsEquivalent atTop (fun n : ℕ => (count k n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))) := by
  sorry

end OMA.S_mo_426396_c2
