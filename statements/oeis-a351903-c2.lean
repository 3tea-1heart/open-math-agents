-- corrects: oeis-a351903
import Mathlib

/-!
# A351903: smallest `k` whose symmetric representation of `sigma k` has a part of size `n`

Source: https://oeis.org/A351903
Credit: @trnorga

Let `a n` be the smallest `k` such that the symmetric representation of `sigma k` has a part of
size `n`. The questions: are there infinitely many pairs `x ≠ y` with `a x = y` and `a y = x`, and
are all these pairs of the form `x = 2 ^ k`, `y = 2 ^ (k + 1) - 1` with `k ≥ 0`?

What changed: the original statement had only the second question, which holds even when there is
no pair at all. The first question, the main one, is added.

Each question can be answered separately: the first conjunct is the main question, the second one
is the second question.

## Conventions

* The parts of the symmetric representation of `sigma n` are computed from the divisors of `n`:
  each part is the average of the sum of a maximal 2-dense sublist of the divisors and of the sum
  of its mirror image under `d ↦ n / d`. `part n k` is the part with index `k < numBlocks n`.
* `hasPart n m` says that `m` occurs among these parts, and `IsLeast {k | hasPart k m} y` is the
  assertion `a m = y`.
* For `k = 0` the second question gives the fixed point `x = y = 1`, which is not a pair `x ≠ y`.
-/

namespace OMA.S_oeis_a351903_c2

/-- The divisors of `n` that start a maximal 2-dense sublist: those `d` for which every smaller
divisor `e` of `n` satisfies `2 * e < d`. (`1` is always such a divisor, so `n >= 1` has at
least one.) -/
def blockStarts (n : ℕ) : Finset ℕ :=
  (Nat.divisors n).filter (fun d => ∀ e ∈ Nat.divisors n, e < d → 2 * e < d)

/-- The sum of the 2-dense sublist of divisors of `n` that starts at `d`. -/
def blockSum (n d : ℕ) : ℕ :=
  ∑ e ∈ (Nat.divisors n).filter
    (fun e => d ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (d < f ∧ f ≤ e)), e

/-- The 2-dense sublists of divisors of `n`, ordered by their starting divisor. -/
def blockList (n : ℕ) : List ℕ := (blockStarts n).sort (· ≤ ·)

/-- The number of parts of the symmetric representation of `sigma n`. -/
def numBlocks (n : ℕ) : ℕ := (blockStarts n).card

/-- The sum of the `k`-th 2-dense sublist, counted from the smallest. -/
def blockSumAt (n k : ℕ) : ℕ := blockSum n ((blockList n).getD k 0)

/-- The `k`-th part of the symmetric representation of `sigma n`: the average of the `k`-th and
the `(numBlocks n - 1 - k)`-th 2-dense sublist sums, so that the parts read the same from both
ends, as in row `n` of A237270. -/
def part (n k : ℕ) : ℕ := (blockSumAt n k + blockSumAt n (numBlocks n - 1 - k)) / 2

/-- `hasPart n m`: the symmetric representation of `sigma n` has a part of size `m`. -/
def hasPart (n m : ℕ) : Prop := ∃ k, k < numBlocks n ∧ part n k = m

/-- There are infinitely many such pairs, and every one belongs to the family `2 ^ k`,
`2 ^ (k + 1) - 1`. -/
theorem main :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧
      IsLeast {k : ℕ | hasPart k p.1} p.2 ∧ IsLeast {k : ℕ | hasPart k p.2} p.1}.Infinite ∧
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      IsLeast {k : ℕ | hasPart k x} y → IsLeast {k : ℕ | hasPart k y} x →
      ∃ k : ℕ, (x = 2 ^ k ∧ y = 2 ^ (k + 1) - 1) ∨ (y = 2 ^ k ∧ x = 2 ^ (k + 1) - 1)) := by
  sorry

end OMA.S_oeis_a351903_c2
