-- corrects: oeis-a199920
import Mathlib

/-!
# A199920: sums n = p + k with p, p+6, 6k-1 and 6k+1 prime

Source: https://oeis.org/A199920
Credit: @jagraj28

The question (Zhi-Wei Sun): can every integer `n > 11` be written as `n = p + k` with `k` a positive
integer such that `p`, `p+6`, `6k-1` and `6k+1` are all prime?

What changed: the original statement joined this with a further conjecture of the source. A
counterexample to that one would have refuted it without answering the question. Here only the
question is stated.

For `k ≥ 1` the subtraction in `6k - 1` is exact.

## Not covered

The further conjecture, on `p`, `p+6`, `3k-2+(n mod 2)` and `3k+2-(n mod 2)` for `n > 6`, `n ≠ 319`.
-/

namespace OMA.S_oeis_a199920_c2

/-- Every `n > 11` is `p + k` with `k ≥ 1` and `p`, `p + 6`, `6k - 1`, `6k + 1` prime. -/
theorem main : ∀ n : ℕ, 11 < n → ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧
    p.Prime ∧ (p + 6).Prime ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime := by
  sorry

end OMA.S_oeis_a199920_c2
