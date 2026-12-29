-- corrects: oeis-a347469
import Mathlib

/-!
# A347469: common values of two Beatty sequences

Source: https://oeis.org/A347469
Credit: @stoyanov-x

Let `s 1 < s 2 < ...` be the positive integers that lie in both Beatty sequences `⌊n √2⌋` and
`⌊n √3⌋`, with `n ≥ 1`. The question: is `s k = ⌊k √6⌋` for infinitely many positive integers `k`?

What changed: the original statement numbered the common values from 0, so its `s k` was the
`s (k + 1)` of the page. The numbering now starts at 1. The first solutions are 19, 20, 22, 48,
69, 70.
-/

namespace OMA.S_oeis_a347469_c2

/-- A positive integer lies in both Beatty sequences for `sqrt 2` and
`sqrt 3`. -/
def IsCommonBeattyValue (x : ℕ) : Prop :=
  0 < x ∧
    (∃ n : ℕ, 1 ≤ n ∧ x = ⌊(n : ℝ) * Real.sqrt 2⌋₊) ∧
    ∃ n : ℕ, 1 ≤ n ∧ x = ⌊(n : ℝ) * Real.sqrt 3⌋₊

/-- The increasing enumeration of the common Beatty values, with `s 1 = 1` the first one. -/
noncomputable def s (k : ℕ) : ℕ :=
  by
    classical
    exact Nat.nth IsCommonBeattyValue (k - 1)

/-- The equality `s k = ⌊k √6⌋` holds for infinitely many `k ≥ 1`. -/
theorem main :
    {k : ℕ | 1 ≤ k ∧ s k = ⌊(k : ℝ) * Real.sqrt 6⌋₊}.Infinite := by
  sorry

end OMA.S_oeis_a347469_c2
