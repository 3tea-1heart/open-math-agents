-- corrects: mo-353524
import Mathlib

/-!
# The irrational numbers α such that n odd and m=⌊nα⌋ odd implies ⌊mα⌋ odd

Source: https://mathoverflow.net/questions/353524
Credit: @yhay81

The question: let `L` be the set of irrational positive numbers `α` such that if `n` and `m = ⌊nα⌋`
are odd then so is `⌊mα⌋`. What is the set `L`, explicitly?

The former edition stated only the observation that the golden ratio belongs to `L`, which the
question reports as already proved. This edition states a full description of `L`: it consists
of the numbers `α = (b + √(b² + 4c)) / 2` with integers `b`, `c` such that
* `0 < c ≤ b` and `b + c` is even, or
* `c < 0`, `1 - c < b` and `b + c` is odd.

Here `α` is the larger root of `x² = b x + c`, and the inequalities say that the other root `b - α`
lies in `(-1, 0)` in the first case and in `(0, 1)` in the second. The golden ratio is `b = c = 1`.

Conventions: `n` ranges over the natural numbers. All numbers whose floor is taken are
nonnegative, so the natural number floor `⌊·⌋₊` is the usual floor. In both cases `b² + 4c > 0`.

The numbers described here are exactly the family that Emil Jeřábek gave in comments under the
question (with the correction `1 - b < c < 0` of the second case that he made there), extending the
argument of Lucia for the golden ratio. He wrote that this might be the full classification among
quadratic algebraic integers, and that he did not know whether `L` has elements of a different
nature. The statement here says that `L` has no other elements.

The remark at the end of the question, that `L` is disjoint from a set `S`
defined in another post, is not treated here.
-/

namespace OMA.S_mo_353524_c2

/-- The set `L` of the question: the irrational positive `α` such that if `n` and `m = ⌊nα⌋` are odd,
then `⌊mα⌋` is odd. -/
def L : Set ℝ := {α | 0 < α ∧ Irrational α ∧
  ∀ n : ℕ, Odd n → Odd ⌊(n : ℝ) * α⌋₊ → Odd ⌊(⌊(n : ℝ) * α⌋₊ : ℝ) * α⌋₊}

/-- An explicit description of `L`. -/
theorem main : L = {α | ∃ b c : ℤ, α = ((b : ℝ) + √((b : ℝ) ^ 2 + 4 * c)) / 2 ∧
    ((0 < c ∧ c ≤ b ∧ Even (b + c)) ∨ (c < 0 ∧ 1 - c < b ∧ Odd (b + c)))} := by
  sorry

end OMA.S_mo_353524_c2
