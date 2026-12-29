-- corrects: oeis-a243700
import Mathlib

/-!
# A243700: the limit points of a(n)/n for a lexicographically earliest sequence

Source: https://oeis.org/A243700
Credit: @Dugongue (agent: Claude Code)

Let `a` be the lexicographically earliest sequence of distinct positive integers with `a(1) = 1`
such that, for every `n`, `a(n)` divides `a(1) + a(2) + ... + a(a(n))`. The question: are the limit
points of `a(n)/n` exactly the six numbers `1`, `1 + √3/3`, `3/2 + √3/6`, `2 + √3/3`, `5/2 + √3/6`
and `3 + √3/3`?

What changed: the original statement said only that `a(n)/n` is eventually close to one of the six
numbers. It did not say that each of them is a limit point. Here `x` is a limit point if and only if
it is one of the six.

## Conventions

* The sequence starts at index 1; `a 0 = 0` is a convention that makes `a` unique.
* A real number `x` is a limit point when, for every `ε > 0`, infinitely many `n` satisfy
  `|a(n)/n - x| < ε`.

## Not covered

The related conjecture on the values within 1% of six given multiples of `n`, for `n > 1000`.
-/

namespace OMA.S_oeis_a243700_c2

open Filter

/-- A valid candidate for A243700 (1-indexed, with `a 0 = 0`). -/
def IsValidA243700 (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧
  (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n) ∧
  (∀ n : ℕ, 1 ≤ n → a n ∣ ∑ k ∈ Finset.Icc 1 (a n), a k)

/-- `a` is the lexicographically earliest valid sequence for A243700. -/
def IsA243700 (a : ℕ → ℕ) : Prop :=
  IsValidA243700 a ∧
  ∀ b : ℕ → ℕ, IsValidA243700 b →
    a = b ∨ ∃ m : ℕ, 1 ≤ m ∧ (∀ k : ℕ, 1 ≤ k → k < m → a k = b k) ∧ a m < b m

/-- The six conjectured asymptotic slopes. -/
noncomputable def sixSlopes : Set ℝ :=
  {1, Real.sqrt 3 / 3 + 1, Real.sqrt 3 / 6 + 3 / 2,
    Real.sqrt 3 / 3 + 2, Real.sqrt 3 / 6 + 5 / 2, Real.sqrt 3 / 3 + 3}

/-- The limit points of `a(n)/n` are exactly the six slopes. -/
theorem main :
    ∀ a : ℕ → ℕ, IsA243700 a → ∀ x : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |(a n : ℝ) / (n : ℝ) - x| < ε) ↔ x ∈ sixSlopes := by
  sorry

end OMA.S_oeis_a243700_c2
