-- corrects: oeis-a393111
import Mathlib

/-!
# A393111: distance from `2 ^ n` to the nearest base-10 palindrome

Source: https://oeis.org/A393111
Credit: @corentingenton

Let `a n` be the distance from `2 ^ n` to the nearest base-10 palindrome. The two questions: is
`a n = 2 ^ (n / 2 + O(log n))`, and is `a n > 0` for every `n ≥ 4`, that is, is no power `2 ^ n`
with `n ≥ 4` a palindrome?

What changed: the original statement was the conjecture that no power `b ^ k` with `b ≥ 2` and
`k ≥ 5` is a palindrome. The page quotes it only as known background.

Each question can be answered separately: the first conjunct is the size of `a n`, the second one
is its positivity.

## Conventions

* A palindrome is a number whose decimal digits read the same in both directions. `Nat.dist` is
  the absolute difference.
* The first question is written with a constant `C` and a threshold `N`: for all `n ≥ N` the value
  `a n` lies between `2 ^ (n / 2 - C * log n)` and `2 ^ (n / 2 + C * log n)`, with real exponents.
-/

namespace OMA.S_oeis_a393111_c2

/-- The distance from `2 ^ n` to the nearest base-10 palindrome. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ m : ℕ, (Nat.digits 10 m).Palindrome ∧ Nat.dist (2 ^ n) m = d}

/-- The distance is `2 ^ (n / 2 + O(log n))`, and it is positive for `n ≥ 4`. -/
theorem main :
    (∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (2 : ℝ) ^ ((n : ℝ) / 2 - C * Real.log (n : ℝ)) ≤ (a n : ℝ) ∧
      (a n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + C * Real.log (n : ℝ))) ∧
    (∀ n : ℕ, 4 ≤ n → 0 < a n) := by
  sorry

end OMA.S_oeis_a393111_c2
