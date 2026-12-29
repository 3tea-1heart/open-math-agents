-- corrects: mo-491563
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# No central trinomial coefficient T_n with n > 1 is a perfect power

Source: https://mathoverflow.net/questions/491563

`T_n` is the coefficient of `x^n` in `(x^2 + x + 1)^n`. The question (conjecture of Z.-W. Sun): is
it true that for every `n > 1`, `T_n` is not a perfect power?

What changed: the original statement joined this with a second conjecture, on the `q`-log-convexity
of two sequences of polynomials, which the source asks separately.

## Conventions

* `T_n` is computed by the formula `∑ k, binom(n, 2k) binom(2k, k)`.
* A perfect power is `b^e` with `e ≥ 2`. Since `T_n > 1` for `n > 1`, the values `b = 0` and `b = 1`
  need no exclusion.

## Not covered

Conjecture 2, on `q`-log-convexity.
-/

open scoped BigOperators

namespace OMA.S_mo_491563_c2

/-- The coefficient of X ^ n in (X ^ 2 + X + 1) ^ n. -/
def centralTrinomial (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k

/-- For `n > 1`, `T_n` is not a perfect power. -/
theorem main : ∀ n b e : ℕ, 1 < n → 1 < e → centralTrinomial n ≠ b ^ e := by
  sorry

end OMA.S_mo_491563_c2
