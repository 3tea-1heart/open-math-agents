-- corrects: mo-199402
import Mathlib

/-!
# For which real x is the sequence of Faulhaber quotients A_d(x) bounded in d?

Source: https://mathoverflow.net/questions/199402
Credit: @yhay81

For positive integers `n, d` the source puts
`A_d(n) = (∑_{k=1}^n k^(2d)) / (n (n + 1) (2n + 1))`, recalls that for fixed `d` this is a
polynomial in `n`, so that `A_d(x)` makes sense for every real `x`, and asks for which real `x`
the sequence `(A_d(x))_{d ≥ 1}` is bounded.

The answer stated here: exactly for `x = 1`, `x = -2`, `x = 1/2` and `x = -3/2`.
This set is given in the answer by მამუკა ჯიბლაძე on the source page, which refers to
https://math.stackexchange.com/a/1188054/214353 for the argument.

`IsQuotient d P` says that the real polynomial `P` takes the value `A_d(n)` at every positive
integer `n`. The first part of the theorem says that for each `d ≥ 1` there is exactly one such
polynomial, so `A_d(x)` is well defined; the second part answers the question. At the
zeros `0, -1, -1/2` of `x (x + 1) (2x + 1)` the value `A_d(x)` is the value of the polynomial.

The former edition stated only the explicit formulas for `d = 1, 2, 3` and not the question about
boundedness. The degree `2d - 2`, which the source recalls as well known, is not part of this
edition.
-/

namespace OMA.S_mo_199402_c2

open Polynomial

/-- The real polynomial `P` extends `n ↦ (∑_{k=1}^n k^(2d)) / (n (n + 1) (2n + 1))` from the
positive integers. -/
def IsQuotient (d : ℕ) (P : ℝ[X]) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    P.eval (n : ℝ) =
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (2 * d)) / ((n : ℝ) * (n + 1) * (2 * n + 1))

theorem main :
    (∀ d : ℕ, 1 ≤ d → ∃! P : ℝ[X], IsQuotient d P) ∧
    ∀ A : ℕ → ℝ[X], (∀ d : ℕ, 1 ≤ d → IsQuotient d (A d)) →
      ∀ x : ℝ, (∃ C : ℝ, ∀ d : ℕ, 1 ≤ d → |(A d).eval x| ≤ C) ↔
        (x = 1 ∨ x = -2 ∨ x = 1 / 2 ∨ x = -3 / 2) := by
  sorry

end OMA.S_mo_199402_c2
