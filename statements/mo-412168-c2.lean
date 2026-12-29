-- corrects: mo-412168
import Mathlib

/-!
# Rational and algebraic values of `t_0`, `t_1`, `t_2`

Source: https://mathoverflow.net/questions/412168
Credit: @yhay81

The source defines `t_k(x) = ∑_{n ≥ 0} x^(3n+k) / (3n+k)!` for `k = 0, 1, 2` and asks four
questions. This edition treats the third one: does there exist an `x ∈ ℂ` such that `t_0(x)` or
`t_1(x)` or `t_2(x)` is an algebraic number or a rational number?

Read literally, this is answered by `x = 0`, because `t_0(0) = 1`. The statement below is a
stronger positive answer: for each `k = 0, 1, 2`, every complex number `c` equals `t_k(x)` for
infinitely many `x ∈ ℂ`. In particular each of the three functions takes every rational and every
algebraic value, and it does so at infinitely many points.

The former edition stated only the addition theorem for the `t_k`, which the source already
states and does not ask about.

Not treated: the first question (more properties that the functions `s_k` of the source share with
`sin` and `cos`), the second (an infinite product for `s_1`) and the fourth (parametrizing the
integer solutions of `x^3 + y^3 + z^3 - 3xyz = n^3` by the `t_k`).
-/

namespace OMA.S_mo_412168_c2

/-- The function `t_k(x) = ∑_{n ≥ 0} x^(3n+k) / (3n+k)!` of the source, used for `k = 0, 1, 2`. -/
noncomputable def t (k : ℕ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, x ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)

/-- Each of `t_0`, `t_1`, `t_2` takes every complex value, in particular every rational and every
algebraic value, at infinitely many points of `ℂ`. -/
theorem main : ∀ k < 3, ∀ c : ℂ, {x : ℂ | t k x = c}.Infinite := by
  sorry

end OMA.S_mo_412168_c2
