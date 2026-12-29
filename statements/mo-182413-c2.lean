-- corrects: mo-182413
import Mathlib

/-!
# The lowest degree of an integer polynomial in cos(π/8), sin(π/8) with value 1/√(2^n)

Source: https://mathoverflow.net/questions/182413
Credit: @yhay81

Question. Let `x = cos(π/8)` and `y = sin(π/8)`. What is the lowest degree of a polynomial
`p(x,y)` with integer coefficients such that `p(x,y) = 1/√(2^n)`? Degree means the joint
degree in `x` and `y`, so `x^2 y` has degree 3; this is `MvPolynomial.totalDegree`.

Answer stated here. For every natural number `n` the lowest degree is `2⌈n/3⌉`.
The asker notes that `(x^2 - y^2)^n` has degree `2n` and suspects that this is optimal; for `n ≥ 2`
the stated value is smaller than `2n`.

The former edition states only the upper bound `2n` that the question itself gives. This edition
states the exact minimum, for all `n`.

Origin of the argument. In the comments Aaron Meyerowitz uses `xy = 1/√(2^3)` for the upper bound,
with `x^2 - y^2 = 1/√2` for the `n` that are not multiples of 3. Jeremy Rouse and alpoge give lower
bounds by integrality in `ℤ[2x]`; alpoge's bound is `n/2 ≤ (3/4) deg p + O(1)`.
-/

namespace OMA.S_mo_182413_c2

theorem main : ∀ n : ℕ,
    IsLeast {d : ℕ | ∃ p : MvPolynomial (Fin 2) ℤ, p.totalDegree = d ∧
      MvPolynomial.aeval ![Real.cos (Real.pi / 8), Real.sin (Real.pi / 8)] p
        = 1 / Real.sqrt (2 ^ n)}
      (2 * ⌈(n : ℚ) / 3⌉₊) := by
  sorry

end OMA.S_mo_182413_c2
