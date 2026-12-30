-- corrects: mse-511378
import Mathlib

/-!
# Apéry's constant

Source: https://math.stackexchange.com/questions/511378
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox (original statement).

Can one prove, for some specific integer `d ≥ 2`, that `ζ(3)` is not a root of any polynomial of
degree `d` with integer coefficients? The question notes that the statement for degree `d`
includes all smaller positive degrees, so `d = 2` is the first open step: `ζ(3)` is not a
quadratic irrational.

Correction (second reading): the previous version stated `6/5 < ζ(3) < 11/9` and that `ζ(3)` is
not a fraction with denominator at most 10, far weaker than Apéry's theorem and with no degree
`≥ 2`. Here: `ζ(3)` is not a root of any nonzero integer polynomial of degree at most 2. Since
the degree-`d` statement implies the degree-2 one for every `d ≥ 2`, "for some `d ≥ 2`" has the
same truth value as this case; a disproof shows that `ζ(3)` is rational or quadratic (Apéry
excludes rational). Nonzero constant polynomials have no roots, so "at most 2" and "exactly 2"
(after multiplying by `X`) agree.
-/

namespace OMA.S_mse_511378_c2

noncomputable def zetaThree : ℝ := ∑' n : ℕ, 1/((n:ℝ)+1)^3

theorem main : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ 2 →
    Polynomial.aeval zetaThree P ≠ 0 := by
  sorry

end OMA.S_mse_511378_c2
