-- corrects: mo-185349
import Mathlib

/-!
# Question on effective Mordell conjecture (curves without rational points)

Source: https://mathoverflow.net/questions/185349
Credit: @yhay81

The question. Let `F(x, y, z)` be a homogeneous polynomial over `ℚ` such that `C : F = 0` is a
curve of genus at least `2`, and suppose that `C` has no rational points. Is it then true that
`|F(x, y, z)| ≫ g(H(x, y, z))` for all `(x, y, z) ∈ ℤ^3`, where `H` is the naive height and
`g(t)` tends to infinity with `t`?

What was wrong before. The former edition dropped the hypothesis that `C` has no rational points
and only treated `F = x^4 + y^4 - z^4`, which has rational points. That was the version of the
question before it was edited. The hypothesis is restored here, and `F` is a variable.

The claim stated here. For every `d ≥ 4` and every homogeneous `F ∈ ℚ[x, y, z]` of degree `d`
whose plane curve is smooth and has no rational point, there are a function `g : ℕ → ℝ` tending
to infinity and a constant `c > 0` with `c * g(H(v)) ≤ |F(v)|` for all `v ∈ ℤ^3`.

Conventions.
* The genus. A smooth plane curve of degree `d` has genus `(d - 1)(d - 2) / 2`, so `d ≥ 4` gives
  genus at least `3`. The source allows every plane curve of genus at least `2`, singular ones
  included. Smooth curves are among them, so the claim below follows from the bound that the source
  asks about, and refuting the claim answers the question of the source in the negative.
* Smooth means nonsingular over `ℂ`: no nonzero complex zero of `F` kills all three partial
  derivatives. In particular `F` is not the zero polynomial.
* No rational points means that `(0, 0, 0)` is the only rational zero of `F`.
* `g` and `c` may depend on `F`, and neither has to be computable. This is the weakest reading of
  the bound, so its failure also rules out every effective version. `g` may take negative values,
  hence the point `v = 0` puts no restriction on the claim.
* `H(x, y, z) = max(|x|, |y|, |z|)`.

The usual meaning of `effective Mordell`, an effective bound for the height of the rational points of
a curve, is not treated here: what the source writes out and asks for is the inequality above.

The claim is false. In a comment Felipe Voloch remarks that the bound is equivalent to the
finiteness of the integral points of `F(x, y, z) = c` for every `c`, and that such a surface may
contain a conic also when `C` has no rational point; he gives no example. The following example
is our own: `F = (x^2 + x y - y^2 - z^2)(x^2 + x y + y^2) + z^4`. Its curve is smooth and has no
rational point (look modulo `2`), and `F = 1` on the conic `z = 1`, `x^2 + x y - y^2 = 1`, which
has infinitely many integer points. These points have `z = 1`, so they are primitive vectors, and
the failure does not come from multiples of one point.
-/

namespace OMA.S_mo_185349_c2

open MvPolynomial

/-- The plane curve `F = 0` is nonsingular over `ℂ`: at every nonzero complex zero of `F` some
partial derivative of `F` is nonzero. -/
def IsSmoothPlaneCurve (F : MvPolynomial (Fin 3) ℚ) : Prop :=
  ∀ v : Fin 3 → ℂ, v ≠ 0 → aeval v F = 0 → ∃ i, aeval v (pderiv i F) ≠ 0

/-- The naive height `max(|x|, |y|, |z|)` of an integer vector. -/
def H (v : Fin 3 → ℤ) : ℕ := max (v 0).natAbs (max (v 1).natAbs (v 2).natAbs)

/-- If a smooth plane curve `F = 0` of degree `d ≥ 4` has no rational point, then
`|F(v)| ≫ g(H(v))` on `ℤ^3` for some function `g` tending to infinity. -/
theorem main : ∀ (d : ℕ) (F : MvPolynomial (Fin 3) ℚ), 4 ≤ d → F.IsHomogeneous d →
    IsSmoothPlaneCurve F → (∀ v : Fin 3 → ℚ, eval v F = 0 → v = 0) →
    ∃ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop ∧ ∃ c : ℝ, 0 < c ∧
      ∀ v : Fin 3 → ℤ, c * g (H v) ≤ |((eval (fun i => (v i : ℚ)) F : ℚ) : ℝ)| := by
  sorry

end OMA.S_mo_185349_c2
