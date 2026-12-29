-- corrects: mo-391045
import Mathlib

/-!
# The relation between `G_{h'}` and `(G_h)'` for positive-homogeneous `h`

Source: https://mathoverflow.net/questions/391045
Credit: @yhay81

For a continuous `h : ℝ → ℝ` that is positive-homogeneous of order `p ≥ 1`, the question defines
`G_h(u) = ∫_0^{2π} h(cos t) h(cos(t - arccos u)) dt` on `[-1, 1]`. It asks whether there is a functional
relationship between `G_{h'}` and `G_h`, and suggests the form `G_{h'}(u) = f_p((G_h)'(u))` for some
function `f_p : ℝ → ℝ`, perhaps the linear function `f_p(z) = (p - 1) z`.

Stated here, for every `p ≥ 1`: `G_h` is differentiable on `[-1, 1]` for all such `h`, and a function
`f : ℝ → ℝ` satisfies `G_{h'}(u) = f((G_h)'(u))` for all such `h` and all `u ∈ [-1, 1]` if and only if
`f(z) = 2 p z` for all `z`. So a relation of the suggested form exists, and the factor is `2 p`.

The factor `p - 1` in the question comes from its example `h(x) = x^3`: there `G_{h'}` is written with the
factor `3` in front of the integral, but `h'(x) = 3 x^2` occurs twice in the integrand, so the factor
is `9`, and then `G_{h'} = 6 (G_h)'`.

The former edition stated only the closed form of `G_h` for the example `h(x) = x^3`.

Conventions: the derivative of `G_h` is the derivative within `[-1, 1]`, which is one-sided at `u = 1` and
`u = -1`. The almost-everywhere differentiability of `h` is not a hypothesis, because it follows from
homogeneity: `h` is a multiple of `|x|^p` on each side of `0`. `deriv h` has the value `0` where `h` is not
differentiable; this can happen only at `x = 0`, and `cos t` and `cos(t - arccos u)` vanish for only
finitely many `t` in `[0, 2π]`, so this value has no effect on the integral.
-/

namespace OMA.S_mo_391045_c2

/-- `G_h(u) = ∫_0^{2π} h(cos t) h(cos(t - arccos u)) dt`. -/
noncomputable def G (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), h (Real.cos t) * h (Real.cos (t - Real.arccos u))

/-- `h` is positive-homogeneous of order `p`: `h(c x) = c^p h(x)` for all `c > 0` and all real `x`. -/
def PosHomogeneous (p : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ c x : ℝ, 0 < c → h (c * x) = c ^ p * h x

theorem main : ∀ p : ℝ, 1 ≤ p →
    (∀ h : ℝ → ℝ, Continuous h → PosHomogeneous p h →
      DifferentiableOn ℝ (G h) (Set.Icc (-1) 1)) ∧
    ∀ f : ℝ → ℝ,
      (∀ h : ℝ → ℝ, Continuous h → PosHomogeneous p h → ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        G (deriv h) u = f (derivWithin (G h) (Set.Icc (-1) 1) u)) ↔
      ∀ z : ℝ, f z = 2 * p * z := by
  sorry

end OMA.S_mo_391045_c2
