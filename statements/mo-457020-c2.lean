-- corrects: mo-457020
import Mathlib

/-!
# Distributions in H^{-N} of the disc that are smooth off the origin: no weight |x|^{2k} suffices

Source: https://mathoverflow.net/questions/457020
Credit: @yhay81

Question. Let `D` be the open unit disc of the plane, `N > 0` a natural number, and `u ∈ H^{-N}(D)` a
distribution whose restriction to `D \ {0}` is smooth. What is the least `k ∈ ℕ`, depending on `N`, such that
`∫_{D \ {0}} |x|^{2k} |u|² dx < ∞` for every such `u`?

Answer stated here. For no `N > 0` is there such a `k`, so there is no least one. This is the case `r = 1`
of the theorem. The theorem says the same with the integral taken only over `0 < |x| < r`, for every
`0 < r ≤ 1`, so the failure occurs at the origin and not only at the boundary circle.

Conventions. Distributions are those of Mathlib: complex valued, tested on real test functions.
`H^{-N}(D)` is the dual of `H^N_0(D)`: the distributions bounded on test functions by a constant times
the `H^N` norm. That `u` is smooth off the origin means that a function `g`, smooth on `D \ {0}`,
represents `u` on all test functions whose support avoids the origin; the integral is that of
`|x|^{2k} |g|²`.

Example used in the proof: `u = (∂₁ + i ∂₂) f` with the bounded function `f(x) = exp(i exp(1 / |x|²))`. It
lies in `H^{-1}(D)`, and off the origin `|u| = 2 |x|⁻³ exp(1 / |x|²)`.

The former edition stated only that `r^{2k+1} / (1 - r²)` is not integrable on `(1/2, 1)`; it contained no
distribution, no Sobolev space and no dependence on `N`.
-/

namespace OMA.S_mo_457020_c2

open MeasureTheory Metric Set
open scoped Distributions ContDiff

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The open unit disc centred at the origin. -/
def disc : TopologicalSpace.Opens Plane := ⟨ball 0 1, isOpen_ball⟩

/-- The `H^N` norm of a test function: the square root of the sum over `j ≤ N` of the integrals of the
squared norm of the `j`-th derivative. -/
noncomputable def sobolevNorm (N : ℕ) (φ : 𝓓(disc, ℝ)) : ℝ :=
  √(∑ j ∈ Finset.range (N + 1), ∫ x : Plane, ‖iteratedFDeriv ℝ j φ x‖ ^ 2)

/-- `u ∈ H^{-N}(D)`: `u` is bounded with respect to the `H^N` norm on test functions. -/
def MemNegSobolev (N : ℕ) (u : 𝓓'(disc, ℂ)) : Prop :=
  ∃ C : ℝ, ∀ φ : 𝓓(disc, ℝ), ‖u φ‖ ≤ C * sobolevNorm N φ

/-- The restriction of `u` to `D \ {0}` is the smooth function `g`. -/
def IsSmoothOffOrigin (u : 𝓓'(disc, ℂ)) (g : Plane → ℂ) : Prop :=
  ContDiffOn ℝ ∞ g (ball 0 1 \ {0}) ∧
    ∀ φ : 𝓓(disc, ℝ), (0 : Plane) ∉ tsupport φ → u φ = ∫ x in ball 0 1 \ {0}, φ x • g x

theorem main : ∀ N : ℕ, 0 < N → ∀ r : ℝ, 0 < r → r ≤ 1 →
    ¬ ∃ k : ℕ, ∀ (u : 𝓓'(disc, ℂ)) (g : Plane → ℂ), MemNegSobolev N u → IsSmoothOffOrigin u g →
      IntegrableOn (fun x : Plane => ‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) (ball 0 r \ {0}) := by
  sorry

end OMA.S_mo_457020_c2
