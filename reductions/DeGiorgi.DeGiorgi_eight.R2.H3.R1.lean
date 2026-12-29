import OMAReductions.R_DeGiorgi_DeGiorgi_eight_R2

/-!
# Reduction of `DeGiorgi.DeGiorgi_eight.R2.H3` (Savin's step in dimension 8)

`DeGiorgi.DeGiorgi_eight.R2.H3` asks: a bounded classical solution `u` of `Δu + u - u³ = 0` on
`ℝ⁸` with `∂₁u > 0` that tends to `1` and `-1` along every line in the first coordinate direction
has constant derivative quotients `∂ᵢu = cᵢ ∂₁u`.

The classical proof has two independent halves, which become the two hypotheses here.

* `H1` (Alberti, Ambrosio and Cabré, 2001): a monotone solution with the limits `±1` is a global
  minimizer of the Allen-Cahn energy `∫ (|∇v|² / 2 + (1 - v²)² / 4)`: on every ball, the energy of
  `u` is at most the energy of every `C¹` perturbation `u + φ` with `φ = 0` outside the ball.
  The proof uses the foliation of space by the translates `u (· + t e₀)`.
* `H2` (Savin, 2009): a bounded global minimizer in dimension 8 that is monotone in the first
  coordinate is one-dimensional: `u x = g ⟪a, x⟫` for a unit vector `a` and a profile `g`.
  Monotonicity is kept in `H2` on purpose: in dimension 8 there are global minimizers that are
  not one-dimensional (Pacard and Wei, built on the Simons cone), so the dimension-7 statement
  "every global minimizer is one-dimensional" fails here. Savin's dimension-8 argument uses
  monotonicity: the blow-down of the level set `{u = 0}` is a minimal cone that is monotone in
  `e₀`, hence either a cylinder over a minimal cone in `ℝ⁷` or an entire minimal graph over `ℝ⁷`,
  and in both cases a hyperplane (Simons, Bernstein); improvement of flatness then gives 1D.

What is proved here (no gaps): a one-dimensional `C¹` function `u = g ∘ ⟪a, ·⟫` with `∂₁u > 0`
has constant derivative quotients `∂ᵢu / ∂₁u = aᵢ / a₁` (the profile need not be assumed
differentiable: `u = u ∘ P` for the rank-one projection `P x = ⟪a, x⟫ a`).
-/

namespace OMA.R_DeGiorgi_DeGiorgi_eight_R2_H3_R1

open Filter Topology InnerProductSpace
open scoped Laplacian

/-- Alberti-Ambrosio-Cabré in dimension 8: a bounded solution with `∂₁u > 0` and limits `±1`
along the first coordinate direction is a global minimizer of the Allen-Cahn energy with respect
to `C¹` perturbations that vanish outside a ball. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 8),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atBot (𝓝 (-1))) →
    ∀ (R : ℝ) (φ : EuclideanSpace ℝ (Fin 8) → ℝ), ContDiff ℝ 1 φ →
      (∀ x, R ≤ ‖x‖ → φ x = 0) →
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R,
          (‖fderiv ℝ u x‖ ^ 2 / 2 + (1 - u x ^ 2) ^ 2 / 4) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R,
          (‖fderiv ℝ (fun y => u y + φ y) x‖ ^ 2 / 2 + (1 - (u x + φ x) ^ 2) ^ 2 / 4)

/-- Savin's theorem for monotone global minimizers in dimension 8: a bounded classical solution
with `∂₁u > 0` that minimizes the Allen-Cahn energy on every ball (with respect to `C¹`
perturbations vanishing outside the ball) is one-dimensional. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ (R : ℝ) (φ : EuclideanSpace ℝ (Fin 8) → ℝ), ContDiff ℝ 1 φ →
      (∀ x, R ≤ ‖x‖ → φ x = 0) →
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R,
          (‖fderiv ℝ u x‖ ^ 2 / 2 + (1 - u x ^ 2) ^ 2 / 4) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R,
          (‖fderiv ℝ (fun y => u y + φ y) x‖ ^ 2 / 2 + (1 - (u x + φ x) ^ 2) ^ 2 / 4)) →
    ∃ (a : EuclideanSpace ℝ (Fin 8)) (g : ℝ → ℝ), ‖a‖ = 1 ∧ ∀ x, u x = g (inner ℝ a x)

theorem quotient_of_one_dimensional (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hu : Differentiable ℝ u) (a : EuclideanSpace ℝ (Fin 8)) (g : ℝ → ℝ) (ha : ‖a‖ = 1)
    (hg : ∀ x, u x = g (inner ℝ a x))
    (hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) :
    ∃ c : Fin 8 → ℝ, ∀ x (i : Fin 8), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
  let P : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    (innerSL ℝ a).smulRight a
  have hP (x : EuclideanSpace ℝ (Fin 8)) : P x = inner ℝ a x • a := rfl
  have haa : inner ℝ a a = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hcomp : u ∘ P = u := by
    funext x
    simp only [Function.comp_apply, hP, hg, inner_smul_right, haa, mul_one]
  have hfd (x v : EuclideanSpace ℝ (Fin 8)) :
      fderiv ℝ u x v = inner ℝ a v * fderiv ℝ u (P x) a := by
    have h1 : HasFDerivAt (u ∘ P) ((fderiv ℝ u (P x)).comp P) x :=
      (hu (P x)).hasFDerivAt.comp x P.hasFDerivAt
    rw [hcomp] at h1
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, hP v, map_smul, smul_eq_mul]
  set e0 : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single (0 : Fin 8) (1 : ℝ) with he0
  have ha0 : inner ℝ a e0 ≠ (0 : ℝ) := by
    intro h
    have := hv 0
    rw [hfd, h, zero_mul] at this
    exact lt_irrefl _ this
  refine ⟨fun i => inner ℝ a (EuclideanSpace.single i (1 : ℝ)) / inner ℝ a e0, fun x i => ?_⟩
  rw [hfd x (EuclideanSpace.single i (1 : ℝ)), hfd x e0]
  field_simp

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_eight_R2.H3 := by
  intro h1 h2 u hu hpos hlim
  have hmin := h1 u hu hpos hlim
  obtain ⟨a, g, ha, hg⟩ := h2 u hu hpos hmin
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
    intro x
    simpa only [(hud x).lineDeriv_eq_fderiv] using hpos x
  exact quotient_of_one_dimensional u hud a g ha hg hv

end OMA.R_DeGiorgi_DeGiorgi_eight_R2_H3_R1
