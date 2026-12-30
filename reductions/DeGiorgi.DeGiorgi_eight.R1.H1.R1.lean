import OMAReductions.R_DeGiorgi_DeGiorgi_eight_R1

/-!
# Reduction of `DeGiorgi.DeGiorgi_eight.R1.H1` (Savin's step in dimension 8)

`DeGiorgi.DeGiorgi_eight.R1.H1` asks: a bounded classical solution `u` of `Δu + u - u³ = 0` on
`ℝ⁸` with `∂₁u > 0` that tends to `1` and `-1` along every line in the first coordinate direction
has hyperplanes as level sets.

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
differentiable: `u = u ∘ P` for the rank-one projection `P x = ⟪a, x⟫ a`), and constant quotients
give hyperplane level sets (the ridge argument of the merged reductions `DeGiorgi_two.R1`,
`DeGiorgi_three.R1` and `DeGiorgi_six.R1`).
-/

namespace OMA.R_DeGiorgi_DeGiorgi_eight_R1_H1_R1

open Filter Topology InnerProductSpace
open scoped Laplacian

/-- Alberti-Ambrosio-Cabré in dimension 8: a bounded solution with `∂₁u > 0` and limits `±1`
along the first coordinate direction is a global minimizer of the Allen-Cahn energy with respect
to `C¹` perturbations that vanish outside a ball. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 8),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atBot (𝓝 (-1))) →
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

/-- Constant derivative quotients give hyperplane level sets (dimension 8 version of
`hyperplanes_of_constant_quotient` from the merged reductions `DeGiorgi_two.R1`,
`DeGiorgi_three.R1` and `DeGiorgi_six.R1`). -/
theorem hyperplanes_of_constant_quotient (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)))
    (c : Fin 8 → ℝ)
    (hw : ∀ x (i : Fin 8), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) :
    ∀ y ∈ Set.range u, ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 8)),
      u ⁻¹' {y} = S ∧ Module.finrank ℝ S.direction = 8 - 1 := by
  let e0 : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single (0 : Fin 8) (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ :=
    { toFun := fun d => ∑ i, c i * d i
      map_add' := by
        intro a b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Finset.mul_sum, mul_left_comm] }
  have hL (d : EuclideanSpace ℝ (Fin 8)) : L d = ∑ i, c i * d i := rfl
  have hc0 : c 0 = 1 := by
    have h := hw 0 0
    have hpos := hv 0
    have h2 : (c 0 - 1) * fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h1 | h1
    · linarith
    · exact absurd h1 hpos.ne'
  have hLsingle (i : Fin 8) : L (EuclideanSpace.single i (1 : ℝ)) = c i := by
    rw [hL]
    simp
  have hL0 : L e0 = 1 := by
    change L (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 1
    rw [hLsingle, hc0]
  have hgradient (x d : EuclideanSpace ℝ (Fin 8)) :
      fderiv ℝ u x d = fderiv ℝ u x e0 * L d := by
    have hlin : (fderiv ℝ u x : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ) = (fderiv ℝ u x e0) • L := by
      apply (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.ext
      intro i
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_eq_mul]
      rw [hLsingle, hw x i]
      ring
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ => f d) hlin
    simpa using h
  have hline (x d : EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t := by
    exact (hu _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))
  have hsame (x z : EuclideanSpace ℝ (Fin 8)) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have hdifferent (x z : EuclideanSpace ℝ (Fin 8)) (h : u x = u z) : L x = L z := by
    let t := L x - L z
    have hLz : L (z + t • e0) = L x := by
      rw [map_add, map_smul, hL0]
      simp [t]
    have hu0 : u (z + t • e0) = u z := (hsame _ _ hLz).trans h
    have hinj : Function.Injective (fun s : ℝ => u (z + s • e0)) := by
      apply StrictMono.injective
      apply strictMono_of_deriv_pos
      intro s
      rw [(hline z e0 s).deriv]
      exact hv _
    have ht : t = 0 := hinj (by simpa using hu0)
    exact sub_eq_zero.mp ht
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨AffineSubspace.mk' x (LinearMap.ker L), ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x (LinearMap.ker L)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨hdifferent z x, hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • e0, by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin] at hdim
    simp only [Module.finrank_self] at hdim
    rw [AffineSubspace.direction_mk']
    omega

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_eight_R1.H1 := by
  intro h1 h2 u hu hpos hlim
  have hmin := h1 u hu hpos hlim
  obtain ⟨a, g, ha, hg⟩ := h2 u hu hpos hmin
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
    intro x
    simpa only [(hud x).lineDeriv_eq_fderiv] using hpos x
  obtain ⟨c, hc⟩ := quotient_of_one_dimensional u hud a g ha hg hv
  exact hyperplanes_of_constant_quotient u hud hv c hc

end OMA.R_DeGiorgi_DeGiorgi_eight_R1_H1_R1
