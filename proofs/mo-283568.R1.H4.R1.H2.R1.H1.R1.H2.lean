import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_283568 InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Topology

/-- The solid extension of a spherical eigenfunction is harmonic off the origin. -/
def H1 : Prop :=
  ∀ (l : ℕ) (u : S2 → ℝ),
    (∃ P : MvPolynomial (Fin 3) ℝ, u = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) →
    (∀ x : S2, sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x) →
    HarmonicOnNhd (fun y : E3 => ‖y‖^l * radialExtend u y) ({0}ᶜ : Set E3)

/-- Interior derivative estimates for harmonic functions in three dimensions. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : E3 → ℝ),
    HarmonicOnNhd f (closedBall 0 1) →
    ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k f 0‖ ≤ A * Real.sqrt ((∫ y in ball (0 : E3) 1, (f y)^2))

/-- The ball energy is bounded by the energy in a thin shell about the sphere. -/
def H3 : Prop :=
  ∀ (l : ℕ) (u : S2 → ℝ), Continuous u → ∀ x : S2,
    (∫ y in ball (x : E3) ((2 * ((l : ℝ) + 1))⁻¹), (‖y‖^l * radialExtend u y)^2) ≤ 8 * (2 * ((l : ℝ) + 1))⁻¹ * (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))

section Helpers

private lemma punctured_open : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton

private lemma sphere_norm (x : S2) : ‖(x : E3)‖ = 1 := by
  simpa using x.property

private lemma sphere_ne_zero (x : S2) : (x : E3) ≠ 0 := by
  intro h
  simpa [h] using sphere_norm x

private lemma normalize_norm {y : E3} (hy : y ≠ 0) : ‖(fun y : E3 => ‖y‖⁻¹ • y) y‖ = 1 := by
  change ‖‖y‖⁻¹ • y‖ = 1
  rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private lemma normalize_sphere (x : S2) : ‖(x : E3)‖⁻¹ • (x : E3) = (x : E3) := by
  simp [sphere_norm x]

private lemma normalize_smooth : ContDiffOn ℝ 2 (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) := by
  have hn : ContDiffOn ℝ 2 (fun y : E3 => ‖y‖) ({0}ᶜ : Set E3) := by
    intro y hy
    exact (contDiffAt_norm ℝ (show y ≠ 0 from hy)).contDiffWithinAt
  exact (hn.inv fun y hy => norm_ne_zero_iff.mpr (show y ≠ 0 from hy)).smul
    contDiff_id.contDiffOn

private lemma solid_normalize (l : ℕ) (u : S2 → ℝ) {y : E3} (hy : y ≠ 0) :
    (fun y : E3 => ‖y‖^l * radialExtend u y) ((fun y : E3 => ‖y‖⁻¹ • y) y) = radialExtend u y := by
  have hn : ‖(fun y : E3 => ‖y‖⁻¹ • y) y‖ = 1 := normalize_norm hy
  have hne : (fun y : E3 => ‖y‖⁻¹ • y) y ≠ 0 := by
    intro h
    simpa [h] using hn
  simp only [hn, one_pow, one_mul, radialExtend, dif_neg hne, dif_neg hy,
    inv_one, one_smul]

private lemma normalize_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x : S2, ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ‖iteratedFDerivWithin ℝ k (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) x‖ ≤ D^k := by
  have bounded (k : ℕ) (hk : k ≤ 2) :
      ∃ b : ℝ, ∀ x : S2, ‖iteratedFDerivWithin ℝ k (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) x‖ ≤ b := by
    have hs : sphere (0 : E3) 1 ⊆ ({0}ᶜ : Set E3) := fun y hy => sphere_ne_zero ⟨y, hy⟩
    have hc := (normalize_smooth.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hk) punctured_open.uniqueDiffOn).norm.mono hs
    obtain ⟨b, hb⟩ := bddAbove_def.mp ((isCompact_sphere (0 : E3) 1).bddAbove_image hc)
    exact ⟨b, fun x => hb _ (mem_image_of_mem _ x.property)⟩
  obtain ⟨b₁, hb₁⟩ := bounded 1 (by decide)
  obtain ⟨b₂, hb₂⟩ := bounded 2 (by decide)
  let D := max 1 (max b₁ b₂)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, hD, fun x k h₁ h₂ => ?_⟩
  interval_cases k
  · simpa only [pow_one] using (hb₁ x).trans ((le_max_left b₁ b₂).trans (le_max_right 1 _))
  · exact (hb₂ x).trans (((le_max_right b₁ b₂).trans (le_max_right 1 _)).trans (by nlinarith))

private lemma normalize_jet_bound {f : E3 → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set E3))
    {D : ℝ} (hD : 1 ≤ D)
    (hN : ∀ x : S2, ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ‖iteratedFDerivWithin ℝ k (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) x‖ ≤ D^k)
    (l : ℕ) (u : S2 → ℝ) (he : f = (fun y : E3 => ‖y‖^l * radialExtend u y))
    (x : S2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k (radialExtend u) x‖ ≤ 2 * D^2 * C := by
  intro k hk
  have hx : (x : E3) ∈ ({0}ᶜ : Set E3) := sphere_ne_zero x
  have hEq : f ∘ (fun y : E3 => ‖y‖⁻¹ • y) =ᶠ[𝓝 (x : E3)] radialExtend u :=
    Filter.eventually_of_mem (punctured_open.mem_nhds hx) fun y hy => by rw [he]; exact solid_normalize l u hy
  have hBd := norm_iteratedFDerivWithin_comp_le hf normalize_smooth
    (by exact_mod_cast hk) punctured_open.uniqueDiffOn punctured_open.uniqueDiffOn
    (show MapsTo (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) ({0}ᶜ : Set E3) from fun y hy => by
      intro hzero
      have hn := normalize_norm hy
      rw [show (fun y : E3 => ‖y‖⁻¹ • y) y = 0 from hzero, norm_zero] at hn
      norm_num at hn) hx
    (C := C) (D := D) (fun i hi => by
      rw [normalize_sphere, iteratedFDerivWithin_of_isOpen _ punctured_open hx]
      exact h i (hi.trans hk))
    (fun i hi hik => hN x i hi (hik.trans hk))
  rw [iteratedFDerivWithin_of_isOpen _ punctured_open hx,
    (hEq.iteratedFDeriv ℝ k).eq_of_nhds] at hBd
  refine hBd.trans ?_
  interval_cases k <;> norm_num [Nat.factorial] <;> nlinarith [
    mul_nonneg (sub_nonneg.mpr hD) hC,
    mul_nonneg (sq_nonneg (D - 1)) hC]

private lemma energy_nonneg (u : S2 → ℝ) : 0 ≤ (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere)) :=
  integral_nonneg fun _ => sq_nonneg _

lemma affine_deriv {r : ℝ} (hr : 0 < r) (x y : E3) (f : E3 → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => f (x + r • z)) y =
      r^k • iteratedFDeriv ℝ k f (x + r • y) := by
  let a : ℝˣ := Units.mk0 r hr.ne'
  let e : E3 ≃L[ℝ] E3 := a • ContinuousLinearEquiv.refl ℝ E3
  have he (z : E3) : e z = r • z := rfl
  let g : E3 → ℝ := fun z => f (x + z)
  have h := e.iteratedFDerivWithin_comp_right (s := univ) g uniqueDiffOn_univ (x := y) (mem_univ _) k
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ k (g ∘ e) y = _
  rw [h]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, he, smul_apply]
  calc
    _ = (∏ _i : Fin k, r) • iteratedFDeriv ℝ k g (r • y) v :=
      (iteratedFDeriv ℝ k g (r • y)).map_smul_univ (fun _ => r) v
    _ = _ := by simp [g, iteratedFDeriv_comp_add_left']

lemma harmonic_affine {r : ℝ} (hr : 0 < r) {x y : E3} {f : E3 → ℝ}
    (hf : HarmonicAt f (x + r • y)) : HarmonicAt (fun z => f (x + r • z)) y := by
  have hc : Continuous (fun z : E3 => x + r • z) := by fun_prop
  refine ⟨hf.1.comp y (by fun_prop), ?_⟩
  filter_upwards [hc.continuousAt.eventually hf.2] with z hz
  change _ = 0
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  rw [affine_deriv hr, show (∑ i : Fin 3, (r^2 • iteratedFDeriv ℝ 2 f (x + r • z))
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]) =
      r^2 * Laplacian.laplacian f (x + r • z) by
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
        simp [smul_eq_mul, Finset.mul_sum]]
  change Laplacian.laplacian f (x + r • z) = 0 at hz
  rw [hz, mul_zero]

private lemma ballEnergy_affine {r : ℝ} (hr : 0 < r) (x : E3) (f : E3 → ℝ) :
    (∫ y in ball (0 : E3) 1, (f (x + r • y))^2) = (∫ y in ball x r, (f y)^2) / r^3 := by
  let F := (ball x r).indicator fun y => (f y)^2
  have h (y : E3) : x + r • y ∈ ball x r ↔ y ∈ ball 0 1 := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, sub_zero]
    constructor <;> intro hy <;> nlinarith
  have hF : (ball (0 : E3) 1).indicator (fun y => (f (x + r • y))^2) =
      fun y => F (x + r • y) := by
    funext y
    by_cases hy : y ∈ ball (0 : E3) 1
    · simp [F, indicator_of_mem hy, indicator_of_mem ((h y).mpr hy)]
    · simp [F, indicator_of_notMem hy, indicator_of_notMem (hy ∘ (h y).mp)]
  rw [← integral_indicator measurableSet_ball, hF]
  change (∫ y, (fun z => F (x+z)) (r • y)) = _
  calc
    _ = (r ^ Module.finrank ℝ E3)⁻¹ • ∫ z, F (x+z) :=
      Measure.integral_comp_smul_of_nonneg volume (fun z => F (x+z)) r (hR := hr.le)
    _ = _ := by
      rw [integral_add_left_eq_self, show Module.finrank ℝ E3 = 3 by simp [E3]]
      change (r^3)⁻¹ • (∫ y, (ball x r).indicator (fun z => (f z)^2) y) = _
      rw [integral_indicator measurableSet_ball, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma scale_estimate (h₂ : H2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : E3 → ℝ) (x : E3) (r : ℝ), 0 < r →
      HarmonicOnNhd f (closedBall x r) →
      ∀ k : ℕ, k ≤ 2 →
        r^k * ‖iteratedFDeriv ℝ k f x‖ ≤ A * Real.sqrt ((∫ y in ball x r, (f y)^2) / r^3) := by
  obtain ⟨A, hA, h₂⟩ := h₂
  refine ⟨A, hA, fun f x r hr hf k hk => ?_⟩
  have hh : HarmonicOnNhd (fun y => f (x+r • y)) (closedBall 0 1) := by
    intro y hy
    apply harmonic_affine hr (hf _ ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mem_closedBall, dist_zero_right] at hy
    nlinarith
  have hb := h₂ _ hh k hk
  rw [ballEnergy_affine hr, affine_deriv hr, smul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at hb
  exact hb

private lemma solid_jet_bound (h₂ : H2) (h₃ : H3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℕ) (u : S2 → ℝ), Continuous u →
      HarmonicOnNhd (fun y : E3 => ‖y‖^l * radialExtend u y) ({0}ᶜ : Set E3) →
      ∀ x : S2, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun y : E3 => ‖y‖^l * radialExtend u y) x‖ ≤ K * ((l : ℝ) + 1)^3 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) := by
  obtain ⟨A, hA, h₂⟩ := scale_estimate h₂
  refine ⟨8 * A * Real.sqrt 8, by positivity, ?_⟩
  intro l u hu hh x k hk
  let r := (2 * ((l : ℝ) + 1))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hL : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hr₁ : r < 1 := by
    unfold r
    apply (inv_lt_one₀ (by positivity)).mpr
    linarith
  have hb : closedBall (x : E3) r ⊆ ({0}ᶜ : Set E3) := by
    intro y hy he
    have hd : dist y (x : E3) ≤ r := mem_closedBall.mp hy
    rw [show y = 0 from he, dist_zero_left, sphere_norm x] at hd
    exact hr₁.not_ge hd
  have h := h₂ (fun y : E3 => ‖y‖^l * radialExtend u y) x r hr (hh.mono hb) k hk
  have hI : (∫ y in ball (x : E3) r, (‖y‖^l * radialExtend u y)^2) / r^3 ≤ (8 * (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * (r⁻¹)^2 := by
    calc
      _ ≤ (8 * r * (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) / r^3 :=
        div_le_div_of_nonneg_right (h₃ l u hu x) (by positivity)
      _ = _ := by field_simp [hr.ne']
  have hs : Real.sqrt ((∫ y in ball (x : E3) r, (‖y‖^l * radialExtend u y)^2) / r^3) ≤
      Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹ := by
    apply (Real.sqrt_le_sqrt hI).trans
    rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (energy_nonneg u)),
      Real.sqrt_sq (inv_nonneg.mpr hr.le), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  have hi : r⁻¹ = 2 * ((l : ℝ) + 1) := inv_inv _
  have hpow : 1 ≤ r⁻¹ := by rw [hi]; linarith
  have hdiv : ‖iteratedFDeriv ℝ k (fun y : E3 => ‖y‖^l * radialExtend u y) x‖ ≤
      A * (Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹) * (r⁻¹)^k := by
    have hh' := h.trans (mul_le_mul_of_nonneg_left hs hA)
    have hh'' := mul_le_mul_of_nonneg_right hh' (pow_nonneg (inv_nonneg.mpr hr.le) k)
    calc
      _ = (r^k * ‖iteratedFDeriv ℝ k (fun y : E3 => ‖y‖^l * radialExtend u y) x‖) * (r⁻¹)^k := by
        rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
      _ ≤ _ := hh''
  calc
    _ ≤ A * (Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹) * (r⁻¹)^k := hdiv
    _ ≤ A * (Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹) * (r⁻¹)^2 := by
      gcongr
    _ = _ := by rw [hi]; ring

theorem main : H1 → H2 → H3 → OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃
  obtain ⟨K, hK, hK'⟩ := solid_jet_bound h₂ h₃
  obtain ⟨D, hD, hD'⟩ := normalize_bound
  refine ⟨2 * D^2 * K, by positivity, ?_⟩
  intro l u hu x
  have hs := h₁ l u hu.1 hu.2
  have hc : Continuous u := by
    have hval : (fun x : S2 => ‖(x : E3)‖^l * radialExtend u x) = u := by
      funext y
      have hy := solid_normalize l u (sphere_ne_zero y)
      dsimp only at hy
      rw [normalize_sphere] at hy
      rw [hy]
      unfold radialExtend
      rw [dif_neg (sphere_ne_zero y)]
      congr 1
      apply Subtype.ext
      exact normalize_sphere y
    rw [← hval]
    exact hs.continuousOn.comp_continuous continuous_subtype_val (fun y => sphere_ne_zero y)
  have hC : 0 ≤ K * ((l : ℝ) + 1)^3 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) := by positivity
  have hj := normalize_jet_bound hs.contDiffOn hD hD' l u rfl x hC (hK' l u hc hs x)
  have h0 := hj 0 (by decide)
  have h1 := hj 1 (by decide)
  have h2 := hj 2 (by decide)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
  simp only [mul_assoc] at h0 h1 h2 ⊢
  exact ⟨h0, h1, h2⟩

end Helpers

end OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy
/-! The solid extension of a spherical Laplacian eigenfunction is harmonic off the origin. -/

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.S_mo_283568 InnerProductSpace Filter Set Metric
open scoped ContDiff Topology RealInnerProductSpace

private lemma punctured_nhds {x : E3} (hx : x ≠ 0) :
    ({0}ᶜ : Set E3) ∈ 𝓝 x :=
  isOpen_compl_singleton.mem_nhds hx

private lemma sphere_norm (x : S2) : ‖(x : E3)‖ = 1 := by
  simpa using x.property

private lemma sphere_ne_zero (x : S2) : (x : E3) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [sphere_norm]; exact one_ne_zero)

private lemma eval_smooth {s : Set E3} {v : Fin 3 → E3 → ℝ}
    (hv : ∀ k, ContDiffOn ℝ 2 (v k) s) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => v k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hv n)

private lemma radial_smooth (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))
      ({0}ᶜ : Set E3) := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine eval_smooth (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend
  rw [dif_neg (show ¬ y = 0 from hy)]
  simp

private lemma radial_homogeneous (u : S2 → ℝ) {c : ℝ} (hc : 0 < c) (y : E3) :
    radialExtend u (c • y) = radialExtend u y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  unfold radialExtend
  rw [dif_neg (smul_ne_zero hc.ne' hy), dif_neg hy]
  congr 1
  apply Subtype.ext
  change ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  have := norm_ne_zero_iff.mpr hy
  field_simp

private lemma radial_value (u : S2 → ℝ) (x : S2) : radialExtend u x = u x := by
  unfold radialExtend
  rw [dif_neg (sphere_ne_zero x)]
  congr 1
  apply Subtype.ext
  simp [sphere_norm]

private noncomputable def dir (f : E3 → ℝ) (v x : E3) : ℝ := fderiv ℝ f x v

private lemma dir_mul {f g : E3 → ℝ} {x v : E3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir (fun y => f y * g y) v x = dir f v x * g x + f x * dir g v x := by
  change (fderiv ℝ (f * g) x) v = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [dir, mul_comm, add_comm]

private lemma dir_diff {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (v : E3) :
    DifferentiableAt ℝ (dir f v) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact hd.clm_apply (differentiableAt_const v)

private lemma dir_dir_mul {f g : E3 → ℝ} {x v : E3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    dir (dir (fun y => f y * g y) v) v x =
      dir (dir f v) v x * g x + 2 * dir f v x * dir g v x + f x * dir (dir g v) v x := by
  have hn : dir (fun y => f y * g y) v =ᶠ[𝓝 x]
      fun y => dir f v y * g y + f y * dir g v y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
    exact dir_mul (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have hf' := hf.differentiableAt (by norm_num)
  have hg' := hg.differentiableAt (by norm_num)
  have hdf := dir_diff hf v
  have hdg := dir_diff hg v
  have hadd : dir (fun y => dir f v y * g y + f y * dir g v y) v x =
      dir (fun y => dir f v y * g y) v x + dir (fun y => f y * dir g v y) v x := by
    let a : E3 → ℝ := fun y => dir f v y * g y
    let b : E3 → ℝ := fun y => f y * dir g v y
    change (fderiv ℝ (a + b) x) v = (fderiv ℝ a x) v + (fderiv ℝ b x) v
    rw [fderiv_add (show DifferentiableAt ℝ a x from hdf.mul hg')
      (show DifferentiableAt ℝ b x from hf'.mul hdg)]
    rfl
  change fderiv ℝ (dir (fun y => f y * g y) v) x v = _
  rw [hn.fderiv_eq]
  change dir (fun y => dir f v y * g y + f y * dir g v y) v x = _
  rw [hadd, dir_mul hdf hg', dir_mul hf' hdg]
  ring

private lemma dir_radial (u : S2 → ℝ) {x : E3}
    (hx : DifferentiableAt ℝ (radialExtend u) x) : dir (radialExtend u) x x = 0 := by
  have ha : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hc := hx.hasFDerivAt.comp_hasDerivAt_of_eq 1 ha (one_smul ℝ x).symm
  have hn : (fun t : ℝ => radialExtend u (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ => radialExtend u x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact radial_homogeneous u ht x
  have he := hc.deriv
  change deriv (fun t : ℝ => radialExtend u (t • x)) 1 = _ at he
  rw [hn.deriv_eq, deriv_const] at he
  simpa [dir] using he.symm

private noncomputable def radPow (p : ℝ) (x : E3) : ℝ := (‖x‖ ^ 2) ^ p

private lemma radPow_nat (l : ℕ) (x : E3) :
    radPow ((l : ℝ) / 2) x = ‖x‖ ^ l := by
  unfold radPow
  calc
    _ = ‖x‖ ^ ((2 : ℝ) * ((l : ℝ) / 2)) := by
      rw [Real.rpow_mul (norm_nonneg x), Real.rpow_two]
    _ = _ := by rw [show (2 : ℝ) * ((l : ℝ) / 2) = (l : ℝ) by ring, Real.rpow_natCast]

private lemma radPow_smooth (l : ℕ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (radPow ((l : ℝ) / 2)) x := by
  rw [show radPow ((l : ℝ) / 2) = (fun z : E3 => ‖z‖ ^ l) from funext (radPow_nat l)]
  exact (contDiffAt_norm ℝ hx).pow l

private lemma dir_radPow (p : ℝ) {x : E3} (hx : x ≠ 0) (v : E3) :
    dir (radPow p) v x = (2 * p) * radPow (p - 1) x * ⟪x, v⟫ := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  unfold dir radPow
  rw [h.fderiv]
  simp
  ring

private lemma dir_dir_radPow (p : ℝ) {x : E3} (hx : ‖x‖ = 1) (v : E3) :
    dir (dir (radPow p) v) v x = (2 * p) * (2 * p - 2) * ⟪x, v⟫ ^ 2 +
      (2 * p) * ‖v‖ ^ 2 := by
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have he : dir (radPow p) v =ᶠ[𝓝 x]
      fun y => (2 * p) * (radPow (p - 1) y * ⟪y, v⟫) := by
    filter_upwards [punctured_nhds hx'] with y hy
    rw [dir_radPow p (show y ≠ 0 from hy)]
    ring
  have hr := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p - 1) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx')))
  have hi : HasFDerivAt (fun y : E3 => ⟪y, v⟫) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt using 1
    funext y
    exact real_inner_comm v y
  have hd : HasFDerivAt (fun y => (2 * p) * (radPow (p - 1) y * ⟪y, v⟫)) _ x :=
    (hr.mul hi).const_mul (2 * p)
  change fderiv ℝ (dir (radPow p) v) x v = _
  rw [he.fderiv_eq, hd.fderiv]
  simp [hx]
  ring

private lemma dir_dir_eq {f : E3 → ℝ} {x v : E3} (hf : ContDiffAt ℝ 2 f x) :
    dir (dir f v) v x = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [iteratedFDeriv_two_apply]
  unfold dir
  simpa using congrArg (fun L : E3 →L[ℝ] ℝ => L v) h.fderiv

private noncomputable def e : OrthonormalBasis (Fin 3) ℝ E3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private lemma lap_dir {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x = ∑ i, dir (dir f (e i)) (e i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  simp_rw [dir_dir_eq hf]

private lemma lap_radial (u : S2 → ℝ) (x : S2)
    (hf : ContDiffAt ℝ 2 (radialExtend u) (x : E3)) :
    Laplacian.laplacian (radialExtend u) x = sphereLaplacian u x := by
  rw [lap_dir hf]
  unfold sphereLaplacian
  simp [e, EuclideanSpace.basisFun_apply, basisVec3, dir, partialDeriv3] <;> rfl

private noncomputable def solid (l : ℕ) (u : S2 → ℝ) (x : E3) : ℝ :=
  ‖x‖ ^ l * radialExtend u x

private lemma solid_smooth {l : ℕ} {u : S2 → ℝ} {x : E3} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 (radialExtend u) x) : ContDiffAt ℝ 2 (solid l u) x :=
  ((contDiffAt_norm ℝ hx).pow l).mul hf

private lemma solid_lap_unit (l : ℕ) (u : S2 → ℝ) (x : S2)
    (hg : ContDiffAt ℝ 2 (radialExtend u) (x : E3))
    (heig : sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x) :
    Laplacian.laplacian (solid l u) x = 0 := by
  let y : E3 := x
  let g := radialExtend u
  let p : ℝ := (l : ℝ) / 2
  have hn : ‖y‖ = 1 := sphere_norm x
  have hne : y ≠ 0 := sphere_ne_zero x
  have hpow : solid l u = fun z => radPow p z * g z := by
    funext z
    rw [solid, show radPow p z = ‖z‖ ^ l from radPow_nat l z]
  have hr : ContDiffAt ℝ 2 (radPow p) y := radPow_smooth l hne
  have hval : radPow p y = 1 := by simp [radPow, hn]
  have hfirst (v : E3) : dir (radPow p) v y = (l : ℝ) * ⟪y, v⟫ := by
    rw [dir_radPow p hne]
    simp only [radPow, hn, one_pow, Real.one_rpow, mul_one, p]
    ring
  have hsecond (v : E3) :
      dir (dir (radPow p) v) v y =
        (l : ℝ) * ((l : ℝ) - 2) * ⟪y, v⟫ ^ 2 + (l : ℝ) * ‖v‖ ^ 2 := by
    rw [dir_dir_radPow p hn]
    dsimp [p]
    ring
  have hcross : (∑ i, ⟪y, e i⟫ * dir g (e i) y) = 0 := by
    have hh := congrArg (fun z => fderiv ℝ g y z) (e.sum_repr' y)
    change fderiv ℝ g y (∑ i, ⟪e i, y⟫ • e i) = _ at hh
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    have hc (i : Fin 3) : ⟪y, e i⟫ = ⟪e i, y⟫ := real_inner_comm (e i) y
    simp_rw [hc, dir]
    exact hh.trans (dir_radial u (hg.differentiableAt (by norm_num)))
  have hsum : (∑ i, ⟪y, e i⟫ ^ 2) = 1 := by
    rw [e.sum_sq_inner_left, hn, one_pow]
  have hb (i : Fin 3) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have hs (i : Fin 3) :
      dir (dir (solid l u) (e i)) (e i) y =
        ((l : ℝ) * ((l : ℝ) - 2) * g y) * ⟪y, e i⟫ ^ 2 + (l : ℝ) * g y +
          (2 * (l : ℝ)) * (⟪y, e i⟫ * dir g (e i) y) +
          dir (dir g (e i)) (e i) y := by
    rw [hpow, dir_dir_mul hr hg, hfirst, hsecond, hval, hb]
    ring
  rw [lap_dir (solid_smooth hne hg)]
  change (∑ i, dir (dir (solid l u) (e i)) (e i) y) = 0
  simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcross]
  rw [← lap_dir hg, lap_radial u x hg, heig]
  have hu : g y = u x := radial_value u x
  simp [hu]
  ring

private lemma solid_scale (l : ℕ) (u : S2 → ℝ) {c : ℝ} (hc : 0 < c) :
    (fun z => solid l u (c • z)) = c ^ l • solid l u := by
  funext z
  simp [solid, norm_smul, Real.norm_of_nonneg hc.le, radial_homogeneous u hc,
    mul_pow, mul_assoc]

private lemma dir_comp_smul (f : E3 → ℝ) (c : ℝ) (v : E3) :
    dir (fun z => f (c • z)) v = fun z => c * dir f v (c • z) := by
  funext z
  unfold dir
  rw [fderiv_comp_smul]
  rfl

private lemma dir_const_smul (f : E3 → ℝ) (c : ℝ) (v : E3) :
    dir (c • f) v = c • dir f v := by
  funext z
  unfold dir
  rw [fderiv_const_smul_field (𝕜 := ℝ)]
  rfl

private lemma dir_dir_comp_smul (f : E3 → ℝ) (c : ℝ) (v x : E3) :
    dir (dir (fun z => f (c • z)) v) v x = c ^ 2 * dir (dir f v) v (c • x) := by
  rw [dir_comp_smul]
  change dir (c • (fun z => dir f v (c • z))) v x = _
  rw [dir_const_smul, dir_comp_smul]
  simp [pow_two, mul_assoc]

private lemma solid_lap (l : ℕ) (u : S2 → ℝ)
    (hg : ContDiffOn ℝ 2 (radialExtend u) ({0}ᶜ : Set E3))
    (heig : ∀ x : S2, sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x)
    {y : E3} (hy : y ≠ 0) : Laplacian.laplacian (solid l u) y = 0 := by
  let c := ‖y‖
  have hc : 0 < c := norm_pos_iff.mpr hy
  let x : S2 := ⟨c⁻¹ • y, by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hc.ne'⟩
  have hxy : c • (x : E3) = y := by
    change c • (c⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hxg := hg.contDiffAt (punctured_nhds (sphere_ne_zero x))
  have hyg := hg.contDiffAt (punctured_nhds hy)
  have hunit := solid_lap_unit l u x hxg (heig x)
  have h := calc
    c ^ 2 * Laplacian.laplacian (solid l u) y =
        ∑ i, dir (dir (fun z => solid l u (c • z)) (e i)) (e i) x := by
      rw [lap_dir (solid_smooth hy hyg), Finset.mul_sum]
      simp_rw [dir_dir_comp_smul, hxy]
    _ = c ^ l * Laplacian.laplacian (solid l u) x := by
      rw [solid_scale l u hc, lap_dir (solid_smooth (sphere_ne_zero x) hxg)]
      simp_rw [dir_const_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hunit, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hc.ne')

open OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1 in
theorem solution_aux : H1 := by
  intro l u hu heig
  obtain ⟨P, rfl⟩ := hu
  intro y hy
  have hg := radial_smooth P
  refine ⟨solid_smooth hy (hg.contDiffAt (punctured_nhds hy)), ?_⟩
  filter_upwards [punctured_nhds hy] with z hz
  exact solid_lap l _ hg heig hz

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

theorem result : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1.solution_aux

end Child0

namespace Child1

-- Credit: @bigdegenenergy

/-!
Interior estimates for the first two derivatives of a harmonic function.
The convolution with a normalized radial kernel reproduces the function near
the center. Differentiating the kernel and applying Cauchy–Schwarz gives the bounds.
-/

open OMA.S_mo_283568 MeasureTheory Metric Set Filter Function InnerProductSpace
open scoped ContDiff Topology Convolution ENNReal

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2
-- The gradient of the potential is the radial weight times the position vector.
private noncomputable def radiusArg (y : E3) : ℝ := 1 / 4 - ‖y‖ ^ 2

private noncomputable def potential (y : E3) : ℝ := expNegInvGlue (radiusArg y)

private noncomputable def weight (y : E3) : ℝ := deriv expNegInvGlue (radiusArg y)

private lemma arg_smooth {n : ℕ∞} : ContDiff ℝ n radiusArg := by
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

private lemma pot_smooth {n : ℕ∞} : ContDiff ℝ n potential :=
  expNegInvGlue.contDiff.comp arg_smooth

private lemma weight_smooth {n : ℕ∞} : ContDiff ℝ n weight :=
  (expNegInvGlue.contDiff : ContDiff ℝ (n + 1) expNegInvGlue).deriv'.comp arg_smooth

private lemma scalar_weight (t : ℝ) : deriv expNegInvGlue t = (t⁻¹)^2 * expNegInvGlue t := by
  simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t).deriv

private lemma arg_nonpos {y : E3} (hy : y ∉ closedBall 0 (1 / 2)) : radiusArg y ≤ 0 := by
  have hn : 1 / 2 < ‖y‖ := by simpa [mem_closedBall, not_le] using hy
  unfold radiusArg
  nlinarith

private lemma pot_supp : tsupport potential ⊆ closedBall 0 (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  contrapose! hy
  exact notMem_support.mpr (expNegInvGlue.zero_of_nonpos (arg_nonpos hy))

private lemma weight_supp : tsupport weight ⊆ closedBall 0 (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  contrapose! hy
  apply notMem_support.mpr
  simp [weight, scalar_weight, expNegInvGlue.zero_of_nonpos (arg_nonpos hy)]

private lemma pot_compact : HasCompactSupport potential :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure pot_supp

private lemma weight_compact : HasCompactSupport weight :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure weight_supp

private noncomputable def mass : ℝ := ∫ y, weight y

private lemma mass_pos : 0 < mass := by
  apply (weight_smooth (n := 0)).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero weight_compact
    (x := (0 : E3))
  · intro y
    simp only [weight, scalar_weight]
    positivity [expNegInvGlue.nonneg (radiusArg y)]
  · simp [weight, scalar_weight, radiusArg]

private lemma pot_derivative (y v : E3) :
    fderiv ℝ potential y v = -2 * weight y * inner ℝ y v := by
  have hd : HasFDerivAt radiusArg (-(2 • innerSL ℝ y)) y := by
    change HasFDerivAt ((fun _ : E3 => 1 / 4) - fun z => ‖z‖ ^ 2) _ y
    simpa only [zero_sub] using
      (hasFDerivAt_const (1 / 4 : ℝ) y).sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h := (expNegInvGlue.contDiff.differentiable one_ne_zero (radiusArg y)).hasDerivAt.comp_hasFDerivAt y hd
  rw [show expNegInvGlue ∘ radiusArg = potential from rfl] at h
  rw [h.fderiv]
  simp [weight]
  ring

private lemma smooth_extension {f : E3 → ℝ} (hf : HarmonicOnNhd f (closedBall 0 1)) :
    ∃ g : E3 → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ EqOn g f (ball 0 (3 / 4)) := by
  let b : ContDiffBump (0 : E3) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let g : E3 → ℝ := fun y => b y * f y
  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_right, ?_⟩
  · intro y
    by_cases hy : y ∈ closedBall (0 : E3) 1
    · exact b.contDiff.contDiffAt.mul (hf y hy).1
    · have he : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        have hb : b z = 0 := notMem_support.mp fun hz' =>
          hz (ball_subset_closedBall (b.support_eq ▸ hz'))
        simp [g, hb]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro y hy
    have hb : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [g, hb]

private lemma scaled_derivative_integral {g : E3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hcg : HasCompactSupport g) (x : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, weight y * g (x + s • y))
      (∫ y, weight y * fderiv ℝ g (x + t • y) y) t := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hcg.fderiv ℝ |>.exists_bound_of_continuous hg'
  have hi (s : ℝ) : Integrable (fun y => weight y * g (x + s • y)) :=
    ((weight_smooth (n := 0)).continuous.mul (hg.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      weight_compact.mul_right
  have hb : Integrable (fun y => ‖weight y‖ * (max C 0 * ‖y‖)) :=
    ((weight_smooth (n := 0)).continuous.norm.mul (continuous_const.mul continuous_norm)).integrable_of_hasCompactSupport
      weight_compact.norm.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    (F' := fun s y => weight y * fderiv ℝ g (x + s • y) y) ?_ ?_ hb ?_).2
  · exact ((weight_smooth (n := 0)).continuous.mul ((hg'.comp (by fun_prop)).clm_apply continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y s _ => ?_
    rw [norm_mul]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _))
  · refine Eventually.of_forall fun y s _ => ?_
    have ha : HasDerivAt (fun r : ℝ => x + r • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s ha).const_mul _

private lemma integrable_mul_potential {g : E3 → ℝ} (hg : Continuous g) :
    Integrable (fun y => g y * potential y) :=
  (hg.mul (pot_smooth (n := 0)).continuous).integrable_of_hasCompactSupport pot_compact.mul_left

private lemma second_deriv_integrals {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (x v : E3) (t : ℝ) :
    (∫ y, (fderiv ℝ g (x + t • y) v) * (weight y * inner ℝ y v)) =
      (t / 2) * ∫ y, (fderiv ℝ (fderiv ℝ g) (x + t • y) v v) * potential y := by
  let F : E3 → ℝ := fun y => fderiv ℝ g (x + t • y) v
  let G : E3 → ℝ := fun y => t * fderiv ℝ (fderiv ℝ g) (x + t • y) v v
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg'' : Continuous (fderiv ℝ (fderiv ℝ g)) := hg'.continuous_fderiv (by norm_num)
  have hF : Continuous F := by
    unfold F
    exact (hg'.continuous.comp (by fun_prop)).clm_apply continuous_const
  have hG : Continuous G := by
    unfold G
    exact continuous_const.mul (((hg''.comp (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const)
  have hFd (y : E3) : fderiv ℝ F y v = G y := by
    let A : E3 →L[ℝ] E3 := t • ContinuousLinearMap.id ℝ E3
    have ha : HasFDerivAt (fun z : E3 => x + t • z) A y := by
      simpa [A] using (A.hasFDerivAt (x := y)).const_add x
    have hd := (hg'.differentiable (by norm_num) _).hasFDerivAt.comp y ha
    have hd' := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hd
    change HasFDerivAt F _ y at hd'
    rw [hd'.fderiv]
    simp [A, G, smul_eq_mul]
  have hInt : Integrable (fun y => F y * fderiv ℝ potential y v) :=
    (hF.mul (((pot_smooth (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((pot_compact.fderiv_apply ℝ v).mul_left)
  have hInt' : Integrable (fun y => fderiv ℝ F y v * potential y) := by
    simpa only [hFd] using integrable_mul_potential hG
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hInt' hInt
    (integrable_mul_potential hF)
    (fun y _ => by
      have hc : Differentiable ℝ F := by
        unfold F
        exact ((hg'.differentiable (by norm_num)).comp (by fun_prop)).clm_apply (differentiable_const _)
      exact hc y)
    (fun y _ => (pot_smooth (n := 1)).differentiable one_ne_zero y)
  have hleft : (fun y => F y * fderiv ℝ potential y v) =
      fun y => (-2 : ℝ) * (F y * (weight y * inner ℝ y v)) := by
    funext y
    rw [pot_derivative]
    ring
  have hright : (fun y => G y * potential y) =
      fun y => t * (fderiv ℝ (fderiv ℝ g) (x + t • y) v v * potential y) := by
    funext y
    simp only [G, mul_assoc]
  rw [hleft, integral_const_mul, show (fun y => fderiv ℝ F y v * potential y) =
    (fun y => G y * potential y) by simp only [hFd], hright, integral_const_mul] at hi
  dsimp only [F] at hi
  linarith

-- Integration by parts turns the scale derivative into a weighted Laplacian.
private lemma harmonic_average_derivative {g : E3 → ℝ} (hg : ContDiff ℝ 2 g)
    (x : E3) (t : ℝ)
    (hzero : ∀ y ∈ closedBall (0 : E3) (1 / 2), Laplacian.laplacian g (x + t • y) = 0) :
    (∫ y, weight y * fderiv ℝ g (x + t • y) y) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum (y : E3) :
      weight y * fderiv ℝ g (x + t • y) y =
        ∑ i : Fin 3, fderiv ℝ g (x + t • y) (b i) * (weight y * inner ℝ y (b i)) := by
    conv_lhs => arg 2; arg 2; rw [← b.sum_repr' y]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, real_inner_comm]
    ring
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hcont' : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hbi (i : Fin 3) :
      Integrable (fun y => fderiv ℝ g (x + t • y) (b i) * (weight y * inner ℝ y (b i))) := by
    refine (((hcont.comp (by fun_prop)).clm_apply continuous_const).mul
      ((weight_smooth (n := 0)).continuous.mul (continuous_id.inner continuous_const))).integrable_of_hasCompactSupport ?_
    exact weight_compact.mul_right.mul_left
  have hpi (i : Fin 3) :
      Integrable (fun y => fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) * potential y) :=
    integrable_mul_potential (((hcont'.comp (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const)
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => hbi i)]
  simp_rw [second_deriv_integrals hg]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hpi i)]
  suffices h : (fun y => ∑ i : Fin 3,
       fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) * potential y) = 0 by simp [h]
  funext y
  rw [← Finset.sum_mul]
  simp_rw [← show ∀ i, iteratedFDeriv ℝ 2 g (x + t • y) ![b i, b i] =
      fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) by intro i; simp [iteratedFDeriv_two_apply]]
  rw [show (∑ i : Fin 3, iteratedFDeriv ℝ 2 g (x + t • y) ![b i, b i]) =
      Laplacian.laplacian g (x + t • y) from
    (congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) (x + t • y)).symm]
  by_cases hy : y ∈ closedBall (0 : E3) (1 / 2)
  · simp [hzero y hy]
  · simp [notMem_support.mp (fun h => hy (pot_supp (subset_closure h)))]

private lemma weighted_mean {f : E3 → ℝ} (hf : HarmonicOnNhd f (closedBall 0 1))
    {x : E3} (hx : x ∈ ball (0 : E3) (1 / 4)) :
    (∫ y, weight y * (ball (0 : E3) 1).indicator f (x + y)) = mass * f x := by
  obtain ⟨g, hg, hcg, he⟩ := smooth_extension hf
  have hx' : ‖x‖ < 1 / 4 := by simpa [mem_ball] using hx
  have hn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : E3)
      (hy : y ∈ closedBall (0 : E3) (1 / 2)) :
      x + s • y ∈ ball (0 : E3) (3 / 4) := by
    have hy' : ‖y‖ ≤ 1 / 2 := by simpa [mem_closedBall] using hy
    rw [mem_ball, dist_zero_right]
    calc
      ‖x + s • y‖ ≤ ‖x‖ + ‖s • y‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        have hh : s * ‖y‖ ≤ 1 * (1 / 2) :=
          mul_le_mul hs.2 hy' (norm_nonneg _) zero_le_one
        linarith
      _ < 3 / 4 := by linarith
  have hdz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => ∫ y, weight y * g (x + t • y)) 0 s := by
    have hd := scaled_derivative_integral hg hcg x s
    have hz := harmonic_average_derivative hg x s (fun y hy => by
      let z := x + s • y
      have hz : z ∈ ball (0 : E3) (3 / 4) := hn s hs y hy
      have hz' : z ∈ closedBall (0 : E3) 1 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
      have hEq : g =ᶠ[𝓝 z] f :=
        mem_of_superset (isOpen_ball.mem_nhds hz) he
      rw [(laplacian_congr_nhds hEq).eq_of_nhds]
      exact (hf z hz').2.eq_of_nhds)
    simpa only [hz] using hd
  have h := constant_of_has_deriv_right_zero
    (fun s hs => (hdz s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdz s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (1 : ℝ) ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, zero_smul, add_zero, integral_mul_const] at h
  have hxg : g x = f x := he (ball_subset_ball (by norm_num) hx)
  rw [hxg] at h
  change (∫ y, weight y * g (x + y)) = mass * f x at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h
  by_cases hy : y ∈ closedBall (0 : E3) (1 / 2)
  · have hz : x + y ∈ ball (0 : E3) (3 / 4) := by
      simpa only [one_smul] using hn 1 ⟨zero_le_one, le_rfl⟩ y hy
    change weight y * (ball (0 : E3) 1).indicator f (x + y) = _
    rw [indicator_of_mem (ball_subset_ball (by norm_num) hz), he hz]
  · have hw : weight y = 0 :=
      notMem_support.mp (fun hh => hy (weight_supp (subset_closure hh)))
    simp [hw]

private noncomputable def kernel : E3 → ℝ := fun y => mass⁻¹ * weight y

private lemma kernel_supp : tsupport kernel ⊆ closedBall 0 (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hn
  have hw : weight y = 0 :=
    notMem_support.mp (fun hh => hn (weight_supp (subset_closure hh)))
  exact hy (by simp [kernel, hw])

private lemma kernel_smooth {n : ℕ∞} : ContDiff ℝ n kernel :=
  contDiff_const.mul weight_smooth

private lemma kernel_compact : HasCompactSupport kernel :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure kernel_supp

private lemma reproduces {f : E3 → ℝ} (hf : HarmonicOnNhd f (closedBall 0 1)) :
    f =ᶠ[𝓝 0] ((ball (0 : E3) 1).indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] kernel) := by
  filter_upwards [ball_mem_nhds (0 : E3) (by norm_num : 0 < (1 / 4 : ℝ))] with x hx
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_neg_eq_self]
  simp only [sub_neg_eq_add, kernel, weight, radiusArg, norm_neg]
  simp_rw [show ∀ a b : ℝ, a * (mass⁻¹ * b) = mass⁻¹ * (b * a) by intro a b; ring]
  rw [integral_const_mul]
  change f x = mass⁻¹ * (∫ y, weight y * (ball (0 : E3) 1).indicator f (x + y))
  rw [weighted_mean hf hx, ← mul_assoc, inv_mul_cancel₀ mass_pos.ne', one_mul]

private lemma ball_integrable {f : E3 → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private lemma abs_integral_bound {f : E3 → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    (∫ y in ball (0 : E3) 1, ‖f y‖) ≤
      Real.sqrt (volume.real (ball (0 : E3) 1)) * Real.sqrt (∫ y in ball (0 : E3) 1, (f y)^2) := by
  let μ := (volume : Measure E3).restrict (ball 0 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfp : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq (ball_integrable hf).aestronglyMeasurable]
    exact ball_integrable (hf.pow 2)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun _ : E3 => (1 : ℝ))
    (g := f) Real.HolderConjugate.two_two
    (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : E3 => (1 : ℝ)) 2 μ))
    (by simpa using hfp)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [μ, Real.rpow_natCast, sq_abs] using h

private lemma conv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} (hg : Continuous g) (hs : tsupport g ⊆ closedBall 0 (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E3 → ℝ), ContinuousOn u (closedBall 0 1) →
      ‖((ball (0 : E3) 1).indicator u ⋆[ContinuousLinearMap.lsmul (E := F) ℝ ℝ, volume] g) 0‖ ≤
        C * Real.sqrt (∫ y in ball (0 : E3) 1, (u y)^2) := by
  have hc : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hs
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨D * Real.sqrt (volume.real (ball (0 : E3) 1)), by positivity, ?_⟩
  intro u hu
  rw [convolution_def]
  simp only [zero_sub, ContinuousLinearMap.lsmul_apply]
  rw [show (fun t => (ball (0 : E3) 1).indicator u t • g (-t)) =
      (ball (0 : E3) 1).indicator (fun t => u t • g (-t)) by
    funext t
    by_cases ht : t ∈ ball (0 : E3) 1 <;> simp [ht],
    integral_indicator measurableSet_ball]
  calc
    _ ≤ ∫ y in ball (0 : E3) 1, ‖u y • g (-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in ball (0 : E3) 1, D * ‖u y‖ := by
      apply setIntegral_mono_on
      · exact ball_integrable ((hu.smul (hg.comp continuous_neg).continuousOn).norm)
      · exact (ball_integrable hu.norm).const_mul _
      · exact measurableSet_ball
      · intro x hx
        rw [norm_smul, mul_comm D]
        exact mul_le_mul_of_nonneg_left ((hB (-x)).trans (le_max_left _ _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_integral_bound hu) hD

-- A derivative of the convolution acts on the smooth kernel.
private lemma conv_derivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    {g : E3 → F} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul (E := F) ℝ ℝ, volume] g) =
      (f ⋆[ContinuousLinearMap.lsmul (E := E3 →L[ℝ] F) ℝ ℝ, volume] fderiv ℝ g) := by
  funext x
  have hd := (hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul (E := F) ℝ ℝ) hf hg x).fderiv
  rw [hd]
  rfl

private lemma estimate : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  have hk₁ : tsupport (fderiv ℝ kernel) ⊆ closedBall (0 : E3) (1 / 2) :=
    (tsupport_fderiv_subset ℝ).trans kernel_supp
  have hk₂ : tsupport (fderiv ℝ (fderiv ℝ kernel)) ⊆ closedBall (0 : E3) (1 / 2) :=
    (tsupport_fderiv_subset ℝ).trans hk₁
  have hs₁ : ContDiff ℝ 1 (fderiv ℝ kernel) :=
    (kernel_smooth (n := 2)).fderiv_right (by norm_num)
  obtain ⟨A₀, hA₀, h₀⟩ := conv_bound (kernel_smooth (n := 0)).continuous kernel_supp
  obtain ⟨A₁, hA₁, h₁⟩ := conv_bound hs₁.continuous hk₁
  obtain ⟨A₂, hA₂, h₂⟩ := conv_bound (hs₁.continuous_fderiv one_ne_zero) hk₂
  refine ⟨A₀ + A₁ + A₂, by positivity, ?_⟩
  intro f hf k hk
  let F := (ball (0 : E3) 1).indicator f
  let G := F ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] kernel
  have hc := hf.contDiffOn.continuousOn
  have hF : LocallyIntegrable F volume :=
    ((ball_integrable hc).integrable_indicator measurableSet_ball).locallyIntegrable
  have he : f =ᶠ[𝓝 0] G := reproduces hf
  have hG₁ : fderiv ℝ G =
      (F ⋆[ContinuousLinearMap.lsmul (E := E3 →L[ℝ] ℝ) ℝ ℝ, volume] fderiv ℝ kernel) :=
    conv_derivatives hF kernel_smooth kernel_compact
  have hG₂ := conv_derivatives hF hs₁ (kernel_compact.fderiv ℝ)
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact (h₀ f hc).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rw [norm_iteratedFDeriv_one, hG₁]
    exact (h₁ f hc).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hG₁, hG₂]
    exact (h₂ f hc).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2

theorem result : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2.estimate

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

open OMA.S_mo_283568 OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1
open MeasureTheory Metric Set
open scoped Topology

noncomputable def solid (l : ℕ) (u : S2 → ℝ) (y : E3) : ℝ :=
  ‖y‖ ^ l * radialExtend u y

noncomputable def radius (l : ℕ) : ℝ := (2 * ((l : ℝ) + 1))⁻¹

noncomputable def energy (u : S2 → ℝ) : ℝ :=
  ∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere)

noncomputable def ballEnergy (f : E3 → ℝ) (x : E3) (r : ℝ) : ℝ :=
  ∫ y in ball x r, (f y)^2

private lemma solid_smul_sphere (l : ℕ) (u : S2 → ℝ) (p : S2) {t : ℝ} (ht : 0 < t) :
    solid l u (t • (p : E3)) = t^l * u p := by
  have hp : ‖(p : E3)‖ = 1 := by simpa using p.property
  have hn : ‖t • (p : E3)‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hp, mul_one]
  have hz : t • (p : E3) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne ht.ne')
  rw [solid, hn, radialExtend, dif_neg hz]
  congr 2
  apply Subtype.ext
  change ‖t • (p : E3)‖⁻¹ • (t • (p : E3)) = (p : E3)
  rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

private lemma solid_measurable (l : ℕ) {u : S2 → ℝ} (hu : Continuous u) :
    Measurable (solid l u) := by
  apply measurable_of_continuousOn_compl_singleton 0
  rw [continuousOn_iff_continuous_domRestrict]
  let e := homeomorphUnitSphereProd E3
  have he (y : ({0}ᶜ : Set E3)) :
      solid l u y = ‖(y : E3)‖^l * u (e y).1 := by
    simp only [solid, radialExtend, dif_neg (show (y : E3) ≠ 0 from y.property)]
    congr 2
    apply Subtype.ext
    change ‖(y : E3)‖⁻¹ • (y : E3) = ((e y).1 : E3)
    simp [e, homeomorphUnitSphereProd_apply_fst_coe]
  change Continuous (fun y : ({0}ᶜ : Set E3) => solid l u y)
  simp_rw [he]
  exact (continuous_norm.comp continuous_subtype_val).pow l |>.mul
    (hu.comp (continuous_fst.comp e.continuous))

private lemma solid_integrable (l : ℕ) {u : S2 → ℝ} (hu : Continuous u) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => (solid l u y)^2) (ball 0 R) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine IntegrableOn.of_bound measure_ball_lt_top ((solid_measurable l hu).pow_const 2).aestronglyMeasurable
    ((R^l * |B|)^2) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hyn : ‖y‖ ≤ R := by simpa using (mem_ball.mp hy).le
  have hv : ‖radialExtend u y‖ ≤ |B| := by
    unfold radialExtend
    split
    · simp
    · exact (hB _ (mem_univ _)).trans (le_abs_self _)
  rw [norm_pow, solid, norm_mul, norm_pow, norm_norm]
  gcongr

private lemma radial_integral (l : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ t : Ioi (0 : ℝ), (Iio R).indicator (fun t : ℝ => t ^ (2*l)) t
      ∂Measure.volumeIoiPow 2) = R^(2*l+3) / (2*l+3 : ℕ) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => Real.toNNReal (t ^ 2) • (Iio R).indicator (fun t : ℝ => t ^ (2*l)) t)]
    calc
      _ = ∫ t in Ioi (0 : ℝ), (Iio R).indicator (fun t : ℝ => t^(2*l+2)) t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change (Real.toNNReal (t^2)) • (Iio R).indicator (fun t : ℝ => t^(2*l)) t = _
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
        by_cases h : t ∈ Iio R
        · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul, pow_add]
          ring
        · simp [indicator_of_notMem h]
      _ = ∫ t in Ioo 0 R, t ^ (2*l+2) := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      _ = _ := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
          integral_pow]
        have hk : 2*l+2+1 = 2*l+3 := by omega
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hk]
        simp
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma solid_ball_formula (l : ℕ) (u : S2 → ℝ) {R : ℝ} (hR : 0 < R) :
    ballEnergy (solid l u) 0 R = energy u * (R^(2*l+3) / (2*l+3 : ℕ)) := by
  let e := homeomorphUnitSphereProd E3
  let f : E3 → ℝ := (ball 0 R).indicator fun y => (solid l u y)^2
  let F : S2 × Ioi (0 : ℝ) → ℝ :=
    fun z => (u z.1)^2 * (Iio R).indicator (fun t : ℝ => t^(2*l)) z.2
  have hp (z : S2 × Ioi (0 : ℝ)) : f (e.symm z) = F z := by
    have ht : 0 < (z.2 : ℝ) := z.2.property
    have hn : ‖(z.1 : E3)‖ = 1 := by simpa using z.1.property
    have hz : (e.symm z : E3) = (z.2 : ℝ) • (z.1 : E3) := homeomorphUnitSphereProd_symm_apply_coe ..
    have hm : (e.symm z : E3) ∈ ball 0 R ↔ (z.2 : ℝ) ∈ Iio R := by
      rw [hz, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one]
      rfl
    change (ball (0 : E3) R).indicator (fun y => (solid l u y)^2) (e.symm z) =
      (u z.1)^2 * (Iio R).indicator (fun t : ℝ => t^(2*l)) z.2
    by_cases h : (z.2 : ℝ) ∈ Iio R
    · rw [ indicator_of_mem (hm.mpr h), indicator_of_mem h, hz, solid_smul_sphere l u z.1 ht,
        mul_pow, ← pow_mul, Nat.mul_comm l 2, mul_comm]
    · rw [indicator_of_notMem (h ∘ hm.mp), indicator_of_notMem h, mul_zero]
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  have hp' : (fun y : ({0}ᶜ : Set E3) => f y) = F ∘ e := by
    funext y
    simpa [e.symm_apply_apply] using hp (e y)
  calc
    _ = ∫ y : E3, f y := (integral_indicator measurableSet_ball).symm
    _ = ∫ y : ({0}ᶜ : Set E3), f y ∂((volume : Measure E3).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ z, F z ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
      rw [hp']
      have hm := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
      rw [hdim] at hm
      exact hm.integral_comp e.measurableEmbedding F
    _ = energy u * (∫ t : Ioi (0 : ℝ), (Iio R).indicator (fun t : ℝ => t^(2*l)) t
        ∂Measure.volumeIoiPow 2) :=
      integral_prod_mul (fun p : S2 => (u p)^2)
        (fun t : Ioi (0 : ℝ) => (Iio R).indicator (fun t : ℝ => t^(2*l)) t)
    _ = _ := by rw [radial_integral l hR]

theorem bound : H3 := by
  intro l u hu x
  let r := radius l
  let R := 1 + r
  have hL : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hr : 0 < r := by unfold r radius; positivity
  have hR : 0 < R := by unfold R; positivity
  have hinv : r * (2 * ((l : ℝ) + 1)) = 1 := inv_mul_cancel₀ (by positivity)
  have hrle : r ≤ 1 / 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hL)]
  have hsub : ball (x : E3) r ⊆ ball (0 : E3) R := by
    intro y hy
    have hx : dist (x : E3) 0 = 1 := x.property
    have hy' := mem_ball.mp hy
    exact mem_ball.mpr (by linarith [dist_triangle y (x : E3) 0])
  have hpow : R^(2*l+2) ≤ 3 := by
    calc
      _ ≤ (Real.exp r)^(2*l+2) := by
        apply pow_le_pow_left₀ hR.le
        simpa [R, add_comm] using Real.add_one_le_exp r
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        linarith
      _ ≤ _ := Real.exp_one_lt_three.le
  have hfrac : R^(2*l+3) / (2*l+3 : ℕ) ≤ 8*r := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    rw [show 2*l+3 = (2*l+2)+1 by omega, pow_succ]
    have hb := mul_le_mul_of_nonneg_right hpow hR.le
    dsimp [R] at hb
    nlinarith
  calc
    _ ≤ ballEnergy (solid l u) 0 R :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl) (ae_of_all _ fun y => sq_nonneg _)
        (solid_integrable l hu hR)
    _ = energy u * (R^(2*l+3) / (2*l+3 : ℕ)) := solid_ball_formula l u hR
    _ ≤ _ := by
      change _ ≤ 8 * r * energy u
      rw [mul_comm (8 * r)]
      exact mul_le_mul_of_nonneg_left hfrac (integral_nonneg fun _ => sq_nonneg _)

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

theorem result : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3.bound

end Child2

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H2 :=
  OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.main Child0.result Child1.result Child2.result
