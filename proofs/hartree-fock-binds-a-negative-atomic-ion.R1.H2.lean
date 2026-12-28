import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1

-- Step hartree-fock-binds-a-negative-atomic-ion.R1.H2: hypothesis H2 of reduction hartree-fock-binds-a-negative-atomic-ion.R1
-- Credit: @budnitzjacob-design

namespace HF_FMinus_H2

open MeasureTheory Set Filter Topology BigOperators
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! ### Section 1: Volume-preserving equivalences and 3D spherical coordinates -/

lemma continuous_coord (i : Fin 3) : Continuous fun x : E3 => x i :=
  (EuclideanSpace.proj i).continuous

lemma measurable_coord (i : Fin 3) : Measurable fun x : E3 => x i :=
  (continuous_coord i).measurable

/-- Measurable equivalence `E3 ≃ᵐ (Fin 3 → ℝ)` preserving Lebesgue measure. -/
noncomputable def e3ToPi : E3 ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

lemma mp_e3ToPi : MeasurePreserving e3ToPi volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

lemma mp_e3ToPi_symm : MeasurePreserving e3ToPi.symm volume volume :=
  PiLp.volume_preserving_toLp (Fin 3)

/-- Split `E3` into coordinate `α` and the remaining two coordinates. -/
noncomputable def e3Split (α : Fin 3) : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  e3ToPi.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) α)

lemma mp_e3Split (α : Fin 3) : MeasurePreserving (e3Split α) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) α).comp mp_e3ToPi

lemma mp_e3Split_symm (α : Fin 3) : MeasurePreserving (e3Split α).symm volume volume :=
  (mp_e3Split α).symm (e3Split α)

/-- Measurable equivalence `E3 ≃ᵐ ℝ × (ℝ × ℝ)` preserving Lebesgue measure. -/
noncomputable def e3ToTriple : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (e3Split 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow))

lemma mp_e3ToTriple : MeasurePreserving e3ToTriple volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  exact ((MeasurePreserving.id volume).prod h1).comp (mp_e3Split 0)

lemma mp_e3ToTriple_symm : MeasurePreserving e3ToTriple.symm volume volume :=
  mp_e3ToTriple.symm e3ToTriple

@[simp] lemma e3ToTriple_apply (x : E3) : e3ToTriple x = (x 0, (x 1, x 2)) := by
  ext <;> rfl

@[simp] lemma e3ToTriple_symm_apply (r θ φ : ℝ) :
    e3ToTriple.symm (r, (θ, φ)) = !₂[r, θ, φ] := by
  ext i
  fin_cases i <;> rfl

/-- Spherical coordinate map on `E3`: `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
noncomputable def sph (u : E3) : E3 :=
  !₂[u 0 * Real.sin (u 1) * Real.cos (u 2),
     u 0 * Real.sin (u 1) * Real.sin (u 2),
     u 0 * Real.cos (u 1)]

/-- Open spherical coordinate box `(0, ∞) × (0, π) × (0, 2π)` inside `E3`. -/
def sphBox : Set E3 :=
  {u | 0 < u 0 ∧ 0 < u 1 ∧ u 1 < Real.pi ∧ 0 < u 2 ∧ u 2 < 2 * Real.pi}

lemma measurableSet_sphBox : MeasurableSet sphBox := by
  have : sphBox = (fun u : E3 => u 0) ⁻¹' Ioi 0 ∩
      ((fun u : E3 => u 1) ⁻¹' Ioo 0 Real.pi ∩
       (fun u : E3 => u 2) ⁻¹' Ioo 0 (2 * Real.pi)) := by
    ext u; simp [sphBox, and_assoc]
  rw [this]
  exact (measurableSet_Ioi.preimage (measurable_coord 0)).inter
    ((measurableSet_Ioo.preimage (measurable_coord 1)).inter
      (measurableSet_Ioo.preimage (measurable_coord 2)))

lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

lemma norm_sph (u : E3) (hr : 0 ≤ u 0) : ‖sph u‖ = u 0 := by
  have hsq : ‖sph u‖ ^ 2 = u 0 ^ 2 := by
    rw [norm_sq_E3]
    simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq (u 1)
    have h2 := Real.sin_sq_add_cos_sq (u 2)
    calc (u 0 * Real.sin (u 1) * Real.cos (u 2)) ^ 2 +
           (u 0 * Real.sin (u 1) * Real.sin (u 2)) ^ 2 + (u 0 * Real.cos (u 1)) ^ 2
        = (u 0 * Real.sin (u 1)) ^ 2 * (Real.sin (u 2) ^ 2 + Real.cos (u 2) ^ 2) +
            (u 0 * Real.cos (u 1)) ^ 2 := by ring
      _ = u 0 ^ 2 * (Real.sin (u 1) ^ 2 + Real.cos (u 1) ^ 2) := by rw [h2]; ring
      _ = u 0 ^ 2 := by rw [h1, mul_one]
  nlinarith [norm_nonneg (sph u), hr]

lemma injOn_sph : InjOn sph sphBox := by
  intro u hu v hv heq
  rcases hu with ⟨hu0, hu1, hu1p, hu2, hu2p⟩
  rcases hv with ⟨hv0, hv1, hv1p, hv2, hv2p⟩
  have h0 : u 0 = v 0 := by
    have := congrArg norm heq
    rwa [norm_sph u hu0.le, norm_sph v hv0.le] at this
  have h2eq : sph u 2 = sph v 2 := congrFun (congrArg WithLp.ofLp heq) 2
  simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val] at h2eq
  have hcos1 : Real.cos (u 1) = Real.cos (v 1) := by
    rw [h0] at h2eq
    exact mul_left_cancel₀ hv0.ne' h2eq
  have h1 : u 1 = v 1 := Real.injOn_cos ⟨hu1.le, hu1p.le⟩ ⟨hv1.le, hv1p.le⟩ hcos1
  have hsin1 : 0 < Real.sin (u 1) := Real.sin_pos_of_pos_of_lt_pi hu1 hu1p
  have h0eq : sph u 0 = sph v 0 := congrFun (congrArg WithLp.ofLp heq) 0
  have h1eq : sph u 1 = sph v 1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0eq h1eq
  rw [h0, h1] at h0eq h1eq
  have hpos : 0 < v 0 * Real.sin (v 1) := mul_pos hv0 (h1 ▸ hsin1)
  have hcos2 : Real.cos (u 2) = Real.cos (v 2) := mul_left_cancel₀ hpos.ne' h0eq
  have hsin2 : Real.sin (u 2) = Real.sin (v 2) := mul_left_cancel₀ hpos.ne' h1eq
  have h2 : u 2 = v 2 := by
    by_cases hus : u 2 ≤ Real.pi
    · have hvs : v 2 ≤ Real.pi := by
        by_contra hlt
        have hlt' : Real.pi < v 2 := not_le.mp hlt
        have hsn_v : Real.sin (v 2) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt') (by linarith)
          rw [Real.sin_sub_pi] at this; linarith
        have hsn_u : 0 ≤ Real.sin (u 2) := Real.sin_nonneg_of_nonneg_of_le_pi hu2.le hus
        linarith
      exact Real.injOn_cos ⟨hu2.le, hus⟩ ⟨hv2.le, hvs⟩ hcos2
    · have hus' : Real.pi < u 2 := not_le.mp hus
      have hsn_u : Real.sin (u 2) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hus') (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      have hvs : Real.pi < v 2 := by
        by_contra hle
        have hle' : v 2 ≤ Real.pi := not_lt.mp hle
        have hsn_v : 0 ≤ Real.sin (v 2) := Real.sin_nonneg_of_nonneg_of_le_pi hv2.le hle'
        linarith
      have hcos' : Real.cos (2 * Real.pi - u 2) = Real.cos (2 * Real.pi - v 2) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]; exact hcos2
      have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos'
      linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma sph_surj_of_y_ne_zero {x : E3} (hx1 : x 1 ≠ 0) : x ∈ sph '' sphBox := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr fun h0 => hx1 (by rw [h0]; rfl)
  set ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0)])
  have hρ_sq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hzr : |x 2 / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    have hsq := norm_sq_E3 x
    have : x 2 ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0)]
    nlinarith [abs_nonneg (x 2), sq_abs (x 2), hr]
  set θ := Real.arccos (x 2 / r)
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hzr).2
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hzr).1
  have hcosθ : Real.cos θ = x 2 / r := Real.cos_arccos (abs_lt.mp hzr).1.le (abs_lt.mp hzr).2.le
  have hsinθ : Real.sin θ = ρ / r := by
    have h1 : Real.sin θ ^ 2 = (ρ / r) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at this
      have hsq := norm_sq_E3 x
      field_simp [hr.ne'] at this ⊢
      nlinarith [hρ_sq]
    have hspos : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).le
    have hrpos : 0 ≤ ρ / r := div_nonneg hρ_pos.le hr.le
    nlinarith
  have hx0ρ : |x 0 / ρ| < 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
    have : x 0 ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1, hρ_sq]
    nlinarith [abs_nonneg (x 0), sq_abs (x 0), hρ_pos]
  set α := Real.arccos (x 0 / ρ)
  have hα_pos : 0 < α := Real.arccos_pos.mpr (abs_lt.mp hx0ρ).2
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hx0ρ).1
  have hcosα : Real.cos α = x 0 / ρ := Real.cos_arccos (abs_lt.mp hx0ρ).1.le (abs_lt.mp hx0ρ).2.le
  have hsinα : Real.sin α = |x 1| / ρ := by
    have h1 : Real.sin α ^ 2 = (|x 1| / ρ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq α
      rw [hcosα] at this
      field_simp [hρ_pos.ne'] at this ⊢
      nlinarith [hρ_sq, sq_abs (x 1)]
    have hspos : 0 ≤ Real.sin α := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).le
    have hrpos : 0 ≤ |x 1| / ρ := div_nonneg (abs_nonneg _) hρ_pos.le
    nlinarith
  by_cases hpos : 0 < x 1
  · refine ⟨!₂[r, θ, α], ?_, ?_⟩
    · simp only [sphBox, mem_setOf_eq, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hr, hθ_pos, hθ_lt, hα_pos, by linarith⟩
    · ext i; fin_cases i
      · simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.zero_eta, Fin.isValue]
        rw [hsinθ, hcosα]; field_simp [hr.ne', hρ_pos.ne']
      · simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.mk_one, Fin.isValue]
        rw [hsinθ, hsinα, abs_of_pos hpos]; field_simp [hr.ne', hρ_pos.ne']
      · simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceFinMk, Fin.isValue]
        rw [hcosθ]; field_simp [hr.ne']
  · have hneg : x 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx1
    refine ⟨!₂[r, θ, 2 * Real.pi - α], ?_, ?_⟩
    · simp only [sphBox, mem_setOf_eq, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hr, hθ_pos, hθ_lt, by linarith, by linarith⟩
    · ext i; fin_cases i
      · simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.zero_eta, Fin.isValue]
        rw [hsinθ, Real.cos_two_pi_sub, hcosα]; field_simp [hr.ne', hρ_pos.ne']
      · simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.mk_one, Fin.isValue]
        rw [hsinθ, Real.sin_two_pi_sub, hsinα, abs_of_neg hneg]; field_simp [hr.ne', hρ_pos.ne']
      · simp only [sph, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceFinMk, Fin.isValue]
        rw [hcosθ]; field_simp [hr.ne']

lemma volume_coord_eq_zero (α : Fin 3) : volume ({x : E3 | x α = 0}) = 0 := by
  have hpre : {x : E3 | x α = 0} = (e3Split α) ⁻¹' ((({0} : Set ℝ)) ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    ext x; simp [e3Split, e3ToPi]
  rw [hpre, (mp_e3Split α).measure_preimage (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_compl_sph_image : volume ((sph '' sphBox)ᶜ) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (volume_coord_eq_zero 1)
  by_contra hx1
  exact hx (sph_surj_of_y_ne_zero hx1)

/-- Explicit Jacobian matrix of `sph` at `u` as a continuous linear map `E3 →L[ℝ] E3`. -/
noncomputable def sphJacMat (u : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin (u 1) * Real.cos (u 2), u 0 * Real.cos (u 1) * Real.cos (u 2), -(u 0 * Real.sin (u 1) * Real.sin (u 2));
     Real.sin (u 1) * Real.sin (u 2), u 0 * Real.cos (u 1) * Real.sin (u 2), u 0 * Real.sin (u 1) * Real.cos (u 2);
     Real.cos (u 1), -(u 0 * Real.sin (u 1)), 0]

noncomputable def sphDeriv (u : E3) : E3 →L[ℝ] E3 :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp
    ((Matrix.toLin' (sphJacMat u)).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)).toContinuousLinearMap

lemma det_sphDeriv (u : E3) : (sphDeriv u).det = u 0 ^ 2 * Real.sin (u 1) := by
  have h1 : (sphDeriv u).det = (sphJacMat u).det := by
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv
    have hcomp : (sphDeriv u : E3 →ₗ[ℝ] E3) = (e : (Fin 3 → ℝ) →ₗ[ℝ] E3) ∘ₗ Matrix.toLin' (sphJacMat u) ∘ₗ (e.symm : E3 →ₗ[ℝ] (Fin 3 → ℝ)) := rfl
    change LinearMap.det (sphDeriv u : E3 →ₗ[ℝ] E3) = _
    rw [hcomp, LinearMap.det_conj, LinearMap.det_toLin']
  rw [h1]
  simp only [sphJacMat, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  have hs1 := Real.sin_sq_add_cos_sq (u 1)
  have hs2 := Real.sin_sq_add_cos_sq (u 2)
  have hring :
      Real.sin (u 1) * Real.cos (u 2) * (u 0 * Real.cos (u 1) * Real.sin (u 2)) * 0 -
        Real.sin (u 1) * Real.cos (u 2) * (u 0 * Real.sin (u 1) * Real.cos (u 2)) * -(u 0 * Real.sin (u 1)) -
        u 0 * Real.cos (u 1) * Real.cos (u 2) * (Real.sin (u 1) * Real.sin (u 2)) * 0 +
        u 0 * Real.cos (u 1) * Real.cos (u 2) * (u 0 * Real.sin (u 1) * Real.cos (u 2)) * Real.cos (u 1) +
        -(u 0 * Real.sin (u 1) * Real.sin (u 2)) * (Real.sin (u 1) * Real.sin (u 2)) * -(u 0 * Real.sin (u 1)) -
        -(u 0 * Real.sin (u 1) * Real.sin (u 2)) * (u 0 * Real.cos (u 1) * Real.sin (u 2)) * Real.cos (u 1) =
      u 0 ^ 2 * Real.sin (u 1) * (Real.sin (u 1) ^ 2 + Real.cos (u 1) ^ 2) * (Real.sin (u 2) ^ 2 + Real.cos (u 2) ^ 2) := by
    ring
  rw [hring, hs1, hs2]; ring

lemma hasFDerivAt_sph (u : E3) : HasFDerivAt sph (sphDeriv u) u := by
  have hd0 : HasFDerivAt (fun v : E3 => v 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hd1 : HasFDerivAt (fun v : E3 => v 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hd2 : HasFDerivAt (fun v : E3 => v 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hpi : HasFDerivAt (fun v : E3 => ![v 0 * Real.sin (v 1) * Real.cos (v 2),
      v 0 * Real.sin (v 1) * Real.sin (v 2), v 0 * Real.cos (v 1)])
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          ((Matrix.toLin' (sphJacMat u)).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap).toContinuousLinearMap) u := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine ((hd0.mul hd1.sin).mul hd2.cos).congr_fderiv ?_
      ext v
      simp [sphJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · refine ((hd0.mul hd1.sin).mul hd2.sin).congr_fderiv ?_
      ext v
      simp [sphJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · refine (hd0.mul hd1.cos).congr_fderiv ?_
      ext v
      simp [sphJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [sphDeriv]

/-- 3D spherical coordinate integration formula. -/
lemma integral_E3_spherical {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E3 → G) (hf : Integrable f) :
    ∫ x : E3, f x =
      ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (r ^ 2 * Real.sin θ) • f (sph !₂[r, θ, φ]) := by
  have hset : ∫ x : E3, f x = ∫ x in sph '' sphBox, f x := by
    rw [← setIntegral_univ]
    symm
    exact setIntegral_congr_set (ae_eq_univ.mpr volume_compl_sph_image)
  rw [hset]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphBox
    (fun u _ => (hasFDerivAt_sph u).hasFDerivWithinAt) injOn_sph]
  have hcongr : ∫ u in sphBox, |(sphDeriv u).det| • f (sph u) =
      ∫ u in sphBox, (u 0 ^ 2 * Real.sin (u 1)) • f (sph u) := by
    refine setIntegral_congr_fun measurableSet_sphBox fun u hu => ?_
    rw [det_sphDeriv, abs_of_pos (mul_pos (sq_pos_of_pos hu.1) (Real.sin_pos_of_pos_of_lt_pi hu.2.1 hu.2.2.1))]
  rw [hcongr]
  have hpre : e3ToTriple.symm ⁻¹' sphBox = Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
    ext ⟨r, θ, φ⟩
    simp only [mem_preimage, e3ToTriple_symm_apply, sphBox, mem_setOf_eq, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_prod, mem_Ioi, mem_Ioo, and_assoc]
  have htr : ∫ u in sphBox, (u 0 ^ 2 * Real.sin (u 1)) • f (sph u) =
      ∫ p in Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)),
        (p.1 ^ 2 * Real.sin p.2.1) • f (sph !₂[p.1, p.2.1, p.2.2]) := by
    have hcomp := (mp_e3ToTriple_symm).setIntegral_preimage_emb e3ToTriple.symm.measurableEmbedding
      (fun u => (u 0 ^ 2 * Real.sin (u 1)) • f (sph u)) sphBox
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun (MeasurableSet.prod measurableSet_Ioi (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo)) ?_
    rintro ⟨r, θ, φ⟩ _
    simp only [e3ToTriple_symm_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [htr]
  have hint_sph : IntegrableOn (fun u => (u 0 ^ 2 * Real.sin (u 1)) • f (sph u)) sphBox := by
    have h1 : IntegrableOn f (sph '' sphBox) := hf.integrableOn
    have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_sphBox
      (fun u _ => (hasFDerivAt_sph u).hasFDerivWithinAt) injOn_sph f).mp h1
    refine h2.congr_fun (fun u hu => ?_) measurableSet_sphBox
    dsimp only
    rw [det_sphDeriv, abs_of_pos (mul_pos (sq_pos_of_pos hu.1) (Real.sin_pos_of_pos_of_lt_pi hu.2.1 hu.2.2.1))]
  have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) => (p.1 ^ 2 * Real.sin p.2.1) • f (sph !₂[p.1, p.2.1, p.2.2]))
      ((volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
    have h2 := ((mp_e3ToTriple_symm).integrableOn_comp_preimage e3ToTriple.symm.measurableEmbedding).mpr hint_sph
    rw [hpre] at h2
    exact h2.congr_fun (fun ⟨r, θ, φ⟩ _ => by
      simp only [Function.comp_apply, e3ToTriple_symm_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one])
      (MeasurableSet.prod measurableSet_Ioi (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo))
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [hint_prod.prod_right_ae] with r hr
  exact integral_prod _ hr

/-- Radial integration in `ℝ³`: `∫ x, f ‖x‖ = 4π ∫_{r>0} r² f(r)`. -/
lemma integral_E3_radial (f : ℝ → ℝ) (hf : Integrable (fun x : E3 => f ‖x‖)) :
    ∫ x : E3, f ‖x‖ = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_E3_spherical (fun x => f ‖x‖) hf]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (r ^ 2 * Real.sin θ) • f ‖sph !₂[r, θ, φ]‖) = 4 * Real.pi * (r ^ 2 * f r) := by
    intro r hr
    have hφ : ∀ θ : ℝ, (∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (r ^ 2 * Real.sin θ) • f ‖sph !₂[r, θ, φ]‖) = (2 * Real.pi) * (r ^ 2 * Real.sin θ * f r) := by
      intro θ
      have hcon : ∀ φ : ℝ, (r ^ 2 * Real.sin θ) • f ‖sph !₂[r, θ, φ]‖ = r ^ 2 * Real.sin θ * f r := by
        intro φ
        rw [norm_sph !₂[r, θ, φ] (by simpa using hr.le)]
        simp [smul_eq_mul]
      simp_rw [hcon, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0), sub_zero]
    simp_rw [hφ]
    have hθ_eq : (fun θ : ℝ => 2 * Real.pi * (r ^ 2 * Real.sin θ * f r)) =
        fun θ => (2 * Real.pi * (r ^ 2 * f r)) * Real.sin θ := by ext θ; ring
    rw [hθ_eq, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hsin : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
      rw [integral_sin]; norm_num
    rw [hsin]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]

/-- Reflection in coordinate `m` is a linear isometry equivalence on `E3`. -/
noncomputable def reflectCoord (m : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x => WithLp.toLp 2 fun i => if i = m then -x i else x i
    invFun := fun x => WithLp.toLp 2 fun i => if i = m then -x i else x i
    left_inv := fun x => by ext i; simp only [WithLp.ofLp_toLp]; split_ifs <;> ring
    right_inv := fun x => by ext i; simp only [WithLp.ofLp_toLp]; split_ifs <;> ring
    map_add' := fun x y => by ext i; simp only [PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> ring
    map_smul' := fun c x => by ext i; simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
    norm_map' := fun x => by
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      congr 1; apply Finset.sum_congr rfl; intro i _
      change (if i = m then -x i else x i) ^ 2 = x i ^ 2
      split_ifs <;> ring }

lemma reflectCoord_apply_self (m : Fin 3) (x : E3) : reflectCoord m x m = -x m := by
  simp [reflectCoord]

lemma reflectCoord_apply_ne {m n : Fin 3} (hmn : n ≠ m) (x : E3) : reflectCoord m x n = x n := by
  simp [reflectCoord, hmn]

lemma integral_E3_odd_coord (m : Fin 3) (f : ℝ → ℝ) :
    ∫ x : E3, x m * f ‖x‖ = 0 := by
  have hmp : MeasurePreserving (reflectCoord m).toHomeomorph.toMeasurableEquiv volume volume :=
    (reflectCoord m).measurePreserving
  have h := hmp.integral_comp' (g := fun x : E3 => x m * f ‖x‖)
  have hneg : ∀ x : E3,
      (reflectCoord m).toHomeomorph.toMeasurableEquiv x m * f ‖(reflectCoord m).toHomeomorph.toMeasurableEquiv x‖ =
      -(x m * f ‖x‖) := by
    intro x
    change reflectCoord m x m * f ‖reflectCoord m x‖ = -(x m * f ‖x‖)
    rw [(reflectCoord m).norm_map, reflectCoord_apply_self]; ring
  simp_rw [hneg, integral_neg] at h
  linarith

lemma integral_E3_cross_coord {m n : Fin 3} (hmn : m ≠ n) (f : ℝ → ℝ) :
    ∫ x : E3, x m * x n * f ‖x‖ = 0 := by
  have hmp : MeasurePreserving (reflectCoord m).toHomeomorph.toMeasurableEquiv volume volume :=
    (reflectCoord m).measurePreserving
  have h := hmp.integral_comp' (g := fun x : E3 => x m * x n * f ‖x‖)
  have hneg : ∀ x : E3,
      (reflectCoord m).toHomeomorph.toMeasurableEquiv x m *
      (reflectCoord m).toHomeomorph.toMeasurableEquiv x n *
      f ‖(reflectCoord m).toHomeomorph.toMeasurableEquiv x‖ = -(x m * x n * f ‖x‖) := by
    intro x
    change reflectCoord m x m * reflectCoord m x n * f ‖reflectCoord m x‖ = -(x m * x n * f ‖x‖)
    rw [(reflectCoord m).norm_map, reflectCoord_apply_self, reflectCoord_apply_ne hmn.symm]; ring
  simp_rw [hneg, integral_neg] at h
  linarith

/-- Coordinate swap isometry on `E3`. -/
noncomputable def swapCoord (m n : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x => WithLp.toLp 2 fun i => x (Equiv.swap m n i)
    invFun := fun x => WithLp.toLp 2 fun i => x (Equiv.swap m n i)
    left_inv := fun x => by ext i; simp [WithLp.ofLp_toLp]
    right_inv := fun x => by ext i; simp [WithLp.ofLp_toLp]
    map_add' := fun x y => by ext i; simp [WithLp.ofLp_toLp]
    map_smul' := fun c x => by ext i; simp [WithLp.ofLp_toLp]
    norm_map' := fun x => by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp (Equiv.swap m n) fun i => ‖x i‖ ^ 2 }

lemma integral_E3_coord_sq_radial (m : Fin 3) (f : ℝ → ℝ)
    (hf : ∀ k : Fin 3, Integrable (fun x : E3 => (x k) ^ 2 * f ‖x‖)) :
    ∫ x : E3, (x m) ^ 2 * f ‖x‖ = (4 * Real.pi / 3) * ∫ r in Ioi (0 : ℝ), r ^ 4 * f r := by
  have heq : ∀ k : Fin 3, ∫ x : E3, (x k) ^ 2 * f ‖x‖ = ∫ x : E3, (x m) ^ 2 * f ‖x‖ := by
    intro k
    have hmp : MeasurePreserving (swapCoord k m).toHomeomorph.toMeasurableEquiv volume volume :=
      (swapCoord k m).measurePreserving
    have h := hmp.integral_comp' (g := fun x : E3 => (x m) ^ 2 * f ‖x‖)
    rw [← h]
    congr 1; ext x
    change (x k) ^ 2 * f ‖x‖ = (swapCoord k m x m) ^ 2 * f ‖swapCoord k m x‖
    rw [(swapCoord k m).norm_map]
    have : swapCoord k m x m = x k := by simp [swapCoord]
    rw [this]
  have hsum : ∑ k : Fin 3, ∫ x : E3, (x k) ^ 2 * f ‖x‖ = 3 * ∫ x : E3, (x m) ^ 2 * f ‖x‖ := by
    simp_rw [heq]; simp
  have htot : ∫ x : E3, ‖x‖ ^ 2 * f ‖x‖ = ∑ k : Fin 3, ∫ x : E3, (x k) ^ 2 * f ‖x‖ := by
    rw [← integral_finsetSum _ (fun k _ => hf k)]
    congr 1; ext x
    rw [norm_sq_E3, Fin.sum_univ_three]; ring
  have hint_r : Integrable (fun x : E3 => ‖x‖ ^ 2 * f ‖x‖) := by
    have : (fun x : E3 => ‖x‖ ^ 2 * f ‖x‖) = fun x => ∑ k : Fin 3, (x k) ^ 2 * f ‖x‖ := by
      ext x; rw [norm_sq_E3, Fin.sum_univ_three]; ring
    rw [this]
    exact integrable_finsetSum _ (fun k _ => hf k)
  have hrad := integral_E3_radial (fun r => r ^ 2 * f r) hint_r
  have hpow : (fun r : ℝ => r ^ 2 * (r ^ 2 * f r)) = fun r => r ^ 4 * f r := by ext r; ring
  rw [hpow] at hrad
  linarith

/-! ### Section 2: 1D exponential integrals, 3D integrability, and STO weak gradients -/

lemma integrableOn_pow_mul_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-a * r)) (Ioi 0) := by
  have hha : 0 < a / 2 := half_pos ha
  have hdom : IntegrableOn (fun r : ℝ => Real.exp (-(a / 2) * r)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hha) 0
  have hlim : Tendsto (fun r : ℝ => r ^ k * Real.exp (-(a / 2) * r)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 : Tendsto (fun r : ℝ => (a / 2) * r) atTop atTop :=
      Tendsto.const_mul_atTop hha tendsto_id
    have h3 := h1.comp h2
    have h4 : (fun r : ℝ => ((a / 2) * r) ^ k * Real.exp (-((a / 2) * r))) =
        fun r => (a / 2) ^ k * (r ^ k * Real.exp (-(a / 2) * r)) := by
      ext r; rw [mul_pow]; ring_nf
    rw [Function.comp_def, h4] at h3
    have h5 := h3.const_mul ((a / 2) ^ k)⁻¹
    simp only [mul_zero, inv_mul_cancel_left₀ (pow_ne_zero k hha.ne')] at h5
    exact h5
  obtain ⟨R, hR⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  set M := max (max R 1 ^ k) 1
  refine (hdom.const_mul M).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (Real.exp_pos _).le)]
  have hexp : Real.exp (-a * r) = Real.exp (-(a / 2) * r) * Real.exp (-(a / 2) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  by_cases hle : R ≤ r
  · have hlt : r ^ k * Real.exp (-(a / 2) * r) < 1 := hR r hle
    have hM1 : 1 ≤ M := le_max_right _ _
    have hpos_e := Real.exp_pos (-(a / 2) * r)
    nlinarith
  · have hlt : r < R := not_le.mp hle
    have hpow : r ^ k ≤ max R 1 ^ k := pow_le_pow_left₀ hr0 (le_trans hlt.le (le_max_left R 1)) k
    have hexp1 : Real.exp (-(a / 2) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hM2 : max R 1 ^ k ≤ M := le_max_left _ _
    have hpos_e := Real.exp_pos (-(a / 2) * r)
    have h1 : r ^ k * Real.exp (-(a / 2) * r) ≤ M := by
      calc r ^ k * Real.exp (-(a / 2) * r) ≤ r ^ k * 1 := by nlinarith [pow_nonneg hr0 k]
        _ ≤ max R 1 ^ k := by linarith
        _ ≤ M := hM2
    nlinarith

lemma integral_Ioi_pow_mul_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-a * r) = (Nat.factorial k : ℝ) / a ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (m := (0 : ℝ))
      (f := fun r => -(1 / a) * Real.exp (-a * r))
      (f' := fun r => Real.exp (-a * r))
      (by fun_prop)
      (fun r _ => by
        have hd : HasDerivAt (fun x => -a * x) (-a) r := by
          simpa using (hasDerivAt_id r).const_mul (-a)
        refine ((hd.exp).const_mul (-(1 / a))).congr_deriv ?_
        have ha' : a ≠ 0 := ha.ne'
        field_simp [ha'])
      (by simpa using integrableOn_pow_mul_exp 0 ha)
      (by
        have h1 : Tendsto (fun r : ℝ => -a * r) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / a)))
    simpa using h
  | succ k ih =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (m := (0 : ℝ))
      (f := fun r => -(1 / a) * r ^ (k + 1) * Real.exp (-a * r))
      (f' := fun r => r ^ (k + 1) * Real.exp (-a * r) - ((k + 1 : ℝ) / a) * (r ^ k * Real.exp (-a * r)))
      (by fun_prop)
      (fun r _ => by
        have h1 : HasDerivAt (fun x => -(1 / a) * x ^ (k + 1)) (-(1 / a) * ((k + 1 : ℝ) * r ^ k)) r := by
          simpa using (hasDerivAt_pow (k + 1) r).const_mul (-(1 / a))
        have h2 : HasDerivAt (fun x => Real.exp (-a * x)) (-a * Real.exp (-a * r)) r := by
          have hd : HasDerivAt (fun x => -a * x) (-a) r := by
            simpa using (hasDerivAt_id r).const_mul (-a)
          simpa [mul_comm] using hd.exp
        refine (h1.mul h2).congr_deriv ?_
        have ha' : a ≠ 0 := ha.ne'
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hcancel : a⁻¹ * a = 1 := inv_mul_cancel₀ ha'
        linear_combination (r ^ (k + 1) * Real.exp (-a * r)) * hcancel)
      ((integrableOn_pow_mul_exp (k + 1) ha).sub ((integrableOn_pow_mul_exp k ha).const_mul _))
      (by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
        have h2 : Tendsto (fun r : ℝ => a * r) atTop atTop := Tendsto.const_mul_atTop ha tendsto_id
        have h3 := (h1.comp h2).const_mul (-(1 / a) * (a ^ (k + 1))⁻¹)
        simp only [mul_zero] at h3
        convert h3 using 1; ext r
        simp only [Function.comp_apply, mul_pow, neg_mul]
        have ha' : a ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ha.ne'
        have hcancel : (a ^ (k + 1))⁻¹ * a ^ (k + 1) = 1 := inv_mul_cancel₀ ha'
        linear_combination (-(1 / a) * r ^ (k + 1) * Real.exp (-(a * r))) * hcancel.symm)
    simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul, sub_zero] at h
    rw [integral_sub (integrableOn_pow_mul_exp (k + 1) ha) ((integrableOn_pow_mul_exp k ha).const_mul _),
        integral_const_mul, ih] at h
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℝ)) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    linarith [show ((k + 1 : ℝ) / a) * ((Nat.factorial k : ℝ) / a ^ (k + 1)) =
        (k + 1 : ℝ) * (Nat.factorial k : ℝ) / (a ^ (k + 1) * a) by ring]

/-- 3D integrability of `‖x‖^k * exp(-a * ‖x‖)` for `k : ℕ`, `a > 0`. -/
lemma integrable_E3_norm_pow_mul_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E3 => ‖x‖ ^ k * Real.exp (-a * ‖x‖)) := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖x‖ ^ k * Real.exp (-a * ‖x‖)) volume :=
    (by fun_prop : Continuous fun x : E3 => ‖x‖ ^ k * Real.exp (-a * ‖x‖)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le)]
  have hset : ∫⁻ x : E3, ENNReal.ofReal (‖x‖ ^ k * Real.exp (-a * ‖x‖)) =
      ∫⁻ x in sph '' sphBox, ENNReal.ofReal (‖x‖ ^ k * Real.exp (-a * ‖x‖)) := by
    rw [← setLIntegral_univ]; symm
    exact setLIntegral_congr (ae_eq_univ.mpr volume_compl_sph_image)
  rw [hset, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_sphBox
    (fun u _ => (hasFDerivAt_sph u).hasFDerivWithinAt) injOn_sph]
  have hcongr : ∫⁻ u in sphBox, ENNReal.ofReal |(sphDeriv u).det| * ENNReal.ofReal (‖sph u‖ ^ k * Real.exp (-a * ‖sph u‖)) =
      ∫⁻ u in sphBox, ENNReal.ofReal ((u 0 ^ (k + 2) * Real.exp (-a * u 0)) * Real.sin (u 1)) := by
    refine setLIntegral_congr_fun measurableSet_sphBox fun u hu => ?_
    have hpos_det : 0 < u 0 ^ 2 * Real.sin (u 1) := mul_pos (sq_pos_of_pos hu.1) (Real.sin_pos_of_pos_of_lt_pi hu.2.1 hu.2.2.1)
    rw [det_sphDeriv, norm_sph u hu.1.le, abs_of_pos hpos_det, ← ENNReal.ofReal_mul hpos_det.le]
    congr 1; ring
  rw [hcongr]
  have hpre : e3ToTriple.symm ⁻¹' sphBox = Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
    ext ⟨r, θ, φ⟩
    simp only [mem_preimage, e3ToTriple_symm_apply, sphBox, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_prod, mem_Ioi, mem_Ioo, and_assoc]
  have hcomp := mp_e3ToTriple_symm.setLIntegral_comp_preimage_emb e3ToTriple.symm.measurableEmbedding
    (fun u => ENNReal.ofReal ((u 0 ^ (k + 2) * Real.exp (-a * u 0)) * Real.sin (u 1))) sphBox
  rw [hpre] at hcomp; rw [← hcomp]
  have hsimp : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (((e3ToTriple.symm p) 0 ^ (k + 2) * Real.exp (-a * (e3ToTriple.symm p) 0)) * Real.sin ((e3ToTriple.symm p) 1)) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (p.1 ^ (k + 2) * Real.exp (-a * p.1)) * ENNReal.ofReal (Real.sin p.2.1) := by
    refine setLIntegral_congr_fun (MeasurableSet.prod measurableSet_Ioi (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo)) ?_
    rintro ⟨r, θ, φ⟩ ⟨hr, _, _⟩
    simp only [e3ToTriple_symm_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)]
  rw [hsimp, Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := fun r => ENNReal.ofReal (r ^ (k + 2) * Real.exp (-a * r)))
        (g := fun q : ℝ × ℝ => ENNReal.ofReal (Real.sin q.1)) (by fun_prop) (by fun_prop)]
  have h23 : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.sin q.1) ∂(volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) =
      (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ)) * ∫⁻ _ in Ioo (0 : ℝ) (2 * Real.pi), (1 : ENNReal) := by
    simpa only [mul_one] using
      lintegral_prod_mul (f := fun θ => ENNReal.ofReal (Real.sin θ)) (g := fun _ : ℝ => (1 : ENNReal))
        (by fun_prop) measurable_const.aemeasurable
  rw [h23]
  have h1 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k + 2) * Real.exp (-a * r))) < ⊤ := by
    have hfin := (integrableOn_pow_mul_exp (k + 2) ha).2
    rw [hasFiniteIntegral_iff_norm] at hfin
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)])
  have h2 : (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ)) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (Real.sin_le_one θ)) ?_
    simp [Real.volume_Ioo]
  have h3 : (∫⁻ _ in Ioo (0 : ℝ) (2 * Real.pi), (1 : ENNReal)) < ⊤ := by
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top h1 (ENNReal.mul_lt_top h2 h3)

/-- 3D integrability of `‖x‖⁻¹ * exp(-a * ‖x‖)` for `a > 0`. -/
lemma integrable_E3_inv_norm_mul_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E3 => ‖x‖⁻¹ * Real.exp (-a * ‖x‖)) := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖x‖⁻¹ * Real.exp (-a * ‖x‖)) volume :=
    (Continuous.measurable (by fun_prop) |>.inv.mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (Real.exp_pos _).le)]
  have hset : ∫⁻ x : E3, ENNReal.ofReal (‖x‖⁻¹ * Real.exp (-a * ‖x‖)) =
      ∫⁻ x in sph '' sphBox, ENNReal.ofReal (‖x‖⁻¹ * Real.exp (-a * ‖x‖)) := by
    rw [← setLIntegral_univ]; symm
    exact setLIntegral_congr (ae_eq_univ.mpr volume_compl_sph_image)
  rw [hset, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_sphBox
    (fun u _ => (hasFDerivAt_sph u).hasFDerivWithinAt) injOn_sph]
  have hcongr : ∫⁻ u in sphBox, ENNReal.ofReal |(sphDeriv u).det| * ENNReal.ofReal (‖sph u‖⁻¹ * Real.exp (-a * ‖sph u‖)) =
      ∫⁻ u in sphBox, ENNReal.ofReal ((u 0 ^ 1 * Real.exp (-a * u 0)) * Real.sin (u 1)) := by
    refine setLIntegral_congr_fun measurableSet_sphBox fun u hu => ?_
    have hpos_det : 0 < u 0 ^ 2 * Real.sin (u 1) := mul_pos (sq_pos_of_pos hu.1) (Real.sin_pos_of_pos_of_lt_pi hu.2.1 hu.2.2.1)
    rw [det_sphDeriv, norm_sph u hu.1.le, abs_of_pos hpos_det, ← ENNReal.ofReal_mul hpos_det.le]
    congr 1; field_simp [hu.1.ne']
  rw [hcongr]
  have hpre : e3ToTriple.symm ⁻¹' sphBox = Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
    ext ⟨r, θ, φ⟩
    simp only [mem_preimage, e3ToTriple_symm_apply, sphBox, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_prod, mem_Ioi, mem_Ioo, and_assoc]
  have hcomp := mp_e3ToTriple_symm.setLIntegral_comp_preimage_emb e3ToTriple.symm.measurableEmbedding
    (fun u => ENNReal.ofReal ((u 0 ^ 1 * Real.exp (-a * u 0)) * Real.sin (u 1))) sphBox
  rw [hpre] at hcomp; rw [← hcomp]
  have hsimp : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (((e3ToTriple.symm p) 0 ^ 1 * Real.exp (-a * (e3ToTriple.symm p) 0)) * Real.sin ((e3ToTriple.symm p) 1)) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (p.1 ^ 1 * Real.exp (-a * p.1)) * ENNReal.ofReal (Real.sin p.2.1) := by
    refine setLIntegral_congr_fun (MeasurableSet.prod measurableSet_Ioi (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo)) ?_
    rintro ⟨r, θ, φ⟩ ⟨hr, _, _⟩
    simp only [e3ToTriple_symm_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)]
  rw [hsimp, Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := fun r => ENNReal.ofReal (r ^ 1 * Real.exp (-a * r)))
        (g := fun q : ℝ × ℝ => ENNReal.ofReal (Real.sin q.1)) (by fun_prop) (by fun_prop)]
  have h23 : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.sin q.1) ∂(volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) =
      (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ)) * ∫⁻ _ in Ioo (0 : ℝ) (2 * Real.pi), (1 : ENNReal) := by
    simpa only [mul_one] using
      lintegral_prod_mul (f := fun θ => ENNReal.ofReal (Real.sin θ)) (g := fun _ : ℝ => (1 : ENNReal))
        (by fun_prop) measurable_const.aemeasurable
  rw [h23]
  have h1 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 1 * Real.exp (-a * r))) < ⊤ := by
    have hfin := (integrableOn_pow_mul_exp 1 ha).2
    rw [hasFiniteIntegral_iff_norm] at hfin
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)])
  have h2 : (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ)) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (Real.sin_le_one θ)) ?_
    simp [Real.volume_Ioo]
  have h3 : (∫⁻ _ in Ioo (0 : ℝ) (2 * Real.pi), (1 : ENNReal)) < ⊤ := by
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top h1 (ENNReal.mul_lt_top h2 h3)

/-- Real `s`-type Slater basis function `exp(-a ‖x‖)`. -/
noncomputable def sOrb (a : ℝ) (x : E3) : ℝ := Real.exp (-a * ‖x‖)

/-- Weak gradient of `sOrb a`. -/
noncomputable def sGrad (a : ℝ) (α : Fin 3) (x : E3) : ℝ :=
  -a * (x α / ‖x‖) * Real.exp (-a * ‖x‖)

/-- Real `p`-type Slater basis function `x m * exp(-b ‖x‖)`. -/
noncomputable def pOrb (b : ℝ) (m : Fin 3) (x : E3) : ℝ := x m * Real.exp (-b * ‖x‖)

/-- Weak gradient of `pOrb b m`. -/
noncomputable def pGrad (b : ℝ) (m : Fin 3) (α : Fin 3) (x : E3) : ℝ :=
  ((if α = m then (1 : ℝ) else 0) - b * (x m * x α / ‖x‖)) * Real.exp (-b * ‖x‖)

lemma abs_coord_le_norm (x : E3) (α : Fin 3) : |x α| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x α

/-- General weak-gradient criterion on `E3` via Fubini along coordinate `α` on slices `y ≠ 0`. -/
lemma isWeakGradient_of_slice {f : E3 → ℝ} {g : Fin 3 → E3 → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2)
    (hg : ∀ α, MemLp (fun x => (g α x : ℂ)) 2)
    (hderiv : ∀ (α : Fin 3) (y : Fin 2 → ℝ), y ≠ 0 → ∀ t : ℝ,
      HasDerivAt (fun s => f ((e3Split α).symm (s, y))) (g α ((e3Split α).symm (t, y))) t) :
    IsWeakGradient (fun x => (f x : ℂ)) (fun α x => (g α x : ℂ)) := by
  intro ψ hψ1 hψ2 α
  have hψ_L2 : MemLp ψ 2 := hψ1.continuous.memLp_of_hasCompactSupport hψ2
  have hd_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_supp : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    (hψ2.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α 1)) (by simp)
  have hd_L2 : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) 2 :=
    hd_cont.memLp_of_hasCompactSupport hd_supp
  have hintL : Integrable (fun x => (f x : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    hf.integrable_mul hd_L2
  have hintR : Integrable (fun x => (g α x : ℂ) * ψ x) :=
    (hg α).integrable_mul hψ_L2
  have hL : (∫ x, (f x : ℂ) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
      ∫ p : ℝ × (Fin 2 → ℝ), (f ((e3Split α).symm p) : ℂ) * fderiv ℝ ψ ((e3Split α).symm p) (EuclideanSpace.single α 1) :=
    ((mp_e3Split_symm α).integral_comp' _).symm
  have hR : (∫ x, (g α x : ℂ) * ψ x) =
      ∫ p : ℝ × (Fin 2 → ℝ), (g α ((e3Split α).symm p) : ℂ) * ψ ((e3Split α).symm p) :=
    ((mp_e3Split_symm α).integral_comp' _).symm
  have hintL' : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (f ((e3Split α).symm p) : ℂ) * fderiv ℝ ψ ((e3Split α).symm p) (EuclideanSpace.single α 1)) :=
    (mp_e3Split_symm α).integrable_comp_of_integrable hintL
  have hintR' : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (g α ((e3Split α).symm p) : ℂ) * ψ ((e3Split α).symm p)) :=
    (mp_e3Split_symm α).integrable_comp_of_integrable hintR
  have hintS' : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (g α ((e3Split α).symm p) : ℂ) * ψ ((e3Split α).symm p) +
      (f ((e3Split α).symm p) : ℂ) * fderiv ℝ ψ ((e3Split α).symm p) (EuclideanSpace.single α 1)) :=
    hintR'.add hintL'
  have hsum_zero : ∫ p : ℝ × (Fin 2 → ℝ),
      ((g α ((e3Split α).symm p) : ℂ) * ψ ((e3Split α).symm p) +
       (f ((e3Split α).symm p) : ℂ) * fderiv ℝ ψ ((e3Split α).symm p) (EuclideanSpace.single α 1)) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hintS']
    have hzero_ae : ∀ᵐ y : Fin 2 → ℝ,
        (∫ t : ℝ, ((g α ((e3Split α).symm (t, y)) : ℂ) * ψ ((e3Split α).symm (t, y)) +
          (f ((e3Split α).symm (t, y)) : ℂ) * fderiv ℝ ψ ((e3Split α).symm (t, y)) (EuclideanSpace.single α 1))) = 0 := by
      have hne0 : ∀ᵐ y : Fin 2 → ℝ, y ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0, hintS'.prod_left_ae] with y hy hty
      let γ : ℝ → E3 := fun s => (e3Split α).symm (s, y)
      have hγ : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single α 1) t := by
        intro t
        have heq : γ = fun s => γ 0 + s • EuclideanSpace.single α 1 := by
          ext s i
          by_cases hi : i = α
          · subst hi; simp [γ, e3Split, e3ToPi]
          · simp [γ, e3Split, e3ToPi, EuclideanSpace.single_apply, hi]
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            simp
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single α 1)).const_add (γ 0)
      have hψγ : ∀ t : ℝ, HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (EuclideanSpace.single α 1)) t := by
        intro t
        exact (hψ1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
      have hfγ : ∀ t : ℝ, HasDerivAt (fun s => (f (γ s) : ℂ)) (g α (γ t) : ℂ) t := by
        intro t
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv α y hy t)
      have hprod : ∀ t : ℝ, HasDerivAt (fun s => (f (γ s) : ℂ) * ψ (γ s))
          ((g α (γ t) : ℂ) * ψ (γ t) + (f (γ t) : ℂ) * fderiv ℝ ψ (γ t) (EuclideanSpace.single α 1)) t :=
        fun t => (hfγ t).mul (hψγ t)
      obtain ⟨R, hR⟩ := hψ2.isCompact.isBounded.subset_closedBall (0 : E3)
      have hvanish : ∀ s : ℝ, R < |s| → (f (γ s) : ℂ) * ψ (γ s) = 0 := by
        intro s hs
        have hns : γ s ∉ tsupport ψ := by
          intro hmem
          have hle : ‖γ s‖ ≤ R := by simpa using hR hmem
          have hcoord : |s| ≤ ‖γ s‖ := by
            have h1 : γ s α = s := by simp [γ, e3Split, e3ToPi]
            simpa [h1] using abs_coord_le_norm (γ s) α
          linarith
        have h0 : ψ (γ s) = 0 := image_eq_zero_of_notMem_tsupport hns
        simp [h0]
      have htop : Tendsto (fun s => (f (γ s) : ℂ) * ψ (γ s)) atTop (nhds 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop (max R 0)] with s hs
          symm; exact hvanish s (by rw [abs_of_pos (lt_of_le_of_lt (le_max_right R 0) hs)]; exact lt_of_le_of_lt (le_max_left R 0) hs))
      have hbot : Tendsto (fun s => (f (γ s) : ℂ) * ψ (γ s)) atBot (nhds 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_lt_atBot (-(max R 0))] with s hs
          symm; exact hvanish s (by rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith [le_max_left R 0]))
      have hftc := integral_of_hasDerivAt_of_tendsto hprod hty hbot htop
      simpa using hftc
    rw [integral_congr_ae hzero_ae, integral_zero]
  rw [integral_add hintR' hintL'] at hsum_zero
  rw [hL, hR]
  exact eq_neg_of_add_eq_zero_right hsum_zero

lemma isH1_sOrb {a : ℝ} (ha : 0 < a) :
    IsH1 (fun x => (sOrb a x : ℂ)) (fun α x => (sGrad a α x : ℂ)) := by
  have hf_cont : Continuous fun x : E3 => (sOrb a x : ℂ) := by
    unfold sOrb; fun_prop
  have hf : MemLp (fun x => (sOrb a x : ℂ)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
    have : (fun x : E3 => ‖(sOrb a x : ℂ)‖ ^ 2) = fun x => ‖x‖ ^ 0 * Real.exp (-(2 * a) * ‖x‖) := by
      ext x; simp only [sOrb, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul, sq, ← Real.exp_add]
      congr 1; ring
    rw [this]; exact integrable_E3_norm_pow_mul_exp 0 (by linarith)
  have hg : ∀ α, MemLp (fun x => (sGrad a α x : ℂ)) 2 := by
    intro α
    have hmeas : AEStronglyMeasurable (fun x : E3 => (sGrad a α x : ℂ)) volume := by
      unfold sGrad
      exact (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul ((measurable_coord α).div continuous_norm.measurable)).mul
          ((Continuous.measurable (by fun_prop : Continuous fun x : E3 => Real.exp (-a * ‖x‖)))))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine ((integrable_E3_norm_pow_mul_exp 0 (by linarith : 0 < 2 * a)).const_mul (a ^ 2)).mono'
      (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real]
    simp only [sGrad, Real.norm_eq_abs, pow_zero, one_mul]
    have hdiv : |x α / ‖x‖| ≤ 1 := by
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · rw [abs_div, abs_of_pos (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)), div_le_one (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))]
        exact abs_coord_le_norm x α
    have hexp : Real.exp (-a * ‖x‖) ^ 2 = Real.exp (-(2 * a) * ‖x‖) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc |(-a * (x α / ‖x‖) * Real.exp (-a * ‖x‖))| ^ 2
        = a ^ 2 * |x α / ‖x‖| ^ 2 * Real.exp (-a * ‖x‖) ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]; ring
      _ ≤ a ^ 2 * 1 * Real.exp (-(2 * a) * ‖x‖) := by
          rw [hexp]
          have hsq1 : |x α / ‖x‖| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x α / ‖x‖)]
          have hepos := Real.exp_pos (-(2 * a) * ‖x‖)
          have h1 : a ^ 2 * |x α / ‖x‖| ^ 2 ≤ a ^ 2 * 1 := by nlinarith [sq_nonneg a]
          nlinarith
      _ = a ^ 2 * Real.exp (-(2 * a) * ‖x‖) := by ring
  refine ⟨hf, hg, isWeakGradient_of_slice hf hg fun α y hy t => ?_⟩
  let γ : ℝ → E3 := fun s => (e3Split α).symm (s, y)
  have hnorm_pos : 0 < ‖γ t‖ := by
    by_contra h0
    have h0' : ‖γ t‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    have hγ0 : γ t = 0 := norm_eq_zero.mp h0'
    apply hy; ext j
    have : γ t (α.succAbove j) = y j := by simp [γ, e3Split, e3ToPi]
    rw [← this, hγ0]; rfl
  have hsq : ∀ s, ‖γ s‖ ^ 2 = s ^ 2 + ∑ j : Fin 2, (y j) ^ 2 := by
    intro s
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ α]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    · have : γ s α = s := by simp [γ, e3Split, e3ToPi]
      rw [this]
    · apply Finset.sum_congr rfl; intro j _
      have : γ s (α.succAbove j) = y j := by simp [γ, e3Split, e3ToPi]
      rw [this]
  have hnorm_eq : (fun s => ‖γ s‖) = fun s => Real.sqrt (s ^ 2 + ∑ j : Fin 2, (y j) ^ 2) := by
    ext s; rw [← hsq s, Real.sqrt_sq (norm_nonneg _)]
  have hpos_sq : 0 < t ^ 2 + ∑ j : Fin 2, (y j) ^ 2 := by
    rw [← hsq t]; exact sq_pos_of_pos hnorm_pos
  have hd_n : HasDerivAt (fun s => ‖γ s‖) (t / ‖γ t‖) t := by
    rw [hnorm_eq]
    have h1 : HasDerivAt (fun s => s ^ 2 + ∑ j : Fin 2, (y j) ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (∑ j : Fin 2, (y j) ^ 2)
    have h2 := h1.sqrt hpos_sq.ne'
    convert h2 using 1
    rw [← hsq t, Real.sqrt_sq (norm_nonneg _)]; field_simp [hnorm_pos.ne']
  have hd_s := ((hd_n.const_mul (-a)).exp)
  have hcoord : γ t α = t := by simp [γ, e3Split, e3ToPi]
  have hd_s' : HasDerivAt (fun s => sOrb a (γ s)) (sGrad a α (γ t)) t := by
    refine hd_s.congr_deriv ?_
    simp only [sGrad, hcoord]; ring
  exact hd_s'

lemma isH1_pOrb {b : ℝ} (hb : 0 < b) (m : Fin 3) :
    IsH1 (fun x => (pOrb b m x : ℂ)) (fun α x => (pGrad b m α x : ℂ)) := by
  have hf_cont : Continuous fun x : E3 => (pOrb b m x : ℂ) := by
    unfold pOrb
    exact Complex.continuous_ofReal.comp ((continuous_coord m).mul (by fun_prop))
  have hf : MemLp (fun x => (pOrb b m x : ℂ)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
    refine (integrable_E3_norm_pow_mul_exp 2 (by linarith : 0 < 2 * b)).mono'
      (hf_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    simp only [pOrb]
    have hexp : Real.exp (-b * ‖x‖) ^ 2 = Real.exp (-(2 * b) * ‖x‖) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hx : |x m| ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [abs_coord_le_norm x m, abs_nonneg (x m), norm_nonneg x]
    calc |x m * Real.exp (-b * ‖x‖)| ^ 2
        = |x m| ^ 2 * Real.exp (-(2 * b) * ‖x‖) := by rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, hexp]
      _ ≤ ‖x‖ ^ 2 * Real.exp (-(2 * b) * ‖x‖) := by nlinarith [Real.exp_pos (-(2 * b) * ‖x‖)]
  have hg : ∀ α, MemLp (fun x => (pGrad b m α x : ℂ)) 2 := by
    intro α
    have hmeas : AEStronglyMeasurable (fun x : E3 => (pGrad b m α x : ℂ)) volume := by
      unfold pGrad
      exact (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.sub (measurable_const.mul
          (((measurable_coord m).mul (measurable_coord α)).div continuous_norm.measurable))).mul
          (Continuous.measurable (by fun_prop : Continuous fun x : E3 => Real.exp (-b * ‖x‖))))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hdom := ((integrable_E3_norm_pow_mul_exp 0 (by linarith : 0 < 2 * b)).const_mul 2).add
      ((integrable_E3_norm_pow_mul_exp 2 (by linarith : 0 < 2 * b)).const_mul (2 * b ^ 2))
    refine hdom.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    simp only [pGrad, pow_zero, one_mul]
    have hexp : Real.exp (-b * ‖x‖) ^ 2 = Real.exp (-(2 * b) * ‖x‖) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hc2 : |x m * x α / ‖x‖| ≤ ‖x‖ := by
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        rw [abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
        nlinarith [abs_coord_le_norm x m, abs_coord_le_norm x α, abs_nonneg (x m), abs_nonneg (x α)]
    have hsq_bound : ((if α = m then (1 : ℝ) else 0) - b * (x m * x α / ‖x‖)) ^ 2 ≤
        2 + 2 * b ^ 2 * ‖x‖ ^ 2 := by
      have h1 : (if α = m then (1 : ℝ) else 0) ^ 2 ≤ 1 := by split_ifs <;> norm_num
      have h2 : (b * (x m * x α / ‖x‖)) ^ 2 ≤ b ^ 2 * ‖x‖ ^ 2 := by
        rw [mul_pow, ← sq_abs (x m * x α / ‖x‖)]
        have h3 : |x m * x α / ‖x‖| ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [abs_nonneg (x m * x α / ‖x‖), norm_nonneg x]
        nlinarith [sq_nonneg b]
      nlinarith [sq_nonneg ((if α = m then (1 : ℝ) else 0) + b * (x m * x α / ‖x‖))]
    calc |((if α = m then (1 : ℝ) else 0) - b * (x m * x α / ‖x‖)) * Real.exp (-b * ‖x‖)| ^ 2
        = ((if α = m then (1 : ℝ) else 0) - b * (x m * x α / ‖x‖)) ^ 2 * Real.exp (-(2 * b) * ‖x‖) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, sq_abs, hexp]
      _ ≤ (2 + 2 * b ^ 2 * ‖x‖ ^ 2) * Real.exp (-(2 * b) * ‖x‖) := by
          nlinarith [Real.exp_pos (-(2 * b) * ‖x‖)]
      _ = 2 * Real.exp (-(2 * b) * ‖x‖) + 2 * b ^ 2 * (‖x‖ ^ 2 * Real.exp (-(2 * b) * ‖x‖)) := by ring
  refine ⟨hf, hg, isWeakGradient_of_slice hf hg fun α y hy t => ?_⟩
  let γ : ℝ → E3 := fun s => (e3Split α).symm (s, y)
  have hnorm_pos : 0 < ‖γ t‖ := by
    by_contra h0
    have hγ0 : γ t = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    apply hy; ext j
    have : γ t (α.succAbove j) = y j := by simp [γ, e3Split, e3ToPi]
    rw [← this, hγ0]; rfl
  have hsq : ∀ s, ‖γ s‖ ^ 2 = s ^ 2 + ∑ j : Fin 2, (y j) ^ 2 := by
    intro s
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ α]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    · have : γ s α = s := by simp [γ, e3Split, e3ToPi]
      rw [this]
    · apply Finset.sum_congr rfl; intro j _
      have : γ s (α.succAbove j) = y j := by simp [γ, e3Split, e3ToPi]
      rw [this]
  have hnorm_eq : (fun s => ‖γ s‖) = fun s => Real.sqrt (s ^ 2 + ∑ j : Fin 2, (y j) ^ 2) := by
    ext s; rw [← hsq s, Real.sqrt_sq (norm_nonneg _)]
  have hpos_sq : 0 < t ^ 2 + ∑ j : Fin 2, (y j) ^ 2 := by
    rw [← hsq t]; exact sq_pos_of_pos hnorm_pos
  have hd_n : HasDerivAt (fun s => ‖γ s‖) (t / ‖γ t‖) t := by
    rw [hnorm_eq]
    have h1 : HasDerivAt (fun s => s ^ 2 + ∑ j : Fin 2, (y j) ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (∑ j : Fin 2, (y j) ^ 2)
    convert h1.sqrt hpos_sq.ne' using 1
    rw [← hsq t, Real.sqrt_sq (norm_nonneg _)]; field_simp [hnorm_pos.ne']
  have hd_exp : HasDerivAt (fun s => Real.exp (-b * ‖γ s‖))
      ((-b * (t / ‖γ t‖)) * Real.exp (-b * ‖γ t‖)) t := by
    simpa [mul_comm] using (hd_n.const_mul (-b)).exp
  have hd_coord : HasDerivAt (fun s => γ s m) (if α = m then (1 : ℝ) else 0) t := by
    by_cases hαm : α = m
    · subst hαm
      have : (fun s => γ s α) = id := by ext s; simp [γ, e3Split, e3ToPi]
      rw [this]; simpa using hasDerivAt_id t
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hαm)
      have : (fun s => γ s m) = fun _ => y j := by ext s; rw [← hj]; simp [γ, e3Split, e3ToPi]
      rw [this, if_neg hαm]; exact hasDerivAt_const t (y j)
  have hcoordα : γ t α = t := by simp [γ, e3Split, e3ToPi]
  have hd_p' : HasDerivAt (fun s => pOrb b m (γ s)) (pGrad b m α (γ t)) t := by
    refine (hd_coord.mul hd_exp).congr_deriv ?_
    simp only [pGrad, hcoordα]; ring
  exact hd_p'

/-! ### Section 3: Exact one-electron integrals (overlap, nuclear, kinetic) -/

lemma s_overlap_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, sOrb a x * sOrb b x = 8 * Real.pi / (a + b) ^ 3 := by
  have heq : (fun x : E3 => sOrb a x * sOrb b x) = fun x => Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [sOrb, ← Real.exp_add]; congr 1; ring
  rw [heq]
  have hint : Integrable (fun x : E3 => Real.exp (-(a + b) * ‖x‖)) := by
    simpa using integrable_E3_norm_pow_mul_exp 0 (add_pos ha hb)
  rw [integral_E3_radial (fun r => Real.exp (-(a + b) * r)) hint,
      integral_Ioi_pow_mul_exp 2 (add_pos ha hb)]
  norm_num [Nat.factorial]; ring

lemma s_nuclear_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, ‖x‖⁻¹ * (sOrb a x * sOrb b x) = 4 * Real.pi / (a + b) ^ 2 := by
  have heq : (fun x : E3 => ‖x‖⁻¹ * (sOrb a x * sOrb b x)) = fun x => ‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [sOrb, ← Real.exp_add]; congr 2; ring
  rw [heq]
  rw [integral_E3_radial (fun r => r⁻¹ * Real.exp (-(a + b) * r)) (integrable_E3_inv_norm_mul_exp (add_pos ha hb))]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r⁻¹ * Real.exp (-(a + b) * r)) =
      ∫ r in Ioi (0 : ℝ), r ^ 1 * Real.exp (-(a + b) * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    field_simp [(Set.mem_Ioi.mp hr).ne']
  rw [hcongr, integral_Ioi_pow_mul_exp 1 (add_pos ha hb)]
  norm_num [Nat.factorial]; ring

lemma s_kinetic_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, (∑ α : Fin 3, sGrad a α x * sGrad b α x) / 2 = 4 * Real.pi * a * b / (a + b) ^ 3 := by
  have hae : (fun x : E3 => (∑ α : Fin 3, sGrad a α x * sGrad b α x) / 2) =ᵐ[volume]
      fun x => (a * b / 2) * (sOrb a x * sOrb b x) := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hnp : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [sGrad, sOrb]
    have hsum : ∑ α : Fin 3, (-a * (x α / ‖x‖) * Real.exp (-a * ‖x‖)) * (-b * (x α / ‖x‖) * Real.exp (-b * ‖x‖)) =
        a * b * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2) * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by
      rw [Fin.sum_univ_three]; ring
    rw [hsum, ← norm_sq_E3 x, div_self (pow_ne_zero 2 hnp)]; ring
  rw [integral_congr_ae hae, integral_const_mul, s_overlap_integral ha hb]; ring

lemma p_overlap_integral (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, pOrb a m x * pOrb b m x = 32 * Real.pi / (a + b) ^ 5 := by
  have heq : (fun x : E3 => pOrb a m x * pOrb b m x) = fun x => (x m) ^ 2 * Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc x m * Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖))
        = (x m) ^ 2 * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by ring
      _ = (x m) ^ 2 * Real.exp (-(a + b) * ‖x‖) := by rw [this]
  rw [heq]
  have hint : ∀ k : Fin 3, Integrable (fun x : E3 => (x k) ^ 2 * Real.exp (-(a + b) * ‖x‖)) := by
    intro k
    have hc : Continuous fun x : E3 => (x k) ^ 2 * Real.exp (-(a + b) * ‖x‖) :=
      ((continuous_coord k).pow 2).mul (by fun_prop)
    refine (integrable_E3_norm_pow_mul_exp 2 (add_pos ha hb)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have : (x k) ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs (x k)]; nlinarith [abs_coord_le_norm x k, abs_nonneg (x k), norm_nonneg x]
    nlinarith [Real.exp_pos (-(a + b) * ‖x‖)]
  rw [integral_E3_coord_sq_radial m (fun r => Real.exp (-(a + b) * r)) hint,
      integral_Ioi_pow_mul_exp 4 (add_pos ha hb)]
  norm_num [Nat.factorial]; ring

lemma p_nuclear_integral (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, ‖x‖⁻¹ * (pOrb a m x * pOrb b m x) = 8 * Real.pi / (a + b) ^ 4 := by
  have heq : (fun x : E3 => ‖x‖⁻¹ * (pOrb a m x * pOrb b m x)) =
      fun x => (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) := by
    ext x; simp only [pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖x‖⁻¹ * (x m * Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖)))
        = (x m) ^ 2 * (‖x‖⁻¹ * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖))) := by ring
      _ = (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) := by rw [this]
  rw [heq]
  have hint : ∀ k : Fin 3, Integrable (fun x : E3 => (x k) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖))) := by
    intro k
    have hmeas : AEStronglyMeasurable (fun x : E3 => (x k) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖))) volume :=
      (((measurable_coord k).pow_const 2).mul
        (continuous_norm.measurable.inv.mul
          (Continuous.measurable (by fun_prop : Continuous fun x : E3 => Real.exp (-(a + b) * ‖x‖))))).aestronglyMeasurable
    refine (integrable_E3_norm_pow_mul_exp 1 (add_pos ha hb)).mono' hmeas
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (Real.exp_pos _).le))]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hle : (x k) ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs (x k)]; nlinarith [abs_coord_le_norm x k, abs_nonneg (x k), norm_nonneg x]
      have hle' : (x k) ^ 2 * ‖x‖⁻¹ ≤ ‖x‖ ^ 1 := by
        rw [pow_one, mul_inv_le_iff₀ hpos]; nlinarith
      nlinarith [Real.exp_pos (-(a + b) * ‖x‖)]
  rw [integral_E3_coord_sq_radial m (fun r => r⁻¹ * Real.exp (-(a + b) * r)) hint]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ 4 * (r⁻¹ * Real.exp (-(a + b) * r)) =
      ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-(a + b) * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    field_simp [(Set.mem_Ioi.mp hr).ne']
  rw [hcongr, integral_Ioi_pow_mul_exp 3 (add_pos ha hb)]
  norm_num [Nat.factorial]; ring

lemma p_kinetic_integral (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, (∑ α : Fin 3, pGrad a m α x * pGrad b m α x) / 2 = 16 * Real.pi * a * b / (a + b) ^ 5 := by
  have hae : (fun x : E3 => (∑ α : Fin 3, pGrad a m α x * pGrad b m α x) / 2) =ᵐ[volume]
      fun x => (1 / 2) * Real.exp (-(a + b) * ‖x‖) -
               ((a + b) / 2) * ((x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖))) +
               (a * b / 2) * ((x m) ^ 2 * Real.exp (-(a + b) * ‖x‖)) := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hnp : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [pGrad]
    have hexp : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum : ∑ α : Fin 3,
        (((if α = m then (1 : ℝ) else 0) - a * (x m * x α / ‖x‖)) * Real.exp (-a * ‖x‖)) *
        (((if α = m then (1 : ℝ) else 0) - b * (x m * x α / ‖x‖)) * Real.exp (-b * ‖x‖)) =
        (1 - (a + b) * ((x m) ^ 2 / ‖x‖) + a * b * ((x m) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2)) *
          Real.exp (-(a + b) * ‖x‖) := by
      rw [← hexp]
      fin_cases m <;> simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub] <;> ring
    rw [hsum, ← norm_sq_E3 x]
    field_simp [hnp]
  rw [integral_congr_ae hae]
  have h1 : Integrable (fun x : E3 => Real.exp (-(a + b) * ‖x‖)) := by
    simpa using integrable_E3_norm_pow_mul_exp 0 (add_pos ha hb)
  have h2 : Integrable (fun x : E3 => (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖))) := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖))) volume :=
      (((measurable_coord m).pow_const 2).mul
        (continuous_norm.measurable.inv.mul
          (Continuous.measurable (by fun_prop : Continuous fun x : E3 => Real.exp (-(a + b) * ‖x‖))))).aestronglyMeasurable
    refine (integrable_E3_norm_pow_mul_exp 1 (add_pos ha hb)).mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (Real.exp_pos _).le))]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hle : (x m) ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs (x m)]; nlinarith [abs_coord_le_norm x m, abs_nonneg (x m), norm_nonneg x]
      have hle' : (x m) ^ 2 * ‖x‖⁻¹ ≤ ‖x‖ ^ 1 := by rw [pow_one, mul_inv_le_iff₀ hpos]; nlinarith
      nlinarith [Real.exp_pos (-(a + b) * ‖x‖)]
  have h3 : Integrable (fun x : E3 => (x m) ^ 2 * Real.exp (-(a + b) * ‖x‖)) := by
    have hc : Continuous fun x : E3 => (x m) ^ 2 * Real.exp (-(a + b) * ‖x‖) :=
      ((continuous_coord m).pow 2).mul (by fun_prop)
    refine (integrable_E3_norm_pow_mul_exp 2 (add_pos ha hb)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hle : (x m) ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs (x m)]; nlinarith [abs_coord_le_norm x m, abs_nonneg (x m), norm_nonneg x]
    nlinarith [Real.exp_pos (-(a + b) * ‖x‖)]
  have h12 : Integrable (fun x : E3 => (1 / 2) * Real.exp (-(a + b) * ‖x‖) -
      ((a + b) / 2) * ((x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)))) :=
    (h1.const_mul _).sub (h2.const_mul _)
  rw [integral_add h12 (h3.const_mul _),
      integral_sub (h1.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have i1 : ∫ x : E3, Real.exp (-(a + b) * ‖x‖) = 8 * Real.pi / (a + b) ^ 3 := by
    have := s_overlap_integral ha hb
    convert this using 1; congr 1; ext x; simp only [sOrb, ← Real.exp_add]; congr 1; ring
  have i2 : ∫ x : E3, (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) = 8 * Real.pi / (a + b) ^ 4 := by
    have := p_nuclear_integral m ha hb
    convert this using 1; congr 1; ext x; simp only [pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖))
        = ‖x‖⁻¹ * ((x m) ^ 2 * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖))) := by rw [this]; ring
      _ = ‖x‖⁻¹ * (x m * Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖))) := by ring
  have i3 : ∫ x : E3, (x m) ^ 2 * Real.exp (-(a + b) * ‖x‖) = 32 * Real.pi / (a + b) ^ 5 := by
    have := p_overlap_integral m ha hb
    convert this using 1; congr 1; ext x; simp only [pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (x m) ^ 2 * Real.exp (-(a + b) * ‖x‖)
        = (x m) ^ 2 * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by rw [this]
      _ = x m * Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖)) := by ring
  rw [i1, i2, i3]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [hab]; ring

/-! ### Section 4: Householder rotation, angular shell integrals, and 6D two-electron integrals -/

/-- Householder reflection along a nonzero vector `u : E3`. -/
noncomputable def householderRefl (u : E3) (hu : u ≠ 0) : E3 ≃ₗᵢ[ℝ] E3 :=
  let c : E3 → ℝ := fun y => 2 * inner ℝ u y / ‖u‖ ^ 2
  { toFun := fun y => y - c y • u
    invFun := fun y => y - c y • u
    left_inv := fun y => by
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hc : c (y - c y • u) = -c y := by
        simp only [c, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu2]; ring
      change (y - c y • u) - c (y - c y • u) • u = y
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    right_inv := fun y => by
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hc : c (y - c y • u) = -c y := by
        simp only [c, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hu2]; ring
      change (y - c y • u) - c (y - c y • u) • u = y
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    map_add' := fun x y => by
      have hc : c (x + y) = c x + c y := by
        simp only [c, inner_add_right]; ring
      rw [hc, add_smul]; abel
    map_smul' := fun r x => by
      have hc : c (r • x) = r * c x := by
        simp only [c, inner_smul_right]; ring
      simp only [RingHom.id_apply, hc, mul_smul, smul_sub]
    norm_map' := fun y => by
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hsq : ‖y - c y • u‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsym : inner ℝ y u = inner ℝ u y := real_inner_comm u y
        rw [hsym]
        simp only [c]
        field_simp [hu2]; ring
      change ‖y - c y • u‖ = ‖y‖
      nlinarith [norm_nonneg (y - c y • u), norm_nonneg y] }

/-- Unit vector along the third axis. -/
noncomputable def ez : E3 := EuclideanSpace.single 2 1

/-- Explicit linear isometry on `E3` sending `ez` to `‖x‖⁻¹ • x` (for `x ≠ 0`). -/
noncomputable def rotToDir (x : E3) (hx : x ≠ 0) : E3 ≃ₗᵢ[ℝ] E3 :=
  if h : ez = ‖x‖⁻¹ • x then LinearIsometryEquiv.refl ℝ E3
  else householderRefl (ez - ‖x‖⁻¹ • x) (sub_ne_zero.mpr h)

lemma norm_ez : ‖ez‖ = 1 := by
  simp [ez]

lemma rotToDir_ez (x : E3) (hx : x ≠ 0) : rotToDir x hx ez = ‖x‖⁻¹ • x := by
  unfold rotToDir
  split_ifs with h
  · exact h
  · set v : E3 := ‖x‖⁻¹ • x
    set u : E3 := ez - v
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hu2 : ‖u‖ ^ 2 = 2 * (1 - inner ℝ ez v) := by
      have := norm_sub_sq_real ez v
      rw [norm_ez, hv] at this; linarith
    have hiu : inner ℝ u ez = 1 - inner ℝ ez v := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_ez, real_inner_comm ez v]; ring
    have hu_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have h1_ne : 1 - inner ℝ ez v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu2; exact hu_ne hu2
    have hc : 2 * inner ℝ u ez / ‖u‖ ^ 2 = 1 := by
      rw [hiu, hu2]; field_simp [h1_ne]
    change ez - (2 * inner ℝ u ez / ‖u‖ ^ 2) • u = v
    rw [hc, one_smul]; simp [u]

lemma rotToDir_scaled_ez (x : E3) (hx : x ≠ 0) : rotToDir x hx (‖x‖ • ez) = x := by
  rw [map_smul, rotToDir_ez x hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

lemma dist_rotToDir (x : E3) (hx : x ≠ 0) (y : E3) :
    dist x (rotToDir x hx y) = ‖‖x‖ • ez - y‖ := by
  calc dist x (rotToDir x hx y)
      = dist (rotToDir x hx (‖x‖ • ez)) (rotToDir x hx y) := by rw [rotToDir_scaled_ez x hx]
    _ = ‖rotToDir x hx (‖x‖ • ez - y)‖ := by rw [dist_eq_norm, map_sub]
    _ = ‖‖x‖ • ez - y‖ := (rotToDir x hx).norm_map _

lemma inner_rotToDir (x : E3) (hx : x ≠ 0) (y : E3) :
    inner ℝ x (rotToDir x hx y) = ‖x‖ * y 2 := by
  calc inner ℝ x (rotToDir x hx y)
      = inner ℝ (rotToDir x hx (‖x‖ • ez)) (rotToDir x hx y) := by rw [rotToDir_scaled_ez x hx]
    _ = inner ℝ (‖x‖ • ez) y := (rotToDir x hx).inner_map_map _ _
    _ = ‖x‖ * y 2 := by rw [inner_smul_left]; simp only [conj_trivial, ez, EuclideanSpace.inner_single_left, one_mul]

/-- Angular shell integral `∫_0^π sin θ / √(r²+t²-2rt cos θ) dθ = 2 / max r t`. -/
lemma shell_integral_0 {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hne : r ≠ t) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ / Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ) =
      2 / max r t := by
  let u : ℝ → ℝ := fun θ => Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ)
  have hpos : ∀ θ : ℝ, 0 < r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := by
    intro θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 < (r - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith [mul_pos hr ht]
  have hupos : ∀ θ : ℝ, 0 < u θ := fun θ => Real.sqrt_pos.mpr (hpos θ)
  have hdu : ∀ θ : ℝ, HasDerivAt u (r * t * Real.sin θ / u θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun s => r ^ 2 + t ^ 2 - 2 * r * t * Real.cos s) (2 * r * t * Real.sin θ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul (2 * r * t)).const_sub (r ^ 2 + t ^ 2)
      refine this.congr_deriv ?_; ring
    refine (h1.sqrt (hpos θ).ne').congr_deriv ?_
    change 2 * r * t * Real.sin θ / (2 * u θ) = r * t * Real.sin θ / u θ
    field_simp [(hupos θ).ne']
  have hdF : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun s => u s / (r * t)) (Real.sin θ / u θ) θ := by
    intro θ _
    refine ((hdu θ).div_const (r * t)).congr_deriv ?_
    field_simp [hr.ne', ht.ne', (hupos θ).ne']
  have hint : IntervalIntegrable (fun θ => Real.sin θ / u θ) volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (Real.continuous_sin.continuousOn).div
      (Continuous.continuousOn (by fun_prop)) (fun θ _ => (hupos θ).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint]
  have hu0 : u 0 = |r - t| := by
    simp only [u, Real.cos_zero, mul_one]
    rw [show r ^ 2 + t ^ 2 - 2 * r * t = (r - t) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hupi : u Real.pi = r + t := by
    simp only [u, Real.cos_pi]
    rw [show r ^ 2 + t ^ 2 - 2 * r * t * -1 = (r + t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hupi, hu0]
  rcases le_total r t with hrt | htr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrt), max_eq_right hrt]
    field_simp [hr.ne', ht.ne']; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr htr), max_eq_left htr]
    field_simp [hr.ne', ht.ne']; ring

/-- Dipole angular shell integral `∫_0^π cos θ sin θ / √(r²+t²-2rt cos θ) dθ = (2/3) min r t / (max r t)²`. -/
lemma shell_integral_1 {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hne : r ≠ t) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ / Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ) =
      (2 / 3) * min r t / (max r t) ^ 2 := by
  let u : ℝ → ℝ := fun θ => Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ)
  have hpos : ∀ θ : ℝ, 0 < r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := by
    intro θ; have := Real.cos_le_one θ; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); nlinarith [mul_pos hr ht]
  have hupos : ∀ θ : ℝ, 0 < u θ := fun θ => Real.sqrt_pos.mpr (hpos θ)
  have husq : ∀ θ : ℝ, u θ ^ 2 = r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := fun θ => Real.sq_sqrt (hpos θ).le
  have hdu : ∀ θ : ℝ, HasDerivAt u (r * t * Real.sin θ / u θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun s => r ^ 2 + t ^ 2 - 2 * r * t * Real.cos s) (2 * r * t * Real.sin θ) θ := by
      refine (((Real.hasDerivAt_cos θ).const_mul (2 * r * t)).const_sub (r ^ 2 + t ^ 2)).congr_deriv ?_; ring
    refine (h1.sqrt (hpos θ).ne').congr_deriv ?_
    change 2 * r * t * Real.sin θ / (2 * u θ) = r * t * Real.sin θ / u θ
    field_simp [(hupos θ).ne']
  let F : ℝ → ℝ := fun θ => ((r ^ 2 + t ^ 2) * u θ - u θ ^ 3 / 3) / (2 * r ^ 2 * t ^ 2)
  have hdF : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.cos θ * Real.sin θ / u θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun s => (r ^ 2 + t ^ 2) * u s) ((r ^ 2 + t ^ 2) * (r * t * Real.sin θ / u θ)) θ :=
      (hdu θ).const_mul (r ^ 2 + t ^ 2)
    have h2 : HasDerivAt (fun s => u s ^ 3 / 3) (u θ ^ 2 * (r * t * Real.sin θ / u θ)) θ := by
      refine (((hdu θ).pow 3).div_const 3).congr_deriv ?_; ring
    refine ((h1.sub h2).div_const (2 * r ^ 2 * t ^ 2)).congr_deriv ?_
    field_simp [hr.ne', ht.ne', (hupos θ).ne']
    rw [husq θ]; ring
  have hint : IntervalIntegrable (fun θ => Real.cos θ * Real.sin θ / u θ) volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((Real.continuous_cos.mul Real.continuous_sin).continuousOn).div
      (Continuous.continuousOn (by fun_prop)) (fun θ _ => (hupos θ).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint]
  have hu0 : u 0 = |r - t| := by
    simp only [u, Real.cos_zero, mul_one]
    rw [show r ^ 2 + t ^ 2 - 2 * r * t = (r - t) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hupi : u Real.pi = r + t := by
    simp only [u, Real.cos_pi]
    rw [show r ^ 2 + t ^ 2 - 2 * r * t * -1 = (r + t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  simp only [F, hupi, hu0]
  rcases le_total r t with hrt | htr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrt), min_eq_left hrt, max_eq_right hrt]
    field_simp [hr.ne', ht.ne']; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr htr), min_eq_right htr, max_eq_left htr]
    field_simp [hr.ne', ht.ne']; ring

/-- Quadrupole angular shell integral `∫_0^π cos²θ sin θ / √(r²+t²-2rt cos θ) dθ`. -/
lemma shell_integral_2 {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hne : r ≠ t) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ / Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ) =
      (2 / 3) / max r t + (4 / 15) * (min r t) ^ 2 / (max r t) ^ 3 := by
  let u : ℝ → ℝ := fun θ => Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ)
  have hpos : ∀ θ : ℝ, 0 < r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := by
    intro θ; have := Real.cos_le_one θ; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); nlinarith [mul_pos hr ht]
  have hupos : ∀ θ : ℝ, 0 < u θ := fun θ => Real.sqrt_pos.mpr (hpos θ)
  have husq : ∀ θ : ℝ, u θ ^ 2 = r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := fun θ => Real.sq_sqrt (hpos θ).le
  have hdu : ∀ θ : ℝ, HasDerivAt u (r * t * Real.sin θ / u θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun s => r ^ 2 + t ^ 2 - 2 * r * t * Real.cos s) (2 * r * t * Real.sin θ) θ := by
      refine (((Real.hasDerivAt_cos θ).const_mul (2 * r * t)).const_sub (r ^ 2 + t ^ 2)).congr_deriv ?_; ring
    refine (h1.sqrt (hpos θ).ne').congr_deriv ?_
    change 2 * r * t * Real.sin θ / (2 * u θ) = r * t * Real.sin θ / u θ
    field_simp [(hupos θ).ne']
  let S : ℝ := r ^ 2 + t ^ 2
  let F : ℝ → ℝ := fun θ => (S ^ 2 * u θ - (2 / 3) * S * u θ ^ 3 + u θ ^ 5 / 5) / (4 * r ^ 3 * t ^ 3)
  have hdF : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.cos θ ^ 2 * Real.sin θ / u θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun s => S ^ 2 * u s) (S ^ 2 * (r * t * Real.sin θ / u θ)) θ :=
      (hdu θ).const_mul (S ^ 2)
    have h2 : HasDerivAt (fun s => (2 / 3) * S * u s ^ 3) (2 * S * u θ ^ 2 * (r * t * Real.sin θ / u θ)) θ := by
      refine (((hdu θ).pow 3).const_mul ((2 / 3) * S)).congr_deriv ?_; ring
    have h3 : HasDerivAt (fun s => u s ^ 5 / 5) (u θ ^ 4 * (r * t * Real.sin θ / u θ)) θ := by
      refine (((hdu θ).pow 5).div_const 5).congr_deriv ?_; ring
    refine (((h1.sub h2).add h3).div_const (4 * r ^ 3 * t ^ 3)).congr_deriv ?_
    field_simp [hr.ne', ht.ne', (hupos θ).ne']
    simp only [S]
    rw [show u θ ^ 4 = (u θ ^ 2) ^ 2 by ring, husq θ]; ring
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * Real.sin θ / u θ) volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (((Real.continuous_cos.pow 2).mul Real.continuous_sin).continuousOn).div
      (Continuous.continuousOn (by fun_prop)) (fun θ _ => (hupos θ).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint]
  have hu0 : u 0 = |r - t| := by
    simp only [u, Real.cos_zero, mul_one]
    rw [show r ^ 2 + t ^ 2 - 2 * r * t = (r - t) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hupi : u Real.pi = r + t := by
    simp only [u, Real.cos_pi]
    rw [show r ^ 2 + t ^ 2 - 2 * r * t * -1 = (r + t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  simp only [F, S, hupi, hu0]
  rcases le_total r t with hrt | htr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrt), min_eq_left hrt, max_eq_right hrt]
    field_simp [hr.ne', ht.ne']; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr htr), min_eq_right htr, max_eq_left htr]
    field_simp [hr.ne', ht.ne']; ring

/-- Antiderivative of `t^n * exp(-b*t)` via telescoping finite sum. -/
noncomputable def expPolyAnti (n : ℕ) (b t : ℝ) : ℝ :=
  -((Nat.factorial n : ℝ) / b ^ (n + 1)) * Real.exp (-b * t) *
    ∑ j ∈ Finset.range (n + 1), (b * t) ^ j / (Nat.factorial j : ℝ)

lemma hasDerivAt_expPolyAnti (n : ℕ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (expPolyAnti n b) (t ^ n * Real.exp (-b * t)) t := by
  let P : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (n + 1), (b * s) ^ j / (Nat.factorial j : ℝ)
  have hP : HasDerivAt P (b * ∑ j ∈ Finset.range n, (b * t) ^ j / (Nat.factorial j : ℝ)) t := by
    have hterm : ∀ j ∈ Finset.range (n + 1),
        HasDerivAt (fun s => (b * s) ^ j / (Nat.factorial j : ℝ))
          (if j = 0 then 0 else b * (b * t) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) t := by
      intro j _
      cases j with
      | zero => simp [hasDerivAt_const]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : HasDerivAt (fun s => (b * s) ^ (k + 1)) ((k + 1 : ℝ) * (b * t) ^ k * b) t := by
          have hb_id : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
          simpa using hb_id.fun_pow (k + 1)
        refine (h1.div_const (Nat.factorial (k + 1) : ℝ)).congr_deriv ?_
        have hfac : (Nat.factorial (k + 1) : ℝ) = (k + 1 : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp [hfk, hk1]
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hexp : HasDerivAt (fun s => Real.exp (-b * s)) (-b * Real.exp (-b * t)) t := by
    have hd : HasDerivAt (fun s => -b * s) (-b) t := by simpa using (hasDerivAt_id t).const_mul (-b)
    simpa [mul_comm] using hd.exp
  have hmul : HasDerivAt (fun s => -((Nat.factorial n : ℝ) / b ^ (n + 1)) * (Real.exp (-b * s) * P s))
      (-((Nat.factorial n : ℝ) / b ^ (n + 1)) *
        (-b * Real.exp (-b * t) * P t + Real.exp (-b * t) * (b * ∑ j ∈ Finset.range n, (b * t) ^ j / (Nat.factorial j : ℝ)))) t :=
    (hexp.mul hP).const_mul (-((Nat.factorial n : ℝ) / b ^ (n + 1)))
  have hfn_eq : expPolyAnti n b = fun s => -((Nat.factorial n : ℝ) / b ^ (n + 1)) * (Real.exp (-b * s) * P s) := by
    ext s; simp only [expPolyAnti, P, mul_assoc]
  rw [hfn_eq]
  refine hmul.congr_deriv ?_
  have hdiff : P t - ∑ j ∈ Finset.range n, (b * t) ^ j / (Nat.factorial j : ℝ) =
      (b * t) ^ n / (Nat.factorial n : ℝ) := by
    simp only [P, Finset.sum_range_succ]; ring
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hbn : b ^ n ≠ 0 := pow_ne_zero n hb.ne'
  have hbn1 : b ^ (n + 1) = b ^ n * b := pow_succ b n
  calc -((Nat.factorial n : ℝ) / b ^ (n + 1)) *
        (-b * Real.exp (-b * t) * P t + Real.exp (-b * t) * (b * ∑ j ∈ Finset.range n, (b * t) ^ j / (Nat.factorial j : ℝ)))
      = ((Nat.factorial n : ℝ) / b ^ n) * Real.exp (-b * t) *
          (P t - ∑ j ∈ Finset.range n, (b * t) ^ j / (Nat.factorial j : ℝ)) := by
        rw [hbn1]; field_simp [hb.ne', hbn]; ring
    _ = ((Nat.factorial n : ℝ) / b ^ n) * Real.exp (-b * t) * ((b * t) ^ n / (Nat.factorial n : ℝ)) := by
        rw [hdiff]
    _ = t ^ n * Real.exp (-b * t) := by
        rw [mul_pow]; field_simp [hfn, hbn]

lemma integral_Ioo_pow_mul_exp (n : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    ∫ t in Ioo (0 : ℝ) r, t ^ n * Real.exp (-b * t) =
      ((Nat.factorial n : ℝ) / b ^ (n + 1)) *
        (1 - Real.exp (-b * r) * ∑ j ∈ Finset.range (n + 1), (b * r) ^ j / (Nat.factorial j : ℝ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
  have hint : IntervalIntegrable (fun t => t ^ n * Real.exp (-b * t)) volume 0 r :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_expPolyAnti n hb t) hint]
  simp only [expPolyAnti, mul_zero, Real.exp_zero, mul_one]
  have h0 : ∑ j ∈ Finset.range (n + 1), (0 : ℝ) ^ j / (Nat.factorial j : ℝ) = 1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [h0]; ring

lemma integral_Ioi_shift_pow_mul_exp (n : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    ∫ t in Ioi r, t ^ n * Real.exp (-b * t) =
      ((Nat.factorial n : ℝ) / b ^ (n + 1)) * Real.exp (-b * r) *
        ∑ j ∈ Finset.range (n + 1), (b * r) ^ j / (Nat.factorial j : ℝ) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-b * t)) (Ioi r) :=
    (integrableOn_pow_mul_exp n hb).mono_set (Ioi_subset_Ioi hr)
  have hlim : Tendsto (expPolyAnti n b) atTop (nhds 0) := by
    have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (n + 1),
        (b * t) ^ j * Real.exp (-(b * t)) / (Nat.factorial j : ℝ)) atTop (nhds 0) := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          Tendsto (fun t : ℝ => (b * t) ^ j * Real.exp (-(b * t)) / (Nat.factorial j : ℝ)) atTop (nhds 0) := by
        intro j _
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (Tendsto.const_mul_atTop hb tendsto_id)
        simpa [Function.comp_def] using h1.div_const (Nat.factorial j : ℝ)
      simpa using tendsto_finsetSum _ hterm
    have hmul := hsum.const_mul (-((Nat.factorial n : ℝ) / b ^ (n + 1)))
    simp only [mul_zero] at hmul
    refine hmul.congr fun t => ?_
    simp only [expPolyAnti, mul_assoc, Finset.mul_sum, neg_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := r) (m := 0)
    (f := expPolyAnti n b) (f' := fun t => t ^ n * Real.exp (-b * t))
    (by unfold expPolyAnti; fun_prop)
    (fun t _ => hasDerivAt_expPolyAnti n hb t) hint hlim
  simpa only [zero_sub, expPolyAnti, neg_mul, neg_neg] using h

/-- Explicit closed-form radial integrals `I_lower`, `I_upper`, and `G_val`. -/
noncomputable def I_upper_val (p q : ℕ) (a b : ℝ) : ℝ :=
  ((Nat.factorial q : ℝ) / b ^ (q + 1)) *
    ∑ j ∈ Finset.range (q + 1),
      (b ^ j / (Nat.factorial j : ℝ)) * ((Nat.factorial (p + j) : ℝ) / (a + b) ^ (p + j + 1))

noncomputable def I_lower_val (m n : ℕ) (a b : ℝ) : ℝ :=
  ((Nat.factorial n : ℝ) / b ^ (n + 1)) * ((Nat.factorial m : ℝ) / a ^ (m + 1)) -
    I_upper_val m n a b

noncomputable def G_val (k m1 m2 : ℕ) (a b : ℝ) : ℝ :=
  I_lower_val (m1 - k - 1) (m2 + k) a b + I_upper_val (m1 + k) (m2 - k - 1) a b

lemma integral_nested_lower (m n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-a * r) * (∫ t in Ioo (0 : ℝ) r, t ^ n * Real.exp (-b * t)) =
      I_lower_val m n a b := by
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ m * Real.exp (-a * r) * (∫ t in Ioo (0 : ℝ) r, t ^ n * Real.exp (-b * t)) =
      ((Nat.factorial n : ℝ) / b ^ (n + 1)) * (r ^ m * Real.exp (-a * r)) -
      ((Nat.factorial n : ℝ) / b ^ (n + 1)) *
        ∑ j ∈ Finset.range (n + 1), (b ^ j / (Nat.factorial j : ℝ)) * (r ^ (m + j) * Real.exp (-(a + b) * r)) := by
    intro r hr
    rw [integral_Ioo_pow_mul_exp n hb (Set.mem_Ioi.mp hr).le]
    have hexp : Real.exp (-a * r) * Real.exp (-b * r) = Real.exp (-(a + b) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (Nat.factorial n : ℝ) / b ^ (n + 1) *
          (b ^ j / (Nat.factorial j : ℝ) * (r ^ (m + j) * Real.exp (-(a + b) * r))) =
        r ^ m * Real.exp (-a * r) * ((Nat.factorial n : ℝ) / b ^ (n + 1) *
          (Real.exp (-b * r) * ((b * r) ^ j / (Nat.factorial j : ℝ)))) := by
      intro j _
      rw [mul_pow, pow_add, ← hexp]; ring
    have hsum_eq : ∑ j ∈ Finset.range (n + 1),
        (Nat.factorial n : ℝ) / b ^ (n + 1) *
          (b ^ j / (Nat.factorial j : ℝ) * (r ^ (m + j) * Real.exp (-(a + b) * r))) =
      r ^ m * Real.exp (-a * r) * ((Nat.factorial n : ℝ) / b ^ (n + 1) *
        (Real.exp (-b * r) * ∑ j ∈ Finset.range (n + 1), (b * r) ^ j / (Nat.factorial j : ℝ))) := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    calc r ^ m * Real.exp (-a * r) *
          ((Nat.factorial n : ℝ) / b ^ (n + 1) *
            (1 - Real.exp (-b * r) * ∑ j ∈ Finset.range (n + 1), (b * r) ^ j / (Nat.factorial j : ℝ)))
        = (Nat.factorial n : ℝ) / b ^ (n + 1) * (r ^ m * Real.exp (-a * r)) -
          r ^ m * Real.exp (-a * r) * ((Nat.factorial n : ℝ) / b ^ (n + 1) *
            (Real.exp (-b * r) * ∑ j ∈ Finset.range (n + 1), (b * r) ^ j / (Nat.factorial j : ℝ))) := by ring
      _ = (Nat.factorial n : ℝ) / b ^ (n + 1) * (r ^ m * Real.exp (-a * r)) -
          ∑ j ∈ Finset.range (n + 1),
            (Nat.factorial n : ℝ) / b ^ (n + 1) *
              (b ^ j / (Nat.factorial j : ℝ) * (r ^ (m + j) * Real.exp (-(a + b) * r))) := by rw [← hsum_eq]
      _ = (Nat.factorial n : ℝ) / b ^ (n + 1) * (r ^ m * Real.exp (-a * r)) -
          (Nat.factorial n : ℝ) / b ^ (n + 1) *
            ∑ j ∈ Finset.range (n + 1), b ^ j / (Nat.factorial j : ℝ) * (r ^ (m + j) * Real.exp (-(a + b) * r)) := by
          rw [Finset.mul_sum]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have h1 : IntegrableOn (fun r : ℝ => ((Nat.factorial n : ℝ) / b ^ (n + 1)) * (r ^ m * Real.exp (-a * r))) (Ioi 0) :=
    (integrableOn_pow_mul_exp m ha).const_mul _
  have h2 : IntegrableOn (fun r : ℝ => ((Nat.factorial n : ℝ) / b ^ (n + 1)) *
      ∑ j ∈ Finset.range (n + 1), (b ^ j / (Nat.factorial j : ℝ)) * (r ^ (m + j) * Real.exp (-(a + b) * r))) (Ioi 0) :=
    (integrable_finsetSum _ fun j _ => (integrableOn_pow_mul_exp (m + j) (add_pos ha hb)).const_mul _).const_mul _
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_Ioi_pow_mul_exp m ha,
      integral_finsetSum _ fun j _ => (integrableOn_pow_mul_exp (m + j) (add_pos ha hb)).const_mul _]
  simp_rw [integral_const_mul, integral_Ioi_pow_mul_exp _ (add_pos ha hb)]
  rfl

lemma integral_nested_upper (p q : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r ^ p * Real.exp (-a * r) * (∫ t in Ioi r, t ^ q * Real.exp (-b * t)) =
      I_upper_val p q a b := by
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ p * Real.exp (-a * r) * (∫ t in Ioi r, t ^ q * Real.exp (-b * t)) =
      ((Nat.factorial q : ℝ) / b ^ (q + 1)) *
        ∑ j ∈ Finset.range (q + 1), (b ^ j / (Nat.factorial j : ℝ)) * (r ^ (p + j) * Real.exp (-(a + b) * r)) := by
    intro r hr
    rw [integral_Ioi_shift_pow_mul_exp q hb (Set.mem_Ioi.mp hr).le]
    have hexp : Real.exp (-a * r) * Real.exp (-b * r) = Real.exp (-(a + b) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, pow_add, ← hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_finsetSum _ fun j _ => (integrableOn_pow_mul_exp (p + j) (add_pos ha hb)).const_mul _]
  simp_rw [integral_const_mul, integral_Ioi_pow_mul_exp _ (add_pos ha hb)]
  rfl

/-- Splitting `Ioi 0` at `r > 0` up to the null singleton `{r}`. -/
lemma Ioi_ae_eq_Ioo_union_Ioi {r : ℝ} (hr : 0 < r) :
    (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 r ∪ Ioi r : Set ℝ) := by
  have h1 : (Ioi (0 : ℝ) : Set ℝ) = (Ioo 0 r ∪ Ioi r) ∪ {r} := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · intro ht; rcases lt_trichotomy t r with h | rfl | h
      · exact Or.inl (Or.inl ⟨ht, h⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
    · rintro ((⟨ht, _⟩ | ht) | rfl) <;> linarith
  rw [h1]
  have hnull : ({r} : Set ℝ) =ᵐ[volume] (∅ : Set ℝ) := by
    rw [ae_eq_empty, Real.volume_singleton]
  exact union_ae_eq_left_of_ae_eq_empty hnull

/-- Exact evaluation of the inner radial integral `∫_{t>0} t^m2 * (min r t^k / max r t^(k+1)) * exp(-b*t)`. -/
lemma integral_Ioi_min_max_eval (k m2 : ℕ) (hm2 : k + 1 ≤ m2) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t) =
      (1 / r ^ (k + 1)) * (∫ t in Ioo (0 : ℝ) r, t ^ (m2 + k) * Real.exp (-b * t)) +
      r ^ k * (∫ t in Ioi r, t ^ (m2 - k - 1) * Real.exp (-b * t)) := by
  have hlo_base : IntegrableOn (fun t : ℝ => (1 / r ^ (k + 1)) * (t ^ (m2 + k) * Real.exp (-b * t))) (Ioo 0 r) :=
    ((integrableOn_pow_mul_exp (m2 + k) hb).mono_set Ioo_subset_Ioi_self).const_mul _
  have hint_lo : IntegrableOn (fun t : ℝ => t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t)) (Ioo 0 r) :=
    IntegrableOn.congr_fun hlo_base (fun t ht => by
      rw [min_eq_right ht.2.le, max_eq_left ht.2.le, pow_add]; ring) measurableSet_Ioo
  have hhi_base : IntegrableOn (fun t : ℝ => r ^ k * (t ^ (m2 - k - 1) * Real.exp (-b * t))) (Ioi r) :=
    ((integrableOn_pow_mul_exp (m2 - k - 1) hb).mono_set (Ioi_subset_Ioi hr.le)).const_mul _
  have hint_hi : IntegrableOn (fun t : ℝ => t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t)) (Ioi r) :=
    IntegrableOn.congr_fun hhi_base (fun t ht => by
      have ht0 : 0 < t := lt_trans hr ht
      rw [min_eq_left (Set.mem_Ioi.mp ht).le, max_eq_right (Set.mem_Ioi.mp ht).le]
      have hpow : t ^ m2 = t ^ (m2 - k - 1) * t ^ (k + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [ht0.ne']) measurableSet_Ioi
  have hdisj : Disjoint (Ioo (0 : ℝ) r) (Ioi r) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2.le ht2
  rw [setIntegral_congr_set (Ioi_ae_eq_Ioo_union_Ioi hr),
      setIntegral_union hdisj measurableSet_Ioi hint_lo hint_hi]
  congr 1
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [min_eq_right ht.2.le, max_eq_left ht.2.le, pow_add]; ring
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans hr ht
    rw [min_eq_left (Set.mem_Ioi.mp ht).le, max_eq_right (Set.mem_Ioi.mp ht).le]
    have hpow : t ^ m2 = t ^ (m2 - k - 1) * t ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [ht0.ne']

/-- Closed-form expression of the inner radial integral as an explicit measurable function of `r > 0`. -/
noncomputable def innerRadClosed (k m2 : ℕ) (b r : ℝ) : ℝ :=
  (1 / r ^ (k + 1)) * (((Nat.factorial (m2 + k) : ℝ) / b ^ (m2 + k + 1)) *
    (1 - Real.exp (-b * r) * ∑ j ∈ Finset.range (m2 + k + 1), (b * r) ^ j / (Nat.factorial j : ℝ))) +
  r ^ k * (((Nat.factorial (m2 - k - 1) : ℝ) / b ^ (m2 - k - 1 + 1)) * Real.exp (-b * r) *
    ∑ j ∈ Finset.range (m2 - k - 1 + 1), (b * r) ^ j / (Nat.factorial j : ℝ))

lemma integral_Ioi_min_max_closed (k m2 : ℕ) (hm2 : k + 1 ≤ m2) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t) =
      innerRadClosed k m2 b r := by
  rw [integral_Ioi_min_max_eval k m2 hm2 hb hr,
      integral_Ioo_pow_mul_exp (m2 + k) hb hr.le,
      integral_Ioi_shift_pow_mul_exp (m2 - k - 1) hb hr.le]
  rfl

lemma measurable_innerRadClosed (k m2 : ℕ) (b : ℝ) : Measurable (innerRadClosed k m2 b) := by
  unfold innerRadClosed
  have h1 : Measurable fun r : ℝ => (1 : ℝ) / r ^ (k + 1) := measurable_const.div (measurable_id.pow_const (k + 1))
  have h2 : Continuous fun r : ℝ => ((Nat.factorial (m2 + k) : ℝ) / b ^ (m2 + k + 1)) *
      (1 - Real.exp (-b * r) * ∑ j ∈ Finset.range (m2 + k + 1), (b * r) ^ j / (Nat.factorial j : ℝ)) := by fun_prop
  have h3 : Continuous fun r : ℝ => r ^ k * (((Nat.factorial (m2 - k - 1) : ℝ) / b ^ (m2 - k - 1 + 1)) *
      Real.exp (-b * r) * ∑ j ∈ Finset.range (m2 - k - 1 + 1), (b * r) ^ j / (Nat.factorial j : ℝ)) := by fun_prop
  exact (h1.mul h2.measurable).add h3.measurable

lemma integral_Ioi_min_max_bounds (k m2 : ℕ) (hm2 : k + 1 ≤ m2) {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    0 ≤ ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t) ∧
    ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t) ≤
      (Nat.factorial (m2 - 1) : ℝ) / b ^ m2 := by
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hmn : 0 ≤ min r t := le_min hr ht0.le
      have hmx : 0 < max r t := lt_of_lt_of_le ht0 (le_max_right _ _)
      positivity
  refine ⟨hnn, ?_⟩
  have hrhs : (Nat.factorial (m2 - 1) : ℝ) / b ^ m2 = ∫ t in Ioi (0 : ℝ), t ^ (m2 - 1) * Real.exp (-b * t) := by
    rw [integral_Ioi_pow_mul_exp (m2 - 1) hb, show m2 - 1 + 1 = m2 by omega]
  rw [hrhs]
  have hdom : ∀ t ∈ Ioi (0 : ℝ),
      t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t) ≤ t ^ (m2 - 1) * Real.exp (-b * t) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hmn : 0 ≤ min r t := le_min hr ht0.le
    have hmx : 0 < max r t := lt_of_lt_of_le ht0 (le_max_right _ _)
    have hfrac : min r t ^ k / max r t ^ (k + 1) ≤ 1 / t := by
      rw [div_le_div_iff₀ (pow_pos hmx (k + 1)) ht0, one_mul, pow_succ]
      have h1 : min r t ^ k ≤ max r t ^ k := pow_le_pow_left₀ hmn min_le_max k
      have h2 : t ≤ max r t := le_max_right _ _
      exact mul_le_mul h1 h2 ht0.le (pow_nonneg hmx.le k)
    have hpow : t ^ m2 = t ^ (m2 - 1) * t := by rw [← pow_succ]; congr 1; omega
    calc t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t)
        ≤ t ^ m2 * (1 / t) * Real.exp (-b * t) := by gcongr
      _ = t ^ (m2 - 1) * Real.exp (-b * t) := by rw [hpow]; field_simp [ht0.ne']
  refine setIntegral_mono_on ?_ (integrableOn_pow_mul_exp (m2 - 1) hb) measurableSet_Ioi hdom
  refine (integrableOn_pow_mul_exp (m2 - 1) hb).mono' ?_ ?_
  · exact (((Continuous.measurable (by fun_prop)).mul
      (((continuous_const.min continuous_id).measurable.pow_const k).div
        ((continuous_const.max continuous_id).measurable.pow_const (k + 1)))).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hmn : 0 ≤ min r t := le_min hr ht0.le
    have hmx : 0 < max r t := lt_of_lt_of_le ht0 (le_max_right _ _)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom t ht

lemma integral_radial_pair (k m1 m2 : ℕ) (hm1 : k + 1 ≤ m1) (hm2 : k + 1 ≤ m2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r ^ m1 * Real.exp (-a * r) *
      (∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t)) =
      G_val k m1 m2 a b := by
  have hsplit : ∀ r ∈ Ioi (0 : ℝ),
      r ^ m1 * Real.exp (-a * r) *
        (∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ k / max r t ^ (k + 1)) * Real.exp (-b * t)) =
      r ^ (m1 - k - 1) * Real.exp (-a * r) * (∫ t in Ioo (0 : ℝ) r, t ^ (m2 + k) * Real.exp (-b * t)) +
      r ^ (m1 + k) * Real.exp (-a * r) * (∫ t in Ioi r, t ^ (m2 - k - 1) * Real.exp (-b * t)) := by
    intro r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    rw [integral_Ioi_min_max_eval k m2 hm2 hb hr0, mul_add]
    have hrm1 : r ^ m1 = r ^ (m1 - k - 1) * r ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    have hrk : r ^ m1 * r ^ k = r ^ (m1 + k) := by rw [← pow_add]
    congr 1
    · rw [hrm1]; field_simp [hr0.ne']
    · rw [← hrk]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  have hint1 : IntegrableOn (fun r : ℝ => r ^ (m1 - k - 1) * Real.exp (-a * r) *
      (∫ t in Ioo (0 : ℝ) r, t ^ (m2 + k) * Real.exp (-b * t))) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ (m1 - k - 1) * Real.exp (-a * r) *
        (∫ t in Ioo (0 : ℝ) r, t ^ (m2 + k) * Real.exp (-b * t))) (volume.restrict (Ioi 0)) := by
      refine AEStronglyMeasurable.congr (f := fun r => r ^ (m1 - k - 1) * Real.exp (-a * r) *
          (((Nat.factorial (m2 + k) : ℝ) / b ^ (m2 + k + 1)) *
            (1 - Real.exp (-b * r) * ∑ j ∈ Finset.range (m2 + k + 1), (b * r) ^ j / (Nat.factorial j : ℝ))))
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [integral_Ioo_pow_mul_exp (m2 + k) hb (Set.mem_Ioi.mp hr).le]
    refine ((integrableOn_pow_mul_exp (m1 - k - 1) ha).const_mul ((Nat.factorial (m2 + k) : ℝ) / b ^ (m2 + k + 1))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hi_nonneg : 0 ≤ ∫ t in Ioo (0 : ℝ) r, t ^ (m2 + k) * Real.exp (-b * t) :=
      setIntegral_nonneg measurableSet_Ioo fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
    have hi_le : ∫ t in Ioo (0 : ℝ) r, t ^ (m2 + k) * Real.exp (-b * t) ≤
        (Nat.factorial (m2 + k) : ℝ) / b ^ (m2 + k + 1) := by
      rw [← integral_Ioi_pow_mul_exp (m2 + k) hb]
      exact setIntegral_mono_set (integrableOn_pow_mul_exp (m2 + k) hb)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
        (Eventually.of_forall Ioo_subset_Ioi_self)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le) hi_nonneg)]
    nlinarith [mul_nonneg (pow_nonneg hr0.le (m1 - k - 1)) (Real.exp_pos (-a * r)).le]
  have hint2 : IntegrableOn (fun r : ℝ => r ^ (m1 + k) * Real.exp (-a * r) *
      (∫ t in Ioi r, t ^ (m2 - k - 1) * Real.exp (-b * t))) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ (m1 + k) * Real.exp (-a * r) *
        (∫ t in Ioi r, t ^ (m2 - k - 1) * Real.exp (-b * t))) (volume.restrict (Ioi 0)) := by
      refine AEStronglyMeasurable.congr (f := fun r => r ^ (m1 + k) * Real.exp (-a * r) *
          (((Nat.factorial (m2 - k - 1) : ℝ) / b ^ (m2 - k - 1 + 1)) * Real.exp (-b * r) *
            ∑ j ∈ Finset.range (m2 - k - 1 + 1), (b * r) ^ j / (Nat.factorial j : ℝ)))
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [integral_Ioi_shift_pow_mul_exp (m2 - k - 1) hb (Set.mem_Ioi.mp hr).le]
    refine ((integrableOn_pow_mul_exp (m1 + k) ha).const_mul ((Nat.factorial (m2 - k - 1) : ℝ) / b ^ (m2 - k - 1 + 1))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hi_nonneg : 0 ≤ ∫ t in Ioi r, t ^ (m2 - k - 1) * Real.exp (-b * t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg (lt_trans hr0 ht).le _) (Real.exp_pos _).le
    have hi_le : ∫ t in Ioi r, t ^ (m2 - k - 1) * Real.exp (-b * t) ≤
        (Nat.factorial (m2 - k - 1) : ℝ) / b ^ (m2 - k - 1 + 1) := by
      rw [← integral_Ioi_pow_mul_exp (m2 - k - 1) hb]
      exact setIntegral_mono_set (integrableOn_pow_mul_exp (m2 - k - 1) hb)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
        (Eventually.of_forall (Ioi_subset_Ioi hr0.le))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le) hi_nonneg)]
    nlinarith [mul_nonneg (pow_nonneg hr0.le (m1 + k)) (Real.exp_pos (-a * r)).le]
  rw [integral_add hint1 hint2, integral_nested_lower _ _ ha hb, integral_nested_upper _ _ ha hb]
  rfl

/-- Integrability of `‖y‖^k * exp(-b*‖y‖) / dist x y` over `y : E3` (for fixed `x : E3`, `b > 0`). -/
lemma integrable_coulomb_y (k : ℕ) {b : ℝ} (hb : 0 < b) (x : E3) :
    Integrable (fun y : E3 => ‖y‖ ^ k * Real.exp (-b * ‖y‖) / dist x y) := by
  have h1 : Integrable (fun y : E3 => ‖y - x‖⁻¹ * Real.exp (-b * ‖y - x‖)) := by
    have h := (integrable_E3_inv_norm_mul_exp hb).comp_sub_right x
    simpa [Function.comp_def] using h
  set M := (‖x‖ + 1) ^ k
  have hdom : Integrable (fun y : E3 => (M * Real.exp b) * (‖y - x‖⁻¹ * Real.exp (-b * ‖y - x‖)) +
      ‖y‖ ^ k * Real.exp (-b * ‖y‖)) :=
    (h1.const_mul _).add (integrable_E3_norm_pow_mul_exp k hb)
  have hmeas : AEStronglyMeasurable (fun y : E3 => ‖y‖ ^ k * Real.exp (-b * ‖y‖) / dist x y) volume :=
    ((Continuous.measurable (by fun_prop : Continuous fun y : E3 => ‖y‖ ^ k * Real.exp (-b * ‖y‖))).div
      (continuous_const.dist continuous_id).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) k) (Real.exp_pos _).le) dist_nonneg)]
  by_cases hd : dist x y ≤ 1
  · have hyx : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
    have hyn : ‖y‖ ≤ ‖x‖ + 1 := by
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + ‖x‖ := by linarith [hyx]
        _ = ‖x‖ + 1 := by ring
    have hpow : ‖y‖ ^ k ≤ M := pow_le_pow_left₀ (norm_nonneg y) hyn k
    have hexp1 : Real.exp (-b * ‖y‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])
    have hexp2 : 1 ≤ Real.exp b * Real.exp (-b * ‖y - x‖) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hyx])
    have hnum : ‖y‖ ^ k * Real.exp (-b * ‖y‖) ≤ M * (Real.exp b * Real.exp (-b * ‖y - x‖)) := by
      calc ‖y‖ ^ k * Real.exp (-b * ‖y‖) ≤ M * 1 := by nlinarith [pow_nonneg (norm_nonneg y) k, Real.exp_pos (-b * ‖y‖)]
        _ ≤ M * (Real.exp b * Real.exp (-b * ‖y - x‖)) := by nlinarith [pow_nonneg (by linarith [norm_nonneg x] : 0 ≤ ‖x‖ + 1) k]
    have hinv : ‖y‖ ^ k * Real.exp (-b * ‖y‖) / dist x y ≤ M * Real.exp b * (‖y - x‖⁻¹ * Real.exp (-b * ‖y - x‖)) := by
      rw [div_eq_mul_inv, ← hyx]
      have hpos_i : 0 ≤ ‖y - x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      calc ‖y‖ ^ k * Real.exp (-b * ‖y‖) * ‖y - x‖⁻¹
          ≤ M * (Real.exp b * Real.exp (-b * ‖y - x‖)) * ‖y - x‖⁻¹ := mul_le_mul_of_nonneg_right hnum hpos_i
        _ = M * Real.exp b * (‖y - x‖⁻¹ * Real.exp (-b * ‖y - x‖)) := by ring
    linarith [mul_nonneg (pow_nonneg (norm_nonneg y) k) (Real.exp_pos (-b * ‖y‖)).le]
  · have hd1 : 1 < dist x y := not_le.mp hd
    have hle : ‖y‖ ^ k * Real.exp (-b * ‖y‖) / dist x y ≤ ‖y‖ ^ k * Real.exp (-b * ‖y‖) :=
      div_le_self (mul_nonneg (pow_nonneg (norm_nonneg y) k) (Real.exp_pos _).le) hd1.le
    have hnonneg : 0 ≤ M * Real.exp b * (‖y - x‖⁻¹ * Real.exp (-b * ‖y - x‖)) := by positivity
    linarith

lemma norm_sub_ez_sph (r t θ φ : ℝ) :
    ‖r • ez - sph !₂[t, θ, φ]‖ = Real.sqrt (r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ) := by
  have hsq : ‖r • ez - sph !₂[t, θ, φ]‖ ^ 2 = r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := by
    rw [norm_sq_E3]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ez, sph,
      PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_sub, mul_one]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    calc (-(t * Real.sin θ * Real.cos φ)) ^ 2 + (-(t * Real.sin θ * Real.sin φ)) ^ 2 + (r - t * Real.cos θ) ^ 2
        = (t * Real.sin θ) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + r ^ 2 - 2 * r * t * Real.cos θ + t ^ 2 * Real.cos θ ^ 2 := by ring
      _ = r ^ 2 + t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * r * t * Real.cos θ := by rw [h2]; ring
      _ = r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ := by rw [h1, mul_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Inner 3D Coulomb integral for `k = 0`: `∫ y, ‖y‖^(m2-2) exp(-b‖y‖) / dist x y`. -/
lemma inner_coulomb_0 (m2 : ℕ) (hm2 : 2 ≤ m2) {b : ℝ} (hb : 0 < b) {x : E3} (hx : x ≠ 0) :
    ∫ y : E3, ‖y‖ ^ (m2 - 2) * Real.exp (-b * ‖y‖) / dist x y =
      4 * Real.pi * ∫ t in Ioi (0 : ℝ), t ^ m2 * (1 / max ‖x‖ t) * Real.exp (-b * t) := by
  have hmp : MeasurePreserving (rotToDir x hx).toHomeomorph.toMeasurableEquiv volume volume :=
    (rotToDir x hx).measurePreserving
  rw [← hmp.integral_comp' (g := fun y : E3 => ‖y‖ ^ (m2 - 2) * Real.exp (-b * ‖y‖) / dist x y)]
  have hrot : (fun y : E3 => ‖(rotToDir x hx).toHomeomorph.toMeasurableEquiv y‖ ^ (m2 - 2) *
      Real.exp (-b * ‖(rotToDir x hx).toHomeomorph.toMeasurableEquiv y‖) /
      dist x ((rotToDir x hx).toHomeomorph.toMeasurableEquiv y)) =
      fun y => ‖y‖ ^ (m2 - 2) * Real.exp (-b * ‖y‖) / ‖‖x‖ • ez - y‖ := by
    ext y
    change ‖rotToDir x hx y‖ ^ (m2 - 2) * Real.exp (-b * ‖rotToDir x hx y‖) / dist x (rotToDir x hx y) = _
    rw [(rotToDir x hx).norm_map, dist_rotToDir x hx y]
  have hint : Integrable (fun y : E3 => ‖y‖ ^ (m2 - 2) * Real.exp (-b * ‖y‖) / ‖‖x‖ • ez - y‖) := by
    rw [← hrot]
    exact hmp.integrable_comp_of_integrable (integrable_coulomb_y (m2 - 2) hb x)
  rw [hrot, integral_E3_spherical _ hint]
  have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hae_t : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (t ^ 2 * Real.sin θ) • (‖sph !₂[t, θ, φ]‖ ^ (m2 - 2) * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
          ‖‖x‖ • ez - sph !₂[t, θ, φ]‖)) =
      4 * Real.pi * (t ^ m2 * (1 / max ‖x‖ t) * Real.exp (-b * t)) := by
    have hne_ae : ∀ᵐ t : ℝ, t ≠ ‖x‖ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne_ae] with t ht hne
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hφ : ∀ θ : ℝ,
        (∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
          (t ^ 2 * Real.sin θ) • (‖sph !₂[t, θ, φ]‖ ^ (m2 - 2) * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
            ‖‖x‖ • ez - sph !₂[t, θ, φ]‖)) =
        (2 * Real.pi * (t ^ m2 * Real.exp (-b * t))) *
          (Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by
      intro θ
      have hcon : ∀ φ : ℝ,
          (t ^ 2 * Real.sin θ) • (‖sph !₂[t, θ, φ]‖ ^ (m2 - 2) * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
            ‖‖x‖ • ez - sph !₂[t, θ, φ]‖) =
          (t ^ m2 * Real.exp (-b * t)) * (Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by
        intro φ
        rw [norm_sph !₂[t, θ, φ] (by simpa using ht0.le), norm_sub_ez_sph ‖x‖ t θ φ]
        simp only [smul_eq_mul, Matrix.cons_val_zero]
        have htm : t ^ 2 * t ^ (m2 - 2) = t ^ m2 := by rw [← pow_add]; congr 1; omega
        calc t ^ 2 * Real.sin θ * (t ^ (m2 - 2) * Real.exp (-b * t) / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ))
            = (t ^ 2 * t ^ (m2 - 2)) * Real.exp (-b * t) * (Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by ring
          _ = t ^ m2 * Real.exp (-b * t) * (Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by rw [htm]
      simp_rw [hcon, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0), sub_zero]; ring
    simp_rw [hφ]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        shell_integral_0 hrpos ht0 hne.symm]
    ring
  rw [integral_congr_ae hae_t, integral_const_mul]

/-- Inner 3D Coulomb integral for `k = 1`: `∫ y, (inner ℝ x y) * exp(-b‖y‖) / dist x y`. -/
lemma inner_coulomb_1 {b : ℝ} (hb : 0 < b) {x : E3} (hx : x ≠ 0) :
    ∫ y : E3, inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y =
      (4 * Real.pi / 3) * ‖x‖ * ∫ t in Ioi (0 : ℝ), t ^ 3 * (min ‖x‖ t / max ‖x‖ t ^ 2) * Real.exp (-b * t) := by
  have hmp : MeasurePreserving (rotToDir x hx).toHomeomorph.toMeasurableEquiv volume volume :=
    (rotToDir x hx).measurePreserving
  rw [← hmp.integral_comp' (g := fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y)]
  have hrot : (fun y : E3 => inner ℝ x ((rotToDir x hx).toHomeomorph.toMeasurableEquiv y) *
      Real.exp (-b * ‖(rotToDir x hx).toHomeomorph.toMeasurableEquiv y‖) /
      dist x ((rotToDir x hx).toHomeomorph.toMeasurableEquiv y)) =
      fun y => (‖x‖ * y 2) * Real.exp (-b * ‖y‖) / ‖‖x‖ • ez - y‖ := by
    ext y
    change inner ℝ x (rotToDir x hx y) * Real.exp (-b * ‖rotToDir x hx y‖) / dist x (rotToDir x hx y) = _
    rw [(rotToDir x hx).norm_map, dist_rotToDir x hx y, inner_rotToDir x hx y]
  have hint_orig : Integrable (fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y) := by
    have hmeas : AEStronglyMeasurable (fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y) volume :=
      ((Continuous.measurable (by fun_prop : Continuous fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖))).div
        (continuous_const.dist continuous_id).measurable).aestronglyMeasurable
    refine ((integrable_coulomb_y 1 hb x).const_mul ‖x‖).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [norm_div, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg dist_nonneg]
    have hcs : ‖inner ℝ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
    calc ‖inner ℝ x y‖ * Real.exp (-b * ‖y‖) / dist x y
        ≤ (‖x‖ * ‖y‖) * Real.exp (-b * ‖y‖) / dist x y := by gcongr
      _ = ‖x‖ * (‖y‖ ^ 1 * Real.exp (-b * ‖y‖) / dist x y) := by rw [pow_one]; ring
  have hint : Integrable (fun y : E3 => (‖x‖ * y 2) * Real.exp (-b * ‖y‖) / ‖‖x‖ • ez - y‖) := by
    rw [← hrot]
    exact hmp.integrable_comp_of_integrable hint_orig
  rw [hrot, integral_E3_spherical _ hint]
  have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hae_t : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (t ^ 2 * Real.sin θ) • ((‖x‖ * sph !₂[t, θ, φ] 2) * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
          ‖‖x‖ • ez - sph !₂[t, θ, φ]‖)) =
      (4 * Real.pi / 3) * ‖x‖ * (t ^ 3 * (min ‖x‖ t / max ‖x‖ t ^ 2) * Real.exp (-b * t)) := by
    have hne_ae : ∀ᵐ t : ℝ, t ≠ ‖x‖ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne_ae] with t ht hne
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hφ : ∀ θ : ℝ,
        (∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
          (t ^ 2 * Real.sin θ) • ((‖x‖ * sph !₂[t, θ, φ] 2) * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
            ‖‖x‖ • ez - sph !₂[t, θ, φ]‖)) =
        (2 * Real.pi * ‖x‖ * t ^ 3 * Real.exp (-b * t)) *
          (Real.cos θ * Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by
      intro θ
      have hcon : ∀ φ : ℝ,
          (t ^ 2 * Real.sin θ) • ((‖x‖ * sph !₂[t, θ, φ] 2) * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
            ‖‖x‖ • ez - sph !₂[t, θ, φ]‖) =
          (‖x‖ * t ^ 3 * Real.exp (-b * t)) * (Real.cos θ * Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by
        intro φ
        rw [norm_sph !₂[t, θ, φ] (by simpa using ht0.le), norm_sub_ez_sph ‖x‖ t θ φ]
        simp only [smul_eq_mul, sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      simp_rw [hcon, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0), sub_zero]; ring
    simp_rw [hφ]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        shell_integral_1 hrpos ht0 hne.symm]
    ring
  rw [integral_congr_ae hae_t, integral_const_mul]

/-- Inner 3D Coulomb integral for `k = 2`: `∫ y, (inner ℝ x y)² * exp(-b‖y‖) / dist x y`. -/
lemma inner_coulomb_2 {b : ℝ} (hb : 0 < b) {x : E3} (hx : x ≠ 0) :
    ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y =
      2 * Real.pi * ‖x‖ ^ 2 * ∫ t in Ioi (0 : ℝ),
        t ^ 4 * ((2 / 3) / max ‖x‖ t + (4 / 15) * (min ‖x‖ t) ^ 2 / (max ‖x‖ t) ^ 3) * Real.exp (-b * t) := by
  have hmp : MeasurePreserving (rotToDir x hx).toHomeomorph.toMeasurableEquiv volume volume :=
    (rotToDir x hx).measurePreserving
  rw [← hmp.integral_comp' (g := fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y)]
  have hrot : (fun y : E3 => (inner ℝ x ((rotToDir x hx).toHomeomorph.toMeasurableEquiv y)) ^ 2 *
      Real.exp (-b * ‖(rotToDir x hx).toHomeomorph.toMeasurableEquiv y‖) /
      dist x ((rotToDir x hx).toHomeomorph.toMeasurableEquiv y)) =
      fun y => (‖x‖ * y 2) ^ 2 * Real.exp (-b * ‖y‖) / ‖‖x‖ • ez - y‖ := by
    ext y
    change (inner ℝ x (rotToDir x hx y)) ^ 2 * Real.exp (-b * ‖rotToDir x hx y‖) / dist x (rotToDir x hx y) = _
    rw [(rotToDir x hx).norm_map, dist_rotToDir x hx y, inner_rotToDir x hx y]
  have hint_orig : Integrable (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by
    have hmeas : AEStronglyMeasurable (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) volume :=
      ((Continuous.measurable (by fun_prop : Continuous fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖))).div
        (continuous_const.dist continuous_id).measurable).aestronglyMeasurable
    refine ((integrable_coulomb_y 2 hb x).const_mul (‖x‖ ^ 2)).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) dist_nonneg)]
    have hcs : (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y
      rw [← sq_abs (inner ℝ x y)]; nlinarith [abs_nonneg (inner ℝ x y), norm_nonneg x, norm_nonneg y]
    calc (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y
        ≤ (‖x‖ ^ 2 * ‖y‖ ^ 2) * Real.exp (-b * ‖y‖) / dist x y := by gcongr
      _ = ‖x‖ ^ 2 * (‖y‖ ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by ring
  have hint : Integrable (fun y : E3 => (‖x‖ * y 2) ^ 2 * Real.exp (-b * ‖y‖) / ‖‖x‖ • ez - y‖) := by
    rw [← hrot]
    exact hmp.integrable_comp_of_integrable hint_orig
  rw [hrot, integral_E3_spherical _ hint]
  have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hae_t : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (t ^ 2 * Real.sin θ) • ((‖x‖ * sph !₂[t, θ, φ] 2) ^ 2 * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
          ‖‖x‖ • ez - sph !₂[t, θ, φ]‖)) =
      2 * Real.pi * ‖x‖ ^ 2 * (t ^ 4 * ((2 / 3) / max ‖x‖ t + (4 / 15) * (min ‖x‖ t) ^ 2 / (max ‖x‖ t) ^ 3) * Real.exp (-b * t)) := by
    have hne_ae : ∀ᵐ t : ℝ, t ≠ ‖x‖ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne_ae] with t ht hne
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hφ : ∀ θ : ℝ,
        (∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
          (t ^ 2 * Real.sin θ) • ((‖x‖ * sph !₂[t, θ, φ] 2) ^ 2 * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
            ‖‖x‖ • ez - sph !₂[t, θ, φ]‖)) =
        (2 * Real.pi * ‖x‖ ^ 2 * t ^ 4 * Real.exp (-b * t)) *
          (Real.cos θ ^ 2 * Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by
      intro θ
      have hcon : ∀ φ : ℝ,
          (t ^ 2 * Real.sin θ) • ((‖x‖ * sph !₂[t, θ, φ] 2) ^ 2 * Real.exp (-b * ‖sph !₂[t, θ, φ]‖) /
            ‖‖x‖ • ez - sph !₂[t, θ, φ]‖) =
          (‖x‖ ^ 2 * t ^ 4 * Real.exp (-b * t)) * (Real.cos θ ^ 2 * Real.sin θ / Real.sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * ‖x‖ * t * Real.cos θ)) := by
        intro φ
        rw [norm_sph !₂[t, θ, φ] (by simpa using ht0.le), norm_sub_ez_sph ‖x‖ t θ φ]
        simp only [smul_eq_mul, sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      simp_rw [hcon, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0), sub_zero]; ring
    simp_rw [hφ]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        shell_integral_2 hrpos ht0 hne.symm]
    ring
  rw [integral_congr_ae hae_t, integral_const_mul]

/-- Integrability of the outer radial product on `E3`. -/
lemma integrable_E3_radial_min_max (k m1 m2 : ℕ) (hm1 : 2 ≤ m1) (hm2 : k + 1 ≤ m2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => ‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖) *
      ∫ t in Ioi (0 : ℝ), t ^ m2 * (min ‖x‖ t ^ k / max ‖x‖ t ^ (k + 1)) * Real.exp (-b * t)) := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖) *
      ∫ t in Ioi (0 : ℝ), t ^ m2 * (min ‖x‖ t ^ k / max ‖x‖ t ^ (k + 1)) * Real.exp (-b * t)) volume := by
    have hcon : (fun x : E3 => ‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖) * innerRadClosed k m2 b ‖x‖) =ᵐ[volume]
        fun x => ‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖) *
          ∫ t in Ioi (0 : ℝ), t ^ m2 * (min ‖x‖ t ^ k / max ‖x‖ t ^ (k + 1)) * Real.exp (-b * t) := by
      have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      rw [integral_Ioi_min_max_closed k m2 hm2 hb (norm_pos_iff.mpr hx)]
    refine AEStronglyMeasurable.congr ?_ hcon
    exact ((Continuous.measurable (by fun_prop : Continuous fun x : E3 => ‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖))).mul
      ((measurable_innerRadClosed k m2 b).comp continuous_norm.measurable)).aestronglyMeasurable
  refine ((integrable_E3_norm_pow_mul_exp (m1 - 2) ha).const_mul ((Nat.factorial (m2 - 1) : ℝ) / b ^ m2)).mono' hmeas
    (Eventually.of_forall fun x => ?_)
  obtain ⟨hnn, hle⟩ := integral_Ioi_min_max_bounds k m2 hm2 hb (norm_nonneg x)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) _) (Real.exp_pos _).le) hnn)]
  nlinarith [mul_nonneg (pow_nonneg (norm_nonneg x) (m1 - 2)) (Real.exp_pos (-a * ‖x‖)).le]

/-- Master 6D two-electron integral (`k = 0`). -/
lemma two_elec_0 (m1 m2 : ℕ) (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, ∫ y : E3, ‖x‖ ^ (m1 - 2) * ‖y‖ ^ (m2 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y =
      16 * Real.pi ^ 2 * G_val 0 m1 m2 a b := by
  have hae : (fun x : E3 => ∫ y : E3, ‖x‖ ^ (m1 - 2) * ‖y‖ ^ (m2 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =ᵐ[volume]
      fun x => (4 * Real.pi) * (‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖) *
        ∫ t in Ioi (0 : ℝ), t ^ m2 * (min ‖x‖ t ^ 0 / max ‖x‖ t ^ (0 + 1)) * Real.exp (-b * t)) := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hfact : (fun y : E3 => ‖x‖ ^ (m1 - 2) * ‖y‖ ^ (m2 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => (‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖)) * (‖y‖ ^ (m2 - 2) * Real.exp (-b * ‖y‖) / dist x y) := by
      ext y; ring
    rw [hfact, integral_const_mul, inner_coulomb_0 m2 hm2 hb hx]
    simp only [pow_zero, zero_add, pow_one]; ring
  rw [integral_congr_ae hae, integral_const_mul,
      integral_E3_radial (fun r => r ^ (m1 - 2) * Real.exp (-a * r) *
        ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t))
        (integrable_E3_radial_min_max 0 m1 m2 hm1 (by omega) ha hb)]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (m1 - 2) * Real.exp (-a * r) *
      ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t)) =
      ∫ r in Ioi (0 : ℝ), r ^ m1 * Real.exp (-a * r) *
      ∫ t in Ioi (0 : ℝ), t ^ m2 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hp : r ^ 2 * r ^ (m1 - 2) = r ^ m1 := by rw [← pow_add]; congr 1; omega
    rw [← mul_assoc, ← mul_assoc, hp]
  rw [hcongr, integral_radial_pair 0 m1 m2 (by omega) (by omega) ha hb]
  ring

/-- Master 6D two-electron integral (`k = 1`, for `s-p` exchange). -/
lemma two_elec_1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, ∫ y : E3, inner ℝ x y * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y =
      (16 * Real.pi ^ 2 / 3) * G_val 1 3 3 a b := by
  have hae : (fun x : E3 => ∫ y : E3, inner ℝ x y * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =ᵐ[volume]
      fun x => (4 * Real.pi / 3) * (‖x‖ ^ (3 - 2) * Real.exp (-a * ‖x‖) *
        ∫ t in Ioi (0 : ℝ), t ^ 3 * (min ‖x‖ t ^ 1 / max ‖x‖ t ^ (1 + 1)) * Real.exp (-b * t)) := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hfact : (fun y : E3 => inner ℝ x y * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => Real.exp (-a * ‖x‖) * (inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y) := by
      ext y; ring
    rw [hfact, integral_const_mul, inner_coulomb_1 hb hx]
    simp only [Nat.reduceSub, pow_one]; ring
  rw [integral_congr_ae hae, integral_const_mul,
      integral_E3_radial (fun r => r ^ (3 - 2) * Real.exp (-a * r) *
        ∫ t in Ioi (0 : ℝ), t ^ 3 * (min r t ^ 1 / max r t ^ (1 + 1)) * Real.exp (-b * t))
        (integrable_E3_radial_min_max 1 3 3 (by omega) (by omega) ha hb)]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (3 - 2) * Real.exp (-a * r) *
      ∫ t in Ioi (0 : ℝ), t ^ 3 * (min r t ^ 1 / max r t ^ (1 + 1)) * Real.exp (-b * t)) =
      ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-a * r) *
      ∫ t in Ioi (0 : ℝ), t ^ 3 * (min r t ^ 1 / max r t ^ (1 + 1)) * Real.exp (-b * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Nat.reduceSub, pow_one]; ring
  rw [hcongr, integral_radial_pair 1 3 3 (by omega) (by omega) ha hb]
  ring

/-- Master 6D two-electron integral (`k = 2`, for `p-p` exchange). -/
lemma two_elec_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y =
      8 * Real.pi ^ 2 * ((2 / 3) * G_val 0 4 4 a b + (4 / 15) * G_val 2 4 4 a b) := by
  have hsplit_t : ∀ r : ℝ, 0 < r →
      (∫ t in Ioi (0 : ℝ), t ^ 4 * ((2 / 3) / max r t + (4 / 15) * (min r t) ^ 2 / (max r t) ^ 3) * Real.exp (-b * t)) =
      (2 / 3) * (∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t)) +
      (4 / 15) * (∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 2 / max r t ^ (2 + 1)) * Real.exp (-b * t)) := by
    intro r hr
    have hi0 : IntegrableOn (fun t : ℝ => (2 / 3) * (t ^ 4 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t))) (Ioi 0) := by
      refine ((integrableOn_pow_mul_exp 3 hb).const_mul (2 / 3)).mono' ?_ ?_
      · exact (measurable_const.mul (((Continuous.measurable (by fun_prop)).mul
          (((continuous_const.min continuous_id).measurable.pow_const 0).div
            ((continuous_const.max continuous_id).measurable.pow_const 1))).mul
          (Continuous.measurable (by fun_prop)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hmx : 0 < max r t := lt_of_lt_of_le ht0 (le_max_right _ _)
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [pow_zero, zero_add, pow_one]
        have h1 : 1 / max r t ≤ 1 / t := one_div_le_one_div_of_le ht0 (le_max_right _ _)
        calc (2 / 3) * (t ^ 4 * (1 / max r t) * Real.exp (-b * t))
            ≤ (2 / 3) * (t ^ 4 * (1 / t) * Real.exp (-b * t)) := by gcongr
          _ = (2 / 3) * (t ^ 3 * Real.exp (-b * t)) := by field_simp [ht0.ne']
    have hi2 : IntegrableOn (fun t : ℝ => (4 / 15) * (t ^ 4 * (min r t ^ 2 / max r t ^ (2 + 1)) * Real.exp (-b * t))) (Ioi 0) := by
      refine ((integrableOn_pow_mul_exp 3 hb).const_mul (4 / 15)).mono' ?_ ?_
      · exact (measurable_const.mul (((Continuous.measurable (by fun_prop)).mul
          (((continuous_const.min continuous_id).measurable.pow_const 2).div
            ((continuous_const.max continuous_id).measurable.pow_const 3))).mul
          (Continuous.measurable (by fun_prop)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hmx : 0 < max r t := lt_of_lt_of_le ht0 (le_max_right _ _)
        have hmn : 0 ≤ min r t := le_min hr.le ht0.le
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : min r t ^ 2 / max r t ^ 3 ≤ 1 / t := by
          rw [div_le_div_iff₀ (pow_pos hmx 3) ht0, one_mul, pow_succ]
          exact mul_le_mul (pow_le_pow_left₀ hmn min_le_max 2) (le_max_right _ _) ht0.le (pow_nonneg hmx.le 2)
        calc (4 / 15) * (t ^ 4 * (min r t ^ 2 / max r t ^ 3) * Real.exp (-b * t))
            ≤ (4 / 15) * (t ^ 4 * (1 / t) * Real.exp (-b * t)) := by gcongr
          _ = (4 / 15) * (t ^ 3 * Real.exp (-b * t)) := by field_simp [ht0.ne']
    have heq : (fun t : ℝ => t ^ 4 * ((2 / 3) / max r t + (4 / 15) * (min r t) ^ 2 / (max r t) ^ 3) * Real.exp (-b * t)) =
        fun t => (2 / 3) * (t ^ 4 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t)) +
                 (4 / 15) * (t ^ 4 * (min r t ^ 2 / max r t ^ (2 + 1)) * Real.exp (-b * t)) := by
      ext t; simp only [pow_zero, zero_add, pow_one]; ring
    rw [heq, integral_add hi0 hi2, integral_const_mul, integral_const_mul]
  have hae : (fun x : E3 => ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =ᵐ[volume]
      fun x => (2 * Real.pi * (2 / 3)) * (‖x‖ ^ (4 - 2) * Real.exp (-a * ‖x‖) *
          ∫ t in Ioi (0 : ℝ), t ^ 4 * (min ‖x‖ t ^ 0 / max ‖x‖ t ^ (0 + 1)) * Real.exp (-b * t)) +
        (2 * Real.pi * (4 / 15)) * (‖x‖ ^ (4 - 2) * Real.exp (-a * ‖x‖) *
          ∫ t in Ioi (0 : ℝ), t ^ 4 * (min ‖x‖ t ^ 2 / max ‖x‖ t ^ (2 + 1)) * Real.exp (-b * t)) := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hfact : (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => Real.exp (-a * ‖x‖) * ((inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by
      ext y; ring
    rw [hfact, integral_const_mul, inner_coulomb_2 hb hx, hsplit_t ‖x‖ (norm_pos_iff.mpr hx)]
    simp only [Nat.reduceSub]; ring
  have hint0 := (integrable_E3_radial_min_max 0 4 4 (by omega) (by omega) ha hb).const_mul (2 * Real.pi * (2 / 3))
  have hint2 := (integrable_E3_radial_min_max 2 4 4 (by omega) (by omega) ha hb).const_mul (2 * Real.pi * (4 / 15))
  rw [integral_congr_ae hae, integral_add hint0 hint2, integral_const_mul, integral_const_mul]
  have i0 : ∫ x : E3, ‖x‖ ^ (4 - 2) * Real.exp (-a * ‖x‖) *
      ∫ t in Ioi (0 : ℝ), t ^ 4 * (min ‖x‖ t ^ 0 / max ‖x‖ t ^ (0 + 1)) * Real.exp (-b * t) =
      4 * Real.pi * G_val 0 4 4 a b := by
    rw [integral_E3_radial (fun r => r ^ (4 - 2) * Real.exp (-a * r) *
          ∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t))
          (integrable_E3_radial_min_max 0 4 4 (by omega) (by omega) ha hb)]
    have hc : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (4 - 2) * Real.exp (-a * r) *
        ∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t)) =
        ∫ r in Ioi (0 : ℝ), r ^ 4 * Real.exp (-a * r) *
        ∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 0 / max r t ^ (0 + 1)) * Real.exp (-b * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_; simp only [Nat.reduceSub]; ring
    rw [hc, integral_radial_pair 0 4 4 (by omega) (by omega) ha hb]
  have i2 : ∫ x : E3, ‖x‖ ^ (4 - 2) * Real.exp (-a * ‖x‖) *
      ∫ t in Ioi (0 : ℝ), t ^ 4 * (min ‖x‖ t ^ 2 / max ‖x‖ t ^ (2 + 1)) * Real.exp (-b * t) =
      4 * Real.pi * G_val 2 4 4 a b := by
    rw [integral_E3_radial (fun r => r ^ (4 - 2) * Real.exp (-a * r) *
          ∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 2 / max r t ^ (2 + 1)) * Real.exp (-b * t))
          (integrable_E3_radial_min_max 2 4 4 (by omega) (by omega) ha hb)]
    have hc : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (4 - 2) * Real.exp (-a * r) *
        ∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 2 / max r t ^ (2 + 1)) * Real.exp (-b * t)) =
        ∫ r in Ioi (0 : ℝ), r ^ 4 * Real.exp (-a * r) *
        ∫ t in Ioi (0 : ℝ), t ^ 4 * (min r t ^ 2 / max r t ^ (2 + 1)) * Real.exp (-b * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_; simp only [Nat.reduceSub]; ring
    rw [hc, integral_radial_pair 2 4 4 (by omega) (by omega) ha hb]
  rw [i0, i2]; ring

/-! ### Section 5A: `IsH1` linear combinations, 2-electron integrability helpers, and simplified `G_val` -/

lemma isH1_zero : IsH1 (fun _ => (0 : ℂ)) (fun _ _ => (0 : ℂ)) := by
  refine ⟨MemLp.zero, fun _ => MemLp.zero, fun ψ _ _ α => by simp⟩

lemma isH1_const_mul (c : ℂ) {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (h : IsH1 f g) :
    IsH1 (fun x => c * f x) (fun α x => c * g α x) := by
  obtain ⟨hf, hg, hwg⟩ := h
  refine ⟨hf.const_mul c, fun α => (hg α).const_mul c, fun ψ hψ1 hψ2 α => ?_⟩
  have h1 : (fun x => c * f x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
      fun x => c * (f x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := by ext x; ring
  have h2 : (fun x => c * g α x * ψ x) = fun x => c * (g α x * ψ x) := by ext x; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hwg ψ hψ1 hψ2 α]; ring

lemma isH1_add {f1 f2 : E3 → ℂ} {g1 g2 : Fin 3 → E3 → ℂ} (h1 : IsH1 f1 g1) (h2 : IsH1 f2 g2) :
    IsH1 (fun x => f1 x + f2 x) (fun α x => g1 α x + g2 α x) := by
  obtain ⟨hf1, hg1, hwg1⟩ := h1
  obtain ⟨hf2, hg2, hwg2⟩ := h2
  refine ⟨hf1.add hf2, fun α => (hg1 α).add (hg2 α), fun ψ hψ1 hψ2 α => ?_⟩
  have hψ_L2 : MemLp ψ 2 := hψ1.continuous.memLp_of_hasCompactSupport hψ2
  have hd_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_supp : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) :=
    (hψ2.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single α 1)) (by simp)
  have hd_L2 : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single α 1)) 2 :=
    hd_cont.memLp_of_hasCompactSupport hd_supp
  have hL1 : Integrable (fun x => f1 x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := hf1.integrable_mul hd_L2
  have hL2 : Integrable (fun x => f2 x * fderiv ℝ ψ x (EuclideanSpace.single α 1)) := hf2.integrable_mul hd_L2
  have hR1 : Integrable (fun x => g1 α x * ψ x) := (hg1 α).integrable_mul hψ_L2
  have hR2 : Integrable (fun x => g2 α x * ψ x) := (hg2 α).integrable_mul hψ_L2
  have heqL : (fun x => (f1 x + f2 x) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
      fun x => f1 x * fderiv ℝ ψ x (EuclideanSpace.single α 1) + f2 x * fderiv ℝ ψ x (EuclideanSpace.single α 1) := by
    ext x; ring
  have heqR : (fun x => (g1 α x + g2 α x) * ψ x) = fun x => g1 α x * ψ x + g2 α x * ψ x := by
    ext x; ring
  rw [heqL, heqR, integral_add hL1 hL2, integral_add hR1 hR2, hwg1 ψ hψ1 hψ2 α, hwg2 ψ hψ1 hψ2 α]; ring

lemma isH1_finsetSum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} {g : ι → Fin 3 → E3 → ℂ}
    (h : ∀ i ∈ s, IsH1 (f i) (g i)) :
    IsH1 (fun x => ∑ i ∈ s, f i x) (fun α x => ∑ i ∈ s, g i α x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isH1_zero
  | @insert a s ha ih =>
    have ha' : IsH1 (f a) (g a) := h a (Finset.mem_insert_self a s)
    have hs' : IsH1 (fun x => ∑ i ∈ s, f i x) (fun α x => ∑ i ∈ s, g i α x) :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using isH1_add ha' hs'

lemma integrable_coulomb_inner1_y {b : ℝ} (hb : 0 < b) (x : E3) :
    Integrable (fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y) := by
  have hmeas : AEStronglyMeasurable (fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y) volume :=
    ((Continuous.measurable (by fun_prop : Continuous fun y : E3 => inner ℝ x y * Real.exp (-b * ‖y‖))).div
      (continuous_const.dist continuous_id).measurable).aestronglyMeasurable
  refine ((integrable_coulomb_y 1 hb x).const_mul ‖x‖).mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [norm_div, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg dist_nonneg]
  have hcs : ‖inner ℝ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  calc ‖inner ℝ x y‖ * Real.exp (-b * ‖y‖) / dist x y
      ≤ (‖x‖ * ‖y‖) * Real.exp (-b * ‖y‖) / dist x y := by gcongr
    _ = ‖x‖ * (‖y‖ ^ 1 * Real.exp (-b * ‖y‖) / dist x y) := by rw [pow_one]; ring

lemma integrable_coulomb_inner2_y {b : ℝ} (hb : 0 < b) (x : E3) :
    Integrable (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by
  have hmeas : AEStronglyMeasurable (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) volume :=
    ((Continuous.measurable (by fun_prop : Continuous fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖))).div
      (continuous_const.dist continuous_id).measurable).aestronglyMeasurable
  refine ((integrable_coulomb_y 2 hb x).const_mul (‖x‖ ^ 2)).mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) dist_nonneg)]
  have hcs : (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have h1 : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y
    rw [← sq_abs (inner ℝ x y)]; nlinarith [abs_nonneg (inner ℝ x y), norm_nonneg x, norm_nonneg y]
  calc (inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y
      ≤ (‖x‖ ^ 2 * ‖y‖ ^ 2) * Real.exp (-b * ‖y‖) / dist x y := by gcongr
    _ = ‖x‖ ^ 2 * (‖y‖ ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by ring

lemma integrable_two_elec_0_x (m1 m2 : ℕ) (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => ∫ y : E3, ‖x‖ ^ (m1 - 2) * ‖y‖ ^ (m2 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) := by
  have hae : (fun x : E3 => (4 * Real.pi) * (‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖) *
        ∫ t in Ioi (0 : ℝ), t ^ m2 * (min ‖x‖ t ^ 0 / max ‖x‖ t ^ (0 + 1)) * Real.exp (-b * t))) =ᵐ[volume]
      fun x : E3 => ∫ y : E3, ‖x‖ ^ (m1 - 2) * ‖y‖ ^ (m2 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hfact : (fun y : E3 => ‖x‖ ^ (m1 - 2) * ‖y‖ ^ (m2 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => (‖x‖ ^ (m1 - 2) * Real.exp (-a * ‖x‖)) * (‖y‖ ^ (m2 - 2) * Real.exp (-b * ‖y‖) / dist x y) := by ext y; ring
    rw [hfact, integral_const_mul, inner_coulomb_0 m2 hm2 hb hx]
    simp only [pow_zero, zero_add, pow_one]; ring
  exact ((integrable_E3_radial_min_max 0 m1 m2 hm1 (by omega) ha hb).const_mul (4 * Real.pi)).congr hae

lemma integrable_two_elec_1_x {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => ∫ y : E3, inner ℝ x y * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) := by
  have hae : (fun x : E3 => (4 * Real.pi / 3) * (‖x‖ ^ (3 - 2) * Real.exp (-a * ‖x‖) *
        ∫ t in Ioi (0 : ℝ), t ^ 3 * (min ‖x‖ t ^ 1 / max ‖x‖ t ^ (1 + 1)) * Real.exp (-b * t))) =ᵐ[volume]
      fun x : E3 => ∫ y : E3, inner ℝ x y * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hfact : (fun y : E3 => inner ℝ x y * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => Real.exp (-a * ‖x‖) * (inner ℝ x y * Real.exp (-b * ‖y‖) / dist x y) := by ext y; ring
    rw [hfact, integral_const_mul, inner_coulomb_1 hb hx]
    simp only [Nat.reduceSub, pow_one]; ring
  exact ((integrable_E3_radial_min_max 1 3 3 (by omega) (by omega) ha hb).const_mul (4 * Real.pi / 3)).congr hae

lemma integrable_two_elec_2_x {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) volume := by
    have hae : (fun x : E3 => 2 * Real.pi * ‖x‖ ^ 2 * Real.exp (-a * ‖x‖) *
          ((2 / 3) * innerRadClosed 0 4 b ‖x‖ + (4 / 15) * innerRadClosed 2 4 b ‖x‖)) =ᵐ[volume]
        fun x : E3 => ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y := by
      have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      have hfact : (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
          fun y => Real.exp (-a * ‖x‖) * ((inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by ext y; ring
      rw [hfact, integral_const_mul, inner_coulomb_2 hb hx,
          ← integral_Ioi_min_max_closed 0 4 (by omega) hb (norm_pos_iff.mpr hx),
          ← integral_Ioi_min_max_closed 2 4 (by omega) hb (norm_pos_iff.mpr hx)]
      have hhi0 : IntegrableOn (fun t : ℝ => (2 / 3) * (t ^ 4 * (min ‖x‖ t ^ 0 / max ‖x‖ t ^ (0 + 1)) * Real.exp (-b * t))) (Ioi 0) := by
        refine ((integrableOn_pow_mul_exp 3 hb).const_mul (2 / 3)).mono' ?_ ?_
        · exact (measurable_const.mul (((Continuous.measurable (by fun_prop)).mul
            (((continuous_const.min continuous_id).measurable.pow_const 0).div
              ((continuous_const.max continuous_id).measurable.pow_const 1))).mul
            (Continuous.measurable (by fun_prop)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := Set.mem_Ioi.mp ht
          have hmx : 0 < max ‖x‖ t := lt_of_lt_of_le ht0 (le_max_right _ _)
          rw [Real.norm_of_nonneg (by positivity)]
          simp only [pow_zero, zero_add, pow_one]
          have h1 : 1 / max ‖x‖ t ≤ 1 / t := one_div_le_one_div_of_le ht0 (le_max_right _ _)
          calc (2 / 3) * (t ^ 4 * (1 / max ‖x‖ t) * Real.exp (-b * t))
              ≤ (2 / 3) * (t ^ 4 * (1 / t) * Real.exp (-b * t)) := by gcongr
            _ = (2 / 3) * (t ^ 3 * Real.exp (-b * t)) := by field_simp [ht0.ne']
      have hhi2 : IntegrableOn (fun t : ℝ => (4 / 15) * (t ^ 4 * (min ‖x‖ t ^ 2 / max ‖x‖ t ^ (2 + 1)) * Real.exp (-b * t))) (Ioi 0) := by
        refine ((integrableOn_pow_mul_exp 3 hb).const_mul (4 / 15)).mono' ?_ ?_
        · exact (measurable_const.mul (((Continuous.measurable (by fun_prop)).mul
            (((continuous_const.min continuous_id).measurable.pow_const 2).div
              ((continuous_const.max continuous_id).measurable.pow_const 3))).mul
            (Continuous.measurable (by fun_prop)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := Set.mem_Ioi.mp ht
          have hmx : 0 < max ‖x‖ t := lt_of_lt_of_le ht0 (le_max_right _ _)
          have hmn : 0 ≤ min ‖x‖ t := le_min (norm_nonneg x) ht0.le
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : min ‖x‖ t ^ 2 / max ‖x‖ t ^ 3 ≤ 1 / t := by
            rw [div_le_div_iff₀ (pow_pos hmx 3) ht0, one_mul, pow_succ]
            exact mul_le_mul (pow_le_pow_left₀ hmn min_le_max 2) (le_max_right _ _) ht0.le (pow_nonneg hmx.le 2)
          calc (4 / 15) * (t ^ 4 * (min ‖x‖ t ^ 2 / max ‖x‖ t ^ 3) * Real.exp (-b * t))
              ≤ (4 / 15) * (t ^ 4 * (1 / t) * Real.exp (-b * t)) := by gcongr
            _ = (4 / 15) * (t ^ 3 * Real.exp (-b * t)) := by field_simp [ht0.ne']
      have heq : (fun t : ℝ => t ^ 4 * ((2 / 3) / max ‖x‖ t + (4 / 15) * (min ‖x‖ t) ^ 2 / (max ‖x‖ t) ^ 3) * Real.exp (-b * t)) =
          fun t => (2 / 3) * (t ^ 4 * (min ‖x‖ t ^ 0 / max ‖x‖ t ^ (0 + 1)) * Real.exp (-b * t)) +
                   (4 / 15) * (t ^ 4 * (min ‖x‖ t ^ 2 / max ‖x‖ t ^ (2 + 1)) * Real.exp (-b * t)) := by
        ext t; simp only [pow_zero, zero_add, pow_one]; ring
      rw [heq, integral_add hhi0 hhi2, integral_const_mul, integral_const_mul]; ring
    refine AEStronglyMeasurable.congr ?_ hae
    exact ((Continuous.measurable (by fun_prop : Continuous fun x : E3 => 2 * Real.pi * ‖x‖ ^ 2 * Real.exp (-a * ‖x‖))).mul
      ((measurable_const.mul ((measurable_innerRadClosed 0 4 b).comp continuous_norm.measurable)).add
        (measurable_const.mul ((measurable_innerRadClosed 2 4 b).comp continuous_norm.measurable)))).aestronglyMeasurable
  refine (integrable_two_elec_0_x 4 4 (by omega) (by omega) ha hb).mono' hmeas (Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ ∫ y : E3, (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y :=
    integral_nonneg fun y => by positivity
  rw [Real.norm_of_nonneg hnn]
  have hintL : Integrable (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) := by
    have heq : (fun y : E3 => (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => Real.exp (-a * ‖x‖) * ((inner ℝ x y) ^ 2 * Real.exp (-b * ‖y‖) / dist x y) := by ext y; ring
    rw [heq]; exact (integrable_coulomb_inner2_y hb x).const_mul _
  have hintR : Integrable (fun y : E3 => ‖x‖ ^ (4 - 2) * ‖y‖ ^ (4 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) := by
    have heq : (fun y : E3 => ‖x‖ ^ (4 - 2) * ‖y‖ ^ (4 - 2) * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) / dist x y) =
        fun y => (‖x‖ ^ (4 - 2) * Real.exp (-a * ‖x‖)) * (‖y‖ ^ (4 - 2) * Real.exp (-b * ‖y‖) / dist x y) := by ext y; ring
    rw [heq]; exact (integrable_coulomb_y (4 - 2) hb x).const_mul _
  refine integral_mono hintL hintR fun y => ?_
  have hcs : (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have h1 : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y
    rw [← sq_abs (inner ℝ x y)]; nlinarith [abs_nonneg (inner ℝ x y), norm_nonneg x, norm_nonneg y]
  simp only [Nat.reduceSub]
  have h1 : (inner ℝ x y) ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) ≤
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) := by
    have : 0 ≤ Real.exp (-a * ‖x‖) * Real.exp (-b * ‖y‖) := by positivity
    nlinarith
  exact div_le_div_of_nonneg_right h1 dist_nonneg

lemma G_val_022 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G_val 0 2 2 a b = 2 * (a ^ 2 + 3 * a * b + b ^ 2) / (a ^ 2 * b ^ 2 * (a + b) ^ 3) := by
  unfold G_val I_lower_val I_upper_val
  simp only [Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', hab]; ring

lemma G_val_024 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G_val 0 2 4 a b = 12 * (a ^ 4 + 5 * a ^ 3 * b + 10 * a ^ 2 * b ^ 2 + 10 * a * b ^ 3 + 2 * b ^ 4) /
      (a ^ 2 * b ^ 4 * (a + b) ^ 5) := by
  unfold G_val I_lower_val I_upper_val
  simp only [Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', hab]; ring

lemma G_val_042 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G_val 0 4 2 a b = G_val 0 2 4 b a := by
  rw [G_val_024 hb ha]
  unfold G_val I_lower_val I_upper_val
  simp only [Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hba : b + a ≠ 0 := (add_pos hb ha).ne'
  field_simp [ha.ne', hb.ne', hab, hba]; ring

lemma G_val_044 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G_val 0 4 4 a b = 144 * (a ^ 6 + 7 * a ^ 5 * b + 21 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 +
      21 * a ^ 2 * b ^ 4 + 7 * a * b ^ 5 + b ^ 6) / (a ^ 4 * b ^ 4 * (a + b) ^ 7) := by
  unfold G_val I_lower_val I_upper_val
  simp only [Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', hab]; ring

lemma G_val_133 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G_val 1 3 3 a b = 24 * (a ^ 2 + 5 * a * b + b ^ 2) / (a ^ 2 * b ^ 2 * (a + b) ^ 5) := by
  unfold G_val I_lower_val I_upper_val
  simp only [Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', hab]; ring

lemma G_val_244 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G_val 2 4 4 a b = 720 * (a ^ 2 + 7 * a * b + b ^ 2) / (a ^ 2 * b ^ 2 * (a + b) ^ 7) := by
  unfold G_val I_lower_val I_upper_val
  simp only [Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', hab]; ring

/-! ### Section 5B: Pure-`ℤ` interval arithmetic and certified `F⁻` energy upper bound -/

def sum5 {α : Type*} [Add α] (f : Fin 5 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4

lemma sum_fin5_eq {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i : Fin 5, f i = sum5 f := by
  rw [Fin.sum_univ_five]; rfl

/-- Exact integer interval `[lo / D, hi / D]`. -/
structure Iv (D : ℕ) where
  lo : ℤ
  hi : ℤ

def Iv.mem {D : ℕ} (I : Iv D) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (D : ℝ)

def Iv.ofInt {D : ℕ} (c : ℤ) : Iv D := ⟨c * D, c * D⟩

lemma Iv.mem_ofInt {D : ℕ} (hD : 0 < D) (c : ℤ) : (Iv.ofInt (D := D) c).mem (c : ℝ) := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp only [Iv.mem, Iv.ofInt, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hD', le_refl, and_self]

def Iv.ofNatDiv {D : ℕ} (num den : ℕ) : Iv D :=
  ⟨((D * num) / den : ℕ), ((D * num) / den + 1 : ℕ)⟩

lemma nat_div_bracket {D num den : ℕ} (hD : 0 < D) (hden : 0 < den) :
    (((D * num) / den : ℕ) : ℝ) / (D : ℝ) ≤ (num : ℝ) / (den : ℝ) ∧
    (num : ℝ) / (den : ℝ) ≤ ((((D * num) / den + 1 : ℕ) : ℝ)) / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hdenr : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  constructor
  · rw [div_le_div_iff₀ hDr hdenr]
    have h1 : ((D * num) / den) * den ≤ D * num := Nat.div_mul_le_self (D * num) den
    have h1r : ((((D * num) / den) * den : ℕ) : ℝ) ≤ ((D * num : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; linarith
  · rw [div_le_div_iff₀ hdenr hDr]
    have h2 : D * num ≤ (D * num / den + 1) * den := by
      rw [Nat.add_mul, one_mul]; exact (Nat.lt_div_mul_add hden (a := D * num)).le
    have h2r : ((D * num : ℕ) : ℝ) ≤ ((((D * num) / den + 1) * den : ℕ) : ℝ) := by exact_mod_cast h2
    simp only [Nat.cast_mul] at h2r
    linarith

lemma Iv.mem_ofNatDiv {D : ℕ} (hD : 0 < D) {num den : ℕ} (hden : 0 < den) :
    (Iv.ofNatDiv (D := D) num den).mem ((num : ℝ) / (den : ℝ)) := by
  simpa only [Iv.mem, Iv.ofNatDiv, Int.cast_natCast] using nat_div_bracket hD hden

def Iv.add {D : ℕ} (I J : Iv D) : Iv D := ⟨I.lo + J.lo, I.hi + J.hi⟩

lemma Iv.mem_add {D : ℕ} {I J : Iv D} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (I.add J).mem (x + y) := by
  simp only [Iv.mem, Iv.add, Int.cast_add, add_div]
  exact ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

def Iv.sub {D : ℕ} (I J : Iv D) : Iv D := ⟨I.lo - J.hi, I.hi - J.lo⟩

lemma Iv.mem_sub {D : ℕ} {I J : Iv D} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (I.sub J).mem (x - y) := by
  simp only [Iv.mem, Iv.sub, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hI.1 hJ.2, sub_le_sub hI.2 hJ.1⟩

def Iv.scaleInt {D : ℕ} (c : ℤ) (I : Iv D) : Iv D :=
  if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩

lemma Iv.mem_scaleInt {D : ℕ} (c : ℤ) {I : Iv D} {x : ℝ} (hI : I.mem x) :
    (I.scaleInt c).mem ((c : ℝ) * x) := by
  unfold Iv.scaleInt
  split_ifs with hc
  · have hcr : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [Iv.mem, Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hI.1 hcr, mul_le_mul_of_nonneg_left hI.2 hcr⟩
  · have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hc).le
    simp only [Iv.mem, Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hI.2 hcr, mul_le_mul_of_nonpos_left hI.1 hcr⟩

lemma edivLo_le {a b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  have h1 : (a / b) * b ≤ a := by
    have hrem : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
    have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast h1

lemma le_edivHi {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℤ) : ℝ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have h1 : a ≤ (a / b + 1) * b := by
    have hrem : a % b < b := Int.emod_lt_of_pos a hb
    have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast h1

def Iv.mul {D : ℕ} (I J : Iv D) : Iv D :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨mn / (D : ℤ), mx / (D : ℤ) + 1⟩

lemma Iv.mem_mul {D : ℕ} (hD : 0 < D) {I J : Iv D} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (I.mul J).mem (x * y) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  set p1 := I.lo * J.lo
  set p2 := I.lo * J.hi
  set p3 := I.hi * J.lo
  set p4 := I.hi * J.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hxy_lo : (mn : ℝ) / (D : ℝ) ^ 2 ≤ x * y := by
    have hm1 : (mn : ℝ) ≤ p1 := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : (mn : ℝ) ≤ p2 := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : (mn : ℝ) ≤ p3 := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : (mn : ℝ) ≤ p4 := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    have hx1 : (I.lo : ℝ) ≤ x * D := (div_le_iff₀ hDr).mp hI.1
    have hx2 : x * D ≤ (I.hi : ℝ) := (le_div_iff₀ hDr).mp hI.2
    have hy1 : (J.lo : ℝ) ≤ y * D := (div_le_iff₀ hDr).mp hJ.1
    have hy2 : y * D ≤ (J.hi : ℝ) := (le_div_iff₀ hDr).mp hJ.2
    rw [div_le_iff₀ (pow_pos hDr 2)]
    have hprod : (mn : ℝ) ≤ (x * D) * (y * D) := by
      rcases le_total 0 (x * D) with hx0 | hx0
      · rcases le_total 0 (J.lo : ℝ) with hy0 | hy0
        · nlinarith [show (p1 : ℝ) = (I.lo : ℝ) * (J.lo : ℝ) by simp [p1]]
        · nlinarith [show (p3 : ℝ) = (I.hi : ℝ) * (J.lo : ℝ) by simp [p3]]
      · rcases le_total 0 (J.hi : ℝ) with hy0 | hy0
        · nlinarith [show (p2 : ℝ) = (I.lo : ℝ) * (J.hi : ℝ) by simp [p2]]
        · nlinarith [show (p4 : ℝ) = (I.hi : ℝ) * (J.hi : ℝ) by simp [p4]]
    linarith
  have hxy_hi : x * y ≤ (mx : ℝ) / (D : ℝ) ^ 2 := by
    have hm1 : (p1 : ℝ) ≤ mx := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : (p2 : ℝ) ≤ mx := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have hm3 : (p3 : ℝ) ≤ mx := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have hm4 : (p4 : ℝ) ≤ mx := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have hx1 : (I.lo : ℝ) ≤ x * D := (div_le_iff₀ hDr).mp hI.1
    have hx2 : x * D ≤ (I.hi : ℝ) := (le_div_iff₀ hDr).mp hI.2
    have hy1 : (J.lo : ℝ) ≤ y * D := (div_le_iff₀ hDr).mp hJ.1
    have hy2 : y * D ≤ (J.hi : ℝ) := (le_div_iff₀ hDr).mp hJ.2
    rw [le_div_iff₀ (pow_pos hDr 2)]
    have hprod : (x * D) * (y * D) ≤ (mx : ℝ) := by
      rcases le_total 0 (x * D) with hx0 | hx0
      · rcases le_total 0 (J.hi : ℝ) with hy0 | hy0
        · nlinarith [show (p4 : ℝ) = (I.hi : ℝ) * (J.hi : ℝ) by simp [p4]]
        · nlinarith [show (p2 : ℝ) = (I.lo : ℝ) * (J.hi : ℝ) by simp [p2]]
      · rcases le_total 0 (J.lo : ℝ) with hy0 | hy0
        · nlinarith [show (p3 : ℝ) = (I.hi : ℝ) * (J.lo : ℝ) by simp [p3]]
        · nlinarith [show (p1 : ℝ) = (I.lo : ℝ) * (J.lo : ℝ) by simp [p1]]
    linarith
  constructor
  · have h1 := edivLo_le (a := mn) hDz
    have h2 : ((mn / (D : ℤ) : ℤ) : ℝ) / (D : ℝ) ≤ (mn : ℝ) / (D : ℝ) ^ 2 := by
      rw [show (mn : ℝ) / (D : ℝ) ^ 2 = ((mn : ℝ) / (D : ℝ)) / (D : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by simpa using h1) hDr.le
    exact le_trans h2 hxy_lo
  · have h1 := le_edivHi (a := mx) hDz
    have h2 : (mx : ℝ) / (D : ℝ) ^ 2 ≤ ((mx / (D : ℤ) + 1 : ℤ) : ℝ) / (D : ℝ) := by
      rw [show (mx : ℝ) / (D : ℝ) ^ 2 = ((mx : ℝ) / (D : ℝ)) / (D : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by simpa using h1) hDr.le
    exact le_trans hxy_hi h2

def Iv.divPos {D : ℕ} (I J : Iv D) : Iv D :=
  let lo := min ((D : ℤ) * I.lo / J.hi) ((D : ℤ) * I.lo / J.lo)
  let hi := max ((D : ℤ) * I.hi / J.lo + 1) ((D : ℤ) * I.hi / J.hi + 1)
  ⟨lo, hi⟩

lemma Iv.mem_divPos {D : ℕ} (hD : 0 < D) {I J : Iv D} {x y : ℝ}
    (hI : I.mem x) (hJ : J.mem y) (hJpos : 0 < J.lo) :
    (I.divPos J).mem (x / y) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hJl : (0 : ℝ) < J.lo := by exact_mod_cast hJpos
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hJl hDr) hJ.1
  have hJle : J.lo ≤ J.hi := by
    have : (J.lo : ℝ) / D ≤ (J.hi : ℝ) / D := le_trans hJ.1 hJ.2
    have : (J.lo : ℝ) ≤ J.hi := (div_le_div_iff_of_pos_right hDr).mp this
    exact_mod_cast this
  have hJhi_pos : 0 < J.hi := lt_of_lt_of_le hJpos hJle
  have hJh : (0 : ℝ) < J.hi := by exact_mod_cast hJhi_pos
  have hx1 : (I.lo : ℝ) / D ≤ x := hI.1
  have hx2 : x ≤ (I.hi : ℝ) / D := hI.2
  have hy1 : (J.lo : ℝ) / D ≤ y := hJ.1
  have hy2 : y ≤ (J.hi : ℝ) / D := hJ.2
  set a1 : ℤ := (D : ℤ) * I.lo / J.hi
  set a2 : ℤ := (D : ℤ) * I.lo / J.lo
  set b1 : ℤ := (D : ℤ) * I.hi / J.lo + 1
  set b2 : ℤ := (D : ℤ) * I.hi / J.hi + 1
  constructor
  · change ((min a1 a2 : ℤ) : ℝ) / D ≤ x / y
    rcases le_total 0 (I.lo : ℝ) with h0 | h0
    · have h1 : (a1 : ℝ) ≤ ((D : ℤ) * I.lo : ℝ) / (J.hi : ℝ) := by simpa [a1] using edivLo_le (a := (D : ℤ) * I.lo) hJhi_pos
      have hm : ((min a1 a2 : ℤ) : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast min_le_left a1 a2
      calc ((min a1 a2 : ℤ) : ℝ) / D
          ≤ (a1 : ℝ) / D := div_le_div_of_nonneg_right hm hDr.le
        _ ≤ (((D : ℤ) * I.lo : ℝ) / (J.hi : ℝ)) / D := div_le_div_of_nonneg_right h1 hDr.le
        _ = ((I.lo : ℝ) / D) / ((J.hi : ℝ) / D) := by push_cast; field_simp [hDr.ne', hJh.ne']
        _ ≤ x / y := by
            rw [div_le_div_iff₀ (div_pos hJh hDr) hy_pos]
            have hA := mul_le_mul_of_nonneg_left hy2 (div_nonneg h0 hDr.le)
            have hB := mul_le_mul_of_nonneg_right hx1 (div_pos hJh hDr).le
            linarith
    · have h1 : (a2 : ℝ) ≤ ((D : ℤ) * I.lo : ℝ) / (J.lo : ℝ) := by simpa [a2] using edivLo_le (a := (D : ℤ) * I.lo) hJpos
      have hm : ((min a1 a2 : ℤ) : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast min_le_right a1 a2
      calc ((min a1 a2 : ℤ) : ℝ) / D
          ≤ (a2 : ℝ) / D := div_le_div_of_nonneg_right hm hDr.le
        _ ≤ (((D : ℤ) * I.lo : ℝ) / (J.lo : ℝ)) / D := div_le_div_of_nonneg_right h1 hDr.le
        _ = ((I.lo : ℝ) / D) / ((J.lo : ℝ) / D) := by push_cast; field_simp [hDr.ne', hJl.ne']
        _ ≤ x / y := by
            rw [div_le_div_iff₀ (div_pos hJl hDr) hy_pos]
            have hA := mul_le_mul_of_nonpos_left hy1 (div_nonpos_of_nonpos_of_nonneg h0 hDr.le)
            have hB := mul_le_mul_of_nonneg_right hx1 (div_pos hJl hDr).le
            linarith
  · change x / y ≤ ((max b1 b2 : ℤ) : ℝ) / D
    rcases le_total 0 (I.hi : ℝ) with h0 | h0
    · have h1 : ((D : ℤ) * I.hi : ℝ) / (J.lo : ℝ) ≤ (b1 : ℝ) := by simpa [b1] using le_edivHi (a := (D : ℤ) * I.hi) hJpos
      have hm : (b1 : ℝ) ≤ ((max b1 b2 : ℤ) : ℝ) := by exact_mod_cast le_max_left b1 b2
      calc x / y
          ≤ ((I.hi : ℝ) / D) / ((J.lo : ℝ) / D) := by
            rw [div_le_div_iff₀ hy_pos (div_pos hJl hDr)]
            have hA := mul_le_mul_of_nonneg_right hx2 (div_pos hJl hDr).le
            have hB := mul_le_mul_of_nonneg_left hy1 (div_nonneg h0 hDr.le)
            linarith
        _ = (((D : ℤ) * I.hi : ℝ) / (J.lo : ℝ)) / D := by push_cast; field_simp [hDr.ne', hJl.ne']
        _ ≤ (b1 : ℝ) / D := div_le_div_of_nonneg_right h1 hDr.le
        _ ≤ ((max b1 b2 : ℤ) : ℝ) / D := div_le_div_of_nonneg_right hm hDr.le
    · have h1 : ((D : ℤ) * I.hi : ℝ) / (J.hi : ℝ) ≤ (b2 : ℝ) := by simpa [b2] using le_edivHi (a := (D : ℤ) * I.hi) hJhi_pos
      have hm : (b2 : ℝ) ≤ ((max b1 b2 : ℤ) : ℝ) := by exact_mod_cast le_max_right b1 b2
      calc x / y
          ≤ ((I.hi : ℝ) / D) / ((J.hi : ℝ) / D) := by
            rw [div_le_div_iff₀ hy_pos (div_pos hJh hDr)]
            have hA := mul_le_mul_of_nonneg_right hx2 (div_pos hJh hDr).le
            have hB := mul_le_mul_of_nonpos_left hy2 (div_nonpos_of_nonpos_of_nonneg h0 hDr.le)
            linarith
        _ = (((D : ℤ) * I.hi : ℝ) / (J.hi : ℝ)) / D := by push_cast; field_simp [hDr.ne', hJh.ne']
        _ ≤ (b2 : ℝ) / D := div_le_div_of_nonneg_right h1 hDr.le
        _ ≤ ((max b1 b2 : ℤ) : ℝ) / D := div_le_div_of_nonneg_right hm hDr.le

def sum5Iv {D : ℕ} (f : Fin 5 → Iv D) : Iv D :=
  ((((f 0).add (f 1)).add (f 2)).add (f 3)).add (f 4)

lemma Iv.mem_sum5 {D : ℕ} {I : Fin 5 → Iv D} {x : Fin 5 → ℝ} (h : ∀ i : Fin 5, (I i).mem (x i)) :
    (sum5Iv I).mem (∑ i : Fin 5, x i) := by
  rw [Fin.sum_univ_five]
  exact Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)

-- Exact F⁻ 5s5p Slater-type basis parameters (exponents in units of 1/20)
def D1 : ℕ := 10 ^ 18
def DP : ℕ := 10 ^ 11
def DG : ℕ := 10 ^ 14

def se20 : Fin 5 → ℕ | 0 => 28 | 1 => 42 | 2 => 114 | 3 => 166 | 4 => 254
def pe20 : Fin 5 → ℕ | 0 => 15 | 1 => 23 | 2 => 44 | 3 => 84 | 4 => 188
def c1sZ : Fin 5 → ℤ | 0 => -1 | 1 => 7 | 2 => 127 | 3 => 10000 | 4 => 2005
def c2pZ : Fin 5 → ℤ | 0 => 32 | 1 => 436 | 2 => 3830 | 3 => 10000 | 4 => 2723
def c2aZ : Fin 5 → ℤ | 0 => 1035 | 1 => 3179 | 2 => -10000 | 3 => -782 | 4 => -1083

noncomputable def seR (i : Fin 5) : ℝ := (se20 i : ℝ) / 20
noncomputable def peR (i : Fin 5) : ℝ := (pe20 i : ℝ) / 20
noncomputable def c1sR (i : Fin 5) : ℝ := (c1sZ i : ℝ)
noncomputable def c2pR (i : Fin 5) : ℝ := (c2pZ i : ℝ)

lemma se20_pos (i : Fin 5) : 0 < se20 i := by fin_cases i <;> decide
lemma pe20_pos (i : Fin 5) : 0 < pe20 i := by fin_cases i <;> decide
lemma seR_pos (i : Fin 5) : 0 < seR i := div_pos (Nat.cast_pos.mpr (se20_pos i)) (by norm_num)
lemma peR_pos (i : Fin 5) : 0 < peR i := div_pos (Nat.cast_pos.mpr (pe20_pos i)) (by norm_num)

noncomputable def wR (j : Fin 5) : ℝ := ∑ i : Fin 5, c1sR i * (8 / (seR i + seR j) ^ 3)
noncomputable def c2s0R : ℝ :=
  -((c2aZ 1 : ℝ) * wR 1 + (c2aZ 2 : ℝ) * wR 2 + (c2aZ 3 : ℝ) * wR 3 + (c2aZ 4 : ℝ) * wR 4) / wR 0
noncomputable def c2sR : Fin 5 → ℝ
  | 0 => c2s0R
  | 1 => (c2aZ 1 : ℝ)
  | 2 => (c2aZ 2 : ℝ)
  | 3 => (c2aZ 3 : ℝ)
  | 4 => (c2aZ 4 : ℝ)

noncomputable def N1R : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, c1sR i * c1sR j * (8 / (seR i + seR j) ^ 3)
noncomputable def N2R : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, c2sR i * c2sR j * (8 / (seR i + seR j) ^ 3)
noncomputable def NpR : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, c2pR i * c2pR j * (32 / (peR i + peR j) ^ 5)

noncomputable def H1R : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, c1sR i * c1sR j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2)
noncomputable def H2R : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, c2sR i * c2sR j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2)
noncomputable def HpR : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, c2pR i * c2pR j * (16 * peR i * peR j / (peR i + peR j) ^ 5 - 72 / (peR i + peR j) ^ 4)
noncomputable def E1R : ℝ := 2 * (H1R / N1R) + (2 * (H2R / N2R) + 6 * (HpR / NpR))

noncomputable def PsR (i j : Fin 5) : ℝ := c1sR i * c1sR j / N1R + c2sR i * c2sR j / N2R
noncomputable def PpR (i j : Fin 5) : ℝ := c2pR i * c2pR j / NpR

-- Pure-`ℤ` interval versions
def Ss_iv (i j : Fin 5) : Iv D1 := Iv.ofNatDiv (8 * 20 ^ 3) ((se20 i + se20 j) ^ 3)
def Sp_iv (i j : Fin 5) : Iv D1 := Iv.ofNatDiv (32 * 20 ^ 5) ((pe20 i + pe20 j) ^ 5)
def Ks_iv (i j : Fin 5) : Iv D1 := Iv.ofNatDiv (4 * 20 * se20 i * se20 j) ((se20 i + se20 j) ^ 3)
def Ns_iv (i j : Fin 5) : Iv D1 := Iv.ofNatDiv (36 * 20 ^ 2) ((se20 i + se20 j) ^ 2)
def Kp_iv (i j : Fin 5) : Iv D1 := Iv.ofNatDiv (16 * 20 ^ 3 * pe20 i * pe20 j) ((pe20 i + pe20 j) ^ 5)
def Np_iv (i j : Fin 5) : Iv D1 := Iv.ofNatDiv (72 * 20 ^ 4) ((pe20 i + pe20 j) ^ 4)
def Hs_iv (i j : Fin 5) : Iv D1 := (Ks_iv i j).sub (Ns_iv i j)
def Hp_iv (i j : Fin 5) : Iv D1 := (Kp_iv i j).sub (Np_iv i j)

def w_iv (j : Fin 5) : Iv D1 := sum5Iv fun i => (Ss_iv i j).scaleInt (c1sZ i)
def c2s0_iv : Iv D1 :=
  let num := ((((w_iv 1).scaleInt (-c2aZ 1)).add ((w_iv 2).scaleInt (-c2aZ 2))).add
               ((w_iv 3).scaleInt (-c2aZ 3))).add ((w_iv 4).scaleInt (-c2aZ 4))
  num.divPos (w_iv 0)
def c2s_iv : Fin 5 → Iv D1
  | 0 => c2s0_iv
  | 1 => Iv.ofInt (c2aZ 1)
  | 2 => Iv.ofInt (c2aZ 2)
  | 3 => Iv.ofInt (c2aZ 3)
  | 4 => Iv.ofInt (c2aZ 4)

def N1_iv : Iv D1 := sum5Iv fun i => sum5Iv fun j => (Ss_iv i j).scaleInt (c1sZ i * c1sZ j)
def N2_iv : Iv D1 := sum5Iv fun i => sum5Iv fun j => ((c2s_iv i).mul (c2s_iv j)).mul (Ss_iv i j)
def Np_iv_norm : Iv D1 := sum5Iv fun i => sum5Iv fun j => (Sp_iv i j).scaleInt (c2pZ i * c2pZ j)

def H1_iv : Iv D1 := sum5Iv fun i => sum5Iv fun j => (Hs_iv i j).scaleInt (c1sZ i * c1sZ j)
def H2_iv : Iv D1 := sum5Iv fun i => sum5Iv fun j => ((c2s_iv i).mul (c2s_iv j)).mul (Hs_iv i j)
def Hp_iv_tot : Iv D1 := sum5Iv fun i => sum5Iv fun j => (Hp_iv i j).scaleInt (c2pZ i * c2pZ j)

def E1_iv : Iv D1 :=
  ((H1_iv.divPos N1_iv).scaleInt 2).add
    (((H2_iv.divPos N2_iv).scaleInt 2).add ((Hp_iv_tot.divPos Np_iv_norm).scaleInt 6))

def Ps_iv (i j : Fin 5) : Iv D1 :=
  ((Iv.ofInt (c1sZ i * c1sZ j)).divPos N1_iv).add (((c2s_iv i).mul (c2s_iv j)).divPos N2_iv)
def Pp_iv (i j : Fin 5) : Iv D1 :=
  (Iv.ofInt (c2pZ i * c2pZ j)).divPos Np_iv_norm

def PsZ (i j : Fin 5) : ℤ := (Ps_iv i j).lo / (10 ^ 7 : ℤ)
def PpZ (i j : Fin 5) : ℤ := (Pp_iv i j).lo / (10 ^ 7 : ℤ)

def G022_lo (A B : ℕ) : ℕ := (DG * 20 ^ 5 * 2 * (A ^ 2 + 3 * A * B + B ^ 2)) / (A ^ 2 * B ^ 2 * (A + B) ^ 3)
def G024_lo (A B : ℕ) : ℕ := (DG * 20 ^ 7 * 12 * (A ^ 4 + 5 * A ^ 3 * B + 10 * A ^ 2 * B ^ 2 + 10 * A * B ^ 3 + 2 * B ^ 4)) / (A ^ 2 * B ^ 4 * (A + B) ^ 5)
def G044_lo (A B : ℕ) : ℕ := (DG * 20 ^ 9 * 144 * (A ^ 6 + 7 * A ^ 5 * B + 21 * A ^ 4 * B ^ 2 + 35 * A ^ 3 * B ^ 3 + 21 * A ^ 2 * B ^ 4 + 7 * A * B ^ 5 + B ^ 6)) / (A ^ 4 * B ^ 4 * (A + B) ^ 7)
def G133_lo (A B : ℕ) : ℕ := (DG * 20 ^ 7 * 24 * (A ^ 2 + 5 * A * B + B ^ 2)) / (A ^ 2 * B ^ 2 * (A + B) ^ 5)
def G244_lo (A B : ℕ) : ℕ := (DG * 20 ^ 9 * 720 * (A ^ 2 + 7 * A * B + B ^ 2)) / (A ^ 2 * B ^ 2 * (A + B) ^ 7)

def D_ss_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PsZ i j * PsZ k l * (G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℤ)
def D_sp_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PsZ i j * PpZ k l * (G024_lo (se20 i + se20 j) (pe20 k + pe20 l) : ℤ)
def D_pp_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PpZ i j * PpZ k l * (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℤ)
def Ex_ss_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PsZ i k * PsZ j l * (G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℤ)
def Ex_sp_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PsZ i k * PpZ j l * (G133_lo (se20 i + pe20 j) (se20 k + pe20 l) : ℤ)
def Ex_pp0_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PpZ i k * PpZ j l * (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℤ)
def Ex_pp2_Z : ℤ := sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => PpZ i k * PpZ j l * (G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℤ)

def E2_15Z : ℤ := 480 * (D_ss_Z + 2 * D_sp_Z + D_pp_Z) - 240 * Ex_ss_Z - 160 * Ex_sp_Z - 80 * Ex_pp0_Z - 32 * Ex_pp2_Z

-- Kernel-checked integer certificates
lemma check_pos : 0 < (w_iv 0).lo ∧ 0 < N1_iv.lo ∧ 0 < N2_iv.lo ∧ 0 < Np_iv_norm.lo := by decide
lemma check_Ps_width : ∀ i j : Fin 5, (Ps_iv i j).hi - (Ps_iv i j).lo ≤ 10 ^ 7 := by decide
lemma check_Pp_width : ∀ i j : Fin 5, (Pp_iv i j).hi - (Pp_iv i j).lo ≤ 10 ^ 7 := by decide
lemma check_Ps_abs : ∀ i j : Fin 5, |PsZ i j| ≤ 455 * (DP : ℤ) := by decide
lemma check_Pp_abs : ∀ i j : Fin 5, |PpZ i j| ≤ 92 * (DP : ℤ) := by decide
lemma check_sum_abs_Ps : (sum5 fun i => sum5 fun j => |PsZ i j|) ≤ 820 * (DP : ℤ) := by decide
lemma check_sum_abs_Pp : (sum5 fun i => sum5 fun j => |PpZ i j|) ≤ 270 * (DP : ℤ) := by decide
lemma check_sum_G :
    (sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => (G022_lo (se20 i + se20 j) (se20 k + se20 l) + 1 : ℤ)) ≤ (DG : ℤ) ∧
    (sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => (G024_lo (se20 i + se20 j) (pe20 k + pe20 l) + 1 : ℤ)) ≤ (DG : ℤ) ∧
    (sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) + 1 : ℤ)) ≤ 11 * (DG : ℤ) ∧
    (sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => (G133_lo (se20 i + pe20 j) (se20 k + pe20 l) + 1 : ℤ)) ≤ (DG : ℤ) ∧
    (sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => (G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) + 1 : ℤ)) ≤ 5 * (DG : ℤ) := by decide
lemma check_final_sum :
    15 * 10000 * (E1_iv.hi * (10 ^ 18 : ℤ)) + 10000 * E2_15Z ≤ -994593 * 15 * (10 ^ 36 : ℤ) - 10000 * 15 * (10 ^ 31 : ℤ) := by decide

-- Soundness of the interval enclosures
lemma mem_Ss_iv (i j : Fin 5) : (Ss_iv i j).mem (8 / (seR i + seR j) ^ 3) := by
  have h : (8 : ℝ) / (seR i + seR j) ^ 3 = ((8 * 20 ^ 3 : ℕ) : ℝ) / (((se20 i + se20 j) ^ 3 : ℕ) : ℝ) := by
    simp only [seR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    have hne : (se20 i : ℝ) + (se20 j : ℝ) ≠ 0 := by have := se20_pos i; positivity
    field_simp [hne]
  rw [h]; exact Iv.mem_ofNatDiv (by norm_num [D1]) (pow_pos (Nat.add_pos_left (se20_pos i) _) 3)

lemma mem_Sp_iv (i j : Fin 5) : (Sp_iv i j).mem (32 / (peR i + peR j) ^ 5) := by
  have h : (32 : ℝ) / (peR i + peR j) ^ 5 = ((32 * 20 ^ 5 : ℕ) : ℝ) / (((pe20 i + pe20 j) ^ 5 : ℕ) : ℝ) := by
    simp only [peR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    have hne : (pe20 i : ℝ) + (pe20 j : ℝ) ≠ 0 := by have := pe20_pos i; positivity
    field_simp [hne]
  rw [h]; exact Iv.mem_ofNatDiv (by norm_num [D1]) (pow_pos (Nat.add_pos_left (pe20_pos i) _) 5)

lemma mem_Hs_iv (i j : Fin 5) :
    (Hs_iv i j).mem (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) := by
  have hne : (se20 i : ℝ) + (se20 j : ℝ) ≠ 0 := by
    have : 0 < se20 i := se20_pos i; positivity
  have h1 : 4 * seR i * seR j / (seR i + seR j) ^ 3 =
      ((4 * 20 * se20 i * se20 j : ℕ) : ℝ) / (((se20 i + se20 j) ^ 3 : ℕ) : ℝ) := by
    simp only [seR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hne]
  have h2 : (36 : ℝ) / (seR i + seR j) ^ 2 =
      ((36 * 20 ^ 2 : ℕ) : ℝ) / (((se20 i + se20 j) ^ 2 : ℕ) : ℝ) := by
    simp only [seR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hne]
  rw [h1, h2]
  exact Iv.mem_sub
    (Iv.mem_ofNatDiv (by norm_num [D1]) (pow_pos (Nat.add_pos_left (se20_pos i) _) 3))
    (Iv.mem_ofNatDiv (by norm_num [D1]) (pow_pos (Nat.add_pos_left (se20_pos i) _) 2))

lemma mem_Hp_iv (i j : Fin 5) :
    (Hp_iv i j).mem (16 * peR i * peR j / (peR i + peR j) ^ 5 - 72 / (peR i + peR j) ^ 4) := by
  have hne : (pe20 i : ℝ) + (pe20 j : ℝ) ≠ 0 := by
    have : 0 < pe20 i := pe20_pos i; positivity
  have h1 : 16 * peR i * peR j / (peR i + peR j) ^ 5 =
      ((16 * 20 ^ 3 * pe20 i * pe20 j : ℕ) : ℝ) / (((pe20 i + pe20 j) ^ 5 : ℕ) : ℝ) := by
    simp only [peR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hne]
  have h2 : (72 : ℝ) / (peR i + peR j) ^ 4 =
      ((72 * 20 ^ 4 : ℕ) : ℝ) / (((pe20 i + pe20 j) ^ 4 : ℕ) : ℝ) := by
    simp only [peR, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hne]
  rw [h1, h2]
  exact Iv.mem_sub
    (Iv.mem_ofNatDiv (by norm_num [D1]) (pow_pos (Nat.add_pos_left (pe20_pos i) _) 5))
    (Iv.mem_ofNatDiv (by norm_num [D1]) (pow_pos (Nat.add_pos_left (pe20_pos i) _) 4))

lemma mem_w_iv (j : Fin 5) : (w_iv j).mem (wR j) :=
  Iv.mem_sum5 fun i => Iv.mem_scaleInt (c1sZ i) (mem_Ss_iv i j)

lemma wR_zero_pos : 0 < wR 0 := by
  have h := (mem_w_iv 0).1
  have hpos : (0 : ℝ) < ((w_iv 0).lo : ℝ) / (D1 : ℝ) :=
    div_pos (by exact_mod_cast check_pos.1) (by norm_num [D1])
  linarith

lemma ov12_zero : ∑ i : Fin 5, ∑ j : Fin 5, c1sR i * c2sR j * (8 / (seR i + seR j) ^ 3) = 0 := by
  rw [Finset.sum_comm]
  have hfact : ∀ j : Fin 5, (∑ i : Fin 5, c1sR i * c2sR j * (8 / (seR i + seR j) ^ 3)) = c2sR j * wR j := by
    intro j; simp only [wR, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hfact, Fin.sum_univ_five, c2sR, c2s0R]
  have hw0 : wR 0 ≠ 0 := wR_zero_pos.ne'
  field_simp [hw0]; ring

lemma mem_c2s0_iv : c2s0_iv.mem c2s0R := by
  have hnum_eq : -((c2aZ 1 : ℝ) * wR 1 + (c2aZ 2 : ℝ) * wR 2 + (c2aZ 3 : ℝ) * wR 3 + (c2aZ 4 : ℝ) * wR 4) =
      ((-c2aZ 1 : ℤ) : ℝ) * wR 1 + ((-c2aZ 2 : ℤ) : ℝ) * wR 2 + ((-c2aZ 3 : ℤ) : ℝ) * wR 3 + ((-c2aZ 4 : ℤ) : ℝ) * wR 4 := by
    push_cast; ring
  unfold c2s0R c2s0_iv
  rw [hnum_eq]
  refine Iv.mem_divPos (by norm_num [D1]) ?_ (mem_w_iv 0) check_pos.1
  exact Iv.mem_add (Iv.mem_add (Iv.mem_add
    (Iv.mem_scaleInt (-c2aZ 1) (mem_w_iv 1)) (Iv.mem_scaleInt (-c2aZ 2) (mem_w_iv 2)))
    (Iv.mem_scaleInt (-c2aZ 3) (mem_w_iv 3))) (Iv.mem_scaleInt (-c2aZ 4) (mem_w_iv 4))

lemma mem_c2s_iv (i : Fin 5) : (c2s_iv i).mem (c2sR i) := by
  fin_cases i
  · exact mem_c2s0_iv
  · exact Iv.mem_ofInt (by norm_num [D1]) (c2aZ 1)
  · exact Iv.mem_ofInt (by norm_num [D1]) (c2aZ 2)
  · exact Iv.mem_ofInt (by norm_num [D1]) (c2aZ 3)
  · exact Iv.mem_ofInt (by norm_num [D1]) (c2aZ 4)

lemma mem_N1_iv : N1_iv.mem N1R :=
  Iv.mem_sum5 fun i => Iv.mem_sum5 fun j => by
    simpa [c1sR, mul_assoc] using Iv.mem_scaleInt (c1sZ i * c1sZ j) (mem_Ss_iv i j)

lemma mem_N2_iv : N2_iv.mem N2R :=
  Iv.mem_sum5 fun i => Iv.mem_sum5 fun j =>
    Iv.mem_mul (by norm_num [D1]) (Iv.mem_mul (by norm_num [D1]) (mem_c2s_iv i) (mem_c2s_iv j)) (mem_Ss_iv i j)

lemma mem_Np_iv_norm : Np_iv_norm.mem NpR :=
  Iv.mem_sum5 fun i => Iv.mem_sum5 fun j => by
    simpa [c2pR, mul_assoc] using Iv.mem_scaleInt (c2pZ i * c2pZ j) (mem_Sp_iv i j)

lemma N1R_pos : 0 < N1R := lt_of_lt_of_le (div_pos (by exact_mod_cast check_pos.2.1) (by norm_num [D1])) mem_N1_iv.1
lemma N2R_pos : 0 < N2R := lt_of_lt_of_le (div_pos (by exact_mod_cast check_pos.2.2.1) (by norm_num [D1])) mem_N2_iv.1
lemma NpR_pos : 0 < NpR := lt_of_lt_of_le (div_pos (by exact_mod_cast check_pos.2.2.2) (by norm_num [D1])) mem_Np_iv_norm.1

lemma mem_E1_iv : E1_iv.mem E1R := by
  have hH1 : H1_iv.mem H1R := Iv.mem_sum5 fun i => Iv.mem_sum5 fun j => by
    simpa [c1sR, mul_assoc] using Iv.mem_scaleInt (c1sZ i * c1sZ j) (mem_Hs_iv i j)
  have hH2 : H2_iv.mem H2R := Iv.mem_sum5 fun i => Iv.mem_sum5 fun j =>
    Iv.mem_mul (by norm_num [D1]) (Iv.mem_mul (by norm_num [D1]) (mem_c2s_iv i) (mem_c2s_iv j)) (mem_Hs_iv i j)
  have hHp : Hp_iv_tot.mem HpR := Iv.mem_sum5 fun i => Iv.mem_sum5 fun j => by
    simpa [c2pR, mul_assoc] using Iv.mem_scaleInt (c2pZ i * c2pZ j) (mem_Hp_iv i j)
  have h1 := Iv.mem_scaleInt 2 (Iv.mem_divPos (by norm_num [D1]) hH1 mem_N1_iv check_pos.2.1)
  have h2 := Iv.mem_scaleInt 2 (Iv.mem_divPos (by norm_num [D1]) hH2 mem_N2_iv check_pos.2.2.1)
  have h3 := Iv.mem_scaleInt 6 (Iv.mem_divPos (by norm_num [D1]) hHp mem_Np_iv_norm check_pos.2.2.2)
  simpa [E1R, E1_iv] using Iv.mem_add h1 (Iv.mem_add h2 h3)

lemma mem_Ps_iv (i j : Fin 5) : (Ps_iv i j).mem (PsR i j) := by
  have h1 : ((Iv.ofInt (D := D1) (c1sZ i * c1sZ j)).divPos N1_iv).mem (c1sR i * c1sR j / N1R) := by
    have hnum : (Iv.ofInt (D := D1) (c1sZ i * c1sZ j)).mem (c1sR i * c1sR j) := by
      simpa [c1sR] using Iv.mem_ofInt (by norm_num [D1]) (c1sZ i * c1sZ j)
    exact Iv.mem_divPos (by norm_num [D1]) hnum mem_N1_iv check_pos.2.1
  have h2 : (((c2s_iv i).mul (c2s_iv j)).divPos N2_iv).mem (c2sR i * c2sR j / N2R) :=
    Iv.mem_divPos (by norm_num [D1]) (Iv.mem_mul (by norm_num [D1]) (mem_c2s_iv i) (mem_c2s_iv j)) mem_N2_iv check_pos.2.2.1
  exact Iv.mem_add h1 h2

lemma mem_Pp_iv (i j : Fin 5) : (Pp_iv i j).mem (PpR i j) := by
  have hnum : (Iv.ofInt (D := D1) (c2pZ i * c2pZ j)).mem (c2pR i * c2pR j) := by
    simpa [c2pR] using Iv.mem_ofInt (by norm_num [D1]) (c2pZ i * c2pZ j)
  exact Iv.mem_divPos (by norm_num [D1]) hnum mem_Np_iv_norm check_pos.2.2.2

lemma PsR_approx (i j : Fin 5) : |PsR i j - (PsZ i j : ℝ) / (DP : ℝ)| ≤ 2 / (DP : ℝ) := by
  obtain ⟨hlo, hhi⟩ := mem_Ps_iv i j
  have hw : (Ps_iv i j).hi - (Ps_iv i j).lo ≤ 10 ^ 7 := check_Ps_width i j
  have hten : ((10 ^ 7 : ℤ) : ℝ) = (10 ^ 7 : ℝ) := by norm_num
  have hd1 : (PsZ i j : ℝ) * (10 ^ 7 : ℝ) ≤ ((Ps_iv i j).lo : ℝ) := by
    have h0 := edivLo_le (a := (Ps_iv i j).lo) (b := (10 ^ 7 : ℤ)) (by norm_num)
    rw [hten] at h0
    have h1 : (PsZ i j : ℝ) ≤ ((Ps_iv i j).lo : ℝ) / (10 ^ 7 : ℝ) := by simpa [PsZ] using h0
    rwa [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 7)] at h1
  have hd2 : ((Ps_iv i j).lo : ℝ) ≤ ((PsZ i j : ℝ) + 1) * (10 ^ 7 : ℝ) := by
    have h0 := le_edivHi (a := (Ps_iv i j).lo) (b := (10 ^ 7 : ℤ)) (by norm_num)
    rw [hten] at h0
    have h1 : ((Ps_iv i j).lo : ℝ) / (10 ^ 7 : ℝ) ≤ (PsZ i j : ℝ) + 1 := by
      simpa [PsZ, Int.cast_add, Int.cast_one] using h0
    rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 7)] at h1
  have hwr : ((Ps_iv i j).hi : ℝ) - ((Ps_iv i j).lo : ℝ) ≤ (10 ^ 7 : ℝ) := by exact_mod_cast hw
  have hD : (D1 : ℝ) = (DP : ℝ) * (10 ^ 7 : ℝ) := by norm_num [D1, DP]
  have hDPp : (0 : ℝ) < (DP : ℝ) := by norm_num [DP]
  rw [abs_le]
  constructor
  · have : (PsZ i j : ℝ) / (DP : ℝ) ≤ ((Ps_iv i j).lo : ℝ) / (D1 : ℝ) := by
      rw [hD, div_le_div_iff₀ hDPp (by positivity)]; nlinarith
    linarith [show (0 : ℝ) ≤ 2 / (DP : ℝ) by positivity]
  · have : ((Ps_iv i j).hi : ℝ) / (D1 : ℝ) ≤ ((PsZ i j : ℝ) + 2) / (DP : ℝ) := by
      rw [hD, div_le_div_iff₀ (by positivity) hDPp]; nlinarith
    have : ((PsZ i j : ℝ) + 2) / (DP : ℝ) = (PsZ i j : ℝ) / (DP : ℝ) + 2 / (DP : ℝ) := by ring
    linarith

lemma PpR_approx (i j : Fin 5) : |PpR i j - (PpZ i j : ℝ) / (DP : ℝ)| ≤ 2 / (DP : ℝ) := by
  obtain ⟨hlo, hhi⟩ := mem_Pp_iv i j
  have hw : (Pp_iv i j).hi - (Pp_iv i j).lo ≤ 10 ^ 7 := check_Pp_width i j
  have hten : ((10 ^ 7 : ℤ) : ℝ) = (10 ^ 7 : ℝ) := by norm_num
  have hd1 : (PpZ i j : ℝ) * (10 ^ 7 : ℝ) ≤ ((Pp_iv i j).lo : ℝ) := by
    have h0 := edivLo_le (a := (Pp_iv i j).lo) (b := (10 ^ 7 : ℤ)) (by norm_num)
    rw [hten] at h0
    have h1 : (PpZ i j : ℝ) ≤ ((Pp_iv i j).lo : ℝ) / (10 ^ 7 : ℝ) := by simpa [PpZ] using h0
    rwa [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 7)] at h1
  have hd2 : ((Pp_iv i j).lo : ℝ) ≤ ((PpZ i j : ℝ) + 1) * (10 ^ 7 : ℝ) := by
    have h0 := le_edivHi (a := (Pp_iv i j).lo) (b := (10 ^ 7 : ℤ)) (by norm_num)
    rw [hten] at h0
    have h1 : ((Pp_iv i j).lo : ℝ) / (10 ^ 7 : ℝ) ≤ (PpZ i j : ℝ) + 1 := by
      simpa [PpZ, Int.cast_add, Int.cast_one] using h0
    rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 7)] at h1
  have hwr : ((Pp_iv i j).hi : ℝ) - ((Pp_iv i j).lo : ℝ) ≤ (10 ^ 7 : ℝ) := by exact_mod_cast hw
  have hD : (D1 : ℝ) = (DP : ℝ) * (10 ^ 7 : ℝ) := by norm_num [D1, DP]
  have hDPp : (0 : ℝ) < (DP : ℝ) := by norm_num [DP]
  rw [abs_le]
  constructor
  · have : (PpZ i j : ℝ) / (DP : ℝ) ≤ ((Pp_iv i j).lo : ℝ) / (D1 : ℝ) := by
      rw [hD, div_le_div_iff₀ hDPp (by positivity)]; nlinarith
    linarith [show (0 : ℝ) ≤ 2 / (DP : ℝ) by positivity]
  · have : ((Pp_iv i j).hi : ℝ) / (D1 : ℝ) ≤ ((PpZ i j : ℝ) + 2) / (DP : ℝ) := by
      rw [hD, div_le_div_iff₀ (by positivity) hDPp]; nlinarith
    have : ((PpZ i j : ℝ) + 2) / (DP : ℝ) = (PpZ i j : ℝ) / (DP : ℝ) + 2 / (DP : ℝ) := by ring
    linarith

lemma G022_bracket {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (G022_lo A B : ℝ) / (DG : ℝ) ≤ G_val 0 2 2 ((A : ℝ) / 20) ((B : ℝ) / 20) ∧
    G_val 0 2 2 ((A : ℝ) / 20) ((B : ℝ) / 20) ≤ ((G022_lo A B + 1 : ℕ) : ℝ) / (DG : ℝ) := by
  have hAr : (0 : ℝ) < (A : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hA) (by norm_num)
  have hBr : (0 : ℝ) < (B : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hB) (by norm_num)
  have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hABne : (A : ℝ) + (B : ℝ) ≠ 0 := by positivity
  rw [G_val_022 hAr hBr]
  have heq : 2 * (((A : ℝ) / 20) ^ 2 + 3 * ((A : ℝ) / 20) * ((B : ℝ) / 20) + ((B : ℝ) / 20) ^ 2) /
      (((A : ℝ) / 20) ^ 2 * ((B : ℝ) / 20) ^ 2 * ((A : ℝ) / 20 + (B : ℝ) / 20) ^ 3) =
      ((20 ^ 5 * 2 * (A ^ 2 + 3 * A * B + B ^ 2) : ℕ) : ℝ) / ((A ^ 2 * B ^ 2 * (A + B) ^ 3 : ℕ) : ℝ) := by
    push_cast; field_simp [hAne, hBne, hABne]; ring
  rw [heq]
  have hden : 0 < A ^ 2 * B ^ 2 * (A + B) ^ 3 := by positivity
  simpa only [G022_lo, mul_assoc] using nat_div_bracket (D := DG) (by norm_num [DG]) hden

lemma G024_bracket {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (G024_lo A B : ℝ) / (DG : ℝ) ≤ G_val 0 2 4 ((A : ℝ) / 20) ((B : ℝ) / 20) ∧
    G_val 0 2 4 ((A : ℝ) / 20) ((B : ℝ) / 20) ≤ ((G024_lo A B + 1 : ℕ) : ℝ) / (DG : ℝ) := by
  have hAr : (0 : ℝ) < (A : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hA) (by norm_num)
  have hBr : (0 : ℝ) < (B : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hB) (by norm_num)
  have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hABne : (A : ℝ) + (B : ℝ) ≠ 0 := by positivity
  rw [G_val_024 hAr hBr]
  have heq : 12 * (((A : ℝ) / 20) ^ 4 + 5 * ((A : ℝ) / 20) ^ 3 * ((B : ℝ) / 20) +
        10 * ((A : ℝ) / 20) ^ 2 * ((B : ℝ) / 20) ^ 2 + 10 * ((A : ℝ) / 20) * ((B : ℝ) / 20) ^ 3 +
        2 * ((B : ℝ) / 20) ^ 4) /
      (((A : ℝ) / 20) ^ 2 * ((B : ℝ) / 20) ^ 4 * ((A : ℝ) / 20 + (B : ℝ) / 20) ^ 5) =
      ((20 ^ 7 * 12 * (A ^ 4 + 5 * A ^ 3 * B + 10 * A ^ 2 * B ^ 2 + 10 * A * B ^ 3 + 2 * B ^ 4) : ℕ) : ℝ) /
        ((A ^ 2 * B ^ 4 * (A + B) ^ 5 : ℕ) : ℝ) := by
    push_cast; field_simp [hAne, hBne, hABne]; ring
  rw [heq]
  have hden : 0 < A ^ 2 * B ^ 4 * (A + B) ^ 5 := by positivity
  simpa only [G024_lo, mul_assoc] using nat_div_bracket (D := DG) (by norm_num [DG]) hden

lemma G044_bracket {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (G044_lo A B : ℝ) / (DG : ℝ) ≤ G_val 0 4 4 ((A : ℝ) / 20) ((B : ℝ) / 20) ∧
    G_val 0 4 4 ((A : ℝ) / 20) ((B : ℝ) / 20) ≤ ((G044_lo A B + 1 : ℕ) : ℝ) / (DG : ℝ) := by
  have hAr : (0 : ℝ) < (A : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hA) (by norm_num)
  have hBr : (0 : ℝ) < (B : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hB) (by norm_num)
  have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hABne : (A : ℝ) + (B : ℝ) ≠ 0 := by positivity
  rw [G_val_044 hAr hBr]
  have heq : 144 * (((A : ℝ) / 20) ^ 6 + 7 * ((A : ℝ) / 20) ^ 5 * ((B : ℝ) / 20) +
        21 * ((A : ℝ) / 20) ^ 4 * ((B : ℝ) / 20) ^ 2 + 35 * ((A : ℝ) / 20) ^ 3 * ((B : ℝ) / 20) ^ 3 +
        21 * ((A : ℝ) / 20) ^ 2 * ((B : ℝ) / 20) ^ 4 + 7 * ((A : ℝ) / 20) * ((B : ℝ) / 20) ^ 5 +
        ((B : ℝ) / 20) ^ 6) /
      (((A : ℝ) / 20) ^ 4 * ((B : ℝ) / 20) ^ 4 * ((A : ℝ) / 20 + (B : ℝ) / 20) ^ 7) =
      ((20 ^ 9 * 144 * (A ^ 6 + 7 * A ^ 5 * B + 21 * A ^ 4 * B ^ 2 + 35 * A ^ 3 * B ^ 3 +
        21 * A ^ 2 * B ^ 4 + 7 * A * B ^ 5 + B ^ 6) : ℕ) : ℝ) /
        ((A ^ 4 * B ^ 4 * (A + B) ^ 7 : ℕ) : ℝ) := by
    push_cast; field_simp [hAne, hBne, hABne]; ring
  rw [heq]
  have hden : 0 < A ^ 4 * B ^ 4 * (A + B) ^ 7 := by positivity
  simpa only [G044_lo, mul_assoc] using nat_div_bracket (D := DG) (by norm_num [DG]) hden

lemma G133_bracket {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (G133_lo A B : ℝ) / (DG : ℝ) ≤ G_val 1 3 3 ((A : ℝ) / 20) ((B : ℝ) / 20) ∧
    G_val 1 3 3 ((A : ℝ) / 20) ((B : ℝ) / 20) ≤ ((G133_lo A B + 1 : ℕ) : ℝ) / (DG : ℝ) := by
  have hAr : (0 : ℝ) < (A : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hA) (by norm_num)
  have hBr : (0 : ℝ) < (B : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hB) (by norm_num)
  have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hABne : (A : ℝ) + (B : ℝ) ≠ 0 := by positivity
  rw [G_val_133 hAr hBr]
  have heq : 24 * (((A : ℝ) / 20) ^ 2 + 5 * ((A : ℝ) / 20) * ((B : ℝ) / 20) + ((B : ℝ) / 20) ^ 2) /
      (((A : ℝ) / 20) ^ 2 * ((B : ℝ) / 20) ^ 2 * ((A : ℝ) / 20 + (B : ℝ) / 20) ^ 5) =
      ((20 ^ 7 * 24 * (A ^ 2 + 5 * A * B + B ^ 2) : ℕ) : ℝ) / ((A ^ 2 * B ^ 2 * (A + B) ^ 5 : ℕ) : ℝ) := by
    push_cast; field_simp [hAne, hBne, hABne]; ring
  rw [heq]
  have hden : 0 < A ^ 2 * B ^ 2 * (A + B) ^ 5 := by positivity
  simpa only [G133_lo, mul_assoc] using nat_div_bracket (D := DG) (by norm_num [DG]) hden

lemma G244_bracket {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    (G244_lo A B : ℝ) / (DG : ℝ) ≤ G_val 2 4 4 ((A : ℝ) / 20) ((B : ℝ) / 20) ∧
    G_val 2 4 4 ((A : ℝ) / 20) ((B : ℝ) / 20) ≤ ((G244_lo A B + 1 : ℕ) : ℝ) / (DG : ℝ) := by
  have hAr : (0 : ℝ) < (A : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hA) (by norm_num)
  have hBr : (0 : ℝ) < (B : ℝ) / 20 := div_pos (Nat.cast_pos.mpr hB) (by norm_num)
  have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hABne : (A : ℝ) + (B : ℝ) ≠ 0 := by positivity
  rw [G_val_244 hAr hBr]
  have heq : 720 * (((A : ℝ) / 20) ^ 2 + 7 * ((A : ℝ) / 20) * ((B : ℝ) / 20) + ((B : ℝ) / 20) ^ 2) /
      (((A : ℝ) / 20) ^ 2 * ((B : ℝ) / 20) ^ 2 * ((A : ℝ) / 20 + (B : ℝ) / 20) ^ 7) =
      ((20 ^ 9 * 720 * (A ^ 2 + 7 * A * B + B ^ 2) : ℕ) : ℝ) / ((A ^ 2 * B ^ 2 * (A + B) ^ 7 : ℕ) : ℝ) := by
    push_cast; field_simp [hAne, hBne, hABne]; ring
  rw [heq]
  have hden : 0 < A ^ 2 * B ^ 2 * (A + B) ^ 7 := by positivity
  simpa only [G244_lo, mul_assoc] using nat_div_bracket (D := DG) (by norm_num [DG]) hden

/-- Generic perturbation bound for a 4-index product sum `∑ i j k l, A * B * G`. -/
lemma term_approx_bound {A Ahat B Bhat G Ghat epsP epsG MA MB : ℝ}
    (hepsP : 0 ≤ epsP) (hepsG : 0 ≤ epsG)
    (hA : |A - Ahat| ≤ epsP) (hB : |B - Bhat| ≤ epsP)
    (hMA : |Ahat| ≤ MA) (hMB : |Bhat| ≤ MB)
    (hGlo : Ghat ≤ G) (hGhi : G ≤ Ghat + epsG) (hGnn : 0 ≤ Ghat) :
    |A * B * G - Ahat * Bhat * Ghat| ≤
      epsP * (MA + MB + epsP) * (Ghat + epsG) + |Ahat| * |Bhat| * epsG := by
  have hG0 : 0 ≤ G := le_trans hGnn hGlo
  have hBabs : |B| ≤ MB + epsP := by
    have : |B| - |Bhat| ≤ |B - Bhat| := abs_sub_abs_le_abs_sub B Bhat
    linarith
  have hGd : |G - Ghat| ≤ epsG := by rw [abs_of_nonneg (sub_nonneg.mpr hGlo)]; linarith
  have hdecomp : A * B * G - Ahat * Bhat * Ghat =
      (A - Ahat) * B * G + Ahat * (B - Bhat) * G + Ahat * Bhat * (G - Ghat) := by ring
  rw [hdecomp]
  calc |(A - Ahat) * B * G + Ahat * (B - Bhat) * G + Ahat * Bhat * (G - Ghat)|
      ≤ |(A - Ahat) * B * G + Ahat * (B - Bhat) * G| + |Ahat * Bhat * (G - Ghat)| := abs_add_le _ _
    _ ≤ |(A - Ahat) * B * G| + |Ahat * (B - Bhat) * G| + |Ahat * Bhat * (G - Ghat)| := by
        linarith [abs_add_le ((A - Ahat) * B * G) (Ahat * (B - Bhat) * G)]
    _ = |A - Ahat| * |B| * G + |Ahat| * |B - Bhat| * G + |Ahat| * |Bhat| * |G - Ghat| := by
        simp only [abs_mul, abs_of_nonneg hG0]
    _ ≤ epsP * (MB + epsP) * (Ghat + epsG) + MA * epsP * (Ghat + epsG) + |Ahat| * |Bhat| * epsG := by
        have h1 : |A - Ahat| * |B| * G ≤ epsP * (MB + epsP) * (Ghat + epsG) := by
          have ha1 : |A - Ahat| * |B| ≤ epsP * (MB + epsP) :=
            mul_le_mul hA hBabs (abs_nonneg B) hepsP
          exact mul_le_mul ha1 hGhi hG0 (mul_nonneg hepsP (by linarith [abs_nonneg Bhat]))
        have h2 : |Ahat| * |B - Bhat| * G ≤ MA * epsP * (Ghat + epsG) := by
          have ha2 : |Ahat| * |B - Bhat| ≤ MA * epsP :=
            mul_le_mul hMA hB (abs_nonneg _) (le_trans (abs_nonneg _) hMA)
          exact mul_le_mul ha2 hGhi hG0 (mul_nonneg (le_trans (abs_nonneg _) hMA) hepsP)
        have h3 : |Ahat| * |Bhat| * |G - Ghat| ≤ |Ahat| * |Bhat| * epsG :=
          mul_le_mul_of_nonneg_left hGd (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        linarith
    _ = epsP * (MA + MB + epsP) * (Ghat + epsG) + |Ahat| * |Bhat| * epsG := by ring

noncomputable def D_ssR : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PsR i j * PsR k l * G_val 0 2 2 (seR i + seR j) (seR k + seR l)
noncomputable def D_spR : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PsR i j * PpR k l * G_val 0 2 4 (seR i + seR j) (peR k + peR l)
noncomputable def D_ppR : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PpR i j * PpR k l * G_val 0 4 4 (peR i + peR j) (peR k + peR l)
noncomputable def Ex_ssR : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PsR i k * PsR j l * G_val 0 2 2 (seR i + seR j) (seR k + seR l)
noncomputable def Ex_spR : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PsR i k * PpR j l * G_val 1 3 3 (seR i + peR j) (seR k + peR l)
noncomputable def Ex_pp0R : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PpR i k * PpR j l * G_val 0 4 4 (peR i + peR j) (peR k + peR l)
noncomputable def Ex_pp2R : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, PpR i k * PpR j l * G_val 2 4 4 (peR i + peR j) (peR k + peR l)

lemma sum4_abs_diff_bound_direct
    {A Ahat B Bhat : Fin 5 → Fin 5 → ℝ} {G Ghat : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    {MA MB SA SB SG : ℝ}
    (hA : ∀ i j, |A i j - Ahat i j| ≤ 2 / (DP : ℝ))
    (hB : ∀ k l, |B k l - Bhat k l| ≤ 2 / (DP : ℝ))
    (hMA : ∀ i j, |Ahat i j| ≤ MA) (hMB : ∀ k l, |Bhat k l| ≤ MB)
    (hSA : (∑ i : Fin 5, ∑ j : Fin 5, |Ahat i j|) ≤ SA)
    (hSB : (∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l|) ≤ SB)
    (hG : ∀ i j k l, 0 ≤ Ghat i j k l ∧ Ghat i j k l ≤ G i j k l ∧ G i j k l ≤ Ghat i j k l + 1 / (DG : ℝ))
    (hSG : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, (Ghat i j k l + 1 / (DG : ℝ))) ≤ SG) :
    |(∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, A i j * B k l * G i j k l) -
     (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, Ahat i j * Bhat k l * Ghat i j k l)| ≤
      (2 / (DP : ℝ)) * (MA + MB + 1) * SG + SA * SB / (DG : ℝ) := by
  have hepsP : (0 : ℝ) ≤ 2 / (DP : ℝ) := by norm_num [DP]
  have hepsP1 : (2 : ℝ) / (DP : ℝ) ≤ 1 := by norm_num [DP]
  have hepsG : (0 : ℝ) ≤ 1 / (DG : ℝ) := by norm_num [DG]
  have hMA0 : 0 ≤ MA := le_trans (abs_nonneg _) (hMA 0 0)
  have hMB0 : 0 ≤ MB := le_trans (abs_nonneg _) (hMB 0 0)
  have hSA0 : 0 ≤ SA := le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hSA
  have hSB0 : 0 ≤ SB := le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hSB
  simp_rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hstep : ∀ i : Fin 5,
      |∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, (A i j * B k l * G i j k l - Ahat i j * Bhat k l * Ghat i j k l)| ≤
      ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        ((2 / (DP : ℝ)) * (MA + MB + 1) * (Ghat i j k l + 1 / (DG : ℝ)) + |Ahat i j| * |Bhat k l| * (1 / (DG : ℝ))) := by
    intro i
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => ?_)
    obtain ⟨hgnn, hglo, hghi⟩ := hG i j k l
    have hterm := term_approx_bound hepsP hepsG (hA i j) (hB k l) (hMA i j) (hMB k l) hglo hghi hgnn
    have hmono : (2 / (DP : ℝ)) * (MA + MB + 2 / (DP : ℝ)) * (Ghat i j k l + 1 / (DG : ℝ)) ≤
        (2 / (DP : ℝ)) * (MA + MB + 1) * (Ghat i j k l + 1 / (DG : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hepsP) (by linarith)
    linarith
  refine le_trans (Finset.sum_le_sum fun i _ => hstep i) ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hprod : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, |Ahat i j| * |Bhat k l| * (1 / (DG : ℝ))) =
      (∑ i : Fin 5, ∑ j : Fin 5, |Ahat i j|) * (∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l|) / (DG : ℝ) := by
    have h1 : ∀ i j : Fin 5, (∑ k : Fin 5, ∑ l : Fin 5, |Ahat i j| * |Bhat k l| * (1 / (DG : ℝ))) =
        |Ahat i j| * ((∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l|) * (1 / (DG : ℝ))) := by
      intro i j
      calc ∑ k : Fin 5, ∑ l : Fin 5, |Ahat i j| * |Bhat k l| * (1 / (DG : ℝ))
          = ∑ k : Fin 5, ∑ l : Fin 5, |Ahat i j| * (|Bhat k l| * (1 / (DG : ℝ))) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        _ = |Ahat i j| * ∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l| * (1 / (DG : ℝ)) := by
              simp_rw [← Finset.mul_sum]
        _ = |Ahat i j| * ((∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l|) * (1 / (DG : ℝ))) := by
              simp_rw [← Finset.sum_mul]
    simp_rw [h1, ← Finset.sum_mul]; ring
  rw [hprod]
  have hterm1 : (2 / (DP : ℝ)) * (MA + MB + 1) *
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, (Ghat i j k l + 1 / (DG : ℝ))) ≤
      (2 / (DP : ℝ)) * (MA + MB + 1) * SG :=
    mul_le_mul_of_nonneg_left hSG (mul_nonneg hepsP (by linarith))
  have hterm2 : (∑ i : Fin 5, ∑ j : Fin 5, |Ahat i j|) * (∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l|) / (DG : ℝ) ≤
      SA * SB / (DG : ℝ) := by
    have hnnA : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, |Ahat i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnnB : 0 ≤ ∑ k : Fin 5, ∑ l : Fin 5, |Bhat k l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact div_le_div_of_nonneg_right (mul_le_mul hSA hSB hnnB hSA0) (by norm_num [DG])
  linarith

lemma sum4_abs_diff_bound_exch
    {A Ahat B Bhat : Fin 5 → Fin 5 → ℝ} {G Ghat : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    {MA MB SA SB SG : ℝ}
    (hA : ∀ i k, |A i k - Ahat i k| ≤ 2 / (DP : ℝ))
    (hB : ∀ j l, |B j l - Bhat j l| ≤ 2 / (DP : ℝ))
    (hMA : ∀ i k, |Ahat i k| ≤ MA) (hMB : ∀ j l, |Bhat j l| ≤ MB)
    (hSA : (∑ i : Fin 5, ∑ k : Fin 5, |Ahat i k|) ≤ SA)
    (hSB : (∑ j : Fin 5, ∑ l : Fin 5, |Bhat j l|) ≤ SB)
    (hG : ∀ i j k l, 0 ≤ Ghat i j k l ∧ Ghat i j k l ≤ G i j k l ∧ G i j k l ≤ Ghat i j k l + 1 / (DG : ℝ))
    (hSG : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, (Ghat i j k l + 1 / (DG : ℝ))) ≤ SG) :
    |(∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, A i k * B j l * G i j k l) -
     (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, Ahat i k * Bhat j l * Ghat i j k l)| ≤
      (2 / (DP : ℝ)) * (MA + MB + 1) * SG + SA * SB / (DG : ℝ) := by
  have h1 : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, A i k * B j l * G i j k l) =
      ∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, A i k * B j l * G i j k l :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, Ahat i k * Bhat j l * Ghat i j k l) =
      ∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, Ahat i k * Bhat j l * Ghat i j k l :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hSG' : (∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, (Ghat i j k l + 1 / (DG : ℝ))) ≤ SG := by
    have hsw : (∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, (Ghat i j k l + 1 / (DG : ℝ))) =
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, (Ghat i j k l + 1 / (DG : ℝ)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsw]; exact hSG
  rw [h1, h2]
  exact sum4_abs_diff_bound_direct hA hB hMA hMB hSA hSB (fun i k j l => hG i j k l) hSG'

lemma cast_sum2_Z (f : Fin 5 → Fin 5 → ℤ) :
    ((sum5 fun i => sum5 fun j => f i j : ℤ) : ℝ) =
      ∑ i : Fin 5, ∑ j : Fin 5, (f i j : ℝ) := by
  simp_rw [← sum_fin5_eq, Int.cast_sum]

lemma cast_sum4_Z (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) :
    ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => f i j k l : ℤ) : ℝ) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, (f i j k l : ℝ) := by
  simp_rw [← sum_fin5_eq, Int.cast_sum]

lemma sum4_scaled_eq (A B : Fin 5 → Fin 5 → ℤ) (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℕ) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((A i j : ℝ) / (DP : ℝ)) * ((B k l : ℝ) / (DP : ℝ)) * ((G i j k l : ℝ) / (DG : ℝ))) =
    ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => A i j * B k l * (G i j k l : ℤ) : ℤ) : ℝ) /
      (10 ^ 36 : ℝ) := by
  have hscale : (DP : ℝ) ^ 2 * (DG : ℝ) = (10 ^ 36 : ℝ) := by norm_num [DP, DG]
  rw [cast_sum4_Z, ← hscale]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring

lemma sum4_scaled_eq_exch (A B : Fin 5 → Fin 5 → ℤ) (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℕ) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((A i k : ℝ) / (DP : ℝ)) * ((B j l : ℝ) / (DP : ℝ)) * ((G i j k l : ℝ) / (DG : ℝ))) =
    ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l => A i k * B j l * (G i j k l : ℤ) : ℤ) : ℝ) /
      (10 ^ 36 : ℝ) := by
  have hscale : (DP : ℝ) ^ 2 * (DG : ℝ) = (10 ^ 36 : ℝ) := by norm_num [DP, DG]
  rw [cast_sum4_Z, ← hscale]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring

lemma closedShell_energy_le :
    E1R + 32 * (D_ssR + 2 * D_spR + D_ppR) -
      8 * (2 * Ex_ssR + (4 / 3) * Ex_spR + (2 / 3) * Ex_pp0R + (4 / 15) * Ex_pp2R) ≤
      (-994593 / 10000 : ℝ) := by
  let PsHat : Fin 5 → Fin 5 → ℝ := fun i j => (PsZ i j : ℝ) / (DP : ℝ)
  let PpHat : Fin 5 → Fin 5 → ℝ := fun i j => (PpZ i j : ℝ) / (DP : ℝ)
  have hDPp : (0 : ℝ) < (DP : ℝ) := by norm_num [DP]
  have hDGp : (0 : ℝ) < (DG : ℝ) := by norm_num [DG]
  have hMAs : ∀ i j, |PsHat i j| ≤ 455 := fun i j => by
    have h : ((|PsZ i j| : ℤ) : ℝ) ≤ (455 * (DP : ℤ) : ℤ) := by exact_mod_cast check_Ps_abs i j
    simp only [PsHat, abs_div, abs_of_pos hDPp]; rw [div_le_iff₀ hDPp]
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
  have hMAp : ∀ i j, |PpHat i j| ≤ 92 := fun i j => by
    have h : ((|PpZ i j| : ℤ) : ℝ) ≤ (92 * (DP : ℤ) : ℤ) := by exact_mod_cast check_Pp_abs i j
    simp only [PpHat, abs_div, abs_of_pos hDPp]; rw [div_le_iff₀ hDPp]
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
  have hSAs : (∑ i : Fin 5, ∑ j : Fin 5, |PsHat i j|) ≤ 820 := by
    have h : ((sum5 fun i => sum5 fun j => |PsZ i j| : ℤ) : ℝ) ≤ (820 * (DP : ℤ) : ℤ) := by
      exact_mod_cast check_sum_abs_Ps
    rw [cast_sum2_Z] at h
    simp only [PsHat, abs_div, abs_of_pos hDPp, ← Finset.sum_div]; rw [div_le_iff₀ hDPp]
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
  have hSAp : (∑ i : Fin 5, ∑ j : Fin 5, |PpHat i j|) ≤ 270 := by
    have h : ((sum5 fun i => sum5 fun j => |PpZ i j| : ℤ) : ℝ) ≤ (270 * (DP : ℤ) : ℤ) := by
      exact_mod_cast check_sum_abs_Pp
    rw [cast_sum2_Z] at h
    simp only [PpHat, abs_div, abs_of_pos hDPp, ← Finset.sum_div]; rw [div_le_iff₀ hDPp]
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
  have hse_add : ∀ i j : Fin 5, seR i + seR j = ((se20 i + se20 j : ℕ) : ℝ) / 20 := fun i j => by
    simp only [seR, Nat.cast_add]; ring
  have hpe_add : ∀ i j : Fin 5, peR i + peR j = ((pe20 i + pe20 j : ℕ) : ℝ) / 20 := fun i j => by
    simp only [peR, Nat.cast_add]; ring
  have hsp_add : ∀ i j : Fin 5, seR i + peR j = ((se20 i + pe20 j : ℕ) : ℝ) / 20 := fun i j => by
    simp only [seR, peR, Nat.cast_add]; ring
  -- Bracket sums for the 5 G tables
  have hGss_sum : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ))) ≤ 1 := by
    have h : ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l =>
        (G022_lo (se20 i + se20 j) (se20 k + se20 l) + 1 : ℤ) : ℤ) : ℝ) ≤ ((DG : ℤ) : ℝ) := by
      exact_mod_cast check_sum_G.1
    rw [cast_sum4_Z] at h
    simp_rw [← add_div, ← Finset.sum_div]; rw [div_le_iff₀ hDGp, one_mul]
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using h
  have hGsp0_sum : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((G024_lo (se20 i + se20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ))) ≤ 1 := by
    have h : ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l =>
        (G024_lo (se20 i + se20 j) (pe20 k + pe20 l) + 1 : ℤ) : ℤ) : ℝ) ≤ ((DG : ℤ) : ℝ) := by
      exact_mod_cast check_sum_G.2.1
    rw [cast_sum4_Z] at h
    simp_rw [← add_div, ← Finset.sum_div]; rw [div_le_iff₀ hDGp, one_mul]
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using h
  have hGpp0_sum : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ))) ≤ 11 := by
    have h : ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l =>
        (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) + 1 : ℤ) : ℤ) : ℝ) ≤ ((11 * (DG : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast check_sum_G.2.2.1
    rw [cast_sum4_Z] at h
    simp_rw [← add_div, ← Finset.sum_div]; rw [div_le_iff₀ hDGp]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using h
  have hGsp1_sum : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((G133_lo (se20 i + pe20 j) (se20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ))) ≤ 1 := by
    have h : ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l =>
        (G133_lo (se20 i + pe20 j) (se20 k + pe20 l) + 1 : ℤ) : ℤ) : ℝ) ≤ ((DG : ℤ) : ℝ) := by
      exact_mod_cast check_sum_G.2.2.2.1
    rw [cast_sum4_Z] at h
    simp_rw [← add_div, ← Finset.sum_div]; rw [div_le_iff₀ hDGp, one_mul]
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using h
  have hGpp2_sum : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      ((G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ))) ≤ 5 := by
    have h : ((sum5 fun i => sum5 fun j => sum5 fun k => sum5 fun l =>
        (G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) + 1 : ℤ) : ℤ) : ℝ) ≤ ((5 * (DG : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast check_sum_G.2.2.2.2
    rw [cast_sum4_Z] at h
    simp_rw [← add_div, ← Finset.sum_div]; rw [div_le_iff₀ hDGp]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using h
  -- Relate the 7 real sums to their `ℤ`-scaled counterparts
  have hDss_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PsHat i j * PsHat k l * ((G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℝ) / (DG : ℝ))) =
      (D_ss_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq PsZ PsZ fun i j k l => G022_lo (se20 i + se20 j) (se20 k + se20 l)
  have hDsp_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PsHat i j * PpHat k l * ((G024_lo (se20 i + se20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ))) =
      (D_sp_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq PsZ PpZ fun i j k l => G024_lo (se20 i + se20 j) (pe20 k + pe20 l)
  have hDpp_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PpHat i j * PpHat k l * ((G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ))) =
      (D_pp_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq PpZ PpZ fun i j k l => G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l)
  have hEss_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PsHat i k * PsHat j l * ((G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℝ) / (DG : ℝ))) =
      (Ex_ss_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq_exch PsZ PsZ fun i j k l => G022_lo (se20 i + se20 j) (se20 k + se20 l)
  have hEsp_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PsHat i k * PpHat j l * ((G133_lo (se20 i + pe20 j) (se20 k + pe20 l) : ℝ) / (DG : ℝ))) =
      (Ex_sp_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq_exch PsZ PpZ fun i j k l => G133_lo (se20 i + pe20 j) (se20 k + pe20 l)
  have hEpp0_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PpHat i k * PpHat j l * ((G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ))) =
      (Ex_pp0_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq_exch PpZ PpZ fun i j k l => G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l)
  have hEpp2_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      PpHat i k * PpHat j l * ((G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ))) =
      (Ex_pp2_Z : ℝ) / (10 ^ 36 : ℝ) :=
    sum4_scaled_eq_exch PpZ PpZ fun i j k l => G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l)
  -- Pointwise G brackets
  have hG022 : ∀ i j k l : Fin 5,
      0 ≤ (G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℝ) / (DG : ℝ) ∧
      (G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℝ) / (DG : ℝ) ≤ G_val 0 2 2 (seR i + seR j) (seR k + seR l) ∧
      G_val 0 2 2 (seR i + seR j) (seR k + seR l) ≤ (G022_lo (se20 i + se20 j) (se20 k + se20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ) := by
    intro i j k l
    rw [hse_add, hse_add]
    obtain ⟨h1, h2⟩ := G022_bracket (Nat.add_pos_left (se20_pos i) _) (Nat.add_pos_left (se20_pos k) _)
    exact ⟨by positivity, h1, by simpa only [Nat.cast_add, Nat.cast_one, add_div] using h2⟩
  have hG024 : ∀ i j k l : Fin 5,
      0 ≤ (G024_lo (se20 i + se20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) ∧
      (G024_lo (se20 i + se20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) ≤ G_val 0 2 4 (seR i + seR j) (peR k + peR l) ∧
      G_val 0 2 4 (seR i + seR j) (peR k + peR l) ≤ (G024_lo (se20 i + se20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ) := by
    intro i j k l
    rw [hse_add, hpe_add]
    obtain ⟨h1, h2⟩ := G024_bracket (Nat.add_pos_left (se20_pos i) _) (Nat.add_pos_left (pe20_pos k) _)
    exact ⟨by positivity, h1, by simpa only [Nat.cast_add, Nat.cast_one, add_div] using h2⟩
  have hG044 : ∀ i j k l : Fin 5,
      0 ≤ (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) ∧
      (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) ≤ G_val 0 4 4 (peR i + peR j) (peR k + peR l) ∧
      G_val 0 4 4 (peR i + peR j) (peR k + peR l) ≤ (G044_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ) := by
    intro i j k l
    rw [hpe_add, hpe_add]
    obtain ⟨h1, h2⟩ := G044_bracket (Nat.add_pos_left (pe20_pos i) _) (Nat.add_pos_left (pe20_pos k) _)
    exact ⟨by positivity, h1, by simpa only [Nat.cast_add, Nat.cast_one, add_div] using h2⟩
  have hG133 : ∀ i j k l : Fin 5,
      0 ≤ (G133_lo (se20 i + pe20 j) (se20 k + pe20 l) : ℝ) / (DG : ℝ) ∧
      (G133_lo (se20 i + pe20 j) (se20 k + pe20 l) : ℝ) / (DG : ℝ) ≤ G_val 1 3 3 (seR i + peR j) (seR k + peR l) ∧
      G_val 1 3 3 (seR i + peR j) (seR k + peR l) ≤ (G133_lo (se20 i + pe20 j) (se20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ) := by
    intro i j k l
    rw [hsp_add, hsp_add]
    obtain ⟨h1, h2⟩ := G133_bracket (Nat.add_pos_left (se20_pos i) _) (Nat.add_pos_left (se20_pos k) _)
    exact ⟨by positivity, h1, by simpa only [Nat.cast_add, Nat.cast_one, add_div] using h2⟩
  have hG244' : ∀ i j k l : Fin 5,
      0 ≤ (G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) ∧
      (G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) ≤ G_val 2 4 4 (peR i + peR j) (peR k + peR l) ∧
      G_val 2 4 4 (peR i + peR j) (peR k + peR l) ≤ (G244_lo (pe20 i + pe20 j) (pe20 k + pe20 l) : ℝ) / (DG : ℝ) + 1 / (DG : ℝ) := by
    intro i j k l
    rw [hpe_add, hpe_add]
    obtain ⟨h1, h2⟩ := G244_bracket (Nat.add_pos_left (pe20_pos i) _) (Nat.add_pos_left (pe20_pos k) _)
    exact ⟨by positivity, h1, by simpa only [Nat.cast_add, Nat.cast_one, add_div] using h2⟩
  -- Apply the 7 perturbation bounds
  have bDss : |D_ssR - (D_ss_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (455 + 455 + 1) * 1 + 820 * 820 / (DG : ℝ) := by
    rw [← hDss_eq]; exact sum4_abs_diff_bound_direct PsR_approx PsR_approx hMAs hMAs hSAs hSAs hG022 hGss_sum
  have bDsp : |D_spR - (D_sp_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (455 + 92 + 1) * 1 + 820 * 270 / (DG : ℝ) := by
    rw [← hDsp_eq]; exact sum4_abs_diff_bound_direct PsR_approx PpR_approx hMAs hMAp hSAs hSAp hG024 hGsp0_sum
  have bDpp : |D_ppR - (D_pp_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (92 + 92 + 1) * 11 + 270 * 270 / (DG : ℝ) := by
    rw [← hDpp_eq]; exact sum4_abs_diff_bound_direct PpR_approx PpR_approx hMAp hMAp hSAp hSAp hG044 hGpp0_sum
  have bEss : |Ex_ssR - (Ex_ss_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (455 + 455 + 1) * 1 + 820 * 820 / (DG : ℝ) := by
    rw [← hEss_eq]; exact sum4_abs_diff_bound_exch PsR_approx PsR_approx hMAs hMAs hSAs hSAs hG022 hGss_sum
  have bEsp : |Ex_spR - (Ex_sp_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (455 + 92 + 1) * 1 + 820 * 270 / (DG : ℝ) := by
    rw [← hEsp_eq]; exact sum4_abs_diff_bound_exch PsR_approx PpR_approx hMAs hMAp hSAs hSAp hG133 hGsp1_sum
  have bEpp0 : |Ex_pp0R - (Ex_pp0_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (92 + 92 + 1) * 11 + 270 * 270 / (DG : ℝ) := by
    rw [← hEpp0_eq]; exact sum4_abs_diff_bound_exch PpR_approx PpR_approx hMAp hMAp hSAp hSAp hG044 hGpp0_sum
  have bEpp2 : |Ex_pp2R - (Ex_pp2_Z : ℝ) / (10 ^ 36 : ℝ)| ≤ (2 / (DP : ℝ)) * (92 + 92 + 1) * 5 + 270 * 270 / (DG : ℝ) := by
    rw [← hEpp2_eq]; exact sum4_abs_diff_bound_exch PpR_approx PpR_approx hMAp hMAp hSAp hSAp hG244' hGpp2_sum
  have hE1 : E1R ≤ (E1_iv.hi : ℝ) / (D1 : ℝ) := mem_E1_iv.2
  have hfin : (15 * 10000 * ((E1_iv.hi : ℝ) * (10 ^ 18 : ℝ)) + 10000 * (E2_15Z : ℝ)) ≤
      -994593 * 15 * (10 ^ 36 : ℝ) - 10000 * 15 * (10 ^ 31 : ℝ) := by
    exact_mod_cast check_final_sum
  have hE2_def : (E2_15Z : ℝ) =
      480 * ((D_ss_Z : ℝ) + 2 * (D_sp_Z : ℝ) + (D_pp_Z : ℝ)) -
      240 * (Ex_ss_Z : ℝ) - 160 * (Ex_sp_Z : ℝ) - 80 * (Ex_pp0_Z : ℝ) - 32 * (Ex_pp2_Z : ℝ) := by
    simp only [E2_15Z]; push_cast; ring
  have hE1_E2 : (E1_iv.hi : ℝ) / (D1 : ℝ) + (E2_15Z : ℝ) / (15 * (10 ^ 36 : ℝ)) ≤
      (-994593 / 10000 : ℝ) - (1 / 100000 : ℝ) := by
    have hD1 : (D1 : ℝ) = 10 ^ 18 := by norm_num [D1]
    rw [hD1]
    linarith
  have hDP_val : (DP : ℝ) = 10 ^ 11 := by norm_num [DP]
  have hDG_val : (DG : ℝ) = 10 ^ 14 := by norm_num [DG]
  rw [hDP_val, hDG_val] at bDss bDsp bDpp bEss bEsp bEpp0 bEpp2
  rw [abs_le] at bDss bDsp bDpp bEss bEsp bEpp0 bEpp2
  linarith

/-! ### Section 5C: Closed-shell `F⁻` trial orbitals, admissibility, and energy evaluation -/

noncomputable def α1 : ℝ := (Real.sqrt (Real.pi * N1R))⁻¹
noncomputable def α2 : ℝ := (Real.sqrt (Real.pi * N2R))⁻¹
noncomputable def αp : ℝ := (Real.sqrt (Real.pi * NpR))⁻¹

lemma α1_sq : α1 ^ 2 = (Real.pi * N1R)⁻¹ := by
  simp only [α1, inv_pow, Real.sq_sqrt (mul_pos Real.pi_pos N1R_pos).le]

lemma α2_sq : α2 ^ 2 = (Real.pi * N2R)⁻¹ := by
  simp only [α2, inv_pow, Real.sq_sqrt (mul_pos Real.pi_pos N2R_pos).le]

lemma αp_sq : αp ^ 2 = (Real.pi * NpR)⁻¹ := by
  simp only [αp, inv_pow, Real.sq_sqrt (mul_pos Real.pi_pos NpR_pos).le]

noncomputable def RpF (x : E3) : ℝ := αp * ∑ i : Fin 5, c2pR i * Real.exp (-peR i * ‖x‖)

noncomputable def ψF : Fin 5 → E3 → ℝ
  | 0, x => α1 * ∑ i : Fin 5, c1sR i * sOrb (seR i) x
  | 1, x => α2 * ∑ i : Fin 5, c2sR i * sOrb (seR i) x
  | 2, x => αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) 0 x
  | 3, x => αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) 1 x
  | 4, x => αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) 2 x

noncomputable def gψF : Fin 5 → Fin 3 → E3 → ℝ
  | 0, α, x => α1 * ∑ i : Fin 5, c1sR i * sGrad (seR i) α x
  | 1, α, x => α2 * ∑ i : Fin 5, c2sR i * sGrad (seR i) α x
  | 2, α, x => αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) 0 α x
  | 3, α, x => αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) 1 α x
  | 4, α, x => αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) 2 α x

noncomputable def φF (i : Fin 10) (x : E3) (σ : Fin 2) : ℂ :=
  if σ = ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ then ((ψF ⟨i.val / 2, by omega⟩ x : ℝ) : ℂ) else 0

noncomputable def gF (i : Fin 10) (σ : Fin 2) (α : Fin 3) (x : E3) : ℂ :=
  if σ = ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ then ((gψF ⟨i.val / 2, by omega⟩ α x : ℝ) : ℂ) else 0

lemma isH1_ψF (k : Fin 5) : IsH1 (fun x => (ψF k x : ℂ)) (fun α x => (gψF k α x : ℂ)) := by
  fin_cases k
  · have h1 := isH1_const_mul (α1 : ℂ) (isH1_finsetSum Finset.univ fun i _ =>
      isH1_const_mul (c1sR i : ℂ) (isH1_sOrb (seR_pos i)))
    simpa only [ψF, gψF, Complex.ofReal_mul, Complex.ofReal_sum] using h1
  · have h1 := isH1_const_mul (α2 : ℂ) (isH1_finsetSum Finset.univ fun i _ =>
      isH1_const_mul (c2sR i : ℂ) (isH1_sOrb (seR_pos i)))
    simpa only [ψF, gψF, Complex.ofReal_mul, Complex.ofReal_sum] using h1
  · have h1 := isH1_const_mul (αp : ℂ) (isH1_finsetSum Finset.univ fun i _ =>
      isH1_const_mul (c2pR i : ℂ) (isH1_pOrb (peR_pos i) 0))
    simpa only [ψF, gψF, Complex.ofReal_mul, Complex.ofReal_sum] using h1
  · have h1 := isH1_const_mul (αp : ℂ) (isH1_finsetSum Finset.univ fun i _ =>
      isH1_const_mul (c2pR i : ℂ) (isH1_pOrb (peR_pos i) 1))
    simpa only [ψF, gψF, Complex.ofReal_mul, Complex.ofReal_sum] using h1
  · have h1 := isH1_const_mul (αp : ℂ) (isH1_finsetSum Finset.univ fun i _ =>
      isH1_const_mul (c2pR i : ℂ) (isH1_pOrb (peR_pos i) 2))
    simpa only [ψF, gψF, Complex.ofReal_mul, Complex.ofReal_sum] using h1

lemma integrable_sOrb_mul_sOrb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => sOrb a x * sOrb b x) := by
  have heq : (fun x : E3 => sOrb a x * sOrb b x) = fun x => Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [sOrb, ← Real.exp_add]; congr 1; ring
  rw [heq]; simpa using integrable_E3_norm_pow_mul_exp 0 (add_pos ha hb)

lemma integrable_pOrb_mul_pOrb (m n : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => pOrb a m x * pOrb b n x) := by
  have hc : Continuous fun x : E3 => pOrb a m x * pOrb b n x := by
    simp only [pOrb]; exact ((continuous_coord m).mul (by fun_prop)).mul ((continuous_coord n).mul (by fun_prop))
  refine (integrable_E3_norm_pow_mul_exp 2 (add_pos ha hb)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [pOrb, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : |x m| ≤ ‖x‖ := abs_coord_le_norm x m
  have hn : |x n| ≤ ‖x‖ := abs_coord_le_norm x n
  have hmn : |x m| * |x n| ≤ ‖x‖ ^ 2 := by rw [sq]; exact mul_le_mul hm hn (abs_nonneg _) (norm_nonneg _)
  calc |x m| * Real.exp (-a * ‖x‖) * (|x n| * Real.exp (-b * ‖x‖))
      = (|x m| * |x n|) * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by ring
    _ = (|x m| * |x n|) * Real.exp (-(a + b) * ‖x‖) := by rw [hexp]
    _ ≤ ‖x‖ ^ 2 * Real.exp (-(a + b) * ‖x‖) := mul_le_mul_of_nonneg_right hmn (Real.exp_pos _).le

lemma integrable_sOrb_mul_pOrb (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => sOrb a x * pOrb b m x) := by
  have hc : Continuous fun x : E3 => sOrb a x * pOrb b m x := by
    simp only [sOrb, pOrb]; exact (by fun_prop : Continuous fun x : E3 => Real.exp (-a * ‖x‖)).mul ((continuous_coord m).mul (by fun_prop))
  refine (integrable_E3_norm_pow_mul_exp 1 (add_pos ha hb)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [sOrb, pOrb, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
  have hexp : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-a * ‖x‖) * (|x m| * Real.exp (-b * ‖x‖))
      = |x m| * Real.exp (-(a + b) * ‖x‖) := by rw [← hexp]; ring
    _ ≤ ‖x‖ * Real.exp (-(a + b) * ‖x‖) := mul_le_mul_of_nonneg_right (abs_coord_le_norm x m) (Real.exp_pos _).le

lemma integral_sOrb_mul_pOrb (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, sOrb a x * pOrb b m x = 0 := by
  have heq : (fun x : E3 => sOrb a x * pOrb b m x) = fun x => x m * Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [sOrb, pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖))
        = x m * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by ring
      _ = x m * Real.exp (-(a + b) * ‖x‖) := by rw [this]
  rw [heq]; exact integral_E3_odd_coord m (fun r => Real.exp (-(a + b) * r))

lemma integral_pOrb_mul_pOrb_ne {m n : Fin 3} (hmn : m ≠ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : E3, pOrb a m x * pOrb b n x = 0 := by
  have heq : (fun x : E3 => pOrb a m x * pOrb b n x) = fun x => x m * x n * Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by rw [← Real.exp_add]; congr 1; ring
    calc x m * Real.exp (-a * ‖x‖) * (x n * Real.exp (-b * ‖x‖))
        = x m * x n * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by ring
      _ = x m * x n * Real.exp (-(a + b) * ‖x‖) := by rw [this]
  rw [heq]; exact integral_E3_cross_coord hmn (fun r => Real.exp (-(a + b) * r))

lemma integral_lincomb_s_s (u v : Fin 5 → ℝ) :
    ∫ x : E3, (∑ i : Fin 5, u i * sOrb (seR i) x) * (∑ j : Fin 5, v j * sOrb (seR j) x) =
      Real.pi * ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * (8 / (seR i + seR j) ^ 3) := by
  have hexp : ∀ x : E3, (∑ i : Fin 5, u i * sOrb (seR i) x) * (∑ j : Fin 5, v j * sOrb (seR j) x) =
      ∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) * (sOrb (seR i) x * sOrb (seR j) x) := by
    intro x; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (integrable_sOrb_mul_sOrb (seR_pos i) (seR_pos j)).const_mul _]
  have hinner : ∀ i : Fin 5, (∫ x : E3, ∑ j : Fin 5, (u i * v j) * (sOrb (seR i) x * sOrb (seR j) x)) =
      Real.pi * ∑ j : Fin 5, u i * v j * (8 / (seR i + seR j) ^ 3) := by
    intro i
    rw [integral_finset_sum _ fun j _ => (integrable_sOrb_mul_sOrb (seR_pos i) (seR_pos j)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, s_overlap_integral (seR_pos i) (seR_pos j)]; ring
  simp_rw [hinner, ← Finset.mul_sum]

lemma integral_lincomb_s_p (u v : Fin 5 → ℝ) (m : Fin 3) :
    ∫ x : E3, (∑ i : Fin 5, u i * sOrb (seR i) x) * (∑ j : Fin 5, v j * pOrb (peR j) m x) = 0 := by
  have hexp : ∀ x : E3, (∑ i : Fin 5, u i * sOrb (seR i) x) * (∑ j : Fin 5, v j * pOrb (peR j) m x) =
      ∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) * (sOrb (seR i) x * pOrb (peR j) m x) := by
    intro x; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (integrable_sOrb_mul_pOrb m (seR_pos i) (peR_pos j)).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (integrable_sOrb_mul_pOrb m (seR_pos i) (peR_pos j)).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul, integral_sOrb_mul_pOrb m (seR_pos i) (peR_pos j), mul_zero]

lemma integral_lincomb_p_p (u v : Fin 5 → ℝ) (m n : Fin 3) :
    ∫ x : E3, (∑ i : Fin 5, u i * pOrb (peR i) m x) * (∑ j : Fin 5, v j * pOrb (peR j) n x) =
      if m = n then Real.pi * ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * (32 / (peR i + peR j) ^ 5) else 0 := by
  have hexp : ∀ x : E3, (∑ i : Fin 5, u i * pOrb (peR i) m x) * (∑ j : Fin 5, v j * pOrb (peR j) n x) =
      ∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) * (pOrb (peR i) m x * pOrb (peR j) n x) := by
    intro x; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (integrable_pOrb_mul_pOrb m n (peR_pos i) (peR_pos j)).const_mul _]
  split_ifs with hmn
  · subst hmn
    have hinner : ∀ i : Fin 5, (∫ x : E3, ∑ j : Fin 5, (u i * v j) * (pOrb (peR i) m x * pOrb (peR j) m x)) =
        Real.pi * ∑ j : Fin 5, u i * v j * (32 / (peR i + peR j) ^ 5) := by
      intro i
      rw [integral_finset_sum _ fun j _ => (integrable_pOrb_mul_pOrb m m (peR_pos i) (peR_pos j)).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, p_overlap_integral m (peR_pos i) (peR_pos j)]; ring
    simp_rw [hinner, ← Finset.mul_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (integrable_pOrb_mul_pOrb m n (peR_pos i) (peR_pos j)).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_pOrb_mul_pOrb_ne hmn (peR_pos i) (peR_pos j), mul_zero]

lemma ψF_orthonormal (k1 k2 : Fin 5) :
    ∫ x : E3, ψF k1 x * ψF k2 x = if k1 = k2 then 1 else 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hN1 : N1R ≠ 0 := N1R_pos.ne'
  have hN2 : N2R ≠ 0 := N2R_pos.ne'
  have hNp : NpR ≠ 0 := NpR_pos.ne'
  have hpull : ∀ (c1 c2 : ℝ) (f1 f2 : E3 → ℝ),
      (∫ x : E3, (c1 * f1 x) * (c2 * f2 x)) = (c1 * c2) * ∫ x : E3, f1 x * f2 x := by
    intro c1 c2 f1 f2
    have : (fun x : E3 => (c1 * f1 x) * (c2 * f2 x)) = fun x => (c1 * c2) * (f1 x * f2 x) := by ext x; ring
    rw [this, integral_const_mul]
  fin_cases k1 <;> fin_cases k2 <;> simp only [ψF, ↓reduceIte, Fin.mk.injEq, Nat.reduceEqDiff]
  · rw [hpull, integral_lincomb_s_s]; change (α1 * α1) * (Real.pi * N1R) = 1
    rw [← sq, α1_sq]; field_simp [hpi, hN1]
  · rw [hpull, integral_lincomb_s_s, ov12_zero]; ring
  · rw [hpull, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_s_s]
    have hsym : ∑ i : Fin 5, ∑ j : Fin 5, c2sR i * c1sR j * (8 / (seR i + seR j) ^ 3) =
        ∑ i : Fin 5, ∑ j : Fin 5, c1sR i * c2sR j * (8 / (seR i + seR j) ^ 3) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsym, ov12_zero]; ring
  · rw [hpull, integral_lincomb_s_s]; change (α2 * α2) * (Real.pi * N2R) = 1
    rw [← sq, α2_sq]; field_simp [hpi, hN2]
  · rw [hpull, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_s_p]; ring
  · rw [hpull]; have : (fun x => (∑ i : Fin 5, c2pR i * pOrb (peR i) 0 x) * (∑ j : Fin 5, c1sR j * sOrb (seR j) x)) =
        fun x => (∑ j : Fin 5, c1sR j * sOrb (seR j) x) * (∑ i : Fin 5, c2pR i * pOrb (peR i) 0 x) := by ext x; ring
    rw [this, integral_lincomb_s_p]; ring
  · rw [hpull]; have : (fun x => (∑ i : Fin 5, c2pR i * pOrb (peR i) 0 x) * (∑ j : Fin 5, c2sR j * sOrb (seR j) x)) =
        fun x => (∑ j : Fin 5, c2sR j * sOrb (seR j) x) * (∑ i : Fin 5, c2pR i * pOrb (peR i) 0 x) := by ext x; ring
    rw [this, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_p_p]; simp only [↓reduceIte]; change (αp * αp) * (Real.pi * NpR) = 1
    rw [← sq, αp_sq]; field_simp [hpi, hNp]
  · rw [hpull, integral_lincomb_p_p]; simp
  · rw [hpull, integral_lincomb_p_p]; simp
  · rw [hpull]; have : (fun x => (∑ i : Fin 5, c2pR i * pOrb (peR i) 1 x) * (∑ j : Fin 5, c1sR j * sOrb (seR j) x)) =
        fun x => (∑ j : Fin 5, c1sR j * sOrb (seR j) x) * (∑ i : Fin 5, c2pR i * pOrb (peR i) 1 x) := by ext x; ring
    rw [this, integral_lincomb_s_p]; ring
  · rw [hpull]; have : (fun x => (∑ i : Fin 5, c2pR i * pOrb (peR i) 1 x) * (∑ j : Fin 5, c2sR j * sOrb (seR j) x)) =
        fun x => (∑ j : Fin 5, c2sR j * sOrb (seR j) x) * (∑ i : Fin 5, c2pR i * pOrb (peR i) 1 x) := by ext x; ring
    rw [this, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_p_p]; simp
  · rw [hpull, integral_lincomb_p_p]; simp only [↓reduceIte]; change (αp * αp) * (Real.pi * NpR) = 1
    rw [← sq, αp_sq]; field_simp [hpi, hNp]
  · rw [hpull, integral_lincomb_p_p]; simp
  · rw [hpull]; have : (fun x => (∑ i : Fin 5, c2pR i * pOrb (peR i) 2 x) * (∑ j : Fin 5, c1sR j * sOrb (seR j) x)) =
        fun x => (∑ j : Fin 5, c1sR j * sOrb (seR j) x) * (∑ i : Fin 5, c2pR i * pOrb (peR i) 2 x) := by ext x; ring
    rw [this, integral_lincomb_s_p]; ring
  · rw [hpull]; have : (fun x => (∑ i : Fin 5, c2pR i * pOrb (peR i) 2 x) * (∑ j : Fin 5, c2sR j * sOrb (seR j) x)) =
        fun x => (∑ j : Fin 5, c2sR j * sOrb (seR j) x) * (∑ i : Fin 5, c2pR i * pOrb (peR i) 2 x) := by ext x; ring
    rw [this, integral_lincomb_s_p]; ring
  · rw [hpull, integral_lincomb_p_p]; simp
  · rw [hpull, integral_lincomb_p_p]; simp
  · rw [hpull, integral_lincomb_p_p]; simp only [↓reduceIte]; change (αp * αp) * (Real.pi * NpR) = 1
    rw [← sq, αp_sq]; field_simp [hpi, hNp]

lemma isAdmissible_F : IsAdmissible φF gF := by
  refine ⟨?_, ?_⟩
  · intro i σ
    unfold φF gF
    by_cases hσ : σ = ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
    · simp only [hσ, ↓reduceIte]; exact isH1_ψF ⟨i.val / 2, by omega⟩
    · simp only [hσ, ↓reduceIte]; exact isH1_zero
  · intro i j
    set si : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
    set sj : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩
    set ki : Fin 5 := ⟨i.val / 2, by omega⟩
    set kj : Fin 5 := ⟨j.val / 2, by omega⟩
    by_cases hs : si = sj
    · have hsum : (∑ σ : Fin 2, ∫ x : E3, starRingEnd ℂ (φF i x σ) * φF j x σ) =
          ∫ x : E3, ((ψF ki x * ψF kj x : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single si]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [φF, si, sj, ki, kj, hs, ↓reduceIte, Complex.conj_ofReal, Complex.ofReal_mul]
        · intro σ _ hne
          have hne' : σ ≠ sj := hs ▸ hne
          simp [φF, si, sj, hne, hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, show (∫ x : E3, ((ψF ki x * ψF kj x : ℝ) : ℂ)) = ((∫ x : E3, ψF ki x * ψF kj x : ℝ) : ℂ) from integral_ofReal,
          ψF_orthonormal ki kj]
      have hij : (i = j) ↔ (ki = kj) := by
        constructor
        · intro h; subst h; rfl
        · intro hk
          ext
          have h1 : i.val / 2 = j.val / 2 := congrArg Fin.val hk
          have h2 : i.val % 2 = j.val % 2 := congrArg Fin.val hs
          omega
      by_cases hk : ki = kj
      · simp [hk, hij.mpr hk]
      · simp [hk, show i ≠ j from fun h => hk (hij.mp h)]
    · have hij : i ≠ j := fun h => hs (by subst h; rfl)
      have hne_mod : i.val % 2 ≠ j.val % 2 := fun h => hs (Fin.ext h)
      have hzero : ∀ σ : Fin 2, (∫ x : E3, starRingEnd ℂ (φF i x σ) * φF j x σ) = 0 := by
        intro σ
        by_cases h1 : σ = si
        · simp [φF, si, h1, hne_mod]
        · simp [φF, si, h1]
      simp [hzero, hij]

-- One-electron energy of each spatial orbital
lemma integrable_sGrad_mul_sGrad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => (∑ α : Fin 3, sGrad a α x * sGrad b α x) / 2) := by
  have hae : (fun x : E3 => (a * b / 2) * (sOrb a x * sOrb b x)) =ᵐ[volume]
      fun x : E3 => (∑ α : Fin 3, sGrad a α x * sGrad b α x) / 2 := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hnp : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [sGrad, sOrb]
    have hsum : ∑ α : Fin 3, (-a * (x α / ‖x‖) * Real.exp (-a * ‖x‖)) * (-b * (x α / ‖x‖) * Real.exp (-b * ‖x‖)) =
        a * b * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2) * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by
      rw [Fin.sum_univ_three]; ring
    rw [hsum, ← norm_sq_E3 x, div_self (pow_ne_zero 2 hnp)]; ring
  exact ((integrable_sOrb_mul_sOrb ha hb).const_mul (a * b / 2)).congr hae

lemma integrable_sNuc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => ‖x‖⁻¹ * (sOrb a x * sOrb b x)) := by
  have heq : (fun x : E3 => ‖x‖⁻¹ * (sOrb a x * sOrb b x)) = fun x => ‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖) := by
    ext x; simp only [sOrb, ← Real.exp_add]; congr 2; ring
  rw [heq]; exact integrable_E3_inv_norm_mul_exp (add_pos ha hb)

lemma integrable_pNuc (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => ‖x‖⁻¹ * (pOrb a m x * pOrb b m x)) := by
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖x‖⁻¹ * (pOrb a m x * pOrb b m x)) volume := by
    have : (fun x : E3 => ‖x‖⁻¹ * (pOrb a m x * pOrb b m x)) =
        fun x => (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) := by
      ext x; simp only [pOrb]
      have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by rw [← Real.exp_add]; congr 1; ring
      calc ‖x‖⁻¹ * (x m * Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖)))
          = (x m) ^ 2 * (‖x‖⁻¹ * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖))) := by ring
        _ = (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) := by rw [this]
    rw [this]
    exact (((measurable_coord m).pow_const 2).mul (continuous_norm.measurable.inv.mul
      (Continuous.measurable (by fun_prop : Continuous fun x : E3 => Real.exp (-(a + b) * ‖x‖))))).aestronglyMeasurable
  refine (integrable_E3_norm_pow_mul_exp 1 (add_pos ha hb)).mono' hmeas (Eventually.of_forall fun x => ?_)
  have heq : ‖x‖⁻¹ * (pOrb a m x * pOrb b m x) = (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) := by
    simp only [pOrb]
    have : Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖) = Real.exp (-(a + b) * ‖x‖) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖x‖⁻¹ * (x m * Real.exp (-a * ‖x‖) * (x m * Real.exp (-b * ‖x‖)))
        = (x m) ^ 2 * (‖x‖⁻¹ * (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖))) := by ring
      _ = (x m) ^ 2 * (‖x‖⁻¹ * Real.exp (-(a + b) * ‖x‖)) := by rw [this]
  rw [heq, Real.norm_of_nonneg (by positivity)]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hle : (x m) ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs (x m)]; nlinarith [abs_coord_le_norm x m, abs_nonneg (x m), norm_nonneg x]
    have hle' : (x m) ^ 2 * ‖x‖⁻¹ ≤ ‖x‖ ^ 1 := by rw [pow_one, mul_inv_le_iff₀ hpos]; nlinarith
    nlinarith [Real.exp_pos (-(a + b) * ‖x‖)]

lemma integrable_pGrad_mul_pGrad (m : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E3 => (∑ α : Fin 3, pGrad a m α x * pGrad b m α x) / 2) := by
  have hae : (fun x : E3 => (1 / 2) * (sOrb a x * sOrb b x) -
      ((a + b) / 2) * (‖x‖⁻¹ * (pOrb a m x * pOrb b m x)) +
      (a * b / 2) * (pOrb a m x * pOrb b m x)) =ᵐ[volume]
      fun x : E3 => (∑ α : Fin 3, pGrad a m α x * pGrad b m α x) / 2 := by
    have hne : ∀ᵐ x : E3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hnp : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [pGrad, pOrb, sOrb]
    have hsum : ∑ α : Fin 3,
        (((if α = m then (1 : ℝ) else 0) - a * (x m * x α / ‖x‖)) * Real.exp (-a * ‖x‖)) *
        (((if α = m then (1 : ℝ) else 0) - b * (x m * x α / ‖x‖)) * Real.exp (-b * ‖x‖)) =
        (1 - (a + b) * ((x m) ^ 2 / ‖x‖) + a * b * ((x m) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2)) *
          (Real.exp (-a * ‖x‖) * Real.exp (-b * ‖x‖)) := by
      fin_cases m <;> simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub] <;> ring
    rw [hsum, ← norm_sq_E3 x]
    field_simp [hnp]
  exact ((((integrable_sOrb_mul_sOrb ha hb).const_mul _).sub
    ((integrable_pNuc m ha hb).const_mul _)).add
    ((integrable_pOrb_mul_pOrb m m ha hb).const_mul _)).congr hae

lemma one_body_s (u : Fin 5 → ℝ) (α : ℝ) :
    ∫ x : E3, ((∑ β : Fin 3, (α * ∑ i : Fin 5, u i * sGrad (seR i) β x) ^ 2) / 2 -
        (9 : ℝ) / ‖x‖ * (α * ∑ i : Fin 5, u i * sOrb (seR i) x) ^ 2) =
      α ^ 2 * Real.pi * ∑ i : Fin 5, ∑ j : Fin 5,
        u i * u j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) := by
  have heq : ∀ x : E3,
      ((∑ β : Fin 3, (α * ∑ i : Fin 5, u i * sGrad (seR i) β x) ^ 2) / 2 -
        (9 : ℝ) / ‖x‖ * (α * ∑ i : Fin 5, u i * sOrb (seR i) x) ^ 2) =
      ∑ i : Fin 5, ∑ j : Fin 5, (α ^ 2 * u i * u j) *
        ((∑ β : Fin 3, sGrad (seR i) β x * sGrad (seR j) β x) / 2 -
          9 * (‖x‖⁻¹ * (sOrb (seR i) x * sOrb (seR j) x))) := by
    intro x
    have hk : (∑ β : Fin 3, (α * ∑ i : Fin 5, u i * sGrad (seR i) β x) ^ 2) / 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, (α ^ 2 * u i * u j) *
          ((∑ β : Fin 3, sGrad (seR i) β x * sGrad (seR j) β x) / 2) := by
      have h1 : ∀ β : Fin 3, (α * ∑ i : Fin 5, u i * sGrad (seR i) β x) ^ 2 =
          ∑ i : Fin 5, ∑ j : Fin 5, (α ^ 2 * u i * u j) * (sGrad (seR i) β x * sGrad (seR j) β x) := by
        intro β; rw [sq, mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ i : Fin 5, (∑ β : Fin 3, ∑ j : Fin 5, (α ^ 2 * u i * u j) * (sGrad (seR i) β x * sGrad (seR j) β x)) =
          ∑ j : Fin 5, (α ^ 2 * u i * u j) * ∑ β : Fin 3, sGrad (seR i) β x * sGrad (seR j) β x := by
        intro i; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      simp_rw [h2, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_div]; ring
    have hn : (9 : ℝ) / ‖x‖ * (α * ∑ i : Fin 5, u i * sOrb (seR i) x) ^ 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, (α ^ 2 * u i * u j) * (9 * (‖x‖⁻¹ * (sOrb (seR i) x * sOrb (seR j) x))) := by
      rw [sq, mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring
    rw [hk, hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [heq]
  have hint : ∀ i j : Fin 5, Integrable (fun x : E3 => (α ^ 2 * u i * u j) *
      ((∑ β : Fin 3, sGrad (seR i) β x * sGrad (seR j) β x) / 2 -
        9 * (‖x‖⁻¹ * (sOrb (seR i) x * sOrb (seR j) x)))) := fun i j =>
    ((integrable_sGrad_mul_sGrad (seR_pos i) (seR_pos j)).sub ((integrable_sNuc (seR_pos i) (seR_pos j)).const_mul 9)).const_mul _
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint i j]
  have hinner : ∀ i : Fin 5, (∫ x : E3, ∑ j : Fin 5, (α ^ 2 * u i * u j) *
      ((∑ β : Fin 3, sGrad (seR i) β x * sGrad (seR j) β x) / 2 -
        9 * (‖x‖⁻¹ * (sOrb (seR i) x * sOrb (seR j) x)))) =
      (α ^ 2 * Real.pi) * ∑ j : Fin 5, u i * u j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) := by
    intro i
    rw [integral_finset_sum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,
        integral_sub (integrable_sGrad_mul_sGrad (seR_pos i) (seR_pos j)) ((integrable_sNuc (seR_pos i) (seR_pos j)).const_mul 9),
        integral_const_mul, s_kinetic_integral (seR_pos i) (seR_pos j), s_nuclear_integral (seR_pos i) (seR_pos j)]
    ring
  simp_rw [hinner, ← Finset.mul_sum]

lemma one_body_p (m : Fin 3) :
    ∫ x : E3, ((∑ β : Fin 3, (αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) m β x) ^ 2) / 2 -
        (9 : ℝ) / ‖x‖ * (αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) m x) ^ 2) =
      αp ^ 2 * Real.pi * HpR := by
  have heq : ∀ x : E3,
      ((∑ β : Fin 3, (αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) m β x) ^ 2) / 2 -
        (9 : ℝ) / ‖x‖ * (αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) m x) ^ 2) =
      ∑ i : Fin 5, ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) *
        ((∑ β : Fin 3, pGrad (peR i) m β x * pGrad (peR j) m β x) / 2 -
          9 * (‖x‖⁻¹ * (pOrb (peR i) m x * pOrb (peR j) m x))) := by
    intro x
    have hk : (∑ β : Fin 3, (αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) m β x) ^ 2) / 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) *
          ((∑ β : Fin 3, pGrad (peR i) m β x * pGrad (peR j) m β x) / 2) := by
      have h1 : ∀ β : Fin 3, (αp * ∑ i : Fin 5, c2pR i * pGrad (peR i) m β x) ^ 2 =
          ∑ i : Fin 5, ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) * (pGrad (peR i) m β x * pGrad (peR j) m β x) := by
        intro β; rw [sq, mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ i : Fin 5, (∑ β : Fin 3, ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) * (pGrad (peR i) m β x * pGrad (peR j) m β x)) =
          ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) * ∑ β : Fin 3, pGrad (peR i) m β x * pGrad (peR j) m β x := by
        intro i; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      simp_rw [h2, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_div]; ring
    have hn : (9 : ℝ) / ‖x‖ * (αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) m x) ^ 2 =
        ∑ i : Fin 5, ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) * (9 * (‖x‖⁻¹ * (pOrb (peR i) m x * pOrb (peR j) m x))) := by
      rw [sq, mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring
    rw [hk, hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [heq]
  have hint : ∀ i j : Fin 5, Integrable (fun x : E3 => (αp ^ 2 * c2pR i * c2pR j) *
      ((∑ β : Fin 3, pGrad (peR i) m β x * pGrad (peR j) m β x) / 2 -
        9 * (‖x‖⁻¹ * (pOrb (peR i) m x * pOrb (peR j) m x)))) := fun i j =>
    ((integrable_pGrad_mul_pGrad m (peR_pos i) (peR_pos j)).sub ((integrable_pNuc m (peR_pos i) (peR_pos j)).const_mul 9)).const_mul _
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint i j]
  have hinner : ∀ i : Fin 5, (∫ x : E3, ∑ j : Fin 5, (αp ^ 2 * c2pR i * c2pR j) *
      ((∑ β : Fin 3, pGrad (peR i) m β x * pGrad (peR j) m β x) / 2 -
        9 * (‖x‖⁻¹ * (pOrb (peR i) m x * pOrb (peR j) m x)))) =
      (αp ^ 2 * Real.pi) * ∑ j : Fin 5, c2pR i * c2pR j * (16 * peR i * peR j / (peR i + peR j) ^ 5 - 72 / (peR i + peR j) ^ 4) := by
    intro i
    rw [integral_finset_sum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,
        integral_sub (integrable_pGrad_mul_pGrad m (peR_pos i) (peR_pos j)) ((integrable_pNuc m (peR_pos i) (peR_pos j)).const_mul 9),
        integral_const_mul, p_kinetic_integral m (peR_pos i) (peR_pos j), p_nuclear_integral m (peR_pos i) (peR_pos j)]
    ring
  simp_rw [hinner, ← Finset.mul_sum]; rfl

lemma one_body_total :
    (∑ i : Fin 10, ∑ σ : Fin 2, ∫ x : E3,
        ((∑ α : Fin 3, ‖gF i σ α x‖ ^ 2) / 2 - (9 : ℝ) / ‖x‖ * ‖φF i x σ‖ ^ 2)) = E1R := by
  have hterm : ∀ i : Fin 10,
      (∑ σ : Fin 2, ∫ x : E3, ((∑ α : Fin 3, ‖gF i σ α x‖ ^ 2) / 2 - (9 : ℝ) / ‖x‖ * ‖φF i x σ‖ ^ 2)) =
      ∫ x : E3, ((∑ α : Fin 3, (gψF ⟨i.val / 2, by omega⟩ α x) ^ 2) / 2 -
        (9 : ℝ) / ‖x‖ * (ψF ⟨i.val / 2, by omega⟩ x) ^ 2) := by
    intro i
    set s : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
    rw [Finset.sum_eq_single s]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [φF, gF, s, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro σ _ hne; simp [φF, gF, s, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Fin.sum_univ_def]
  have h10 : (List.finRange 10).map (fun i : Fin 10 =>
      ∫ x : E3, ((∑ α : Fin 3, (gψF ⟨i.val / 2, by omega⟩ α x) ^ 2) / 2 -
        (9 : ℝ) / ‖x‖ * (ψF ⟨i.val / 2, by omega⟩ x) ^ 2)) =
      [∫ x : E3, ((∑ α : Fin 3, (gψF 0 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 0 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 0 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 0 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 1 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 1 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 1 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 1 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 2 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 2 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 2 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 2 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 3 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 3 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 3 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 3 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 4 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 4 x) ^ 2),
       ∫ x : E3, ((∑ α : Fin 3, (gψF 4 α x) ^ 2) / 2 - (9 : ℝ) / ‖x‖ * (ψF 4 x) ^ 2)] := by
    rfl
  rw [h10]
  simp only [List.sum_cons, List.sum_nil, add_zero, ψF, gψF]
  rw [one_body_s c1sR α1, one_body_s c2sR α2, one_body_p 0, one_body_p 1, one_body_p 2]
  have hlin : α1 ^ 2 * Real.pi * ∑ i : Fin 5, ∑ j : Fin 5, c1sR i * c1sR j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) +
      (α1 ^ 2 * Real.pi * ∑ i : Fin 5, ∑ j : Fin 5, c1sR i * c1sR j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) +
      (α2 ^ 2 * Real.pi * ∑ i : Fin 5, ∑ j : Fin 5, c2sR i * c2sR j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) +
      (α2 ^ 2 * Real.pi * ∑ i : Fin 5, ∑ j : Fin 5, c2sR i * c2sR j * (4 * seR i * seR j / (seR i + seR j) ^ 3 - 36 / (seR i + seR j) ^ 2) +
      (αp ^ 2 * Real.pi * HpR + (αp ^ 2 * Real.pi * HpR + (αp ^ 2 * Real.pi * HpR +
      (αp ^ 2 * Real.pi * HpR + (αp ^ 2 * Real.pi * HpR + αp ^ 2 * Real.pi * HpR)))))))) =
      2 * (α1 ^ 2 * Real.pi * H1R) + 2 * (α2 ^ 2 * Real.pi * H2R) + 6 * (αp ^ 2 * Real.pi * HpR) := by
    unfold H1R H2R; ring
  rw [hlin, α1_sq, α2_sq, αp_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hN1 : N1R ≠ 0 := N1R_pos.ne'
  have hN2 : N2R ≠ 0 := N2R_pos.ne'
  have hNp : NpR ≠ 0 := NpR_pos.ne'
  unfold E1R; field_simp [hpi, hN1, hN2, hNp]; ring

-- Algebraic expansion of density and densityMatrix for closed-shell F⁻
lemma density_F_eq (x : E3) :
    density φF x =
      2 * (Real.pi⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, PsR i j * Real.exp (-(seR i + seR j) * ‖x‖) +
           ‖x‖ ^ 2 * (Real.pi⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, PpR i j * Real.exp (-(peR i + peR j) * ‖x‖))) := by
  have hsum : density φF x = 2 * (ψF 0 x ^ 2 + ψF 1 x ^ 2 + ψF 2 x ^ 2 + ψF 3 x ^ 2 + ψF 4 x ^ 2) := by
    unfold density
    have hterm : ∀ i : Fin 10, (∑ σ : Fin 2, ‖φF i x σ‖ ^ 2) = (ψF ⟨i.val / 2, by omega⟩ x) ^ 2 := by
      intro i
      set s : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
      rw [Finset.sum_eq_single s]
      · simp [φF, s, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · intro σ _ hne; simp [φF, s, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hterm]
    rw [Fin.sum_univ_def]
    have h10 : (List.finRange 10).map (fun i : Fin 10 => (ψF ⟨i.val / 2, by omega⟩ x) ^ 2) =
        [ψF 0 x ^ 2, ψF 0 x ^ 2, ψF 1 x ^ 2, ψF 1 x ^ 2, ψF 2 x ^ 2, ψF 2 x ^ 2,
         ψF 3 x ^ 2, ψF 3 x ^ 2, ψF 4 x ^ 2, ψF 4 x ^ 2] := rfl
    rw [h10]; simp only [List.sum_cons, List.sum_nil]; ring
  rw [hsum]
  have hs : ψF 0 x ^ 2 + ψF 1 x ^ 2 =
      Real.pi⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, PsR i j * Real.exp (-(seR i + seR j) * ‖x‖) := by
    simp only [ψF, sOrb, PsR]
    have h1 : (α1 * ∑ i : Fin 5, c1sR i * Real.exp (-seR i * ‖x‖)) ^ 2 =
        Real.pi⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, (c1sR i * c1sR j / N1R) * Real.exp (-(seR i + seR j) * ‖x‖) := by
      rw [mul_pow, α1_sq, sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Real.exp (-seR i * ‖x‖) * Real.exp (-seR j * ‖x‖) = Real.exp (-(seR i + seR j) * ‖x‖) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_inv]; rw [← hexp]; ring
    have h2 : (α2 * ∑ i : Fin 5, c2sR i * Real.exp (-seR i * ‖x‖)) ^ 2 =
        Real.pi⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, (c2sR i * c2sR j / N2R) * Real.exp (-(seR i + seR j) * ‖x‖) := by
      rw [mul_pow, α2_sq, sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Real.exp (-seR i * ‖x‖) * Real.exp (-seR j * ‖x‖) = Real.exp (-(seR i + seR j) * ‖x‖) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_inv]; rw [← hexp]; ring
    rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hp : ψF 2 x ^ 2 + ψF 3 x ^ 2 + ψF 4 x ^ 2 =
      ‖x‖ ^ 2 * (Real.pi⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, PpR i j * Real.exp (-(peR i + peR j) * ‖x‖)) := by
    have hfactor : ∀ m : Fin 3, αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) m x = x m * RpF x := by
      intro m; simp only [pOrb, RpF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ψF, hfactor]
    have hsum3 : (x 0 * RpF x) ^ 2 + (x 1 * RpF x) ^ 2 + (x 2 * RpF x) ^ 2 = ‖x‖ ^ 2 * RpF x ^ 2 := by
      rw [norm_sq_E3 x]; ring
    rw [hsum3]
    congr 1
    simp only [RpF, PpR]
    rw [mul_pow, αp_sq, sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : Real.exp (-peR i * ‖x‖) * Real.exp (-peR j * ‖x‖) = Real.exp (-(peR i + peR j) * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_inv, ← hexp]; ring
  linarith

lemma sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]; rfl

lemma exchange_F_eq (x y : E3) :
    (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φF x σ y τ‖ ^ 2) =
      2 * (Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, PsR i k * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖) +
           inner ℝ x y * (Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, PpR i k * Real.exp (-peR i * ‖x‖) * Real.exp (-peR k * ‖y‖))) ^ 2 := by
  have hdm : ∀ σ τ : Fin 2, densityMatrix φF x σ y τ =
      if σ = τ then ((ψF 0 x * ψF 0 y + ψF 1 x * ψF 1 y + ψF 2 x * ψF 2 y + ψF 3 x * ψF 3 y + ψF 4 x * ψF 4 y : ℝ) : ℂ) else 0 := by
    intro σ τ
    unfold densityMatrix φF
    rw [sum_fin10]
    fin_cases σ <;> fin_cases τ <;> (simp [Complex.conj_ofReal]; try ring)
  simp_rw [hdm]
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs : ψF 0 x * ψF 0 y + ψF 1 x * ψF 1 y =
      Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, PsR i k * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖) := by
    simp only [ψF, sOrb, PsR]
    have h1 : (α1 * ∑ i : Fin 5, c1sR i * Real.exp (-seR i * ‖x‖)) * (α1 * ∑ k : Fin 5, c1sR k * Real.exp (-seR k * ‖y‖)) =
        Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, (c1sR i * c1sR k / N1R) * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖) := by
      have ha : α1 * α1 = Real.pi⁻¹ * N1R⁻¹ := by rw [← sq, α1_sq, mul_inv]
      calc (α1 * ∑ i : Fin 5, c1sR i * Real.exp (-seR i * ‖x‖)) * (α1 * ∑ k : Fin 5, c1sR k * Real.exp (-seR k * ‖y‖))
          = (α1 * α1) * ((∑ i : Fin 5, c1sR i * Real.exp (-seR i * ‖x‖)) * (∑ k : Fin 5, c1sR k * Real.exp (-seR k * ‖y‖))) := by ring
        _ = Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, (c1sR i * c1sR k / N1R) * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖) := by
            rw [ha, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : (α2 * ∑ i : Fin 5, c2sR i * Real.exp (-seR i * ‖x‖)) * (α2 * ∑ k : Fin 5, c2sR k * Real.exp (-seR k * ‖y‖)) =
        Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, (c2sR i * c2sR k / N2R) * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖) := by
      have ha : α2 * α2 = Real.pi⁻¹ * N2R⁻¹ := by rw [← sq, α2_sq, mul_inv]
      calc (α2 * ∑ i : Fin 5, c2sR i * Real.exp (-seR i * ‖x‖)) * (α2 * ∑ k : Fin 5, c2sR k * Real.exp (-seR k * ‖y‖))
          = (α2 * α2) * ((∑ i : Fin 5, c2sR i * Real.exp (-seR i * ‖x‖)) * (∑ k : Fin 5, c2sR k * Real.exp (-seR k * ‖y‖))) := by ring
        _ = Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, (c2sR i * c2sR k / N2R) * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖) := by
            rw [ha, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have hp : ψF 2 x * ψF 2 y + ψF 3 x * ψF 3 y + ψF 4 x * ψF 4 y =
      inner ℝ x y * (Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, PpR i k * Real.exp (-peR i * ‖x‖) * Real.exp (-peR k * ‖y‖)) := by
    have hfactor : ∀ (m : Fin 3) (z : E3), αp * ∑ i : Fin 5, c2pR i * pOrb (peR i) m z = z m * RpF z := by
      intro m z; simp only [pOrb, RpF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ψF, hfactor]
    have hinner : x 0 * RpF x * (y 0 * RpF y) + x 1 * RpF x * (y 1 * RpF y) + x 2 * RpF x * (y 2 * RpF y) =
        inner ℝ x y * (RpF x * RpF y) := by
      have hi : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]
      rw [hi]; ring
    rw [hinner]; congr 1
    simp only [RpF, PpR]
    have ha : αp * αp = Real.pi⁻¹ * NpR⁻¹ := by rw [← sq, αp_sq, mul_inv]
    calc (αp * ∑ i : Fin 5, c2pR i * Real.exp (-peR i * ‖x‖)) * (αp * ∑ k : Fin 5, c2pR k * Real.exp (-peR k * ‖y‖))
        = (αp * αp) * ((∑ i : Fin 5, c2pR i * Real.exp (-peR i * ‖x‖)) * (∑ k : Fin 5, c2pR k * Real.exp (-peR k * ‖y‖))) := by ring
      _ = Real.pi⁻¹ * ∑ i : Fin 5, ∑ k : Fin 5, (c2pR i * c2pR k / NpR) * Real.exp (-peR i * ‖x‖) * Real.exp (-peR k * ‖y‖) := by
          rw [ha, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hcomb : ψF 0 x * ψF 0 y + ψF 1 x * ψF 1 y + ψF 2 x * ψF 2 y + ψF 3 x * ψF 3 y + ψF 4 x * ψF 4 y =
      (ψF 0 x * ψF 0 y + ψF 1 x * ψF 1 y) + (ψF 2 x * ψF 2 y + ψF 3 x * ψF 3 y + ψF 4 x * ψF 4 y) := by ring
  rw [hcomb, hs, hp]; ring

-- Push `∫ x, ∫ y` through a 4-index sum over `Fin 5`
lemma double_integral_sum4 {f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ}
    (hint_y : ∀ x i j k l, Integrable (fun y => f i j k l x y))
    (hint_x : ∀ i j k l, Integrable (fun x => ∫ y, f i j k l x y)) :
    ∫ x : E3, ∫ y : E3, (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, f i j k l x y) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, ∫ x : E3, ∫ y : E3, f i j k l x y := by
  have hy : ∀ x : E3, (∫ y : E3, ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, f i j k l x y) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, ∫ y : E3, f i j k l x y := by
    intro x
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
        integrable_finset_sum _ fun l _ => hint_y x i j k l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
        integrable_finset_sum _ fun l _ => hint_y x i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hint_y x i j k l]
    refine Finset.sum_congr rfl fun k _ => integral_finset_sum _ fun l _ => hint_y x i j k l
  simp_rw [hy]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hint_x i j k l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hint_x i j k l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hint_x i j k l]
  refine Finset.sum_congr rfl fun k _ => integral_finset_sum _ fun l _ => hint_x i j k l

lemma sum2_mul_sum2_div (f g : Fin 5 → Fin 5 → ℝ) (c d : ℝ) :
    c * (∑ i : Fin 5, ∑ j : Fin 5, f i j) * (∑ k : Fin 5, ∑ l : Fin 5, g k l) / d =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, c * f i j * g k l / d := by
  have h1 : (∑ i : Fin 5, ∑ j : Fin 5, f i j) * (∑ k : Fin 5, ∑ l : Fin 5, g k l) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, f i j * g k l := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [mul_assoc, h1, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma integral_add7 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f1 f2 f3 f4 f5 f6 f7 : α → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) (h6 : Integrable f6 μ) (h7 : Integrable f7 μ) :
    ∫ x, (f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x) ∂μ =
      (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + (∫ x, f3 x ∂μ) + (∫ x, f4 x ∂μ) +
      (∫ x, f5 x ∂μ) + (∫ x, f6 x ∂μ) + (∫ x, f7 x ∂μ) := by
  have h12 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have h13 : Integrable (fun x => f1 x + f2 x + f3 x) μ := h12.add h3
  have h14 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x) μ := h13.add h4
  have h15 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x) μ := h14.add h5
  have h16 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x + f6 x) μ := h15.add h6
  rw [integral_add h16 h7, integral_add h15 h6, integral_add h14 h5,
      integral_add h13 h4, integral_add h12 h3, integral_add h1 h2]

lemma two_body_total :
    (1 / 2 : ℝ) * (∫ x : E3, ∫ y : E3,
        (density φF x * density φF y - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φF x σ y τ‖ ^ 2)) / dist x y) =
      32 * (D_ssR + 2 * D_spR + D_ppR) -
        8 * (2 * Ex_ssR + (4 / 3) * Ex_spR + (2 / 3) * Ex_pp0R + (4 / 15) * Ex_pp2R) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  -- Define the 7 four-index summands (already including `(1 / 2)` prefactors and `π⁻²`)
  let T1 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (2 * Real.pi⁻¹ ^ 2 * PsR i j * PsR k l) *
      (‖x‖ ^ (2 - 2) * ‖y‖ ^ (2 - 2) * Real.exp (-(seR i + seR j) * ‖x‖) * Real.exp (-(seR k + seR l) * ‖y‖) / dist x y)
  let T2 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (2 * Real.pi⁻¹ ^ 2 * PsR i j * PpR k l) *
      (‖x‖ ^ (2 - 2) * ‖y‖ ^ (4 - 2) * Real.exp (-(seR i + seR j) * ‖x‖) * Real.exp (-(peR k + peR l) * ‖y‖) / dist x y)
  let T3 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (2 * Real.pi⁻¹ ^ 2 * PpR i j * PsR k l) *
      (‖x‖ ^ (4 - 2) * ‖y‖ ^ (2 - 2) * Real.exp (-(peR i + peR j) * ‖x‖) * Real.exp (-(seR k + seR l) * ‖y‖) / dist x y)
  let T4 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (2 * Real.pi⁻¹ ^ 2 * PpR i j * PpR k l) *
      (‖x‖ ^ (4 - 2) * ‖y‖ ^ (4 - 2) * Real.exp (-(peR i + peR j) * ‖x‖) * Real.exp (-(peR k + peR l) * ‖y‖) / dist x y)
  let T5 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (-(Real.pi⁻¹ ^ 2 * PsR i k * PsR j l)) *
      (‖x‖ ^ (2 - 2) * ‖y‖ ^ (2 - 2) * Real.exp (-(seR i + seR j) * ‖x‖) * Real.exp (-(seR k + seR l) * ‖y‖) / dist x y)
  let T6 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (-(2 * Real.pi⁻¹ ^ 2 * PsR i k * PpR j l)) *
      (inner ℝ x y * Real.exp (-(seR i + peR j) * ‖x‖) * Real.exp (-(seR k + peR l) * ‖y‖) / dist x y)
  let T7 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → E3 → E3 → ℝ := fun i j k l x y =>
    (-(Real.pi⁻¹ ^ 2 * PpR i k * PpR j l)) *
      ((inner ℝ x y) ^ 2 * Real.exp (-(peR i + peR j) * ‖x‖) * Real.exp (-(peR k + peR l) * ‖y‖) / dist x y)
  -- Pointwise algebraic identity for the integrand (with factor `1 / 2` pulled inside)
  have hpoint : ∀ x y : E3,
      (1 / 2 : ℝ) * ((density φF x * density φF y - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φF x σ y τ‖ ^ 2)) / dist x y) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
         T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) := by
    intro x y
    rw [density_F_eq x, density_F_eq y, exchange_F_eq x y]
    set As : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, PsR i j * Real.exp (-(seR i + seR j) * ‖x‖)
    set Bs : ℝ := ∑ k : Fin 5, ∑ l : Fin 5, PsR k l * Real.exp (-(seR k + seR l) * ‖y‖)
    set Ap : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, PpR i j * Real.exp (-(peR i + peR j) * ‖x‖)
    set Bp : ℝ := ∑ k : Fin 5, ∑ l : Fin 5, PpR k l * Real.exp (-(peR k + peR l) * ‖y‖)
    set Cs : ℝ := ∑ i : Fin 5, ∑ k : Fin 5, PsR i k * Real.exp (-seR i * ‖x‖) * Real.exp (-seR k * ‖y‖)
    set Cp : ℝ := ∑ j : Fin 5, ∑ l : Fin 5, PpR j l * Real.exp (-peR j * ‖x‖) * Real.exp (-peR l * ‖y‖)
    have hAsBs : 2 * Real.pi⁻¹ ^ 2 * As * Bs / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T1 i j k l x y := by
      rw [sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T1, Nat.sub_self, pow_zero, one_mul]; ring
    have hAsBp : 2 * Real.pi⁻¹ ^ 2 * As * (‖y‖ ^ 2 * Bp) / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T2 i j k l x y := by
      rw [show 2 * Real.pi⁻¹ ^ 2 * As * (‖y‖ ^ 2 * Bp) / dist x y =
          (2 * Real.pi⁻¹ ^ 2 * ‖y‖ ^ 2) * As * Bp / dist x y by ring, sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T2, Nat.sub_self, Nat.reduceSub, pow_zero, one_mul]; ring
    have hApBs : 2 * Real.pi⁻¹ ^ 2 * (‖x‖ ^ 2 * Ap) * Bs / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T3 i j k l x y := by
      rw [show 2 * Real.pi⁻¹ ^ 2 * (‖x‖ ^ 2 * Ap) * Bs / dist x y =
          (2 * Real.pi⁻¹ ^ 2 * ‖x‖ ^ 2) * Ap * Bs / dist x y by ring, sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T3, Nat.sub_self, Nat.reduceSub, pow_zero, mul_one]; ring
    have hApBp : 2 * Real.pi⁻¹ ^ 2 * (‖x‖ ^ 2 * Ap) * (‖y‖ ^ 2 * Bp) / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T4 i j k l x y := by
      rw [show 2 * Real.pi⁻¹ ^ 2 * (‖x‖ ^ 2 * Ap) * (‖y‖ ^ 2 * Bp) / dist x y =
          (2 * Real.pi⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) * Ap * Bp / dist x y by ring, sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T4, Nat.reduceSub]; ring
    have hCs2 : -(Real.pi⁻¹ ^ 2 * Cs ^ 2) / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T5 i j k l x y := by
      rw [show -(Real.pi⁻¹ ^ 2 * Cs ^ 2) / dist x y = (-Real.pi⁻¹ ^ 2) * Cs * Cs / dist x y by ring, sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T5, Nat.sub_self, pow_zero, one_mul]
      have hx : Real.exp (-seR i * ‖x‖) * Real.exp (-seR j * ‖x‖) = Real.exp (-(seR i + seR j) * ‖x‖) := by
        rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (-seR k * ‖y‖) * Real.exp (-seR l * ‖y‖) = Real.exp (-(seR k + seR l) * ‖y‖) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hx, ← hy]; ring
    have hCsCp : -(2 * Real.pi⁻¹ ^ 2 * inner ℝ x y * Cs * Cp) / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T6 i j k l x y := by
      rw [show -(2 * Real.pi⁻¹ ^ 2 * inner ℝ x y * Cs * Cp) / dist x y =
          (-(2 * Real.pi⁻¹ ^ 2 * inner ℝ x y)) * Cs * Cp / dist x y by ring, sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T6]
      have hx : Real.exp (-seR i * ‖x‖) * Real.exp (-peR j * ‖x‖) = Real.exp (-(seR i + peR j) * ‖x‖) := by
        rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (-seR k * ‖y‖) * Real.exp (-peR l * ‖y‖) = Real.exp (-(seR k + peR l) * ‖y‖) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hx, ← hy]; ring
    have hCp2 : -(Real.pi⁻¹ ^ 2 * (inner ℝ x y) ^ 2 * Cp ^ 2) / dist x y = ∑ i, ∑ j, ∑ k, ∑ l, T7 i j k l x y := by
      rw [show -(Real.pi⁻¹ ^ 2 * (inner ℝ x y) ^ 2 * Cp ^ 2) / dist x y =
          (-(Real.pi⁻¹ ^ 2 * (inner ℝ x y) ^ 2)) * Cp * Cp / dist x y by ring, sum2_mul_sum2_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [T7]
      have hx : Real.exp (-peR i * ‖x‖) * Real.exp (-peR j * ‖x‖) = Real.exp (-(peR i + peR j) * ‖x‖) := by
        rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (-peR k * ‖y‖) * Real.exp (-peR l * ‖y‖) = Real.exp (-(peR k + peR l) * ‖y‖) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hx, ← hy]; ring
    simp_rw [Finset.sum_add_distrib]
    rw [← hAsBs, ← hAsBp, ← hApBs, ← hApBp, ← hCs2, ← hCsCp, ← hCp2]
    ring
  -- Pull `(1 / 2)` inside both integrals and apply `hpoint`
  rw [← integral_const_mul]
  have hp2 : ∀ x : E3,
      (1 / 2 : ℝ) * (∫ y : E3, (density φF x * density φF y - (∑ σ : Fin 2, ∑ τ : Fin 2, ‖densityMatrix φF x σ y τ‖ ^ 2)) / dist x y) =
      ∫ y : E3, ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
         T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) := by
    intro x; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => hpoint x y)
  simp_rw [hp2]
  -- Integrability in `y` for each of the 7 summands
  have hi1_y : ∀ x i j k l, Integrable (fun y => T1 i j k l x y) := fun x i j k l => by
    have : (fun y => T1 i j k l x y) = fun y => (2 * Real.pi⁻¹ ^ 2 * PsR i j * PsR k l * ‖x‖ ^ (2 - 2) * Real.exp (-(seR i + seR j) * ‖x‖)) *
        (‖y‖ ^ (2 - 2) * Real.exp (-(seR k + seR l) * ‖y‖) / dist x y) := by ext y; simp only [T1]; ring
    rw [this]; exact (integrable_coulomb_y (2 - 2) (add_pos (seR_pos k) (seR_pos l)) x).const_mul _
  have hi2_y : ∀ x i j k l, Integrable (fun y => T2 i j k l x y) := fun x i j k l => by
    have : (fun y => T2 i j k l x y) = fun y => (2 * Real.pi⁻¹ ^ 2 * PsR i j * PpR k l * ‖x‖ ^ (2 - 2) * Real.exp (-(seR i + seR j) * ‖x‖)) *
        (‖y‖ ^ (4 - 2) * Real.exp (-(peR k + peR l) * ‖y‖) / dist x y) := by ext y; simp only [T2]; ring
    rw [this]; exact (integrable_coulomb_y (4 - 2) (add_pos (peR_pos k) (peR_pos l)) x).const_mul _
  have hi3_y : ∀ x i j k l, Integrable (fun y => T3 i j k l x y) := fun x i j k l => by
    have : (fun y => T3 i j k l x y) = fun y => (2 * Real.pi⁻¹ ^ 2 * PpR i j * PsR k l * ‖x‖ ^ (4 - 2) * Real.exp (-(peR i + peR j) * ‖x‖)) *
        (‖y‖ ^ (2 - 2) * Real.exp (-(seR k + seR l) * ‖y‖) / dist x y) := by ext y; simp only [T3]; ring
    rw [this]; exact (integrable_coulomb_y (2 - 2) (add_pos (seR_pos k) (seR_pos l)) x).const_mul _
  have hi4_y : ∀ x i j k l, Integrable (fun y => T4 i j k l x y) := fun x i j k l => by
    have : (fun y => T4 i j k l x y) = fun y => (2 * Real.pi⁻¹ ^ 2 * PpR i j * PpR k l * ‖x‖ ^ (4 - 2) * Real.exp (-(peR i + peR j) * ‖x‖)) *
        (‖y‖ ^ (4 - 2) * Real.exp (-(peR k + peR l) * ‖y‖) / dist x y) := by ext y; simp only [T4]; ring
    rw [this]; exact (integrable_coulomb_y (4 - 2) (add_pos (peR_pos k) (peR_pos l)) x).const_mul _
  have hi5_y : ∀ x i j k l, Integrable (fun y => T5 i j k l x y) := fun x i j k l => by
    have : (fun y => T5 i j k l x y) = fun y => (-(Real.pi⁻¹ ^ 2 * PsR i k * PsR j l) * ‖x‖ ^ (2 - 2) * Real.exp (-(seR i + seR j) * ‖x‖)) *
        (‖y‖ ^ (2 - 2) * Real.exp (-(seR k + seR l) * ‖y‖) / dist x y) := by ext y; simp only [T5]; ring
    rw [this]; exact (integrable_coulomb_y (2 - 2) (add_pos (seR_pos k) (seR_pos l)) x).const_mul _
  have hi6_y : ∀ x i j k l, Integrable (fun y => T6 i j k l x y) := fun x i j k l => by
    have : (fun y => T6 i j k l x y) = fun y => (-(2 * Real.pi⁻¹ ^ 2 * PsR i k * PpR j l) * Real.exp (-(seR i + peR j) * ‖x‖)) *
        (inner ℝ x y * Real.exp (-(seR k + peR l) * ‖y‖) / dist x y) := by ext y; simp only [T6]; ring
    rw [this]; exact (integrable_coulomb_inner1_y (add_pos (seR_pos k) (peR_pos l)) x).const_mul _
  have hi7_y : ∀ x i j k l, Integrable (fun y => T7 i j k l x y) := fun x i j k l => by
    have : (fun y => T7 i j k l x y) = fun y => (-(Real.pi⁻¹ ^ 2 * PpR i k * PpR j l) * Real.exp (-(peR i + peR j) * ‖x‖)) *
        ((inner ℝ x y) ^ 2 * Real.exp (-(peR k + peR l) * ‖y‖) / dist x y) := by ext y; simp only [T7]; ring
    rw [this]; exact (integrable_coulomb_inner2_y (add_pos (peR_pos k) (peR_pos l)) x).const_mul _
  -- Integrability in `x` for each of the 7 summands
  have hi1_x : ∀ i j k l, Integrable (fun x => ∫ y, T1 i j k l x y) := fun i j k l => by
    simp_rw [T1, integral_const_mul]
    exact (integrable_two_elec_0_x 2 2 le_rfl le_rfl (add_pos (seR_pos i) (seR_pos j)) (add_pos (seR_pos k) (seR_pos l))).const_mul _
  have hi2_x : ∀ i j k l, Integrable (fun x => ∫ y, T2 i j k l x y) := fun i j k l => by
    simp_rw [T2, integral_const_mul]
    exact (integrable_two_elec_0_x 2 4 le_rfl (by omega) (add_pos (seR_pos i) (seR_pos j)) (add_pos (peR_pos k) (peR_pos l))).const_mul _
  have hi3_x : ∀ i j k l, Integrable (fun x => ∫ y, T3 i j k l x y) := fun i j k l => by
    simp_rw [T3, integral_const_mul]
    exact (integrable_two_elec_0_x 4 2 (by omega) le_rfl (add_pos (peR_pos i) (peR_pos j)) (add_pos (seR_pos k) (seR_pos l))).const_mul _
  have hi4_x : ∀ i j k l, Integrable (fun x => ∫ y, T4 i j k l x y) := fun i j k l => by
    simp_rw [T4, integral_const_mul]
    exact (integrable_two_elec_0_x 4 4 (by omega) (by omega) (add_pos (peR_pos i) (peR_pos j)) (add_pos (peR_pos k) (peR_pos l))).const_mul _
  have hi5_x : ∀ i j k l, Integrable (fun x => ∫ y, T5 i j k l x y) := fun i j k l => by
    simp_rw [T5, integral_const_mul]
    exact (integrable_two_elec_0_x 2 2 le_rfl le_rfl (add_pos (seR_pos i) (seR_pos j)) (add_pos (seR_pos k) (seR_pos l))).const_mul _
  have hi6_x : ∀ i j k l, Integrable (fun x => ∫ y, T6 i j k l x y) := fun i j k l => by
    simp_rw [T6, integral_const_mul]
    exact (integrable_two_elec_1_x (add_pos (seR_pos i) (peR_pos j)) (add_pos (seR_pos k) (peR_pos l))).const_mul _
  have hi7_x : ∀ i j k l, Integrable (fun x => ∫ y, T7 i j k l x y) := fun i j k l => by
    simp_rw [T7, integral_const_mul]
    exact (integrable_two_elec_2_x (add_pos (peR_pos i) (peR_pos j)) (add_pos (peR_pos k) (peR_pos l))).const_mul _
  -- Combined integrability in `y` and `x`
  have hsum_y : ∀ x i j k l, Integrable (fun y =>
      T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
      T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) := fun x i j k l =>
    ((((((hi1_y x i j k l).add (hi2_y x i j k l)).add (hi3_y x i j k l)).add (hi4_y x i j k l)).add
      (hi5_y x i j k l)).add (hi6_y x i j k l)).add (hi7_y x i j k l)
  have hsum_x : ∀ i j k l, Integrable (fun x => ∫ y,
      T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
      T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) := fun i j k l => by
    have heq : (fun x => ∫ y, T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
        T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) =
        fun x => (∫ y, T1 i j k l x y) + (∫ y, T2 i j k l x y) + (∫ y, T3 i j k l x y) +
          (∫ y, T4 i j k l x y) + (∫ y, T5 i j k l x y) + (∫ y, T6 i j k l x y) + (∫ y, T7 i j k l x y) := by
      ext x
      exact integral_add7 (hi1_y x i j k l) (hi2_y x i j k l) (hi3_y x i j k l) (hi4_y x i j k l)
        (hi5_y x i j k l) (hi6_y x i j k l) (hi7_y x i j k l)
    rw [heq]
    exact ((((((hi1_x i j k l).add (hi2_x i j k l)).add (hi3_x i j k l)).add (hi4_x i j k l)).add
      (hi5_x i j k l)).add (hi6_x i j k l)).add (hi7_x i j k l)
  -- Push both integrals inside the 4-index sum and split into the 7 terms
  rw [double_integral_sum4 hsum_y hsum_x]
  have hsplit_term : ∀ i j k l : Fin 5,
      (∫ x, ∫ y, T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
        T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) =
      (∫ x, ∫ y, T1 i j k l x y) + (∫ x, ∫ y, T2 i j k l x y) + (∫ x, ∫ y, T3 i j k l x y) +
      (∫ x, ∫ y, T4 i j k l x y) + (∫ x, ∫ y, T5 i j k l x y) + (∫ x, ∫ y, T6 i j k l x y) +
      (∫ x, ∫ y, T7 i j k l x y) := by
    intro i j k l
    have hy : ∀ x : E3,
        (∫ y, T1 i j k l x y + T2 i j k l x y + T3 i j k l x y + T4 i j k l x y +
          T5 i j k l x y + T6 i j k l x y + T7 i j k l x y) =
        (∫ y, T1 i j k l x y) + (∫ y, T2 i j k l x y) + (∫ y, T3 i j k l x y) +
        (∫ y, T4 i j k l x y) + (∫ y, T5 i j k l x y) + (∫ y, T6 i j k l x y) + (∫ y, T7 i j k l x y) := fun x =>
      integral_add7 (hi1_y x i j k l) (hi2_y x i j k l) (hi3_y x i j k l) (hi4_y x i j k l)
        (hi5_y x i j k l) (hi6_y x i j k l) (hi7_y x i j k l)
    simp_rw [hy]
    exact integral_add7 (hi1_x i j k l) (hi2_x i j k l) (hi3_x i j k l) (hi4_x i j k l)
      (hi5_x i j k l) (hi6_x i j k l) (hi7_x i j k l)
  simp_rw [hsplit_term, Finset.sum_add_distrib]
  -- Evaluate each of the 7 four-index sums using `two_elec_0 / 1 / 2`!
  have e1 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T1 i j k l x y) = 32 * D_ssR := by
    simp only [T1, integral_const_mul, D_ssR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [two_elec_0 2 2 le_rfl le_rfl (add_pos (seR_pos i) (seR_pos j)) (add_pos (seR_pos k) (seR_pos l))]
    field_simp [hpi]; ring
  have e2 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T2 i j k l x y) = 32 * D_spR := by
    simp only [T2, integral_const_mul, D_spR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [two_elec_0 2 4 le_rfl (by omega) (add_pos (seR_pos i) (seR_pos j)) (add_pos (peR_pos k) (peR_pos l))]
    field_simp [hpi]; ring
  have e3 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T3 i j k l x y) = 32 * D_spR := by
    have h1 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T3 i j k l x y) =
        ∑ i, ∑ j, ∑ k, ∑ l, 32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)) := by
      simp only [T3, integral_const_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [two_elec_0 4 2 (by omega) le_rfl (add_pos (peR_pos i) (peR_pos j)) (add_pos (seR_pos k) (seR_pos l)),
          G_val_042 (add_pos (peR_pos i) (peR_pos j)) (add_pos (seR_pos k) (seR_pos l))]
      field_simp [hpi]; ring
    rw [h1]
    -- Swap `(i, j)` with `(k, l)`!
    have hsw : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j))) =
        ∑ k : Fin 5, ∑ l : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
          32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)) := by
      calc (∑ i, ∑ j, ∑ k, ∑ l, 32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)))
          = ∑ i, ∑ k, ∑ j, ∑ l, 32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l, 32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)) :=
              Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j, 32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i, ∑ j, 32 * (PsR k l * PpR i j * G_val 0 2 4 (seR k + seR l) (peR i + peR j)) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hsw]; simp only [D_spR, Finset.mul_sum]
  have e4 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T4 i j k l x y) = 32 * D_ppR := by
    simp only [T4, integral_const_mul, D_ppR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [two_elec_0 4 4 (by omega) (by omega) (add_pos (peR_pos i) (peR_pos j)) (add_pos (peR_pos k) (peR_pos l))]
    field_simp [hpi]; ring
  have e5 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T5 i j k l x y) = -16 * Ex_ssR := by
    simp only [T5, integral_const_mul, Ex_ssR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [two_elec_0 2 2 le_rfl le_rfl (add_pos (seR_pos i) (seR_pos j)) (add_pos (seR_pos k) (seR_pos l))]
    field_simp [hpi]
  have e6 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T6 i j k l x y) = -(32 / 3) * Ex_spR := by
    simp only [T6, integral_const_mul, Ex_spR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [two_elec_1 (add_pos (seR_pos i) (peR_pos j)) (add_pos (seR_pos k) (peR_pos l))]
    field_simp [hpi]; ring
  have e7 : (∑ i, ∑ j, ∑ k, ∑ l, ∫ x, ∫ y, T7 i j k l x y) = -8 * ((2 / 3) * Ex_pp0R + (4 / 15) * Ex_pp2R) := by
    have h7 : ∀ i j k l : Fin 5, (∫ x, ∫ y, T7 i j k l x y) =
        (-8 * (2 / 3)) * (PpR i k * PpR j l * G_val 0 4 4 (peR i + peR j) (peR k + peR l)) +
        (-8 * (4 / 15)) * (PpR i k * PpR j l * G_val 2 4 4 (peR i + peR j) (peR k + peR l)) := by
      intro i j k l
      simp only [T7, integral_const_mul]
      rw [two_elec_2 (add_pos (peR_pos i) (peR_pos j)) (add_pos (peR_pos k) (peR_pos l))]
      field_simp [hpi]; ring
    simp_rw [h7, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Ex_pp0R, Ex_pp2R]; ring
  rw [e1, e2, e3, e4, e5, e6, e7]; ring

lemma hfEnergy_F_le : hfEnergy (9 : ℝ) φF gF ≤ (-994593 / 10000 : ℝ) := by
  unfold hfEnergy
  rw [one_body_total, two_body_total]
  linarith [closedShell_energy_le]

end HF_FMinus_H2

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H2 :=
  ⟨HF_FMinus_H2.φF, HF_FMinus_H2.gF, HF_FMinus_H2.isAdmissible_F, HF_FMinus_H2.hfEnergy_F_le⟩
