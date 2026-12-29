import OMAStatements.S_mo_272730_c2

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_272730_c2
open OMA.S_mo_272730_c2

/-- The scalar function `|x_i - a_i|`. -/
noncomputable def h {d : ℕ} (i : Fin d) (a x : E d) : ℝ := |x i - a i|

lemma h_lip {d : ℕ} (i : Fin d) (a : E d) : LipschitzWith 1 (h i a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : |x i - y i| ≤ dist x y := by
    have := PiLp.norm_apply_le (x - y) i
    simpa [dist_eq_norm] using this
  have h2 : |(|x i - a i| - |y i - a i|)| ≤ |x i - y i| := by
    have := abs_abs_sub_abs_le_abs_sub (x i - a i) (y i - a i)
    simpa using this
  simpa [h, Real.dist_eq] using h2.trans h1

/-- The candidate, `|x_i - a_i|` times a unit vector. -/
noncomputable def f {d : ℕ} (i : Fin d) (a x : E d) : E d :=
  h i a x • EuclideanSpace.single i (1 : ℝ)

/-- Its gradient. -/
noncomputable def G {d : ℕ} (i : Fin d) (a x : E d) : E d →L[ℝ] E d :=
  (fderiv ℝ (h i a) x).smulRight (EuclideanSpace.single i (1 : ℝ))

lemma f_cont {d : ℕ} (i : Fin d) (a : E d) : Continuous (f i a) :=
  (h_lip i a).continuous.smul continuous_const

lemma G_meas {d : ℕ} (i : Fin d) (a : E d) : Measurable (G i a) := by
  have h1 : Continuous fun L : E d →L[ℝ] ℝ => L.smulRight (EuclideanSpace.single i (1 : ℝ)) := by
    fun_prop
  exact h1.measurable.comp (measurable_fderiv ℝ (h i a))

lemma G_bound {d : ℕ} (i : Fin d) (a x : E d) : ‖G i a x‖ ≤ 1 := by
  have := norm_fderiv_le_of_lipschitz ℝ (h_lip i a) (x₀ := x)
  simpa [G, ContinuousLinearMap.norm_smulRight_apply] using this

lemma G_det {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (a x : E d) : (G i a x).det = 0 := by
  by_contra hne
  have hs : Function.Surjective (G i a x) := by
    have hu : IsUnit (LinearMap.det (G i a x : E d →ₗ[ℝ] E d)) := isUnit_iff_ne_zero.mpr hne
    exact (LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
      (f := (G i a x : E d →ₗ[ℝ] E d)) (by simpa using hu)).surjective
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨v, hv⟩ := hs (EuclideanSpace.single j 1)
  have := congrArg (fun w : E d => w j) hv
  simp [G, hj] at this

lemma weakGrad {d : ℕ} (i : Fin d) (a : E d) (Ω : Set (E d)) (hb : Bornology.IsBounded Ω)
    : HasWeakGradient Ω (f i a) (G i a) := by
  refine ⟨(f_cont i a).locallyIntegrable.locallyIntegrableOn _, ?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
    exact IntegrableOn.locallyIntegrableOn (Integrable.of_bound (G_meas i a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (G_bound i a)))
  · rintro φ ⟨hφ, hc, hs⟩ v
    have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
    obtain ⟨C, hC⟩ := (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).lipschitzWith_of_hasCompactSupport hc
      one_ne_zero
    have key := (h_lip i a).integral_lineDeriv_mul_eq (μ := volume) hC hc v
    have e1 : ∫ x in Ω, fderiv ℝ φ x v • f i a x = ∫ x, fderiv ℝ φ x v • f i a x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : fderiv ℝ φ x = 0 := by
        by_contra hne
        exact hx (hs (support_fderiv_subset ℝ hne))
      simp [this]
    have e2 : ∫ x in Ω, φ x • G i a x v = ∫ x, φ x • G i a x v := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : φ x = 0 := by
        by_contra hne
        exact hx (hs (subset_tsupport φ hne))
      simp [this]
    have e3 : ∫ x, lineDeriv ℝ (h i a) x v * φ x = ∫ x, φ x * fderiv ℝ (h i a) x v := by
      refine integral_congr_ae ?_
      filter_upwards [(h_lip i a).ae_differentiableAt (μ := volume)] with x hx
      rw [hx.lineDeriv_eq_fderiv, mul_comm]
    have e4 : ∫ x, lineDeriv ℝ φ x (-v) * h i a x = - ∫ x, fderiv ℝ φ x v * h i a x := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [(hφd x).lineDeriv_eq_fderiv]
    rw [e1, e2]
    simp only [f, G, ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [integral_smul_const, integral_smul_const, ← e3, key, e4, neg_smul, neg_neg]

lemma not_diff {d : ℕ} (i : Fin d) (a : E d) : ¬ DifferentiableAt ℝ (f i a) a := by
  intro hf
  have h1 : DifferentiableAt ℝ (fun t : ℝ => a + t • (EuclideanSpace.single i (1 : ℝ) : E d)) 0 := by
    fun_prop
  have h2 : DifferentiableAt ℝ
      (fun t : ℝ => f i a (a + t • (EuclideanSpace.single i (1 : ℝ) : E d))) 0 :=
    DifferentiableAt.comp (g := f i a) (0 : ℝ) (by rw [zero_smul, add_zero]; exact hf) h1
  have h3 := ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).differentiableAt).comp (0 : ℝ) h2
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  simp [f, h]

end OMA.P_mo_272730_c2

open OMA.S_mo_272730_c2 OMA.P_mo_272730_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_272730_c2.main := by
  intro d hd p _ P hP Ω ho hb hne H
  obtain ⟨a, ha⟩ := hne
  let i : Fin d := ⟨0, by omega⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
  have hw := weakGrad i a Ω hb
  have hflux : flux P (OMA.P_mo_272730_c2.G i a) = fun _ => 0 := by
    funext x
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 1 - 2 / (d : ℝ) ≠ 0 := by
      have : 2 / (d : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact ne_of_gt (by linarith)
    have h2 : P (OMA.P_mo_272730_c2.G i a x).det = 0 := by
      rw [G_det hd i a x, hP 0 le_rfl, Real.zero_rpow h1]
    ext v : 1
    change P (OMA.P_mo_272730_c2.G i a x).det • (OMA.P_mo_272730_c2.G i a x v) = 0
    rw [h2]
    exact zero_smul ℝ _
  obtain ⟨C, hC⟩ := (hb.isCompact_closure).exists_bound_of_continuousOn (f_cont i a).continuousOn
  have hfp : MemLp (OMA.P_mo_272730_c2.f i a) p (volume.restrict Ω) :=
    MemLp.of_bound (f_cont i a).aestronglyMeasurable C
      ((ae_restrict_iff' ho.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)))
  have hGp : MemLp (OMA.P_mo_272730_c2.G i a) p (volume.restrict Ω) :=
    MemLp.of_bound (G_meas i a).aestronglyMeasurable 1 (Filter.Eventually.of_forall (G_bound i a))
  obtain ⟨g, hg, hcl⟩ := H (OMA.P_mo_272730_c2.f i a) ⟨hfp, _, hw, hGp⟩
    ⟨_, hw, by rw [hflux]; exact continuous_const.locallyIntegrable.locallyIntegrableOn _, fun φ _ => by simp [hflux]⟩
  have hgc : ContinuousOn g Ω := fun x hx => (hcl x hx).1.continuousAt.continuousWithinAt
  have heq := Measure.eqOn_open_of_ae_eq hg ho hgc (f_cont i a).continuousOn
  exact not_diff i a ((hcl a ha).1.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (ho.mem_nhds ha) heq.symm))
