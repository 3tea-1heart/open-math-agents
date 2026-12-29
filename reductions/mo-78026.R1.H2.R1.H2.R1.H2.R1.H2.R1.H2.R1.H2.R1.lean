import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.CovarianceCorrector
section PeriodicMaps
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def periodicBilinear (B : E →L[ℝ] F →L[ℝ] G) :
    C(Period, E) →L[ℝ] C(Period, F) →L[ℝ] C(Period, G) := by
  let b : C(Period, E) → C(Period, F) → C(Period, G) := fun f g =>
    ⟨fun t => B (f t) (g t), (B.continuous.comp f.continuous).clm_apply g.continuous⟩
  let L : C(Period, E) →ₗ[ℝ] C(Period, F) →ₗ[ℝ] C(Period, G) :=
    LinearMap.mk₂ ℝ b
      (by intros; ext; simp [b, map_add])
      (by intros; ext; simp [b, map_smul])
      (by intros; ext; simp [b, map_add])
      (by intros; ext; simp [b, map_smul])
  exact L.mkContinuous₂ ‖B‖ (by
    intro f g
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (B.le_opNorm₂ (f t) (g t)).trans (by
      gcongr
      · exact f.norm_coe_le_norm t
      · exact g.norm_coe_le_norm t))
@[simp] theorem periodicBilinear_apply (B : E →L[ℝ] F →L[ℝ] G)
    (f : C(Period, E)) (g : C(Period, F)) (t : Period) :
    periodicBilinear B f g t = B (f t) (g t) := rfl
variable [CompleteSpace E]
public def averageCLM : C(Period, E) →L[ℝ] E :=
  ({ toFun := fun f => ∫ t, f t ∂AddCircle.haarAddCircle
     map_add' := fun f g => integral_add
       (integrable_of_continuous f.continuous) (integrable_of_continuous g.continuous)
     map_smul' := fun c f => integral_smul c f } : C(Period, E) →ₗ[ℝ] E).mkContinuous
    1 (by
      intro f
      have h := norm_integral_le_of_norm_le_const
        (μ := AddCircle.haarAddCircle) (f := fun t => f t)
        (Filter.Eventually.of_forall f.norm_coe_le_norm)
      simpa using h)
omit [CompleteSpace E] in
@[simp] theorem averageCLM_apply (f : C(Period, E)) :
    averageCLM f = ∫ t, f t ∂AddCircle.haarAddCircle := rfl
public def centeredPeriodic (V : C(Period, E)) : C(Period, E) :=
  V - ContinuousMap.const Period (averageCLM V)
omit [CompleteSpace E] in
theorem contDiff_centeredPeriodic : ContDiff ℝ ∞ (centeredPeriodic : C(Period, E) → _) := by
  let L : E →L[ℝ] C(Period, E) := ContinuousLinearMap.const ℝ Period
  exact contDiff_id.sub (L.contDiff.comp (averageCLM (E := E)).contDiff)
end PeriodicMaps
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
public def covarianceCLM (V : C(Period, E)) : E →L[ℝ] E :=
  averageCLM (periodicBilinear (InnerProductSpace.rankOne ℝ)
    (centeredPeriodic V) (centeredPeriodic V))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem covarianceCLM_apply (V : C(Period, E)) (m : E) :
    covarianceCLM V m = covariance V (average V) m := by
  unfold covarianceCLM
  rw [averageCLM_apply]
  change (∫ t, periodicBilinear (InnerProductSpace.rankOne ℝ)
    (centeredPeriodic V) (centeredPeriodic V) t ∂AddCircle.haarAddCircle) m = _
  rw [ContinuousLinearMap.integral_apply (integrable_of_continuous
    (periodicBilinear (InnerProductSpace.rankOne ℝ)
      (centeredPeriodic V) (centeredPeriodic V)).continuous)]
  rfl
omit [CompleteSpace E] in
theorem contDiff_covarianceCLM : ContDiff ℝ ∞ (covarianceCLM : C(Period, E) → _) := by
  rw [contDiff_clm_apply_iff]
  intro m
  let L : C(Period, E) →L[ℝ] C(Period, ℝ) :=
    (innerSL ℝ m).compLeftContinuous ℝ Period
  let B : C(Period, ℝ) →L[ℝ] C(Period, E) →L[ℝ] C(Period, E) :=
    periodicBilinear (ContinuousLinearMap.lsmul ℝ ℝ)
  have hB := B.isBoundedBilinearMap.contDiff.comp
    ((L.contDiff.comp contDiff_centeredPeriodic).prodMk contDiff_centeredPeriodic)
  have hh := averageCLM.contDiff.comp hB
  convert hh using 1
  ext V
  rw [covarianceCLM_apply]
  change (∫ t, inner ℝ (V t - average V) m • (V t - average V)
    ∂AddCircle.haarAddCircle) =
    ∫ t, inner ℝ m (V t - average V) • (V t - average V) ∂AddCircle.haarAddCircle
  congr 1
  funext t
  rw [real_inner_comm]
public def meanCLM (V : C(Period, E)) (q : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - q⁻¹ • covarianceCLM V
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem meanCLM_apply (V : C(Period, E)) (q : ℝ) (m : E) :
    meanCLM V q m = m - q⁻¹ • covariance V (average V) m := by
  simp only [meanCLM, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, covarianceCLM_apply]
theorem meanCLM_isInvertible {V : C(Period, E)} {q : ℝ} (hq : 0 < q)
    (hcircle : ∀ t, inner ℝ (V t) (V t) = q) : (meanCLM V q).IsInvertible := by
  have hinj : Function.Injective (meanCLM V q) := by
    intro m n he
    apply sub_eq_zero.mp
    apply meanOperator_kernel_trivial V.continuous rfl hq hcircle
    change (m - n) - q⁻¹ • covariance V (average V) (m - n) = 0
    rw [← meanCLM_apply, map_sub, he, sub_self]
  have hsurj : Function.Surjective (meanCLM V q) :=
    LinearMap.surjective_of_injective (f := (meanCLM V q).toLinearMap) hinj
  refine ⟨(LinearEquiv.ofBijective (meanCLM V q).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  rfl
public def weightedAverage (V : C(Period, E)) (r : C(Period, ℝ)) : E :=
  averageCLM (periodicBilinear (ContinuousLinearMap.lsmul ℝ ℝ) r V)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem weightedAverage_apply (V : C(Period, E)) (r : C(Period, ℝ)) :
    weightedAverage V r = average (fun t => r t • V t) := rfl
public def covarianceSolution (V : C(Period, E)) (r : C(Period, ℝ)) (q : ℝ) : E :=
  (meanCLM V q).inverse (weightedAverage V r)
theorem covarianceSolution_equation {V : C(Period, E)} (r : C(Period, ℝ))
    {q : ℝ} (hq : 0 < q) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) :
    covarianceSolution V r q - q⁻¹ • covariance V (average V) (covarianceSolution V r q) =
      average (fun t => r t • V t) := by
  rw [← meanCLM_apply]
  exact (meanCLM_isInvertible hq hcircle).self_apply_inverse _
theorem contDiff_covarianceSolution {V : P → C(Period, E)} {r : P → C(Period, ℝ)}
    {q : P → ℝ} (hV : ContDiff ℝ ∞ V) (hr : ContDiff ℝ ∞ r)
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ x, 0 < q x)
    (hcircle : ∀ x t, inner ℝ (V x t) (V x t) = q x) :
    ContDiff ℝ ∞ (fun x => covarianceSolution (V x) (r x) (q x)) := by
  have hM : ContDiff ℝ ∞ (fun x => meanCLM (V x) (q x)) :=
    contDiff_const.sub ((hq.inv (fun x => (hqpos x).ne')).smul
      (contDiff_covarianceCLM.comp hV))
  have hMinv : ContDiff ℝ ∞ (fun x => (meanCLM (V x) (q x)).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (meanCLM_isInvertible (hqpos x) (hcircle x)).contDiffAt_map_inverse.comp x hM.contDiffAt
  have hsource : ContDiff ℝ ∞ (fun x => weightedAverage (V x) (r x)) :=
    by
      let B : C(Period, ℝ) →L[ℝ] C(Period, E) →L[ℝ] C(Period, E) :=
        periodicBilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      exact averageCLM.contDiff.comp (B.isBoundedBilinearMap.contDiff.comp (hr.prodMk hV))
  exact hMinv.clm_apply hsource
public def parameterCorrector (V : P → C(Period, E)) (r : P → C(Period, ℝ))
    (q : P → ℝ) (x : P) : Period → E :=
  correctedVector (V x) (average (V x)) (q x) (r x)
    (covarianceSolution (V x) (r x) (q x))
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem parameterCorrector_average {V : P → C(Period, E)} {r : P → C(Period, ℝ)}
    {q : P → ℝ} (hqpos : ∀ x, 0 < q x)
    (hcircle : ∀ x t, inner ℝ (V x t) (V x t) = q x) (x : P) :
    average (parameterCorrector V r q x) = 0 :=
  average_correctedVector (V x).continuous rfl (r x).continuous (q x)
    (covarianceSolution (V x) (r x) (q x))
    (covarianceSolution_equation (r x) (hqpos x) (hcircle x))
omit [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem parameterCorrector_projection {V : P → C(Period, E)} {r : P → C(Period, ℝ)}
    {q : P → ℝ} (hr0 : ∀ x, average (r x) = 0) (hqpos : ∀ x, 0 < q x)
    (hcircle : ∀ x t, inner ℝ (V x t) (V x t) = q x) (x : P) :
    fluctuation (fun t => inner ℝ (V x t) (parameterCorrector V r q x t)) = r x :=
  corrected_projection (V x) (average (V x)) (r x).continuous (hr0 x)
    (hqpos x).ne' (hcircle x) _
theorem contDiff_parameterCorrector {V : P → C(Period, E)} {r : P → C(Period, ℝ)}
    {q : P → ℝ} (hV : ContDiff ℝ ∞ V) (hr : ContDiff ℝ ∞ r)
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ x, 0 < q x)
    (hcircle : ∀ x t, inner ℝ (V x t) (V x t) = q x)
    (hVlift : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hrlift : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period))) :
    ContDiff ℝ ∞ (fun p : P × ℝ => parameterCorrector V r q p.1 (p.2 : Period)) := by
  have hm : ContDiff ℝ ∞ (fun p : P × ℝ =>
      covarianceSolution (V p.1) (r p.1) (q p.1)) :=
    (contDiff_covarianceSolution hV hr hq hqpos hcircle).comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : P × ℝ => average (V p.1)) :=
    (averageCLM.contDiff.comp hV).comp contDiff_fst
  have hi : ContDiff ℝ ∞ (fun p : P × ℝ => (q p.1)⁻¹) :=
    (hq.comp contDiff_fst).inv (fun p => (hqpos p.1).ne')
  have hs : ContDiff ℝ ∞ (fun p : P × ℝ =>
      correctedScalar (V p.1) (average (V p.1)) (q p.1) (r p.1)
        (covarianceSolution (V p.1) (r p.1) (q p.1)) (p.2 : Period)) := by
    simpa only [correctedScalar, div_eq_mul_inv] using
      hrlift.add (((hVlift.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hVlift).sub hm)
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.CovarianceCorrector
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem contDiff_average_joint {V : P → C(Period, E)}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period))) :
    ContDiff ℝ ∞ (fun p => average (V p)) := by
  have hi := SmoothParameterIntegral.contDiff_integral hV 0 1
  simpa only [PeriodicPrimitive.integral_lift_eq_haar, average] using hi
theorem contDiff_covarianceCLM_joint {V : P → C(Period, E)}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period))) :
    ContDiff ℝ ∞ (fun p => covarianceCLM (V p)) := by
  have hc := hV.sub ((contDiff_average_joint hV).comp contDiff_fst)
  rw [contDiff_clm_apply_iff]
  intro m
  simp_rw [covarianceCLM_apply]
  have hi := SmoothParameterIntegral.contDiff_integral
    ((hc.inner ℝ (contDiff_const (c := m))).smul hc) 0 1
  convert hi using 1
  funext p
  exact (PeriodicPrimitive.integral_lift_eq_haar
    (fun t => inner ℝ (V p t - average (V p)) m • (V p t - average (V p)))).symm
omit [FiniteDimensional ℝ E] in
theorem contDiff_weightedAverage_joint {V : P → C(Period, E)} {r : P → C(Period, ℝ)}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hr : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period))) :
    ContDiff ℝ ∞ (fun p => weightedAverage (V p) (r p)) := by
  have hi := SmoothParameterIntegral.contDiff_integral (hr.smul hV) 0 1
  convert hi using 1
  funext p
  exact (PeriodicPrimitive.integral_lift_eq_haar (fun t => r p t • V p t)).symm
theorem contDiff_covarianceSolution_joint {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hr : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period)))
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p) :
    ContDiff ℝ ∞ (fun p => covarianceSolution (V p) (r p) (q p)) := by
  have hM : ContDiff ℝ ∞ (fun p => meanCLM (V p) (q p)) :=
    contDiff_const.sub ((hq.inv (fun p => (hqpos p).ne')).smul
      (contDiff_covarianceCLM_joint hV))
  have hi : ContDiff ℝ ∞ (fun p => (meanCLM (V p) (q p)).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (meanCLM_isInvertible (hqpos p) (hcircle p)).contDiffAt_map_inverse.comp p hM.contDiffAt
  exact hi.clm_apply (contDiff_weightedAverage_joint hV hr)
theorem contDiff_parameterCorrector_joint {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hr : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period)))
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p) :
    ContDiff ℝ ∞ (fun p : P × ℝ => parameterCorrector V r q p.1 (p.2 : Period)) := by
  have hm : ContDiff ℝ ∞ (fun p : P × ℝ =>
      covarianceSolution (V p.1) (r p.1) (q p.1)) :=
    (contDiff_covarianceSolution_joint hV hr hq hqpos hcircle).comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : P × ℝ => average (V p.1)) :=
    (contDiff_average_joint hV).comp contDiff_fst
  have hi : ContDiff ℝ ∞ (fun p : P × ℝ => (q p.1)⁻¹) :=
    (hq.comp contDiff_fst).inv (fun p => (hqpos p.1).ne')
  have hs : ContDiff ℝ ∞ (fun p : P × ℝ =>
      correctedScalar (V p.1) (average (V p.1)) (q p.1) (r p.1)
        (covarianceSolution (V p.1) (r p.1) (q p.1)) (p.2 : Period)) := by
    simpa only [correctedScalar, div_eq_mul_inv] using
      hr.add (((hV.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hV).sub hm)
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open MeasureTheory
namespace ClosedSurfaceR4.CovarianceCorrector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma average_mem_submodule (P : Submodule ℝ E) {f : Period → E}
    (hf : Continuous f) (hm : ∀ t, f t ∈ P) : average f ∈ P :=
  P.convex.integral_mem P.closed_of_finiteDimensional
    (Filter.Eventually.of_forall hm) (integrable_of_continuous hf)
lemma covariance_mem_submodule (P : Submodule ℝ E) {V : Period → E}
    (hV : Continuous V) (hmem : ∀ t, V t ∈ P) {v : E} (hv : v ∈ P) (m : E) :
    covariance V v m ∈ P := by
  apply average_mem_submodule P
  · exact ((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const)
  · intro t
    exact P.smul_mem _ (P.sub_mem (hmem t) hv)
lemma covarianceSolution_mem_submodule (P : Submodule ℝ E)
    (V : C(Period, E)) (r : C(Period, ℝ)) (hmem : ∀ t, V t ∈ P)
    {q : ℝ} (hq : 0 < q) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) :
    covarianceSolution V r q ∈ P := by
  have hv := average_mem_submodule P V.continuous hmem
  have hc := covariance_mem_submodule P V.continuous hmem hv (covarianceSolution V r q)
  have hr : average (fun t => r t • V t) ∈ P :=
    average_mem_submodule P (r.continuous.smul V.continuous)
      (fun t => P.smul_mem _ (hmem t))
  have he := covarianceSolution_equation r hq hcircle
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  exact P.add_mem hr (P.smul_mem _ hc)
lemma parameterCorrector_mem_submodule {A : Type*} (P : A → Submodule ℝ E)
    (V : A → C(Period, E)) (r : A → C(Period, ℝ)) (q : A → ℝ)
    (hmem : ∀ p t, V p t ∈ P p) (hq : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p) (p : A) (t : Period) :
    parameterCorrector V r q p t ∈ P p := by
  apply (P p).smul_mem
  apply (P p).sub_mem
  · exact (P p).smul_mem _ (hmem p t)
  · exact covarianceSolution_mem_submodule (P p) (V p) (r p) (hmem p) (hq p) (hcircle p)
end ClosedSurfaceR4.CovarianceCorrector
namespace ClosedSurfaceR4.PeriodicPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma intervalIntegral_mem_submodule (P : Submodule ℝ E) {f : ℝ → E}
    (hf : Continuous f) (hm : ∀ t, f t ∈ P) (a b : ℝ) :
    (∫ t in a..b, f t) ∈ P := by
  let g : ℝ → P := fun t => ⟨f t, hm t⟩
  have hg : Continuous g := hf.subtype_mk _
  change (∫ t in a..b, P.subtypeL (g t)) ∈ P
  rw [P.subtypeL.intervalIntegral_comp_comm (hg.intervalIntegrable a b)]
  exact (∫ t in a..b, g t).property
lemma primitive_mem_submodule (P : Submodule ℝ E) {f : ℝ → E}
    (hf : Continuous f) (hm : ∀ t, f t ∈ P) (x : ℝ) : primitive f x ∈ P := by
  apply P.sub_mem (intervalIntegral_mem_submodule P hf hm 0 x)
  exact intervalIntegral_mem_submodule P (rawPrimitive_continuous hf)
    (fun t => intervalIntegral_mem_submodule P hf hm 0 t) 0 1
end ClosedSurfaceR4.PeriodicPrimitive
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.CovarianceCorrector
open PeriodicPrimitive
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def integratedCorrector (V : P → C(Period, E)) (r : P → C(Period, ℝ))
    (q : P → ℝ) (p : P) (t : ℝ) : E :=
  primitive (fun s : ℝ => parameterCorrector V r q p (s : Period)) t
theorem contDiff_integratedCorrector {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hr : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period)))
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p) :
    ContDiff ℝ ∞ (fun p : P × ℝ => integratedCorrector V r q p.1 p.2) :=
  contDiff_primitive_joint (contDiff_parameterCorrector_joint hV hr hq hqpos hcircle)
theorem integratedCorrector_spec {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ}
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hr : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period)))
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p) (p : P) :
    Function.Periodic (integratedCorrector V r q p) 1 ∧
      (∫ t in 0..1, integratedCorrector V r q p t) = 0 ∧
      ∀ t : ℝ, HasDerivAt (integratedCorrector V r q p)
        (parameterCorrector V r q p (t : Period)) t := by
  have hs := (contDiff_parameterCorrector_joint hV hr hq hqpos hcircle).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => (p, t)))
  have hp : Function.Periodic (fun t : ℝ => parameterCorrector V r q p (t : Period)) 1 := by
    intro t
    change parameterCorrector V r q p ((t + 1 : ℝ) : Period) = _
    rw [AddCircle.coe_add_period]
  have hm : (∫ t in 0..1, parameterCorrector V r q p (t : Period)) = 0 := by
    rw [integral_lift_eq_haar]
    exact parameterCorrector_average hqpos hcircle p
  exact ⟨primitive_periodic hs.continuous hp hm, primitive_mean_zero hs.continuous,
    primitive_hasDerivAt hs.continuous⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] in
theorem parameterCorrector_zero {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} {p : P}
    (hr : ∀ t, r p t = 0) (t : Period) : parameterCorrector V r q p t = 0 := by
  have hz : r p = 0 := by ext s; exact hr s
  have hm : covarianceSolution (V p) (r p) (q p) = 0 := by
    rw [covarianceSolution]
    have hw : weightedAverage (V p) (r p) = 0 := by
      rw [weightedAverage_apply]
      simp only [hr, zero_smul]
      exact average_const 0
    rw [hw, map_zero]
  simp only [parameterCorrector, correctedVector, correctedScalar, hm, hr,
    inner_zero_right, zero_div, add_zero, zero_smul, sub_zero, smul_zero]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] in
theorem integratedCorrector_zero {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} {p : P}
    (hr : ∀ t, r p t = 0) (t : ℝ) : integratedCorrector V r q p t = 0 := by
  unfold integratedCorrector
  simp only [parameterCorrector_zero hr]
  exact primitive_zero t
theorem integratedCorrector_mem_submodule {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} (S : P → Submodule ℝ E)
    (hV : ContDiff ℝ ∞ (fun p : P × ℝ => V p.1 (p.2 : Period)))
    (hr : ContDiff ℝ ∞ (fun p : P × ℝ => r p.1 (p.2 : Period)))
    (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p)
    (hmem : ∀ p t, V p t ∈ S p) (p : P) (t : ℝ) :
    integratedCorrector V r q p t ∈ S p := by
  have hs := (contDiff_parameterCorrector_joint hV hr hq hqpos hcircle).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => (p, t)))
  exact primitive_mem_submodule (S p) hs.continuous
    (fun s => parameterCorrector_mem_submodule S V r q hmem hqpos hcircle p (s : Period)) t
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SmoothPeriodicCalculus
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma derivativeFamily_zero_at (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    {p : A} (hp : F p = 0) : derivativeFamily F hF p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd := derivativeFamily_hasDerivAt F hF p x
  have he : (fun s : ℝ => F p (s : Period)) = fun _ => (0 : E) := by
    funext s
    rw [hp]
    rfl
  rw [he] at hd
  exact hd.unique (hasDerivAt_const x 0)
lemma slowDerivativeFamily_zero_on (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    {O : Set A} (hO : IsOpen O) (hz : ∀ p ∈ O, F p = 0) (v : A)
    {p : A} (hp : p ∈ O) : slowDerivativeFamily F hF v p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  change slowDerivative (fun z : A × ℝ => F z.1 (z.2 : Period)) v (p, x) = 0
  rw [← fderiv_slice hF]
  change fderiv ℝ (fun q => F q (x : Period)) p v = 0
  have he : (fun q => F q (x : Period)) =ᶠ[𝓝 p] fun _ => (0 : E) := by
    filter_upwards [hO.mem_nhds hp] with q hq
    rw [hz q hq]
    rfl
  rw [he.fderiv_eq, fderiv_const_apply, zero_apply]
variable [FiniteDimensional ℝ A] [CompleteSpace E]
lemma primitiveFamily_zero_at (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0)
    {p : A} (hp : F p = 0) : primitiveFamily F hF hm p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  rw [primitiveFamily_apply]
  have he : (fun s : ℝ => F p (s : Period)) = fun _ => (0 : E) := by
    funext s
    rw [hp]
    rfl
  rw [he]
  exact PeriodicPrimitive.primitive_zero x
end ClosedSurfaceR4.SmoothPeriodicCalculus
end
end

section
noncomputable section
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.PeriodicCorrector
open CovarianceCorrector SmoothPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def correctorFamily (V : A → C(Period, E)) (r : A → C(Period, ℝ)) (q : A → ℝ) :
    A → C(Period, E) := fun p =>
  ⟨parameterCorrector V r q p, by
    unfold parameterCorrector correctedVector correctedScalar
    exact continuous_const.smul ((((r p).continuous.add
      ((((V p).continuous.sub continuous_const).inner continuous_const).div_const _)).smul
        (V p).continuous).sub continuous_const)⟩
theorem solve_smooth_family (S : A → Submodule ℝ E) (Y C X₀ : A → E)
    (hY : ContDiff ℝ ∞ Y) (hC : ContDiff ℝ ∞ C) (hX₀ : ContDiff ℝ ∞ X₀)
    (hdet : ∀ p, gramDet (Y p) (C p) ≠ 0)
    (hPY : ∀ p w, w ∈ S p → inner ℝ (Y p) w = 0)
    (hPC : ∀ p w, w ∈ S p → inner ℝ (C p) w = 0)
    (hPX : ∀ p w, w ∈ S p → inner ℝ (X₀ p) w = 0)
    (V : A → C(Period, E)) (hVmem : ∀ p t, V p t ∈ S p)
    (hV : ContDiff ℝ ∞ (fun z : A × ℝ => V z.1 (z.2 : Period)))
    (q : A → ℝ) (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p)
    (h K e : A → C(Period, ℝ))
    (hhs : ContDiff ℝ ∞ (fun z : A × ℝ => h z.1 (z.2 : Period)))
    (hKs : ContDiff ℝ ∞ (fun z : A × ℝ => K z.1 (z.2 : Period)))
    (hes : ContDiff ℝ ∞ (fun z : A × ℝ => e z.1 (z.2 : Period)))
    (hmh : ∀ p, average (h p) = 0) (hmK : ∀ p, average (K p) = 0)
    (hme : ∀ p, average (e p) = 0) :
    ∃ U D : A → C(Period, E),
      ContDiff ℝ ∞ (fun z : A × ℝ => U z.1 (z.2 : Period)) ∧
      ContDiff ℝ ∞ (fun z : A × ℝ => D z.1 (z.2 : Period)) ∧
      (∀ p, average (U p) = 0) ∧
      (∀ (p : A) (t : ℝ), HasDerivAt (fun s : ℝ => U p (s : Period)) (D p (t : Period)) t) ∧
      (∀ p t, inner ℝ (C p) (U p t) = K p t ∧ inner ℝ (Y p) (D p t) = h p t) ∧
      (∀ p, fluctuation (fun t => inner ℝ (X₀ p + V p t) (D p t)) = e p) ∧
      (∀ p (t : ℝ), inner ℝ (Y p) (U p (t : Period)) =
        PeriodicPrimitive.primitive (fun s : ℝ => h p (s : Period)) t) ∧
      (∀ p, h p = 0 → K p = 0 → e p = 0 → U p = 0) := by
  let H : A → C(Period, ℝ) := primitiveFamily h hhs hmh
  let K' : A → C(Period, ℝ) := derivativeFamily K hKs
  have hHs : ContDiff ℝ ∞ (fun z : A × ℝ => H z.1 (z.2 : Period)) :=
    primitiveFamily_smooth h hhs hmh
  have hK's : ContDiff ℝ ∞ (fun z : A × ℝ => K' z.1 (z.2 : Period)) :=
    derivativeFamily_smooth K hKs
  let T : A → C(Period, E) := fun p =>
    ⟨fun t => spanSolve (Y p) (C p) (H p t, K p t),
      (spanSolve (Y p) (C p)).continuous.comp ((H p).continuous.prodMk (K p).continuous)⟩
  let T' : A → C(Period, E) := fun p =>
    ⟨fun t => spanSolve (Y p) (C p) (h p t, K' p t),
      (spanSolve (Y p) (C p)).continuous.comp ((h p).continuous.prodMk (K' p).continuous)⟩
  have hTs : ContDiff ℝ ∞ (fun z : A × ℝ => T z.1 (z.2 : Period)) :=
    contDiff_spanSolve (hY.comp contDiff_fst) (hC.comp contDiff_fst)
      (hHs.prodMk hKs) (fun z => hdet z.1)
  have hT's : ContDiff ℝ ∞ (fun z : A × ℝ => T' z.1 (z.2 : Period)) :=
    contDiff_spanSolve (hY.comp contDiff_fst) (hC.comp contDiff_fst)
      (hhs.prodMk hK's) (fun z => hdet z.1)
  have hTd (p : A) (t : ℝ) : HasDerivAt (fun s : ℝ => T p (s : Period)) (T' p (t : Period)) t :=
    (spanSolve (Y p) (C p)).hasFDerivAt.comp_hasDerivAt t
      ((primitiveFamily_hasDerivAt h hhs hmh p t).prodMk (derivativeFamily_hasDerivAt K hKs p t))
  let X : A → C(Period, E) := fun p => ContinuousMap.const Period (X₀ p) + V p
  have hXs : ContDiff ℝ ∞ (fun z : A × ℝ => X z.1 (z.2 : Period)) :=
    (hX₀.comp contDiff_fst).add hV
  let a : A → C(Period, ℝ) := fun p =>
    ⟨fun t => inner ℝ (X p t) (T' p t), (X p).continuous.inner (T' p).continuous⟩
  have has : ContDiff ℝ ∞ (fun z : A × ℝ => a z.1 (z.2 : Period)) := hXs.inner ℝ hT's
  let r : A → C(Period, ℝ) := fun p => e p - (a p - ContinuousMap.const Period (average (a p)))
  have hrs : ContDiff ℝ ∞ (fun z : A × ℝ => r z.1 (z.2 : Period)) :=
    hes.sub (has.sub ((contDiff_average_joint has).comp contDiff_fst))
  have hr0 (p : A) : average (r p) = 0 := by
    change average (fun t => e p t - fluctuation (a p) t) = 0
    rw [average_sub (f := e p) (g := fluctuation (a p)) (e p).continuous
      ((a p).continuous.sub continuous_const), hme p, average_fluctuation (a p).continuous, sub_self]
  let W : A → C(Period, E) := correctorFamily V r q
  have hWs : ContDiff ℝ ∞ (fun z : A × ℝ => W z.1 (z.2 : Period)) :=
    contDiff_parameterCorrector_joint hV hrs hq hqpos hcircle
  have hW0 (p : A) : average (W p) = 0 := parameterCorrector_average hqpos hcircle p
  let Z : A → C(Period, E) := primitiveFamily W hWs hW0
  have hZs : ContDiff ℝ ∞ (fun z : A × ℝ => Z z.1 (z.2 : Period)) :=
    primitiveFamily_smooth W hWs hW0
  have hWmem (p : A) (t : Period) : W p t ∈ S p :=
    parameterCorrector_mem_submodule S V r q hVmem hqpos hcircle p t
  have hZmem (p : A) (t : Period) : Z p t ∈ S p := by
    refine Quotient.inductionOn' t ?_
    intro x
    exact PeriodicPrimitive.primitive_mem_submodule (S p)
      ((W p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s => hWmem p (s : Period)) x
  let U : A → C(Period, E) := fun p => T p + Z p
  let D : A → C(Period, E) := fun p => T' p + W p
  have hU0 (p : A) : average (U p) = 0 := by
    change average (fun t => T p t + Z p t) = 0
    rw [average_add (f := T p) (g := Z p) (T p).continuous (Z p).continuous]
    have ht0 := average_spanSolve (Y p) (C p) (H p).continuous (K p).continuous
      (primitiveFamily_mean_zero h hhs hmh p) (hmK p)
    change average (T p) = 0 at ht0
    rw [ht0, zero_add]
    exact primitiveFamily_mean_zero W hWs hW0 p
  refine ⟨U, D, hTs.add hZs, hT's.add hWs, hU0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p t
    exact (hTd p t).add (primitiveFamily_hasDerivAt W hWs hW0 p t)
  · intro p t
    have hy := hPY p (W p t) (hWmem p t)
    have hc := hPC p (Z p t) (hZmem p t)
    change inner ℝ (C p) (T p t + Z p t) = _ ∧ inner ℝ (Y p) (T' p t + W p t) = _
    rw [inner_add_right, hc, add_zero, inner_add_right, hy, add_zero]
    exact ⟨(spanSolve_pairings (Y p) (C p) (hdet p) _).2,
      (spanSolve_pairings (Y p) (C p) (hdet p) _).1⟩
  · intro p
    have hs := parameterCorrector_projection hr0 hqpos hcircle p
    have heq : (fun t => inner ℝ (X₀ p + V p t) (D p t)) =
        (fun t => a p t + inner ℝ (V p t) (W p t)) := by
      funext t
      change inner ℝ (X₀ p + V p t) (T' p t + W p t) =
        inner ℝ (X₀ p + V p t) (T' p t) + inner ℝ (V p t) (W p t)
      simp only [inner_add_right, inner_add_left, hPX p _ (hWmem p t), zero_add]
    rw [heq]
    change (fun t => a p t + inner ℝ (V p t) (W p t) -
      average (fun s => a p s + inner ℝ (V p s) (W p s))) = e p
    rw [average_add (a p).continuous ((V p).continuous.inner (W p).continuous)]
    funext t
    have ht := congrFun hs t
    change inner ℝ (V p t) (W p t) - average (fun s => inner ℝ (V p s) (W p s)) =
      e p t - (a p t - average (a p)) at ht
    linarith
  · intro p t
    change inner ℝ (Y p) (T p (t : Period) + Z p (t : Period)) = _
    rw [inner_add_right, hPY p _ (hZmem p (t : Period)), add_zero]
    exact (spanSolve_pairings (Y p) (C p) (hdet p) _).1
  · intro p hh hK he
    have hHp : H p = 0 := primitiveFamily_zero_at h hhs hmh hh
    have hK'p : K' p = 0 := derivativeFamily_zero_at K hKs hK
    have hTp : T p = 0 := by
      ext t
      change spanSolve (Y p) (C p) (H p t, K p t) = 0
      rw [hHp, hK]
      exact (spanSolve (Y p) (C p)).map_zero
    have hT'p : T' p = 0 := by
      ext t
      change spanSolve (Y p) (C p) (h p t, K' p t) = 0
      rw [hh, hK'p]
      exact (spanSolve (Y p) (C p)).map_zero
    have hap : a p = 0 := by
      ext t
      change inner ℝ (X p t) (T' p t) = 0
      rw [hT'p]
      exact inner_zero_right _
    have hrp : r p = 0 := by
      ext t
      change e p t - (a p t - average (a p)) = 0
      rw [he, hap]
      change (0 : ℝ) - (0 - average (fun _ => (0 : ℝ))) = 0
      rw [average_const, sub_self, sub_self]
    have hWp : W p = 0 := by
      ext t
      exact parameterCorrector_zero (fun s => congrArg (fun f : C(Period, ℝ) => f s) hrp) t
    have hZp : Z p = 0 := primitiveFamily_zero_at W hWs hW0 hWp
    change T p + Z p = 0
    rw [hTp, hZp, add_zero]
end ClosedSurfaceR4.PeriodicCorrector
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicCorrector
open CovarianceCorrector SmoothPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
theorem solve_full_smooth_family (v : A) (S : A → Submodule ℝ E) (Y C X₀ : A → E)
    (hY : ContDiff ℝ ∞ Y) (hC : ContDiff ℝ ∞ C) (hX₀ : ContDiff ℝ ∞ X₀)
    (hYC : ∀ p, fderiv ℝ Y p v = C p)
    (hdet : ∀ p, gramDet (Y p) (C p) ≠ 0)
    (hPY : ∀ p w, w ∈ S p → inner ℝ (Y p) w = 0)
    (hPC : ∀ p w, w ∈ S p → inner ℝ (C p) w = 0)
    (hPX : ∀ p w, w ∈ S p → inner ℝ (X₀ p) w = 0)
    (V : A → C(Period, E)) (hVmem : ∀ p t, V p t ∈ S p)
    (hV : ContDiff ℝ ∞ (fun z : A × ℝ => V z.1 (z.2 : Period)))
    (q : A → ℝ) (hq : ContDiff ℝ ∞ q) (hqpos : ∀ p, 0 < q p)
    (hcircle : ∀ p t, inner ℝ (V p t) (V p t) = q p)
    (h j e : A → C(Period, ℝ))
    (hhs : ContDiff ℝ ∞ (fun z : A × ℝ => h z.1 (z.2 : Period)))
    (hjs : ContDiff ℝ ∞ (fun z : A × ℝ => j z.1 (z.2 : Period)))
    (hes : ContDiff ℝ ∞ (fun z : A × ℝ => e z.1 (z.2 : Period)))
    (hmh : ∀ p, average (h p) = 0) (hmj : ∀ p, average (j p) = 0)
    (hme : ∀ p, average (e p) = 0) :
    ∃ U D : A → C(Period, E),
      ContDiff ℝ ∞ (fun z : A × ℝ => U z.1 (z.2 : Period)) ∧
      ContDiff ℝ ∞ (fun z : A × ℝ => D z.1 (z.2 : Period)) ∧
      (∀ p, average (U p) = 0) ∧
      (∀ (p : A) (t : ℝ), HasDerivAt (fun s : ℝ => U p (s : Period))
        (D p (t : Period)) t) ∧
      (∀ p t, inner ℝ (Y p) (D p t) = h p t) ∧
      (∀ p (t : ℝ), inner ℝ (Y p)
        (slowDerivative (fun z : A × ℝ => U z.1 (z.2 : Period)) v (p, t)) = j p (t : Period)) ∧
      (∀ p, fluctuation (fun t => inner ℝ (X₀ p + V p t) (D p t)) = e p) ∧
      (∀ O : Set A, IsOpen O → (∀ p ∈ O, h p = 0) →
        (∀ p ∈ O, j p = 0) → (∀ p ∈ O, e p = 0) → ∀ p ∈ O, U p = 0) := by
  let H := primitiveFamily h hhs hmh
  have hHs : ContDiff ℝ ∞ (fun z : A × ℝ => H z.1 (z.2 : Period)) :=
    primitiveFamily_smooth h hhs hmh
  have hH0 : ∀ p, average (H p) = 0 := primitiveFamily_mean_zero h hhs hmh
  let Hᵥ := slowDerivativeFamily H hHs v
  have hHᵥs : ContDiff ℝ ∞ (fun z : A × ℝ => Hᵥ z.1 (z.2 : Period)) :=
    slowDerivativeFamily_smooth H hHs v
  let K : A → C(Period, ℝ) := fun p => Hᵥ p - j p
  have hKs : ContDiff ℝ ∞ (fun z : A × ℝ => K z.1 (z.2 : Period)) := hHᵥs.sub hjs
  have hK0 (p : A) : average (K p) = 0 := by
    have hv0 : average (Hᵥ p) = 0 := slowDerivativeFamily_mean_zero H hHs hH0 v p
    change average (fun t => Hᵥ p t - j p t) = 0
    rw [average_sub (f := Hᵥ p) (g := j p) (Hᵥ p).continuous (j p).continuous,
      hv0, hmj p, sub_self]
  obtain ⟨U, D, hUs, hDs, hU0, hUd, hpair, hfluc, hUH, hzero⟩ :=
    solve_smooth_family S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV
      q hq hqpos hcircle h K e hhs hKs hes hmh hK0 hme
  refine ⟨U, D, hUs, hDs, hU0, hUd, fun p t => (hpair p t).2, ?_, hfluc, ?_⟩
  · intro p t
    have hUt : ContDiff ℝ ∞ (fun p => U p (t : Period)) :=
      hUs.comp (contDiff_id.prodMk contDiff_const)
    have hHt : ContDiff ℝ ∞ (fun p => H p (t : Period)) :=
      hHs.comp (contDiff_id.prodMk contDiff_const)
    have he (p : A) : inner ℝ (Y p) (U p (t : Period)) = H p (t : Period) := hUH p t
    have hK : inner ℝ (C p) (U p (t : Period)) =
        fderiv ℝ (fun p => H p (t : Period)) p v - j p (t : Period) := by
      rw [fderiv_slice hHs]
      exact (hpair p (t : Period)).1
    have hd := directional_pairing_constraint
      (hY.differentiable (by simp) p) (hUt.differentiable (by simp) p)
      (hHt.differentiable (by simp) p) he (hYC p) hK
    rwa [fderiv_slice hUs] at hd
  · intro O hO hhO hjO heO p hp
    have hHO : ∀ q ∈ O, H q = 0 := fun q hq => primitiveFamily_zero_at h hhs hmh (hhO q hq)
    have hHvp : Hᵥ p = 0 := slowDerivativeFamily_zero_on H hHs hO hHO v hp
    have hKp : K p = 0 := by
      change Hᵥ p - j p = 0
      rw [hHvp, hjO p hp, sub_self]
    exact hzero p (hhO p hp) hKp (heO p hp)
end ClosedSurfaceR4.PeriodicCorrector
end
end

section
noncomputable section
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.CovarianceCorrector
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma contDiffOn_average_joint {V : P → C(Period, E)} {S : Set P} (hS : IsOpen S)
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (S ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun p => average (V p)) S := by
  have hi := SmoothParameterIntegral.contDiffOn_integral hS hV 0 1
  simpa only [PeriodicPrimitive.integral_lift_eq_haar, average] using hi
lemma contDiffOn_covarianceCLM_joint {V : P → C(Period, E)} {S : Set P} (hS : IsOpen S)
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (S ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun p => covarianceCLM (V p)) S := by
  have hc := hV.sub ((contDiffOn_average_joint hS hV).comp contDiffOn_fst (fun _ hz => hz.1))
  rw [contDiffOn_clm_apply]
  intro m
  simp_rw [covarianceCLM_apply]
  have hi := SmoothParameterIntegral.contDiffOn_integral hS
    ((hc.inner ℝ (contDiffOn_const (c := m))).smul hc) 0 1
  convert hi using 1
  funext p
  exact (PeriodicPrimitive.integral_lift_eq_haar
    (fun t => inner ℝ (V p t - average (V p)) m • (V p t - average (V p)))).symm
omit [FiniteDimensional ℝ E] in
lemma contDiffOn_weightedAverage_joint {V : P → C(Period, E)} {r : P → C(Period, ℝ)}
    {S : Set P} (hS : IsOpen S)
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hr : ContDiffOn ℝ ∞ (fun z : P × ℝ => r z.1 (z.2 : Period)) (S ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun p => weightedAverage (V p) (r p)) S := by
  have hi := SmoothParameterIntegral.contDiffOn_integral hS (hr.smul hV) 0 1
  convert hi using 1
  funext p
  exact (PeriodicPrimitive.integral_lift_eq_haar (fun t => r p t • V p t)).symm
lemma contDiffOn_covarianceSolution_joint {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} {S : Set P} (hS : IsOpen S)
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hr : ContDiffOn ℝ ∞ (fun z : P × ℝ => r z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q S) (hqpos : ∀ p ∈ S, 0 < q p)
    (hcircle : ∀ p ∈ S, ∀ t, inner ℝ (V p t) (V p t) = q p) :
    ContDiffOn ℝ ∞ (fun p => covarianceSolution (V p) (r p) (q p)) S := by
  have hM : ContDiffOn ℝ ∞ (fun p => meanCLM (V p) (q p)) S :=
    contDiffOn_const.sub ((hq.inv (fun p hp => (hqpos p hp).ne')).smul
      (contDiffOn_covarianceCLM_joint hS hV))
  have hi : ContDiffOn ℝ ∞ (fun p => (meanCLM (V p) (q p)).inverse) S := by
    apply hS.contDiffOn_iff.mpr
    intro p hp
    exact (meanCLM_isInvertible (hqpos p hp) (hcircle p hp)).contDiffAt_map_inverse.comp p
      (hM.contDiffAt (hS.mem_nhds hp))
  exact hi.clm_apply (contDiffOn_weightedAverage_joint hS hV hr)
lemma contDiffOn_parameterCorrector_joint {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} {S : Set P} (hS : IsOpen S)
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hr : ContDiffOn ℝ ∞ (fun z : P × ℝ => r z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q S) (hqpos : ∀ p ∈ S, 0 < q p)
    (hcircle : ∀ p ∈ S, ∀ t, inner ℝ (V p t) (V p t) = q p) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => parameterCorrector V r q z.1 (z.2 : Period))
      (S ×ˢ Set.univ) := by
  have hm : ContDiffOn ℝ ∞ (fun z : P × ℝ =>
      covarianceSolution (V z.1) (r z.1) (q z.1)) (S ×ˢ Set.univ) :=
    (contDiffOn_covarianceSolution_joint hS hV hr hq hqpos hcircle).comp
    contDiffOn_fst (fun _ hz => hz.1)
  have hv : ContDiffOn ℝ ∞ (fun z : P × ℝ => average (V z.1)) (S ×ˢ Set.univ) :=
    (contDiffOn_average_joint hS hV).comp contDiffOn_fst (fun _ hz => hz.1)
  have hi : ContDiffOn ℝ ∞ (fun z : P × ℝ => (q z.1)⁻¹) (S ×ˢ Set.univ) :=
    (hq.comp contDiffOn_fst (fun _ hz => hz.1)).inv (fun z hz => (hqpos z.1 hz.1).ne')
  have hs : ContDiffOn ℝ ∞ (fun z : P × ℝ =>
      correctedScalar (V z.1) (average (V z.1)) (q z.1) (r z.1)
        (covarianceSolution (V z.1) (r z.1) (q z.1)) (z.2 : Period)) (S ×ˢ Set.univ) := by
    simpa only [correctedScalar, div_eq_mul_inv] using
      hr.add (((hV.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hV).sub hm)
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.CovarianceCorrector
variable {E P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
public def realMoment (V : C(Period, E)) (r : ℝ → ℝ) : E :=
  ∫ t in 0..1, r t • V (t : Period)
public def realMeanSolution (V : C(Period, E)) (q : ℝ) (r : ℝ → ℝ) : E :=
  (meanCLM V q).inverse (realMoment V r)
public def realCorrector (V : C(Period, E)) (q : ℝ) (r : ℝ → ℝ) (t : ℝ) : E :=
  let m := realMeanSolution V q r
  q⁻¹ • ((r t + inner ℝ (V (t : Period) - average V) m / q) • V (t : Period) - m)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma realMeanSolution_add (V : C(Period, E)) (q : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    realMeanSolution V q (fun t => f t + g t) =
      realMeanSolution V q f + realMeanSolution V q g := by
  unfold realMeanSolution realMoment
  simp only [add_smul]
  have hfi : IntervalIntegrable (fun t : ℝ => f t • V (t : Period)) volume 0 1 :=
    (hf.smul (V.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  have hgi : IntervalIntegrable (fun t : ℝ => g t • V (t : Period)) volume 0 1 :=
    (hg.smul (V.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hfi hgi, map_add]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma realMeanSolution_smul (V : C(Period, E)) (q a : ℝ) (f : ℝ → ℝ) :
    realMeanSolution V q (fun t => a * f t) = a • realMeanSolution V q f := by
  unfold realMeanSolution realMoment
  simp only [mul_smul, intervalIntegral.integral_smul, map_smul]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma realCorrector_add (V : C(Period, E)) (q : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    realCorrector V q (fun s => f s + g s) t = realCorrector V q f t + realCorrector V q g t := by
  simp only [realCorrector, realMeanSolution_add V q hf hg, inner_add_right, add_div]
  module
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma realCorrector_smul (V : C(Period, E)) (q a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    realCorrector V q (fun s => a * f s) t = a • realCorrector V q f t := by
  simp only [realCorrector, realMeanSolution_smul, inner_smul_right]
  have ha : a * f t + a * inner ℝ (V (t : Period) - average V) (realMeanSolution V q f) / q =
      a * (f t + inner ℝ (V (t : Period) - average V) (realMeanSolution V q f) / q) := by ring
  rw [ha]
  module
omit [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma realCorrector_eq_parameterCorrector (V : P → C(Period, E)) (q : P → ℝ)
    (r : P → C(Period, ℝ)) (p : P) (t : ℝ) :
    realCorrector (V p) (q p) (fun s => r p (s : Period)) t =
      parameterCorrector V r q p (t : Period) := by
  have hm : realMoment (V p) (fun s => r p (s : Period)) = weightedAverage (V p) (r p) := by
    exact PeriodicPrimitive.integral_lift_eq_haar (fun s => r p s • V p s)
  simp only [realCorrector, realMeanSolution, hm, parameterCorrector,
    correctedVector, correctedScalar, covarianceSolution]
lemma contDiffOn_realMeanSolution {O : Set P} (hO : IsOpen O)
    {V : P → C(Period, E)} {q : P → ℝ} {c : P × ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ p ∈ O, 0 < q p)
    (hcircle : ∀ p ∈ O, ∀ t, inner ℝ (V p t) (V p t) = q p)
    (hc : ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun p => realMeanSolution (V p) (q p) (fun t => c (p, t))) O := by
  have hM : ContDiffOn ℝ ∞ (fun p => meanCLM (V p) (q p)) O :=
    contDiffOn_const.sub ((hq.inv (fun p hp => (hqpos p hp).ne')).smul
      (contDiffOn_covarianceCLM_joint hO hV))
  have hi : ContDiffOn ℝ ∞ (fun p => (meanCLM (V p) (q p)).inverse) O := by
    apply hO.contDiffOn_iff.mpr
    intro p hp
    exact (meanCLM_isInvertible (hqpos p hp) (hcircle p hp)).contDiffAt_map_inverse.comp p
      (hM.contDiffAt (hO.mem_nhds hp))
  exact hi.clm_apply (SmoothParameterIntegral.contDiffOn_integral hO (hc.smul hV) 0 1)
lemma contDiffOn_realCorrector {O : Set P} (hO : IsOpen O)
    {V : P → C(Period, E)} {q : P → ℝ} {c : P × ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ p ∈ O, 0 < q p)
    (hcircle : ∀ p ∈ O, ∀ t, inner ℝ (V p t) (V p t) = q p)
    (hc : ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => realCorrector (V z.1) (q z.1)
      (fun t => c (z.1, t)) z.2) (O ×ˢ Set.univ) := by
  have hm : ContDiffOn ℝ ∞ (fun z : P × ℝ =>
      realMeanSolution (V z.1) (q z.1) (fun t => c (z.1, t))) (O ×ˢ Set.univ) :=
    (contDiffOn_realMeanSolution hO hV hq hqpos hcircle hc).comp
    contDiffOn_fst (fun _ hz => hz.1)
  have hv : ContDiffOn ℝ ∞ (fun z : P × ℝ => average (V z.1)) (O ×ˢ Set.univ) :=
    (contDiffOn_average_joint hO hV).comp contDiffOn_fst (fun _ hz => hz.1)
  have hq' : ContDiffOn ℝ ∞ (fun z : P × ℝ => q z.1) (O ×ˢ Set.univ) :=
    hq.comp contDiffOn_fst (fun _ hz => hz.1)
  have hi := hq'.inv (fun z hz => (hqpos z.1 hz.1).ne')
  exact hi.smul (((hc.add (((hV.sub hv).inner ℝ hm).div hq'
    (fun z hz => (hqpos z.1 hz.1).ne'))).smul hV).sub hm)
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open MeasureTheory
namespace ClosedSurfaceR4.JetPolynomial
open PeriodicCorrector CovarianceCorrector
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def angularSourceFunction (Y C X₀ : E) (V : C(Period, E))
    (h K e : ℝ → ℝ) (t : ℝ) : ℝ :=
  let a := fun s : ℝ => inner ℝ (X₀ + V (s : Period)) (spanSolve Y C (h s, deriv K s))
  e t - (a t - ∫ s in 0..1, a s)
public def angularCorrectionFunction (Y C X₀ : E) (V : C(Period, E)) (q : ℝ)
    (h K e : ℝ → ℝ) (t : ℝ) : E :=
  spanSolve Y C (PeriodicPrimitive.primitive h t, K t) +
    PeriodicPrimitive.primitive (realCorrector V q (angularSourceFunction Y C X₀ V h K e)) t
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.CovarianceCorrector
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
theorem contDiffOn_integratedCorrector {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} {S : Set P} (hS : IsOpen S)
    (hV : ContDiffOn ℝ ∞ (fun z : P × ℝ => V z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hr : ContDiffOn ℝ ∞ (fun z : P × ℝ => r z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q S) (hqpos : ∀ p ∈ S, 0 < q p)
    (hcircle : ∀ p ∈ S, ∀ t, inner ℝ (V p t) (V p t) = q p) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => integratedCorrector V r q z.1 z.2)
      (S ×ˢ Set.univ) :=
  PeriodicPrimitive.contDiffOn_primitive_joint hS
    (contDiffOn_parameterCorrector_joint hS hV hr hq hqpos hcircle)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem parameterCorrector_projection_at {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} (p : P)
    (hr : average (r p) = 0) (hq : 0 < q p)
    (hcircle : ∀ t, inner ℝ (V p t) (V p t) = q p) :
    fluctuation (fun t => inner ℝ (V p t) (parameterCorrector V r q p t)) = r p :=
  corrected_projection (V p) (average (V p)) (r p).continuous hr hq.ne' hcircle _
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem parameterCorrector_average_at {V : P → C(Period, E)}
    {r : P → C(Period, ℝ)} {q : P → ℝ} (p : P) (hq : 0 < q p)
    (hcircle : ∀ t, inner ℝ (V p t) (V p t) = q p) :
    average (parameterCorrector V r q p) = 0 :=
  average_correctedVector (V p).continuous rfl (r p).continuous (q p)
    (covarianceSolution (V p) (r p) (q p))
    (covarianceSolution_equation (r p) hq hcircle)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] in
lemma parameterCorrector_mem_submodule_at (N : Submodule ℝ E)
    (V : P → C(Period, E)) (r : P → C(Period, ℝ)) (q : P → ℝ) (p : P)
    (hmem : ∀ t, V p t ∈ N) (hq : 0 < q p)
    (hcircle : ∀ t, inner ℝ (V p t) (V p t) = q p) (t : Period) :
    parameterCorrector V r q p t ∈ N := by
  apply N.smul_mem
  apply N.sub_mem
  · exact N.smul_mem _ (hmem t)
  · exact covarianceSolution_mem_submodule N (V p) (r p) hmem hq hcircle
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicCorrector
open CovarianceCorrector LocalPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma contDiffOn_spanSolve {O : Set A} {Y C : A → E} {a : A → ℝ × ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O)
    (ha : ContDiffOn ℝ ∞ a O) (hD : ∀ p ∈ O, gramDet (Y p) (C p) ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => spanSolve (Y p) (C p) (a p)) O := by
  have hd : ContDiffOn ℝ ∞ (fun p => gramDet (Y p) (C p)) O :=
    ((hY.inner ℝ hY).mul (hC.inner ℝ hC)).sub ((hY.inner ℝ hC).pow 2)
  change ContDiffOn ℝ ∞ (fun p =>
    ((inner ℝ (C p) (C p) * (a p).1 - inner ℝ (Y p) (C p) * (a p).2) /
      gramDet (Y p) (C p)) • Y p +
    ((inner ℝ (Y p) (Y p) * (a p).2 - inner ℝ (Y p) (C p) * (a p).1) /
      gramDet (Y p) (C p)) • C p) O
  exact ((((hC.inner ℝ hC).mul ha.fst).sub ((hY.inner ℝ hC).mul ha.snd)).div hd hD).smul hY |>.add
    (((((hY.inner ℝ hY).mul ha.snd).sub ((hY.inner ℝ hC).mul ha.fst)).div hd hD).smul hC)
theorem solve_smooth_family_on_formula (O : Set A) (hO : IsOpen O) (S : A → Submodule ℝ E) (Y C X₀ : A → E)
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX₀ : ContDiffOn ℝ ∞ X₀ O)
    (hdet : ∀ p ∈ O, gramDet (Y p) (C p) ≠ 0)
    (hPY : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (Y p) w = 0)
    (hPC : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (C p) w = 0)
    (hPX : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (X₀ p) w = 0)
    (V : A → C(Period, E)) (hVmem : ∀ p ∈ O, ∀ t, V p t ∈ S p)
    (hV : ContDiffOn ℝ ∞ (fun z : A × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (q : A → ℝ) (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ p ∈ O, 0 < q p)
    (hcircle : ∀ p ∈ O, ∀ t, inner ℝ (V p t) (V p t) = q p)
    (h K e : A → C(Period, ℝ))
    (hhs : ContDiffOn ℝ ∞ (fun z : A × ℝ => h z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ ∞ (fun z : A × ℝ => K z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hes : ContDiffOn ℝ ∞ (fun z : A × ℝ => e z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hmh : ∀ p ∈ O, average (h p) = 0) (hmK : ∀ p ∈ O, average (K p) = 0)
    (hme : ∀ p ∈ O, average (e p) = 0) :
    ∃ U D : A → C(Period, E),
      ContDiffOn ℝ ∞ (fun z : A × ℝ => U z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun z : A × ℝ => D z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      (∀ p ∈ O, average (U p) = 0) ∧
      (∀ p ∈ O, ∀ (t : ℝ), HasDerivAt (fun s : ℝ => U p (s : Period)) (D p (t : Period)) t) ∧
      (∀ p ∈ O, ∀ t, inner ℝ (C p) (U p t) = K p t ∧ inner ℝ (Y p) (D p t) = h p t) ∧
      (∀ p ∈ O, fluctuation (fun t => inner ℝ (X₀ p + V p t) (D p t)) = e p) ∧
      (∀ p ∈ O, ∀ (t : ℝ), inner ℝ (Y p) (U p (t : Period)) =
        PeriodicPrimitive.primitive (fun s : ℝ => h p (s : Period)) t) ∧
      (∀ p ∈ O, h p = 0 → K p = 0 → e p = 0 → U p = 0) ∧
      (∀ p ∈ O, ∀ t : ℝ, U p (t : Period) =
        JetPolynomial.angularCorrectionFunction (Y p) (C p) (X₀ p) (V p) (q p)
          (fun s => h p (s : Period)) (fun s => K p (s : Period))
          (fun s => e p (s : Period)) t) := by
  let H : A → C(Period, ℝ) := primitiveOn h O hO hhs hmh
  let K' : A → C(Period, ℝ) := angleOn K O hO hKs
  have hHs : ContDiffOn ℝ ∞ (fun z : A × ℝ => H z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    primitiveOn_smooth h O hO hhs hmh
  have hK's : ContDiffOn ℝ ∞ (fun z : A × ℝ => K' z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    angleOn_smooth K O hO hKs
  let T : A → C(Period, E) := fun p =>
    ⟨fun t => spanSolve (Y p) (C p) (H p t, K p t),
      (spanSolve (Y p) (C p)).continuous.comp ((H p).continuous.prodMk (K p).continuous)⟩
  let T' : A → C(Period, E) := fun p =>
    ⟨fun t => spanSolve (Y p) (C p) (h p t, K' p t),
      (spanSolve (Y p) (C p)).continuous.comp ((h p).continuous.prodMk (K' p).continuous)⟩
  have hTs : ContDiffOn ℝ ∞ (fun z : A × ℝ => T z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    contDiffOn_spanSolve (hY.comp contDiffOn_fst (fun _ hz => hz.1))
      (hC.comp contDiffOn_fst (fun _ hz => hz.1))
      (hHs.prodMk hKs) (fun z hz => hdet z.1 hz.1)
  have hT's : ContDiffOn ℝ ∞ (fun z : A × ℝ => T' z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    contDiffOn_spanSolve (hY.comp contDiffOn_fst (fun _ hz => hz.1))
      (hC.comp contDiffOn_fst (fun _ hz => hz.1))
      (hhs.prodMk hK's) (fun z hz => hdet z.1 hz.1)
  have hTd (p : A) (hp : p ∈ O) (t : ℝ) : HasDerivAt (fun s : ℝ => T p (s : Period)) (T' p (t : Period)) t :=
    (spanSolve (Y p) (C p)).hasFDerivAt.comp_hasDerivAt t
      ((primitiveOn_hasDerivAt h O hO hhs hmh hp t).prodMk (angleOn_hasDerivAt K O hO hKs hp t))
  let X : A → C(Period, E) := fun p => ContinuousMap.const Period (X₀ p) + V p
  have hXs : ContDiffOn ℝ ∞ (fun z : A × ℝ => X z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    (hX₀.comp contDiffOn_fst (fun _ hz => hz.1)).add hV
  let a : A → C(Period, ℝ) := fun p =>
    ⟨fun t => inner ℝ (X p t) (T' p t), (X p).continuous.inner (T' p).continuous⟩
  have has : ContDiffOn ℝ ∞ (fun z : A × ℝ => a z.1 (z.2 : Period)) (O ×ˢ Set.univ) := hXs.inner ℝ hT's
  let r : A → C(Period, ℝ) := fun p => e p - (a p - ContinuousMap.const Period (average (a p)))
  have hrs : ContDiffOn ℝ ∞ (fun z : A × ℝ => r z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    hes.sub (has.sub ((contDiffOn_average_joint hO has).comp contDiffOn_fst (fun _ hz => hz.1)))
  have hr0 (p : A) (hp : p ∈ O) : average (r p) = 0 := by
    change average (fun t => e p t - fluctuation (a p) t) = 0
    rw [average_sub (f := e p) (g := fluctuation (a p)) (e p).continuous
      ((a p).continuous.sub continuous_const), hme p hp, average_fluctuation (a p).continuous, sub_self]
  let W : A → C(Period, E) := correctorFamily V r q
  have hWs : ContDiffOn ℝ ∞ (fun z : A × ℝ => W z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    contDiffOn_parameterCorrector_joint hO hV hrs hq hqpos hcircle
  have hW0 (p : A) (hp : p ∈ O) : average (W p) = 0 := parameterCorrector_average_at p (hqpos p hp) (hcircle p hp)
  let Z : A → C(Period, E) := primitiveOn W O hO hWs hW0
  have hZs : ContDiffOn ℝ ∞ (fun z : A × ℝ => Z z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    primitiveOn_smooth W O hO hWs hW0
  have hWmem (p : A) (hp : p ∈ O) (t : Period) : W p t ∈ S p :=
    parameterCorrector_mem_submodule_at (S p) V r q p (hVmem p hp) (hqpos p hp) (hcircle p hp) t
  have hZmem (p : A) (hp : p ∈ O) (t : Period) : Z p t ∈ S p := by
    refine Quotient.inductionOn' t ?_
    intro x
    rw [primitiveOn_apply W O hO hWs hW0 hp]
    exact PeriodicPrimitive.primitive_mem_submodule (S p)
      ((W p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s => hWmem p hp (s : Period)) x
  let U : A → C(Period, E) := fun p => T p + Z p
  let D : A → C(Period, E) := fun p => T' p + W p
  have hU0 (p : A) (hp : p ∈ O) : average (U p) = 0 := by
    change average (fun t => T p t + Z p t) = 0
    rw [average_add (f := T p) (g := Z p) (T p).continuous (Z p).continuous]
    have ht0 := average_spanSolve (Y p) (C p) (H p).continuous (K p).continuous
      (primitiveOn_mean_zero h O hO hhs hmh hp) (hmK p hp)
    change average (T p) = 0 at ht0
    rw [ht0, zero_add]
    exact primitiveOn_mean_zero W O hO hWs hW0 hp
  refine ⟨U, D, hTs.add hZs, hT's.add hWs, hU0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp t
    exact (hTd p hp t).add (primitiveOn_hasDerivAt W O hO hWs hW0 hp t)
  · intro p hp t
    have hy := hPY p hp (W p t) (hWmem p hp t)
    have hc := hPC p hp (Z p t) (hZmem p hp t)
    change inner ℝ (C p) (T p t + Z p t) = _ ∧ inner ℝ (Y p) (T' p t + W p t) = _
    rw [inner_add_right, hc, add_zero, inner_add_right, hy, add_zero]
    exact ⟨(spanSolve_pairings (Y p) (C p) (hdet p hp) _).2,
      (spanSolve_pairings (Y p) (C p) (hdet p hp) _).1⟩
  · intro p hp
    have hs := parameterCorrector_projection_at p (hr0 p hp) (hqpos p hp) (hcircle p hp)
    have heq : (fun t => inner ℝ (X₀ p + V p t) (D p t)) =
        (fun t => a p t + inner ℝ (V p t) (W p t)) := by
      funext t
      change inner ℝ (X₀ p + V p t) (T' p t + W p t) =
        inner ℝ (X₀ p + V p t) (T' p t) + inner ℝ (V p t) (W p t)
      simp only [inner_add_right, inner_add_left, hPX p hp _ (hWmem p hp t), zero_add]
    rw [heq]
    change (fun t => a p t + inner ℝ (V p t) (W p t) -
      average (fun s => a p s + inner ℝ (V p s) (W p s))) = e p
    rw [average_add (a p).continuous ((V p).continuous.inner (W p).continuous)]
    funext t
    have ht := congrFun hs t
    change inner ℝ (V p t) (W p t) - average (fun s => inner ℝ (V p s) (W p s)) =
      e p t - (a p t - average (a p)) at ht
    linarith
  · intro p hp t
    change inner ℝ (Y p) (T p (t : Period) + Z p (t : Period)) = _
    rw [inner_add_right, hPY p hp _ (hZmem p hp (t : Period)), add_zero]
    exact (spanSolve_pairings (Y p) (C p) (hdet p hp) (H p (t : Period), K p (t : Period))).1.trans
      (primitiveOn_apply h O hO hhs hmh hp t)
  · intro p hp hh hK he
    have hHp : H p = 0 := primitiveOn_zero_at h O hO hhs hmh hp hh
    have hK'p : K' p = 0 := angleOn_zero_at K O hO hKs hp hK
    have hTp : T p = 0 := by
      ext t
      change spanSolve (Y p) (C p) (H p t, K p t) = 0
      rw [hHp, hK]
      exact (spanSolve (Y p) (C p)).map_zero
    have hT'p : T' p = 0 := by
      ext t
      change spanSolve (Y p) (C p) (h p t, K' p t) = 0
      rw [hh, hK'p]
      exact (spanSolve (Y p) (C p)).map_zero
    have hap : a p = 0 := by
      ext t
      change inner ℝ (X p t) (T' p t) = 0
      rw [hT'p]
      exact inner_zero_right _
    have hrp : r p = 0 := by
      ext t
      change e p t - (a p t - average (a p)) = 0
      rw [he, hap]
      change (0 : ℝ) - (0 - average (fun _ => (0 : ℝ))) = 0
      rw [average_const, sub_self, sub_self]
    have hWp : W p = 0 := by
      ext t
      exact parameterCorrector_zero (fun s => congrArg (fun f : C(Period, ℝ) => f s) hrp) t
    have hZp : Z p = 0 := primitiveOn_zero_at W O hO hWs hW0 hp hWp
    change T p + Z p = 0
    rw [hTp, hZp, add_zero]
  · intro p hp t
    have hk (s : ℝ) : K' p (s : Period) = deriv (fun u : ℝ => K p (u : Period)) s :=
      (angleOn_hasDerivAt K O hO hKs hp s).deriv.symm
    have hr (s : ℝ) : r p (s : Period) =
        JetPolynomial.angularSourceFunction (Y p) (C p) (X₀ p) (V p)
          (fun u => h p (u : Period)) (fun u => K p (u : Period))
          (fun u => e p (u : Period)) s := by
      have havg : average (a p) = ∫ u in 0..1, a p (u : Period) :=
        (PeriodicPrimitive.integral_lift_eq_haar (a p)).symm
      change e p (s : Period) - (a p (s : Period) - average (a p)) = _
      rw [havg]
      change e p (s : Period) -
        (inner ℝ (X₀ p + V p (s : Period))
          (spanSolve (Y p) (C p) (h p (s : Period), K' p (s : Period))) -
          ∫ u in 0..1, inner ℝ (X₀ p + V p (u : Period))
            (spanSolve (Y p) (C p) (h p (u : Period), K' p (u : Period)))) = _
      simp only [JetPolynomial.angularSourceFunction, hk]
    change T p (t : Period) + Z p (t : Period) = _
    rw [primitiveOn_apply W O hO hWs hW0 hp]
    change spanSolve (Y p) (C p) (H p (t : Period), K p (t : Period)) + _ = _
    rw [primitiveOn_apply h O hO hhs hmh hp]
    unfold JetPolynomial.angularCorrectionFunction
    congr 1
    congr 1
    funext s
    change parameterCorrector V r q p (s : Period) = _
    rw [← realCorrector_eq_parameterCorrector V q r p s]
    congr 1
    exact funext hr
theorem solve_smooth_family_on (O : Set A) (hO : IsOpen O) (S : A → Submodule ℝ E) (Y C X₀ : A → E)
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX₀ : ContDiffOn ℝ ∞ X₀ O)
    (hdet : ∀ p ∈ O, gramDet (Y p) (C p) ≠ 0)
    (hPY : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (Y p) w = 0)
    (hPC : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (C p) w = 0)
    (hPX : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (X₀ p) w = 0)
    (V : A → C(Period, E)) (hVmem : ∀ p ∈ O, ∀ t, V p t ∈ S p)
    (hV : ContDiffOn ℝ ∞ (fun z : A × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (q : A → ℝ) (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ p ∈ O, 0 < q p)
    (hcircle : ∀ p ∈ O, ∀ t, inner ℝ (V p t) (V p t) = q p)
    (h K e : A → C(Period, ℝ))
    (hhs : ContDiffOn ℝ ∞ (fun z : A × ℝ => h z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ ∞ (fun z : A × ℝ => K z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hes : ContDiffOn ℝ ∞ (fun z : A × ℝ => e z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hmh : ∀ p ∈ O, average (h p) = 0) (hmK : ∀ p ∈ O, average (K p) = 0)
    (hme : ∀ p ∈ O, average (e p) = 0) :
    ∃ U D : A → C(Period, E),
      ContDiffOn ℝ ∞ (fun z : A × ℝ => U z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun z : A × ℝ => D z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      (∀ p ∈ O, average (U p) = 0) ∧
      (∀ p ∈ O, ∀ (t : ℝ), HasDerivAt (fun s : ℝ => U p (s : Period)) (D p (t : Period)) t) ∧
      (∀ p ∈ O, ∀ t, inner ℝ (C p) (U p t) = K p t ∧ inner ℝ (Y p) (D p t) = h p t) ∧
      (∀ p ∈ O, fluctuation (fun t => inner ℝ (X₀ p + V p t) (D p t)) = e p) ∧
      (∀ p ∈ O, ∀ (t : ℝ), inner ℝ (Y p) (U p (t : Period)) =
        PeriodicPrimitive.primitive (fun s : ℝ => h p (s : Period)) t) ∧
      (∀ p ∈ O, h p = 0 → K p = 0 → e p = 0 → U p = 0) := by
  obtain ⟨U, D, hUs, hDs, hU0, hUd, hp, hf, hH, hz, _⟩ :=
    solve_smooth_family_on_formula O hO S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV q hq hqpos hcircle h K e hhs hKs hes hmh hmK hme
  exact ⟨U, D, hUs, hDs, hU0, hUd, hp, hf, hH, hz⟩
end ClosedSurfaceR4.PeriodicCorrector
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PeriodicCorrector
open CovarianceCorrector LocalPeriodicCalculus
open SmoothPeriodicCalculus (slowDerivative)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma directional_pairing_constraint_on {O : Set A} (hO : IsOpen O) {Y U : A → E}
    {H : A → ℝ} {p v : A} (hp : p ∈ O) {C : E} {j : ℝ}
    (hY : DifferentiableAt ℝ Y p) (hU : DifferentiableAt ℝ U p)
    (hH : DifferentiableAt ℝ H p) (he : ∀ q ∈ O, inner ℝ (Y q) (U q) = H q)
    (hC : fderiv ℝ Y p v = C)
    (hK : inner ℝ C (U p) = fderiv ℝ H p v - j) :
    inner ℝ (Y p) (fderiv ℝ U p v) = j := by
  have hd := hY.hasFDerivAt.inner ℝ hU.hasFDerivAt
  have hid : (fun q => inner ℝ (Y q) (U q)) =ᶠ[𝓝 p] H := by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact he q hq
  have hv := congrArg (fun L : A →L[ℝ] ℝ => L v)
    ((hd.congr_of_eventuallyEq hid.symm).unique hH.hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hv
  rw [hC] at hv
  linarith
public def fullSolutionFormula (v : A) (Y C X₀ : A → E) (V : A → C(Period, E))
    (q : A → ℝ) (h j e : A → C(Period, ℝ)) (z : A × ℝ) : E :=
  JetPolynomial.angularCorrectionFunction (Y z.1) (C z.1) (X₀ z.1) (V z.1) (q z.1)
    (fun t => h z.1 (t : Period))
    (fun t => fderiv ℝ (fun p => PeriodicPrimitive.primitive
      (fun s : ℝ => h p (s : Period)) t) z.1 v - j z.1 (t : Period))
    (fun t => e z.1 (t : Period)) z.2
theorem solve_full_smooth_family_on_formula (O : Set A) (hO : IsOpen O) (v : A) (S : A → Submodule ℝ E) (Y C X₀ : A → E)
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX₀ : ContDiffOn ℝ ∞ X₀ O)
    (hYC : ∀ p ∈ O, fderiv ℝ Y p v = C p)
    (hdet : ∀ p ∈ O, gramDet (Y p) (C p) ≠ 0)
    (hPY : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (Y p) w = 0)
    (hPC : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (C p) w = 0)
    (hPX : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (X₀ p) w = 0)
    (V : A → C(Period, E)) (hVmem : ∀ p ∈ O, ∀ t, V p t ∈ S p)
    (hV : ContDiffOn ℝ ∞ (fun z : A × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (q : A → ℝ) (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ p ∈ O, 0 < q p)
    (hcircle : ∀ p ∈ O, ∀ t, inner ℝ (V p t) (V p t) = q p)
    (h j e : A → C(Period, ℝ))
    (hhs : ContDiffOn ℝ ∞ (fun z : A × ℝ => h z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hjs : ContDiffOn ℝ ∞ (fun z : A × ℝ => j z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hes : ContDiffOn ℝ ∞ (fun z : A × ℝ => e z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hmh : ∀ p ∈ O, average (h p) = 0) (hmj : ∀ p ∈ O, average (j p) = 0)
    (hme : ∀ p ∈ O, average (e p) = 0) :
    ∃ U D : A → C(Period, E),
      ContDiffOn ℝ ∞ (fun z : A × ℝ => U z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun z : A × ℝ => D z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      (∀ p ∈ O, average (U p) = 0) ∧
      (∀ p ∈ O, ∀ (t : ℝ), HasDerivAt (fun s : ℝ => U p (s : Period))
        (D p (t : Period)) t) ∧
      (∀ p ∈ O, ∀ t, inner ℝ (Y p) (D p t) = h p t) ∧
      (∀ p ∈ O, ∀ (t : ℝ), inner ℝ (Y p)
        (slowDerivative (fun z : A × ℝ => U z.1 (z.2 : Period)) v (p, t)) = j p (t : Period)) ∧
      (∀ p ∈ O, fluctuation (fun t => inner ℝ (X₀ p + V p t) (D p t)) = e p) ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, h p = 0) →
        (∀ p ∈ Z, j p = 0) → (∀ p ∈ Z, e p = 0) → ∀ p ∈ Z, U p = 0) ∧
      (∀ p ∈ O, ∀ t : ℝ, U p (t : Period) = fullSolutionFormula v Y C X₀ V q h j e (p, t)) := by
  let H := primitiveOn h O hO hhs hmh
  have hHs : ContDiffOn ℝ ∞ (fun z : A × ℝ => H z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    primitiveOn_smooth h O hO hhs hmh
  have hH0 : ∀ p ∈ O, average (H p) = 0 := fun p hp => primitiveOn_mean_zero h O hO hhs hmh hp
  let Hᵥ := slowOn H O hO hHs v
  have hHᵥs : ContDiffOn ℝ ∞ (fun z : A × ℝ => Hᵥ z.1 (z.2 : Period)) (O ×ˢ Set.univ) :=
    slowOn_smooth H O hO hHs v
  let K : A → C(Period, ℝ) := fun p => Hᵥ p - j p
  have hKs : ContDiffOn ℝ ∞ (fun z : A × ℝ => K z.1 (z.2 : Period)) (O ×ˢ Set.univ) := hHᵥs.sub hjs
  have hK0 (p : A) (hp : p ∈ O) : average (K p) = 0 := by
    have hv0 : average (Hᵥ p) = 0 := slowOn_mean_zero H O hO hHs hH0 v hp
    change average (fun t => Hᵥ p t - j p t) = 0
    rw [average_sub (f := Hᵥ p) (g := j p) (Hᵥ p).continuous (j p).continuous,
      hv0, hmj p hp, sub_self]
  obtain ⟨U, D, hUs, hDs, hU0, hUd, hpair, hfluc, hUH, hzero, hformula⟩ :=
    solve_smooth_family_on_formula O hO S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV
      q hq hqpos hcircle h K e hhs hKs hes hmh hK0 hme
  refine ⟨U, D, hUs, hDs, hU0, hUd, fun p hp t => (hpair p hp t).2, ?_, hfluc, ?_, ?_⟩
  · intro p hp t
    have hUt : ContDiffAt ℝ ∞ (fun q => U q (t : Period)) p :=
      (hUs.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hHt : ContDiffAt ℝ ∞ (fun q => H q (t : Period)) p :=
      (hHs.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have he : ∀ q ∈ O, inner ℝ (Y q) (U q (t : Period)) = H q (t : Period) := by
      intro q hq
      exact (hUH q hq t).trans (primitiveOn_apply h O hO hhs hmh hq t).symm
    have hK : inner ℝ (C p) (U p (t : Period)) =
        fderiv ℝ (fun q => H q (t : Period)) p v - j p (t : Period) := by
      rw [LocalPeriodicCalculus.fderiv_slice hO hHs hp]
      have hk := (hpair p hp (t : Period)).1
      change inner ℝ (C p) (U p (t : Period)) = Hᵥ p (t : Period) - j p (t : Period) at hk
      rw [slowOn_apply H O hO hHs v hp] at hk
      exact hk
    have hd := directional_pairing_constraint_on hO hp
      ((hY.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      (hUt.differentiableAt (by simp)) (hHt.differentiableAt (by simp)) he (hYC p hp) hK
    rwa [LocalPeriodicCalculus.fderiv_slice hO hUs hp] at hd
  · intro Z hZ hZO hhZ hjZ heZ p hp
    have hHZ : ∀ q ∈ Z, H q = 0 :=
      fun q hq => primitiveOn_zero_at h O hO hhs hmh (hZO hq) (hhZ q hq)
    have hHvp : Hᵥ p = 0 := slowOn_zero_on H O hO hHs hZ hHZ v (hZO hp) hp
    have hKp : K p = 0 := by
      change Hᵥ p - j p = 0
      rw [hHvp, hjZ p hp, sub_self]
    exact hzero p (hZO hp) (hhZ p hp) hKp (heZ p hp)
  · intro p hp t
    have hK : (fun s : ℝ => K p (s : Period)) = fun s : ℝ =>
        fderiv ℝ (fun q => PeriodicPrimitive.primitive (fun u : ℝ => h q (u : Period)) s)
          p v - j p (s : Period) := by
      funext s
      change Hᵥ p (s : Period) - j p (s : Period) = _
      rw [slowOn_apply H O hO hHs v hp, ← fderiv_slice hO hHs hp]
      have heq : (fun q => H q (s : Period)) =ᶠ[𝓝 p]
          (fun q => PeriodicPrimitive.primitive (fun u : ℝ => h q (u : Period)) s) := by
        filter_upwards [hO.mem_nhds hp] with q hq
        exact primitiveOn_apply h O hO hhs hmh hq s
      rw [heq.fderiv_eq]
    rw [hformula p hp t, hK]
    rfl
theorem solve_full_smooth_family_on (O : Set A) (hO : IsOpen O) (v : A) (S : A → Submodule ℝ E) (Y C X₀ : A → E)
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX₀ : ContDiffOn ℝ ∞ X₀ O)
    (hYC : ∀ p ∈ O, fderiv ℝ Y p v = C p)
    (hdet : ∀ p ∈ O, gramDet (Y p) (C p) ≠ 0)
    (hPY : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (Y p) w = 0)
    (hPC : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (C p) w = 0)
    (hPX : ∀ p ∈ O, ∀ w, w ∈ S p → inner ℝ (X₀ p) w = 0)
    (V : A → C(Period, E)) (hVmem : ∀ p ∈ O, ∀ t, V p t ∈ S p)
    (hV : ContDiffOn ℝ ∞ (fun z : A × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (q : A → ℝ) (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ p ∈ O, 0 < q p)
    (hcircle : ∀ p ∈ O, ∀ t, inner ℝ (V p t) (V p t) = q p)
    (h j e : A → C(Period, ℝ))
    (hhs : ContDiffOn ℝ ∞ (fun z : A × ℝ => h z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hjs : ContDiffOn ℝ ∞ (fun z : A × ℝ => j z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hes : ContDiffOn ℝ ∞ (fun z : A × ℝ => e z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hmh : ∀ p ∈ O, average (h p) = 0) (hmj : ∀ p ∈ O, average (j p) = 0)
    (hme : ∀ p ∈ O, average (e p) = 0) :
    ∃ U D : A → C(Period, E),
      ContDiffOn ℝ ∞ (fun z : A × ℝ => U z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun z : A × ℝ => D z.1 (z.2 : Period)) (O ×ˢ Set.univ) ∧
      (∀ p ∈ O, average (U p) = 0) ∧
      (∀ p ∈ O, ∀ (t : ℝ), HasDerivAt (fun s : ℝ => U p (s : Period))
        (D p (t : Period)) t) ∧
      (∀ p ∈ O, ∀ t, inner ℝ (Y p) (D p t) = h p t) ∧
      (∀ p ∈ O, ∀ (t : ℝ), inner ℝ (Y p)
        (slowDerivative (fun z : A × ℝ => U z.1 (z.2 : Period)) v (p, t)) = j p (t : Period)) ∧
      (∀ p ∈ O, fluctuation (fun t => inner ℝ (X₀ p + V p t) (D p t)) = e p) ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, h p = 0) →
        (∀ p ∈ Z, j p = 0) → (∀ p ∈ Z, e p = 0) → ∀ p ∈ Z, U p = 0) := by
  obtain ⟨U, D, hUs, hDs, hU0, hUd, hYd, hYs, hX, hz, _⟩ :=
    solve_full_smooth_family_on_formula O hO v S Y C X₀ hY hC hX₀ hYC hdet hPY hPC hPX V hVmem hV q hq hqpos hcircle h j e hhs hjs hes hmh hmj hme
  exact ⟨U, D, hUs, hDs, hU0, hUd, hYd, hYs, hX, hz⟩
end ClosedSurfaceR4.PeriodicCorrector
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector LocalPeriodicCalculus
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable (O : TopologicalSpace.Opens A) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def smoothFamilies : Submodule ℝ (A → C(Period, E)) where
  carrier := {F | ContDiffOn ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period))
    ((O : Set A) ×ˢ Set.univ) ∧ ∀ p, p ∉ O → F p = 0}
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hF, hF0⟩ ⟨hG, hG0⟩
    exact ⟨hF.add hG, fun p hp => by change F p + G p = 0; rw [hF0 p hp, hG0 p hp, add_zero]⟩
  smul_mem' := by
    rintro c F ⟨hF, hF0⟩
    exact ⟨contDiffOn_const.smul hF, fun p hp => by change c • F p = 0; rw [hF0 p hp, smul_zero]⟩
public def Family := ↥(smoothFamilies O E)
public instance : AddCommGroup (Family O E) := inferInstanceAs (AddCommGroup ↥(smoothFamilies O E))
public instance : Module ℝ (Family O E) := inferInstanceAs (Module ℝ ↥(smoothFamilies O E))
variable {O E}
namespace Family
public def val (F : Family O E) : A → C(Period, E) := F.1
lemma smooth (F : Family O E) :
    ContDiffOn ℝ ∞ (fun z : A × ℝ => F.val z.1 (z.2 : Period))
      ((O : Set A) ×ˢ Set.univ) := F.2.1
lemma outside (F : Family O E) {p : A} (hp : p ∉ O) : F.val p = 0 := F.2.2 p hp
lemma ext {F G : Family O E} (h : ∀ p ∈ O, ∀ t, F.val p t = G.val p t) : F = G := by
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ O
  · exact ContinuousMap.ext (h p hp)
  · exact (F.outside hp).trans (G.outside hp).symm
@[simp] lemma zero_apply (p : A) (t : Period) : (0 : Family O E).val p t = 0 := rfl
@[simp] lemma add_apply (F G : Family O E) (p : A) (t : Period) :
    (F + G).val p t = F.val p t + G.val p t := rfl
@[simp] lemma sub_apply (F G : Family O E) (p : A) (t : Period) :
    (F - G).val p t = F.val p t - G.val p t := rfl
@[simp] lemma neg_apply (F : Family O E) (p : A) (t : Period) :
    (-F).val p t = -F.val p t := rfl
@[simp] lemma smul_apply (c : ℝ) (F : Family O E) (p : A) (t : Period) :
    (c • F).val p t = c • F.val p t := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (F : ι → Family O E)
    (p : A) (t : Period) : (∑ i ∈ s, F i).val p t = ∑ i ∈ s, (F i).val p t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
public def ofLocal (F : A → C(Period, E))
    (hF : ContDiffOn ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)) ((O : Set A) ×ˢ Set.univ)) :
    Family O E :=
  ⟨bundleOn (fun z : A × ℝ => F z.1 (z.2 : Period)) O O.isOpen hF
      (fun p _ => SmoothPeriodicCalculus.periodic_lift F p),
    bundleOn_smooth _ _ _ _ _, fun p hp => by simp [bundleOn, hp]⟩
@[simp] lemma ofLocal_apply (F : A → C(Period, E))
    (hF : ContDiffOn ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)) ((O : Set A) ×ˢ Set.univ))
    {p : A} (hp : p ∈ O) (t : Period) : (ofLocal F hF).val p t = F p t := by
  refine Quotient.inductionOn' t ?_
  intro x
  exact bundleOn_apply _ _ _ _ _ hp x
public def angle (F : Family O E) : Family O E :=
  ofLocal (angleOn F.val O O.isOpen F.smooth) (angleOn_smooth _ _ _ _)
public def slow (F : Family O E) (v : A) : Family O E :=
  ofLocal (slowOn F.val O O.isOpen F.smooth v) (slowOn_smooth _ _ _ _ _)
lemma angle_hasDerivAt (F : Family O E) {p : A} (hp : p ∈ O) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.val p (s : Period)) (F.angle.val p (t : Period)) t := by
  rw [angle, ofLocal_apply _ _ hp]
  exact angleOn_hasDerivAt F.val O O.isOpen F.smooth hp t
@[simp] lemma slow_apply (F : Family O E) (v : A) {p : A} (hp : p ∈ O) (t : ℝ) :
    (F.slow v).val p (t : Period) =
      SmoothPeriodicCalculus.slowDerivative (fun z : A × ℝ => F.val z.1 (z.2 : Period)) v (p, t) := by
  rw [slow, ofLocal_apply _ _ hp, slowOn_apply _ _ _ _ _ hp]
public def inner (F G : Family O E) : Family O ℝ :=
  ⟨fun p => ⟨fun t => Inner.inner ℝ (F.val p t) (G.val p t),
      (F.val p).continuous.inner (G.val p).continuous⟩,
    F.smooth.inner ℝ G.smooth, fun p hp => by ext t; simp [F.outside hp, G.outside hp]⟩
@[simp] lemma inner_apply (F G : Family O E) (p : A) (t : Period) :
    (F.inner G).val p t = Inner.inner ℝ (F.val p t) (G.val p t) := rfl
public def constant (f : A → E) (hf : ContDiffOn ℝ ∞ f O) : Family O E :=
  ofLocal (fun p => ContinuousMap.const Period (f p))
    (hf.comp contDiffOn_fst (fun _ hz => hz.1))
@[simp] lemma constant_apply (f : A → E) (hf : ContDiffOn ℝ ∞ f O)
    {p : A} (hp : p ∈ O) (t : Period) : (constant f hf).val p t = f p :=
  ofLocal_apply _ _ hp t
variable [FiniteDimensional ℝ A] [CompleteSpace E]
public def primitive (F : Family O E) (hm : ∀ p ∈ O, average (F.val p) = 0) : Family O E :=
  ofLocal (primitiveOn F.val O O.isOpen F.smooth hm) (primitiveOn_smooth _ _ _ _ _)
lemma primitive_angle (F : Family O E) (hm : ∀ p ∈ O, average (F.val p) = 0) :
    (F.primitive hm).angle = F := by
  apply ext; intro p hp t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd := (F.primitive hm).angle_hasDerivAt hp x
  have he : (fun s : ℝ => (F.primitive hm).val p (s : Period)) =
      fun s : ℝ => primitiveOn F.val O O.isOpen F.smooth hm p (s : Period) := by
    funext s
    exact ofLocal_apply _ _ hp _
  rw [he] at hd
  exact hd.unique (primitiveOn_hasDerivAt _ _ _ _ _ hp x)
lemma primitive_mean_zero (F : Family O E) (hm : ∀ p ∈ O, average (F.val p) = 0)
    {p : A} (hp : p ∈ O) : average ((F.primitive hm).val p) = 0 := by
  have he : (F.primitive hm).val p = primitiveOn F.val O O.isOpen F.smooth hm p := by
    ext t
    exact ofLocal_apply _ _ hp t
  rw [he]
  exact primitiveOn_mean_zero _ _ _ _ _ hp
omit [CompleteSpace E] in
lemma slow_mean_zero (F : Family O E) (hm : ∀ p ∈ O, average (F.val p) = 0)
    (v : A) {p : A} (hp : p ∈ O) : average ((F.slow v).val p) = 0 := by
  have he : (F.slow v).val p = slowOn F.val O O.isOpen F.smooth v p := by
    ext t
    exact ofLocal_apply _ _ hp t
  rw [he]
  exact slowOn_mean_zero _ _ _ _ hm v hp
end Family
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.LocalPeriodicExpansion.Family
open CovarianceCorrector SmoothPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : TopologicalSpace.Opens A}
lemma angle_apply (F : Family O E) {p : A} (hp : p ∈ O) (t : ℝ) :
    F.angle.val p (t : Period) =
      angleDerivative (fun z : A × ℝ => F.val z.1 (z.2 : Period)) (p, t) := by
  rw [angle, ofLocal_apply _ _ hp]
  exact LocalPeriodicCalculus.bundleOn_apply _ _ _ _ _ hp t
public def fastValue (U : Family O E) (ℓ : A →L[ℝ] ℝ) (z : ℝ) (p : A) : E :=
  U.val p ((ℓ p / z : ℝ) : Period)
lemma fastValue_smooth (U : Family O E) (ℓ : A →L[ℝ] ℝ) (z : ℝ) :
    ContDiffOn ℝ ∞ (U.fastValue ℓ z) O :=
  U.smooth.comp (contDiffOn_id.prodMk (ℓ.contDiff.div_const z).contDiffOn)
    (fun _ hp => ⟨hp, Set.mem_univ _⟩)
lemma fastValue_fderiv (U : Family O E) (ℓ : A →L[ℝ] ℝ) (z : ℝ)
    {p : A} (hp : p ∈ O) (v : A) :
    fderiv ℝ (U.fastValue ℓ z) p v =
      (U.slow v).val p ((ℓ p / z : ℝ) : Period) +
        (ℓ v / z) • U.angle.val p ((ℓ p / z : ℝ) : Period) := by
  let T : A →L[ℝ] A × ℝ := (ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT (p : A) : T p = (p, ℓ p / z) := by simp [T, div_eq_mul_inv, mul_comm]
  have hEq : U.fastValue ℓ z =
      (fun w : A × ℝ => U.val w.1 (w.2 : Period)) ∘ T := by
    funext p
    simp only [Function.comp_apply, hT, fastValue]
  have hd : DifferentiableAt ℝ (fun w : A × ℝ => U.val w.1 (w.2 : Period)) (T p) := by
    rw [hT]
    exact (U.smooth.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds
      ⟨hp, Set.mem_univ _⟩)).differentiableAt (by simp)
  rw [hEq, fderiv_comp p hd T.differentiableAt]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hT]
  change fderiv ℝ (fun w : A × ℝ => U.val w.1 (w.2 : Period)) (p, ℓ p / z) (v, ℓ v / z) = _
  have hv : (v, ℓ v / z) = (v, 0) + (ℓ v / z) • ((0 : A), (1 : ℝ)) := by simp
  rw [hv, map_add, map_smul, slow_apply _ _ hp, angle_apply _ hp]
  rfl
end ClosedSurfaceR4.LocalPeriodicExpansion.Family
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : TopologicalSpace.Opens A}
public def finiteAnsatz (F : A → E) (U : ℕ → Family O E) (ℓ : A →L[ℝ] ℝ)
    (L : ℕ) (z : ℝ) (p : A) : E :=
  F p + ∑ i ∈ Finset.range L, z ^ (i + 1) • (U i).fastValue ℓ z p
lemma finiteAnsatz_smooth {F : A → E} (hF : ContDiffOn ℝ ∞ F O)
    (U : ℕ → Family O E) (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContDiffOn ℝ ∞ (finiteAnsatz F U ℓ L z) O :=
  hF.add (ContDiffOn.sum fun i _ => contDiffOn_const.smul ((U i).fastValue_smooth ℓ z))
lemma finiteAnsatz_fderiv {F : A → E} (hF : ContDiffOn ℝ ∞ F O)
    (U : ℕ → Family O E) (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {p : A} (hp : p ∈ O) (v : A) :
    fderiv ℝ (finiteAnsatz F U ℓ L z) p v = fderiv ℝ F p v +
      ∑ i ∈ Finset.range L, z ^ (i + 1) •
        (((U i).slow v).val p ((ℓ p / z : ℝ) : Period) +
          (ℓ v / z) • (U i).angle.val p ((ℓ p / z : ℝ) : Period)) := by
  have hd (i : ℕ) : DifferentiableAt ℝ ((U i).fastValue ℓ z) p :=
    (((U i).fastValue_smooth ℓ z).contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hterm (i : ℕ) : DifferentiableAt ℝ
      (fun q => z ^ (i + 1) • (U i).fastValue ℓ z q) p := (hd i).const_smul _
  have hsum : DifferentiableAt ℝ
      (fun q => ∑ i ∈ Finset.range L, z ^ (i + 1) • (U i).fastValue ℓ z q) p :=
    DifferentiableAt.fun_sum (fun i _ => hterm i)
  unfold finiteAnsatz
  rw [fderiv_fun_add ((hF.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)) hsum]
  rw [fderiv_fun_sum (fun i _ => hterm i)]
  simp only [add_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_fun_const_smul (hd i), smul_apply,
    Family.fastValue_fderiv _ _ _ hp]
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
namespace ClosedSurfaceR4.LocalPeriodicExpansion.Family
open CovarianceCorrector LocalPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {O : TopologicalSpace.Opens A} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma inner_add_left (F G H : Family O E) : (F + G).inner H = F.inner H + G.inner H := by
  apply ext; intro p hp t
  simp only [inner_apply, add_apply, _root_.inner_add_left]
lemma inner_add_right (F G H : Family O E) : F.inner (G + H) = F.inner G + F.inner H := by
  apply ext; intro p hp t
  simp only [inner_apply, add_apply, _root_.inner_add_right]
lemma angle_zero_at (F : Family O E) {p : A} (hp : p ∈ O) (hz : F.val p = 0) :
    F.angle.val p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd := F.angle_hasDerivAt hp x
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const x 0)
lemma slow_zero_on (F : Family O E) {Z : Set A} (hZ : IsOpen Z)
    (hz : ∀ p ∈ Z, F.val p = 0) (v : A) {p : A} (hp : p ∈ O) (hpZ : p ∈ Z) :
    (F.slow v).val p = 0 := by
  have he : (F.slow v).val p = slowOn F.val O O.isOpen F.smooth v p := by
    ext t
    exact ofLocal_apply _ _ hp _
  rw [he]
  exact slowOn_zero_on _ _ _ _ hZ hz v hp hpZ
variable [FiniteDimensional ℝ A] [CompleteSpace E]
public def vectorMean (F : Family O E) : Family O E :=
  constant (fun p => average (F.val p)) (contDiffOn_average_joint O.isOpen F.smooth)
@[simp] lemma vectorMean_apply (F : Family O E) (p : A) (t : Period) :
    F.vectorMean.val p t = average (F.val p) := by
  by_cases hp : p ∈ O
  · exact constant_apply _ _ hp t
  · rw [F.vectorMean.outside hp, F.outside hp]
    change (0 : E) = average (fun _ => (0 : E))
    rw [average_const]
lemma centered_mean_zero (F : Family O E) (p : A) :
    average ((F - F.vectorMean).val p) = 0 := by
  change average (fun t => F.val p t - F.vectorMean.val p t) = 0
  simp only [vectorMean_apply]
  rw [average_sub (F.val p).continuous continuous_const, average_const, sub_self]
lemma primitive_zero_at (F : Family O E) (hm : ∀ p ∈ O, average (F.val p) = 0)
    {p : A} (hp : p ∈ O) (hz : F.val p = 0) : (F.primitive hm).val p = 0 := by
  have he : (F.primitive hm).val p = primitiveOn F.val O O.isOpen F.smooth hm p := by
    ext t
    exact ofLocal_apply _ _ hp _
  rw [he]
  exact primitiveOn_zero_at _ _ _ _ _ hp hz
lemma primitive_mem (F : Family O E) (hm : ∀ p ∈ O, average (F.val p) = 0)
    [FiniteDimensional ℝ E] (S : A → Submodule ℝ E)
    (hS : ∀ p ∈ O, ∀ t, F.val p t ∈ S p) {p : A} (hp : p ∈ O) (t : Period) :
    (F.primitive hm).val p t ∈ S p := by
  rw [primitive, ofLocal_apply _ _ hp]
  refine Quotient.inductionOn' t ?_
  intro x
  rw [primitiveOn_apply _ _ _ _ _ hp]
  exact PeriodicPrimitive.primitive_mem_submodule (S p)
    ((F.val p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s => hS p hp (s : Period)) x
end ClosedSurfaceR4.LocalPeriodicExpansion.Family
namespace ClosedSurfaceR4.LocalPeriodicExpansion.Family
open CovarianceCorrector
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {O : TopologicalSpace.Opens A}
public def mean (F : Family O ℝ) : Family O ℝ := F.vectorMean
public def fluct (F : Family O ℝ) : Family O ℝ := F - F.mean
@[simp] lemma mean_apply (F : Family O ℝ) (p : A) (t : Period) :
    F.mean.val p t = average (F.val p) := vectorMean_apply F p t
@[simp] lemma fluct_apply (F : Family O ℝ) (p : A) (t : Period) :
    F.fluct.val p t = fluctuation (F.val p) t := by
  simp only [fluct, sub_apply, mean_apply, fluctuation]
lemma fluct_mean_zero (F : Family O ℝ) (p : A) : average (F.fluct.val p) = 0 := by
  change average (fun t => F.fluct.val p t) = 0
  simp only [fluct_apply]
  exact PeriodicCorrector.average_fluctuation (F.val p).continuous
lemma mean_add (F G : Family O ℝ) : (F + G).mean = F.mean + G.mean := by
  apply ext; intro p hp t
  simp only [mean_apply, add_apply]
  exact average_add (F.val p).continuous (G.val p).continuous
lemma mean_smul (c : ℝ) (F : Family O ℝ) : (c • F).mean = c • F.mean := by
  apply ext; intro p hp t
  simp only [mean_apply, smul_apply]
  exact average_const_smul c (F.val p)
lemma mean_mean (F : Family O ℝ) : F.mean.mean = F.mean := by
  apply ext; intro p hp t
  simp only [mean_apply]
  change average (fun s => F.mean.val p s) = average (F.val p)
  simp only [mean_apply]
  exact average_const (average (F.val p))
lemma fluct_add (F G : Family O ℝ) : (F + G).fluct = F.fluct + G.fluct := by
  simp only [fluct, mean_add]
  abel
lemma fluct_smul (c : ℝ) (F : Family O ℝ) : (c • F).fluct = c • F.fluct := by
  simp only [fluct, mean_smul, smul_sub]
lemma fluct_fluct (F : Family O ℝ) : F.fluct.fluct = F.fluct := by
  have hm : F.fluct.mean = 0 := by
    apply ext; intro p hp t
    simpa only [mean_apply, zero_apply] using F.fluct_mean_zero p
  rw [fluct, hm, sub_zero]
lemma fluct_zero_at (F : Family O ℝ) {p : A} (hz : F.val p = 0) : F.fluct.val p = 0 := by
  ext t
  simp only [fluct_apply, fluctuation, hz]
  change (0 : ℝ) - average (fun _ => (0 : ℝ)) = 0
  rw [average_const, sub_self]
end ClosedSurfaceR4.LocalPeriodicExpansion.Family
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector LocalPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
public structure Geometry (O : TopologicalSpace.Opens A) (v : A) where
  plane : A → Submodule ℝ E
  Y : A → E
  C : A → E
  X₀ : A → E
  smoothY : ContDiffOn ℝ ∞ Y O
  smoothC : ContDiffOn ℝ ∞ C O
  smoothX₀ : ContDiffOn ℝ ∞ X₀ O
  derivativeY : ∀ p ∈ O, fderiv ℝ Y p v = C p
  gram_ne : ∀ p ∈ O, PeriodicCorrector.gramDet (Y p) (C p) ≠ 0
  perpY : ∀ p ∈ O, ∀ w, w ∈ plane p → inner ℝ (Y p) w = 0
  perpC : ∀ p ∈ O, ∀ w, w ∈ plane p → inner ℝ (C p) w = 0
  perpX₀ : ∀ p ∈ O, ∀ w, w ∈ plane p → inner ℝ (X₀ p) w = 0
  V : Family O E
  V_mem : ∀ p ∈ O, ∀ t, V.val p t ∈ plane p
  q : A → ℝ
  smoothq : ContDiffOn ℝ ∞ q O
  q_pos : ∀ p ∈ O, 0 < q p
  circle : ∀ p ∈ O, ∀ t, inner ℝ (V.val p t) (V.val p t) = q p
namespace Geometry
variable {v : A} (g : Geometry (E := E) O v)
public def longitudinal : Family O E := Family.constant g.X₀ g.smoothX₀ + g.V
public def transverse : Family O E := Family.constant g.Y g.smoothY
theorem exists_system (h j e : Family O ℝ)
    (hh : ∀ p ∈ O, average (h.val p) = 0) (hj : ∀ p ∈ O, average (j.val p) = 0)
    (he : ∀ p ∈ O, average (e.val p) = 0) :
    ∃ U : Family O E, (∀ p ∈ O, average (U.val p) = 0) ∧
      g.transverse.inner U.angle = h ∧
      g.transverse.inner (U.slow v) = j ∧
      (g.longitudinal.inner U.angle).fluct = e ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, h.val p = 0) →
        (∀ p ∈ Z, j.val p = 0) → (∀ p ∈ Z, e.val p = 0) → ∀ p ∈ Z, U.val p = 0) := by
  obtain ⟨U, D, hUs, _, hU0, hUd, hYd, hYs, hX, hzero⟩ :=
    PeriodicCorrector.solve_full_smooth_family_on O O.isOpen v g.plane g.Y g.C g.X₀
      g.smoothY g.smoothC g.smoothX₀ g.derivativeY g.gram_ne
      g.perpY g.perpC g.perpX₀ g.V.val g.V_mem g.V.smooth
      g.q g.smoothq g.q_pos g.circle h.val j.val e.val h.smooth j.smooth e.smooth hh hj he
  let U' : Family O E := Family.ofLocal U hUs
  have hval (p : A) (hp : p ∈ O) : U'.val p = U p := by
    ext t
    exact Family.ofLocal_apply U hUs hp t
  have hangle (p : A) (hp : p ∈ O) (t : Period) : U'.angle.val p t = D p t := by
    refine Quotient.inductionOn' t ?_
    intro x
    have hd := U'.angle_hasDerivAt hp x
    simp only [hval p hp] at hd
    exact hd.unique (hUd p hp x)
  refine ⟨U', ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hval p hp]
    exact hU0 p hp
  · apply Family.ext; intro p hp t
    simp only [Family.inner_apply, transverse, Family.constant_apply _ _ hp, hangle p hp]
    exact hYd p hp t
  · apply Family.ext; intro p hp t
    refine Quotient.inductionOn' t ?_
    intro x
    simp only [Family.inner_apply, transverse, Family.constant_apply _ _ hp, Family.slow_apply _ _ hp]
    rw [← fderiv_slice O.isOpen U'.smooth hp]
    have hv : (fun q => U'.val q (x : Period)) =ᶠ[𝓝 p] fun q => U q (x : Period) := by
      filter_upwards [O.isOpen.mem_nhds hp] with q hq
      rw [hval q hq]
    rw [hv.fderiv_eq, fderiv_slice O.isOpen hUs hp]
    exact hYs p hp x
  · apply Family.ext; intro p hp t
    have hinner : (g.longitudinal.inner U'.angle).val p =
        ⟨fun t => inner ℝ (g.X₀ p + g.V.val p t) (D p t),
          (continuous_const.add (g.V.val p).continuous).inner (D p).continuous⟩ := by
      ext s
      simp only [Family.inner_apply, longitudinal, Family.add_apply, Family.constant_apply _ _ hp, hangle p hp]
      rfl
    simp only [Family.fluct_apply, fluctuation, hinner]
    exact congrFun (hX p hp) t
  · intro Z hZ hZO hhZ hjZ heZ p hp
    rw [hval p (hZO hp)]
    exact hzero Z hZ hZO hhZ hjZ heZ p hp
theorem exists_cancellation (b c d : Family O ℝ) :
    ∃ U : Family O E, (∀ p ∈ O, average (U.val p) = 0) ∧
      (g.transverse.inner U.angle + b).fluct = 0 ∧
      (g.longitudinal.inner U.angle + c).fluct = 0 ∧
      ((2 : ℝ) • g.transverse.inner (U.slow v) + d).fluct = 0 ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, b.val p = 0) →
        (∀ p ∈ Z, c.val p = 0) → (∀ p ∈ Z, d.val p = 0) → ∀ p ∈ Z, U.val p = 0) := by
  have hs (a : ℝ) (f : Family O ℝ) (p : A) (_ : p ∈ O) :
      average ((a • f.fluct).val p) = 0 := by
    change average (fun t => a • f.fluct.val p t) = 0
    rw [average_const_smul, f.fluct_mean_zero, smul_zero]
  obtain ⟨U, hU0, hY, hS, hX, hzero⟩ := g.exists_system
    ((-1 : ℝ) • b.fluct) ((-1 / 2 : ℝ) • d.fluct) ((-1 : ℝ) • c.fluct)
    (hs _ _) (hs _ _) (hs _ _)
  refine ⟨U, hU0, ?_, ?_, ?_, ?_⟩
  · rw [Family.fluct_add, hY, Family.fluct_smul, Family.fluct_fluct]
    module
  · rw [Family.fluct_add, hX]
    module
  · rw [Family.fluct_add, Family.fluct_smul, hS, Family.fluct_smul, Family.fluct_fluct]
    module
  · intro Z hZ hZO hb hc hd
    have hz (a : ℝ) (f : Family O ℝ) (hf : ∀ p ∈ Z, f.val p = 0) :
        ∀ p ∈ Z, (a • f.fluct).val p = 0 := by
      intro p hp
      change a • f.fluct.val p = 0
      rw [f.fluct_zero_at (hf p hp), smul_zero]
    exact hzero Z hZ hZO (hz _ _ hb) (hz _ _ hd) (hz _ _ hc)
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
public def xCoefficient (dx : A) (U : ℕ → Family O E) (i : ℕ) : Family O E :=
  (U (i - 1)).slow dx + (U i).angle
public def yCoefficient (dy : A) (U : ℕ → Family O E) (i : ℕ) : Family O E :=
  (U (i - 1)).slow dy
public def xxQuadratic (dx : A) (U : ℕ → Family O E) (r : ℕ) : Family O ℝ :=
  ∑ i ∈ Finset.Ico 1 r, (xCoefficient dx U i).inner (xCoefficient dx U (r - i))
public def xyQuadratic (dx dy : A) (U : ℕ → Family O E) (r : ℕ) : Family O ℝ :=
  ∑ i ∈ Finset.Ico 1 r, (xCoefficient dx U i).inner (yCoefficient dy U (r - i))
public def yyQuadratic (dy : A) (U : ℕ → Family O E) (r : ℕ) : Family O ℝ :=
  ∑ i ∈ Finset.Ico 1 r, (yCoefficient dy U i).inner (yCoefficient dy U (r - i))
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
public def xxCoefficient (dx : A) (U : ℕ → Family O E) (r : ℕ) : Family O ℝ :=
  (2 : ℝ) • g.longitudinal.inner (xCoefficient dx U r) + xxQuadratic dx U r
public def xyCoefficient (dx : A) (U : ℕ → Family O E) (r : ℕ) : Family O ℝ :=
  g.longitudinal.inner (yCoefficient dy U r) +
  g.transverse.inner (xCoefficient dx U r) + xyQuadratic dx dy U r
public def yyCoefficient (U : ℕ → Family O E) (r : ℕ) : Family O ℝ :=
  (2 : ℝ) • g.transverse.inner (yCoefficient dy U r) + yyQuadratic dy U r
end Geometry
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xCoefficient_congr {dx : A} {U W : ℕ → Family O E} {i : ℕ}
    (h₁ : U (i - 1) = W (i - 1)) (h₂ : U i = W i) :
    xCoefficient dx U i = xCoefficient dx W i := by
  simp only [xCoefficient, h₁, h₂]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yCoefficient_congr {dy : A} {U W : ℕ → Family O E} {i : ℕ}
    (h : U (i - 1) = W (i - 1)) : yCoefficient dy U i = yCoefficient dy W i := by
  simp only [yCoefficient, h]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xxQuadratic_congr {dx : A} {U W : ℕ → Family O E} {r : ℕ}
    (h : ∀ i < r, U i = W i) : xxQuadratic dx U r = xxQuadratic dx W r := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
  rw [xCoefficient_congr (h _ (by omega)) (h _ hir),
    xCoefficient_congr (h _ (by omega)) (h _ (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xyQuadratic_congr {dx dy : A} {U W : ℕ → Family O E} {r : ℕ}
    (h : ∀ i < r, U i = W i) : xyQuadratic dx dy U r = xyQuadratic dx dy W r := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
  rw [xCoefficient_congr (h _ (by omega)) (h _ hir),
    yCoefficient_congr (h _ (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yyQuadratic_congr {dy : A} {U W : ℕ → Family O E} {r : ℕ}
    (h : ∀ i < r - 1, U i = W i) : yyQuadratic dy U r = yyQuadratic dy W r := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
  rw [yCoefficient_congr (h _ (by omega)), yCoefficient_congr (h _ (by omega))]
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
variable {Z : Set A} (hO : IsOpen Z) (hZO : Z ⊆ O) (U : ℕ → Family O E)
  (hU : ∀ i p, p ∈ Z → (U i).val p = 0)
include hO hU hZO
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xCoefficient_zero_on (dx : A) (i : ℕ) {p : A} (hp : p ∈ Z) :
    (xCoefficient dx U i).val p = 0 := by
  have hs := (U (i - 1)).slow_zero_on hO (hU (i - 1)) dx (hZO hp) hp
  have ha := (U i).angle_zero_at (hZO hp) (hU i p hp)
  ext t
  change ((U (i - 1)).slow dx).val p t + (U i).angle.val p t = 0
  rw [hs, ha]
  simp only [ContinuousMap.zero_apply, add_zero]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yCoefficient_zero_on (dy : A) (i : ℕ) {p : A} (hp : p ∈ Z) :
    (yCoefficient dy U i).val p = 0 :=
  (U (i - 1)).slow_zero_on hO (hU (i - 1)) dy (hZO hp) hp
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xxQuadratic_zero_on (dx : A) (r : ℕ) {p : A} (hp : p ∈ Z) :
    (xxQuadratic dx U r).val p = 0 := by
  ext t
  simp only [xxQuadratic, Family.sum_apply, Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [xCoefficient_zero_on hO hZO U hU dx i hp]
  exact inner_zero_left _
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xyQuadratic_zero_on (dx dy : A) (r : ℕ) {p : A} (hp : p ∈ Z) :
    (xyQuadratic dx dy U r).val p = 0 := by
  ext t
  simp only [xyQuadratic, Family.sum_apply, Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [xCoefficient_zero_on hO hZO U hU dx i hp]
  exact inner_zero_left _
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yyQuadratic_zero_on (dy : A) (r : ℕ) {p : A} (hp : p ∈ Z) :
    (yyQuadratic dy U r).val p = 0 := by
  ext t
  simp only [yyQuadratic, Family.sum_apply, Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [yCoefficient_zero_on hO hZO U hU dy i hp]
  exact inner_zero_left _
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector LocalPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
namespace Geometry
variable {v : A} (g : Geometry (E := E) O v)
public def initial : Family O E :=
  (g.V - g.V.vectorMean).primitive (fun p _ => g.V.centered_mean_zero p)
omit [FiniteDimensional ℝ E] in
lemma initial_mean_zero {p : A} (hp : p ∈ O) : average (g.initial.val p) = 0 :=
  Family.primitive_mean_zero _ _ hp
omit [FiniteDimensional ℝ E] in
lemma initial_angle : g.initial.angle = g.V - g.V.vectorMean :=
  Family.primitive_angle _ _
lemma initial_mem {p : A} (hp : p ∈ O) (t : Period) : g.initial.val p t ∈ g.plane p := by
  apply Family.primitive_mem _ _ _ _ hp
  intro q hq s
  simp only [Family.sub_apply, Family.vectorMean_apply]
  exact (g.plane q).sub_mem (g.V_mem q hq s)
    (average_mem_submodule (g.plane q) (g.V.val q).continuous (g.V_mem q hq))
lemma initial_pairing {p : A} (hp : p ∈ O) (t : Period) :
    inner ℝ (g.Y p) (g.initial.val p t) = 0 ∧
      inner ℝ (g.C p) (g.initial.val p t) = 0 :=
  ⟨g.perpY p hp _ (g.initial_mem hp t), g.perpC p hp _ (g.initial_mem hp t)⟩
lemma initial_transverse_derivative : g.transverse.inner (g.initial.slow v) = 0 := by
  apply Family.ext; intro p hp t
  refine Quotient.inductionOn' t ?_
  intro x
  simp only [Family.inner_apply, transverse, Family.constant_apply _ _ hp,
    Family.slow_apply _ _ hp, Family.zero_apply]
  have hUt : ContDiffAt ℝ ∞ (fun q => g.initial.val q (x : Period)) p :=
    (g.initial.smooth.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds
      ⟨hp, Set.mem_univ x⟩)).comp p (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd := PeriodicCorrector.directional_pairing_constraint_on O.isOpen hp
    ((g.smoothY.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp))
    (hUt.differentiableAt (by simp)) (differentiableAt_const (c := (0 : ℝ)))
    (fun q hq => (g.initial_pairing hq (x : Period)).1) (g.derivativeY p hp)
    (show inner ℝ (g.C p) (g.initial.val p (x : Period)) =
        fderiv ℝ (fun _ : A => (0 : ℝ)) p v - 0 by
      simpa using (g.initial_pairing hp (x : Period)).2)
  rwa [fderiv_slice O.isOpen g.initial.smooth hp] at hd
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xxCoefficient_congr {dx : A} {U W : ℕ → Family O E} {r : ℕ}
    (h : ∀ i ≤ r, U i = W i) : g.xxCoefficient dx U r = g.xxCoefficient dx W r := by
  unfold xxCoefficient
  rw [xCoefficient_congr (h _ (by omega)) (h _ le_rfl),
    xxQuadratic_congr (fun i hi => h i (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xyCoefficient_congr {dx : A} {U W : ℕ → Family O E} {r : ℕ}
    (h : ∀ i ≤ r, U i = W i) : g.xyCoefficient dx U r = g.xyCoefficient dx W r := by
  unfold xyCoefficient
  rw [xCoefficient_congr (h _ (by omega)) (h _ le_rfl),
    yCoefficient_congr (h _ (by omega)), xyQuadratic_congr (fun i hi => h i (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yyCoefficient_congr {U W : ℕ → Family O E} {r : ℕ}
    (hr : 0 < r) (h : ∀ i < r, U i = W i) : g.yyCoefficient U r = g.yyCoefficient W r := by
  unfold yyCoefficient
  rw [yCoefficient_congr (h _ (by omega)), yyQuadratic_congr (fun i hi => h i (by omega))]
theorem advance (dx : A) (U : ℕ → Family O E) (r : ℕ) (hr : 0 < r)
    (hU : ∀ i p, p ∈ O → average ((U i).val p) = 0) :
    ∃ W : ℕ → Family O E,
      (∀ i < r, W i = U i) ∧ (∀ i p, p ∈ O → average ((W i).val p) = 0) ∧
      (g.xxCoefficient dx W r).fluct = 0 ∧
      (g.xyCoefficient dx W r).fluct = 0 ∧
      (g.yyCoefficient W (r + 1)).fluct = 0 ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ i p, p ∈ Z → (U i).val p = 0) →
        ∀ i p, p ∈ Z → (W i).val p = 0) := by
  let b := g.longitudinal.inner (yCoefficient dy U r) +
    g.transverse.inner ((U (r - 1)).slow dx) + xyQuadratic dx dy U r
  let c := g.longitudinal.inner ((U (r - 1)).slow dx) +
    (1 / 2 : ℝ) • xxQuadratic dx U r
  let d := yyQuadratic dy U (r + 1)
  obtain ⟨u, hu0, hb, hc, hd, hzero⟩ := g.exists_cancellation b c d
  let W := Function.update U r u
  have hlow (i : ℕ) (hi : i < r) : W i = U i := by
    exact Function.update_of_ne (a := i) (a' := r) (by omega) u U
  have hprev : W (r - 1) = U (r - 1) := hlow _ (by omega)
  have hcur : W r = u := Function.update_self r u U
  have hA : xCoefficient dx W r = (U (r - 1)).slow dx + u.angle := by
    simp only [xCoefficient, hprev, hcur]
  have hB : yCoefficient dy W r = yCoefficient dy U r := yCoefficient_congr hprev
  have hB' : yCoefficient dy W (r + 1) = u.slow dy := by
    simp only [yCoefficient, Nat.add_sub_cancel, hcur]
  have hxx := xxQuadratic_congr (dx := dx) hlow
  have hxy := xyQuadratic_congr (dx := dx) (dy := dy) hlow
  have hyy : yyQuadratic dy W (r + 1) = d :=
    yyQuadratic_congr (fun i hi => hlow i (by omega))
  refine ⟨W, hlow, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    by_cases hi : i = r
    · subst i
      rw [hcur]
      exact hu0 p hp
    · rw [show W i = U i from Function.update_of_ne hi u U]
      exact hU i p hp
  · have he : g.xxCoefficient dx W r =
        (2 : ℝ) • (g.longitudinal.inner u.angle + c) := by
      unfold xxCoefficient c
      rw [hA, hxx, Family.inner_add_right]
      module
    rw [he, Family.fluct_smul, hc, smul_zero]
  · have he : g.xyCoefficient dx W r = g.transverse.inner u.angle + b := by
      unfold xyCoefficient b
      rw [hA, hB, hxy, Family.inner_add_right]
      abel
    rw [he, hb]
  · change ((2 : ℝ) • g.transverse.inner (yCoefficient dy W (r + 1)) +
      yyQuadratic dy W (r + 1)).fluct = 0
    rw [hB', hyy]
    exact hd
  · intro Z hO hZO hUO i p hp
    have huO : ∀ q ∈ Z, u.val q = 0 := by
      apply hzero Z hO hZO
      · intro q hq
        ext t
        have hs := (U (r - 1)).slow_zero_on hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [b, Family.add_apply, Family.inner_apply,
          yCoefficient_zero_on hO hZO U hUO dy r hq, hs,
          xyQuadratic_zero_on hO hZO U hUO dx dy r hq,
          ContinuousMap.zero_apply, inner_zero_right, add_zero]
      · intro q hq
        ext t
        have hs := (U (r - 1)).slow_zero_on hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [c, Family.add_apply, Family.smul_apply, Family.inner_apply,
          hs, xxQuadratic_zero_on hO hZO U hUO dx r hq,
          ContinuousMap.zero_apply, inner_zero_right, smul_zero, add_zero]
      · intro q hq
        exact yyQuadratic_zero_on hO hZO U hUO dy (r + 1) hq
    by_cases hi : i = r
    · subst i
      rw [hcur]
      exact huO p hp
    · rw [show W i = U i from Function.update_of_ne hi u U]
      exact hUO i p hp
theorem exists_coefficients (dx : A) (n : ℕ) :
    ∃ U : ℕ → Family O E,
      U 0 = g.initial ∧ (∀ i p, p ∈ O → average ((U i).val p) = 0) ∧
      (g.yyCoefficient U 1).fluct = 0 ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, g.initial.val p = 0) →
        ∀ i p, p ∈ Z → (U i).val p = 0) ∧
      ∀ r, 1 ≤ r → r ≤ n →
        (g.xxCoefficient dx U r).fluct = 0 ∧
        (g.xyCoefficient dx U r).fluct = 0 ∧
        (g.yyCoefficient U (r + 1)).fluct = 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ => g.initial, rfl, fun _ _ hp => g.initial_mean_zero hp, ?_, ?_, ?_⟩
    · have hz : g.yyCoefficient (fun _ => g.initial) 1 = 0 := by
        simp only [yyCoefficient, yCoefficient, yyQuadratic,
          Finset.Ico_self, Finset.sum_empty, g.initial_transverse_derivative, smul_zero, add_zero]
      rw [hz]
      apply Family.ext; intro p hp t
      simp only [Family.fluct_apply, CovarianceCorrector.fluctuation, Family.zero_apply]
      change (0 : ℝ) - average (fun _ => (0 : ℝ)) = 0
      rw [average_const, sub_self]
    · intro Z hO hZO hz i p hp
      exact hz p hp
    · intro r hr hn
      omega
  | succ n ih =>
    obtain ⟨U, hinit, hU, hy₁, hsupport, hcoeff⟩ := ih
    obtain ⟨W, hlow, hW, hxx, hxy, hyy, hzero⟩ := g.advance dx U (n + 1) (by omega) hU
    refine ⟨W, (hlow 0 (by omega)).trans hinit, hW, ?_, ?_, ?_⟩
    · rw [g.yyCoefficient_congr (U := W) (W := U) (by omega : 0 < 1)
        (fun i hi => hlow i (by omega))]
      exact hy₁
    · intro Z hO hZO hz
      exact hzero Z hO hZO (hsupport Z hO hZO hz)
    · intro r hr hn
      by_cases he : r = n + 1
      · subst r
        exact ⟨hxx, hxy, hyy⟩
      · have hrn : r ≤ n := by omega
        obtain ⟨hx, hxy', hy⟩ := hcoeff r hr hrn
        rw [g.xxCoefficient_congr (fun i hi => hlow i (by omega)),
          g.xyCoefficient_congr (fun i hi => hlow i (by omega)),
          g.yyCoefficient_congr (by omega) (fun i hi => hlow i (by omega))]
        exact ⟨hx, hxy', hy⟩
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector SmoothPeriodicCalculus
variable (A E : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def smoothFamilies : Submodule ℝ (A → C(Period, E)) where
  carrier := {F | ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period))}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ : A × ℝ => (0 : E)); exact contDiff_const
  add_mem' := by
    intro F G hF hG
    change ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)) at hF
    change ContDiff ℝ ∞ (fun z : A × ℝ => G z.1 (z.2 : Period)) at hG
    change ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period) + G z.1 (z.2 : Period))
    exact hF.add hG
  smul_mem' := by
    intro c F hF
    change ContDiff ℝ ∞ (fun z : A × ℝ => c • F z.1 (z.2 : Period))
    exact contDiff_const.smul hF
public def Family := ↥(smoothFamilies A E)
public instance : AddCommGroup (Family A E) :=
  inferInstanceAs (AddCommGroup ↥(smoothFamilies A E))
public instance : Module ℝ (Family A E) :=
  inferInstanceAs (Module ℝ ↥(smoothFamilies A E))
variable {A E}
namespace Family
public def val (F : Family A E) : A → C(Period, E) := F.1
lemma smooth (F : Family A E) :
    ContDiff ℝ ∞ (fun z : A × ℝ => F.val z.1 (z.2 : Period)) := F.2
lemma ext {F G : Family A E} (h : ∀ p t, F.val p t = G.val p t) : F = G := by
  apply Subtype.ext
  funext p
  exact ContinuousMap.ext (h p)
@[simp] lemma zero_apply (p : A) (t : Period) : (0 : Family A E).val p t = 0 := rfl
@[simp] lemma add_apply (F G : Family A E) (p : A) (t : Period) :
    (F + G).val p t = F.val p t + G.val p t := rfl
@[simp] lemma neg_apply (F : Family A E) (p : A) (t : Period) :
    (-F).val p t = -F.val p t := rfl
@[simp] lemma sub_apply (F G : Family A E) (p : A) (t : Period) :
    (F - G).val p t = F.val p t - G.val p t := rfl
@[simp] lemma smul_apply (c : ℝ) (F : Family A E) (p : A) (t : Period) :
    (c • F).val p t = c • F.val p t := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (F : ι → Family A E)
    (p : A) (t : Period) : (∑ i ∈ s, F i).val p t = ∑ i ∈ s, (F i).val p t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
public def slow (F : Family A E) (v : A) : Family A E :=
  ⟨slowDerivativeFamily F.val F.smooth v, slowDerivativeFamily_smooth F.val F.smooth v⟩
public def angle (F : Family A E) : Family A E :=
  ⟨derivativeFamily F.val F.smooth, derivativeFamily_smooth F.val F.smooth⟩
@[simp] lemma slow_apply (F : Family A E) (v p : A) (t : ℝ) :
    (F.slow v).val p (t : Period) =
      slowDerivative (fun z : A × ℝ => F.val z.1 (z.2 : Period)) v (p, t) := rfl
@[simp] lemma angle_apply (F : Family A E) (p : A) (t : ℝ) :
    F.angle.val p (t : Period) =
      angleDerivative (fun z : A × ℝ => F.val z.1 (z.2 : Period)) (p, t) := rfl
variable [FiniteDimensional ℝ A] [CompleteSpace E]
public def primitive (F : Family A E) (hm : ∀ p, average (F.val p) = 0) : Family A E :=
  ⟨primitiveFamily F.val F.smooth hm, primitiveFamily_smooth F.val F.smooth hm⟩
lemma primitive_angle (F : Family A E) (hm : ∀ p, average (F.val p) = 0) :
    (F.primitive hm).angle = F := by
  apply Subtype.ext
  exact derivativeFamily_primitiveFamily F.val F.smooth hm
lemma primitive_mean_zero (F : Family A E) (hm : ∀ p, average (F.val p) = 0) (p : A) :
    average ((F.primitive hm).val p) = 0 := primitiveFamily_mean_zero F.val F.smooth hm p
omit [CompleteSpace E] in
lemma slow_mean_zero (F : Family A E) (hm : ∀ p, average (F.val p) = 0) (v p : A) :
    average ((F.slow v).val p) = 0 := slowDerivativeFamily_mean_zero F.val F.smooth hm v p
public def inner (F G : Family A E) : Family A ℝ :=
  ⟨fun p => ⟨fun t => Inner.inner ℝ (F.val p t) (G.val p t),
    (F.val p).continuous.inner (G.val p).continuous⟩, F.smooth.inner ℝ G.smooth⟩
omit [FiniteDimensional ℝ A] [CompleteSpace E] in
@[simp] lemma inner_apply (F G : Family A E) (p : A) (t : Period) :
    (F.inner G).val p t = Inner.inner ℝ (F.val p t) (G.val p t) := rfl
end Family
namespace Family
public def constant (f : A → E) (hf : ContDiff ℝ ∞ f) : Family A E :=
  ⟨fun p => ContinuousMap.const Period (f p), hf.comp contDiff_fst⟩
@[simp] lemma constant_apply (f : A → E) (hf : ContDiff ℝ ∞ f) (p : A) (t : Period) :
    (constant f hf).val p t = f p := rfl
variable [FiniteDimensional ℝ A]
public def mean (F : Family A ℝ) : Family A ℝ :=
  constant (fun p => average (F.val p)) (contDiff_average_joint F.smooth)
public def fluct (F : Family A ℝ) : Family A ℝ := F - F.mean
@[simp] lemma mean_apply (F : Family A ℝ) (p : A) (t : Period) :
    F.mean.val p t = average (F.val p) := rfl
@[simp] lemma fluct_apply (F : Family A ℝ) (p : A) (t : Period) :
    F.fluct.val p t = fluctuation (F.val p) t := rfl
lemma fluct_mean_zero (F : Family A ℝ) (p : A) : average (F.fluct.val p) = 0 :=
  PeriodicCorrector.average_fluctuation (F.val p).continuous
lemma fluct_eq_zero_iff (F : Family A ℝ) : F.fluct = 0 ↔ F = F.mean := by
  exact sub_eq_zero
lemma mean_add (F G : Family A ℝ) : (F + G).mean = F.mean + G.mean := by
  apply ext; intro p t
  exact average_add (F.val p).continuous (G.val p).continuous
lemma mean_smul (c : ℝ) (F : Family A ℝ) : (c • F).mean = c • F.mean := by
  apply ext; intro p t
  exact average_const_smul c (F.val p)
lemma mean_mean (F : Family A ℝ) : F.mean.mean = F.mean := by
  apply ext; intro p t
  exact average_const _
lemma fluct_add (F G : Family A ℝ) : (F + G).fluct = F.fluct + G.fluct := by
  simp only [fluct, mean_add]
  abel
lemma fluct_smul (c : ℝ) (F : Family A ℝ) : (c • F).fluct = c • F.fluct := by
  simp only [fluct, mean_smul, smul_sub]
lemma fluct_fluct (F : Family A ℝ) : F.fluct.fluct = F.fluct := by
  have hm : F.fluct.mean = 0 := by
    apply ext; intro p t
    exact F.fluct_mean_zero p
  rw [fluct, hm, sub_zero]
end Family
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma contDiff_of_zero_off_closed {F : A × ℝ → E} {O K : Set A}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F (O ×ˢ Set.univ))
    (hK : IsClosed K) (hKO : K ⊆ O) (hz : ∀ p ∉ K, ∀ t, F (p, t) = 0) :
    ContDiff ℝ ∞ F := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hp : z.1 ∈ O
  · exact hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ z.2⟩)
  · have hpK : z.1 ∉ K := fun hk => hp (hKO hk)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt :
      Filter.Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually (hK.isOpen_compl.mem_nhds hpK)] with w hw
    exact hz w.1 hw w.2
namespace Family
variable {O : TopologicalSpace.Opens A}
lemma smooth_global (F : Family O E) {K : Set A} (hK : IsClosed K) (hKO : K ⊆ O)
    (hz : ∀ p ∈ O, p ∉ K → F.val p = 0) :
    ContDiff ℝ ∞ (fun z : A × ℝ => F.val z.1 (z.2 : Period)) := by
  apply contDiff_of_zero_off_closed O.isOpen F.smooth hK hKO
  intro p hp t
  by_cases hpO : p ∈ O
  · rw [hz p hpO hp]
    rfl
  · rw [F.outside hpO]
    rfl
public def global (F : Family O E) {K : Set A} (hK : IsClosed K) (hKO : K ⊆ O)
    (hz : ∀ p ∈ O, p ∉ K → F.val p = 0) : PeriodicExpansion.Family A E :=
  ⟨F.val, F.smooth_global hK hKO hz⟩
@[simp] lemma global_apply (F : Family O E) {K : Set A} (hK : IsClosed K) (hKO : K ⊆ O)
    (hz : ∀ p ∈ O, p ∉ K → F.val p = 0) (p : A) (t : Period) :
    (F.global hK hKO hz).val p t = F.val p t := rfl
end Family
variable [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
theorem Geometry.exists_supported_coefficients {v : A} (g : Geometry (E := E) O v)
    (dx : A) (n : ℕ) {K : Set A} (hK : IsClosed K) (hKO : K ⊆ O)
    (hz : ∀ p ∈ O, p ∉ K → g.initial.val p = 0) :
    ∃ U : ℕ → Family O E,
      U 0 = g.initial ∧ (∀ i p, p ∈ O → average ((U i).val p) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (fun z : A × ℝ => (U i).val z.1 (z.2 : Period))) ∧
      (∀ i p, p ∉ K → (U i).val p = 0) ∧
      (g.yyCoefficient U 1).fluct = 0 ∧
      ∀ r, 1 ≤ r → r ≤ n →
        (g.xxCoefficient dx U r).fluct = 0 ∧
        (g.xyCoefficient dx U r).fluct = 0 ∧
        (g.yyCoefficient U (r + 1)).fluct = 0 := by
  obtain ⟨U, hinit, hmean, hy, hs, hc⟩ := g.exists_coefficients dx n
  have hzero : ∀ i p, p ∈ O → p ∉ K → (U i).val p = 0 := by
    intro i p hp hk
    exact hs ((O : Set A) ∩ Kᶜ) (O.isOpen.inter hK.isOpen_compl)
      Set.inter_subset_left (fun q hq => hz q hq.1 hq.2) i p ⟨hp, hk⟩
  refine ⟨U, hinit, hmean, ?_, ?_, hy, hc⟩
  · intro i
    exact (U i).smooth_global hK hKO (hzero i)
  · intro i p hp
    by_cases hpO : p ∈ O
    · exact hzero i p hpO hp
    · exact (U i).outside hpO
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma finiteAnsatz_smooth_global {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family O E) {K : Set A} (hK : IsClosed K) (hKO : K ⊆ O)
    (hz : ∀ i p, p ∈ O → p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContDiff ℝ ∞ (finiteAnsatz F U ℓ L z) := by
  apply hF.add
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smul (((U i).smooth_global hK hKO (hz i)).comp
    (contDiff_id.prodMk (ℓ.contDiff.div_const z)))
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma finiteAnsatz_eq_off_support (F : A → E) (U : ℕ → Family O E)
    {K : Set A} (hz : ∀ i p, p ∉ K → (U i).val p = 0)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {p : A} (hp : p ∉ K) :
    finiteAnsatz F U ℓ L z p = F p := by
  simp only [finiteAnsatz, Family.fastValue, hz _ p hp, ContinuousMap.zero_apply,
    smul_zero, Finset.sum_const_zero, add_zero]
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open Filter Set
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.LoopDensity
lemma augment_smooth : ContDiff ℝ ∞ augment := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun _ : Plane => (1 : ℝ))
    exact contDiff_const
  · change ContDiff ℝ ∞ (fun x : Plane => x 0)
    exact contDiff_apply ℝ ℝ 0
  · change ContDiff ℝ ∞ (fun x : Plane => x 1)
    exact contDiff_apply ℝ ℝ 1
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {p : B → ℝ → Plane} {c : B → Plane} {ψ : Fin 3 → ℝ → ℝ}
lemma background_smooth (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2)) :
    ContDiff ℝ ∞ (fun b => background (p b)) :=
  SmoothParameterIntegral.contDiff_integral (augment_smooth.comp hp) 0 1
lemma column_smooth (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (i : Fin 3) :
    ContDiff ℝ ∞ (fun b => column (p b) (ψ i)) :=
  SmoothParameterIntegral.contDiff_integral
    (((hψ i).comp contDiff_snd).smul (augment_smooth.comp hp)) 0 1
lemma momentMap_smooth (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    ContDiff ℝ ∞ (fun b => momentMap (p b) ψ) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight (column_smooth hp hψ i)
lemma weights_smoothAt (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    (hc : ContDiff ℝ ∞ c) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    {b : B} (hM : (momentMap (p b) ψ).IsInvertible) (ε : ℝ) :
    ContDiffAt ℝ ∞ (fun x => weights (p x) ψ ε (c x)) b := by
  exact (hM.contDiffAt_map_inverse.comp b (momentMap_smooth hp hψ).contDiffAt).clm_apply
    (((augment_smooth.comp hc).sub ((background_smooth hp).const_smul ε)).contDiffAt)
lemma weights_smoothOn (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    (hc : ContDiff ℝ ∞ c) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    {U : Set B} (hM : ∀ b ∈ U, (momentMap (p b) ψ).IsInvertible) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun x => weights (p x) ψ ε (c x)) U :=
  fun b hb => (weights_smoothAt hp hc hψ (hM b hb) ε).contDiffWithinAt
theorem exists_positive_density_near
    (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2)) (hc : ContDiff ℝ ∞ c)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψnonneg : ∀ i t, 0 ≤ ψ i t)
    (hψper : ∀ i, Function.Periodic (ψ i) 1)
    {b₀ : B} {ε : ℝ} (hε : 0 < ε) (hM : (momentMap (p b₀) ψ).IsInvertible)
    (hw : ∀ i, 0 < weights (p b₀) ψ ε (c b₀) i) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ Set.univ) ∧
      (∀ b ∈ U, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      ∀ b ∈ U, (∫ t in 0..1, ρ (b, t) • augment (p b t)) = augment (c b) := by
  have hmNear : ∀ᶠ b in 𝓝 b₀, (momentMap (p b) ψ).IsInvertible :=
    (momentMap_smooth hp hψ).continuous.continuousAt.eventually (oai_inv_nhds hM)
  have hwAt := (weights_smoothAt hp hc hψ hM ε).continuousAt
  have hwNear : ∀ᶠ b in 𝓝 b₀, ∀ i, 0 < weights (p b) ψ ε (c b) i := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.comp hwAt).eventually_const_lt (hw i)
  obtain ⟨U, hUsub, hU, hb₀⟩ := mem_nhds_iff.mp (hmNear.and hwNear)
  let ρ : B × ℝ → ℝ := fun z => density ε ψ (weights (p z.1) ψ ε (c z.1)) z.2
  have hweights := weights_smoothOn hp hc hψ (fun b hb => (hUsub hb).1) ε
  refine ⟨U, hU, hb₀, ρ, ?_, ?_, ?_, ?_⟩
  · apply contDiffOn_const.add
    apply ContDiffOn.sum
    intro i _
    have hwi : ContDiffOn ℝ ∞
        (fun z : B × ℝ => weights (p z.1) ψ ε (c z.1) i) (U ×ˢ Set.univ) :=
      ((contDiff_apply ℝ ℝ i).comp_contDiffOn hweights).comp contDiffOn_fst
        (fun _ hz => hz.1)
    exact hwi.mul ((hψ i).comp contDiff_snd).contDiffOn
  · intro b hb t
    exact density_pos hε hψnonneg (fun i => ((hUsub hb).2 i).le) t
  · intro b
    exact density_periodic ε ψ (weights (p b) ψ ε (c b)) hψper
  · intro b hb
    exact solved_moments
      (hp.continuous.comp (continuous_const.prodMk continuous_id))
      (fun i => (hψ i).continuous) (hUsub hb).1 ε (c b)
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.LoopDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ι : Type*} [Fintype ι]
theorem patch_densities
    {p : B → ℝ → Plane} {c : B → Plane}
    (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (ρ : ι → B × ℝ → ℝ)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i ×ˢ univ))
    (hpos : ∀ i b, b ∈ U i → ∀ t, 0 < ρ i (b, t))
    (hper : ∀ i b, Function.Periodic (fun t => ρ i (b, t)) 1)
    (hmom : ∀ i b, b ∈ U i →
      (∫ t in 0..1, ρ i (b, t) • augment (p b t)) = augment (c b))
    (ψ : ι → B → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hn : ∀ i b, 0 ≤ ψ i b) (hsupp : ∀ i, tsupport (ψ i) ⊆ U i) :
    ∃ σ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ σ ({b | 0 < ∑ i, ψ i b} ×ˢ univ) ∧
      (∀ b, 0 < ∑ i, ψ i b → ∀ t, 0 < σ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => σ (b, t)) 1) ∧
      (∀ b, 0 < ∑ i, ψ i b →
        (∫ t in 0..1, σ (b, t) • augment (p b t)) = augment (c b)) ∧
      σ = (fun z => (∑ i, ψ i z.1 * ρ i z) / (∑ i, ψ i z.1)) := by
  let w : ι → B × ℝ → ℝ := fun i z => ψ i z.1 * ρ i z
  have hw (i : ι) : ContDiff ℝ ∞ (w i) := by
    apply LocalPeriodicExpansion.contDiff_of_zero_off_closed (hU i)
      (((hψ i).comp contDiff_fst).contDiffOn.mul (hρ i)) (isClosed_tsupport _) (hsupp i)
    intro b hb t
    have hz : ψ i b = 0 := image_eq_zero_of_notMem_tsupport hb
    change ψ i b * ρ i (b, t) = 0
    rw [hz, zero_mul]
  let S : B → ℝ := fun b => ∑ i, ψ i b
  let W : B × ℝ → ℝ := fun z => ∑ i, w i z
  let σ : B × ℝ → ℝ := fun z => W z / S z.1
  have hS : ContDiff ℝ ∞ S := ContDiff.sum (fun i _ => hψ i)
  have hW : ContDiff ℝ ∞ W := ContDiff.sum (fun i _ => hw i)
  have hUof (i : ι) (b : B) (hne : ψ i b ≠ 0) : b ∈ U i :=
    hsupp i (subset_tsupport _ (Function.mem_support.mpr hne))
  have hterm (i : ι) (b : B) (t : ℝ) : 0 ≤ w i (b, t) := by
    by_cases hz : ψ i b = 0
    · simp [w, hz]
    · exact mul_nonneg (hn i b) (hpos i b (hUof i b hz) t).le
  refine ⟨σ, ?_, ?_, ?_, ?_, rfl⟩
  · exact hW.contDiffOn.div (hS.comp contDiff_fst).contDiffOn (fun z hz => hz.1.ne')
  · intro b hb t
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hn j b)).mp hb
    have hwi : 0 < w i (b, t) := mul_pos hi (hpos i b (hUof i b hi.ne') t)
    exact div_pos (lt_of_lt_of_le hwi (Finset.single_le_sum (fun j _ => hterm j b t)
      (Finset.mem_univ i))) hb
  · intro b t
    change (∑ i, ψ i b * ρ i (b, t + 1)) / S b = (∑ i, ψ i b * ρ i (b, t)) / S b
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : ℝ => ψ i b * x) (hper i b t)
  · intro b hb
    have hpc : Continuous (fun t => augment (p b t)) :=
      augment_continuous.comp (hp.continuous.comp (continuous_const.prodMk continuous_id))
    have hint (i : ι) : IntervalIntegrable (fun t => w i (b, t) • augment (p b t))
        MeasureTheory.volume 0 1 :=
      (((hw i).continuous.comp (continuous_const.prodMk continuous_id)).smul hpc).intervalIntegrable _ _
    have hmean : (∫ t in 0..1, W (b, t) • augment (p b t)) = S b • augment (c b) := by
      change (∫ t in 0..1, (∑ i, w i (b, t)) • augment (p b t)) = _
      simp_rw [Finset.sum_smul]
      rw [intervalIntegral.integral_finsetSum (fun i _ => hint i)]
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : ψ i b = 0
      · simp [w, hz]
      · change (∫ t in 0..1, (ψ i b * ρ i (b, t)) • augment (p b t)) = _
        simp_rw [mul_smul]
        rw [intervalIntegral.integral_smul, hmom i b (hUof i b hz)]
    change (∫ t in 0..1, (W (b, t) / S b) • augment (p b t)) = _
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [intervalIntegral.integral_smul, hmean, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.LoopDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem compact_patch_densities {ι : Type*} {p : B → ℝ → Plane} {c : B → Plane}
    (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (ρ : ι → B × ℝ → ℝ)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i ×ˢ univ))
    (hpos : ∀ i b, b ∈ U i → ∀ t, 0 < ρ i (b, t))
    (hper : ∀ i b, Function.Periodic (fun t => ρ i (b, t)) 1)
    (hmom : ∀ i b, b ∈ U i →
      (∫ t in 0..1, ρ i (b, t) • augment (p b t)) = augment (c b))
    {K : Set B} (hK : IsCompact K) (hcover : K ⊆ ⋃ i, U i) :
    ∃ V : Set B, IsOpen V ∧ K ⊆ V ∧ ∃ σ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ σ (V ×ˢ univ) ∧
      (∀ b ∈ V, ∀ t, 0 < σ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => σ (b, t)) 1) ∧
      (∀ b ∈ V, (∫ t in 0..1, σ (b, t) • augment (p b t)) = augment (c b)) ∧
      ∀ b ∈ V, ∀ t r, (∀ i, b ∈ U i → ρ i (b, t) = r) → σ (b, t) = r := by
  classical
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover U hU hcover
  have hcJ : K ⊆ ⋃ i : J, U i.val := by
    intro b hbk
    obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.mp (hJ hbk)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hbi⟩
  obtain ⟨ψ, hψsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, B))
    hK.isClosed (fun i : J => U i.val) (fun i => hU i.val) hcJ
  have hψ (i : J) : ContDiff ℝ ∞ (ψ i) := (ψ i).contMDiff.contDiff
  let S : B → ℝ := fun b => ∑ i : J, ψ i b
  have hS : ContDiff ℝ ∞ S := ContDiff.sum (fun i _ => hψ i)
  let V : Set B := {b | 0 < S b}
  have hV : IsOpen V := isOpen_lt continuous_const hS.continuous
  have hKV : K ⊆ V := by
    intro b hbk
    have hone : S b = 1 := by
      simpa only [S, finsum_eq_sum_of_fintype] using ψ.sum_eq_one hbk
    change 0 < S b
    rw [hone]
    exact zero_lt_one
  obtain ⟨σ, hσ, hpσ, hperσ, hmσ, hformula⟩ := patch_densities hp
    (fun i : J => U i.val) (fun i : J => hU i.val) (fun i : J => ρ i.val)
    (fun i : J => hρ i.val) (fun i : J => hpos i.val) (fun i : J => hper i.val)
    (fun i : J => hmom i.val) (fun (i : J) b => ψ i b) hψ
    (fun (i : J) b => ψ.nonneg i b) hψsub
  refine ⟨V, hV, hKV, σ, hσ, hpσ, hperσ, hmσ, ?_⟩
  intro b hb t r hr
  rw [hformula]
  change (∑ i : J, ψ i b * ρ i.val (b, t)) / S b = r
  have hsum : (∑ i : J, ψ i b * ρ i.val (b, t)) = S b * r := by
    dsimp only [S]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : ψ i b = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [hr i.val (hψsub i (subset_tsupport _ (Function.mem_support.mpr hz)))]
  rw [hsum]
  exact mul_div_cancel_left₀ r hb.ne'
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.LoopDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem positive_density_compact_preserving
    {p : B → ℝ → Plane} {c : B → Plane}
    (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2))
    {U C K : Set B} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hK : IsCompact K) (ρ₀ : B × ℝ → ℝ)
    (hρ₀ : ContDiffOn ℝ ∞ ρ₀ (U ×ˢ univ))
    (hpos₀ : ∀ b ∈ U, ∀ t, 0 < ρ₀ (b, t))
    (hper₀ : ∀ b, Function.Periodic (fun t => ρ₀ (b, t)) 1)
    (hmom₀ : ∀ b ∈ U, (∫ t in 0..1, ρ₀ (b, t) • augment (p b t)) = augment (c b))
    (hlocal : ∀ b ∈ K \ U, ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (W ×ˢ univ) ∧
      (∀ x ∈ W, ∀ t, 0 < ρ (x, t)) ∧
      (∀ x, Function.Periodic (fun t => ρ (x, t)) 1) ∧
      ∀ x ∈ W, (∫ t in 0..1, ρ (x, t) • augment (p x t)) = augment (c x)) :
    ∃ V : Set B, IsOpen V ∧ K ⊆ V ∧ ∃ σ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ σ (V ×ˢ univ) ∧
      (∀ b ∈ V, ∀ t, 0 < σ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => σ (b, t)) 1) ∧
      (∀ b ∈ V, (∫ t in 0..1, σ (b, t) • augment (p b t)) = augment (c b)) ∧
      ∀ b ∈ V ∩ C, ∀ t, σ (b, t) = ρ₀ (b, t) := by
  classical
  let I := {b : B // b ∈ K \ U}
  choose W hW hbW ρ hρ hpos hper hmom using fun b : I => hlocal b b.property
  let O : Option I → Set B := fun i =>
    match i with
    | none => U
    | some b => W b \ C
  let r : Option I → B × ℝ → ℝ := fun i =>
    match i with
    | none => ρ₀
    | some b => ρ b
  have hO (i : Option I) : IsOpen (O i) := by
    cases i with
    | none => exact hU
    | some b => exact (hW b).sdiff hC
  have hr (i : Option I) : ContDiffOn ℝ ∞ (r i) (O i ×ˢ univ) := by
    cases i with
    | none => exact hρ₀
    | some b => exact (hρ b).mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
  have hrpos (i : Option I) (x : B) (hx : x ∈ O i) (t : ℝ) : 0 < r i (x, t) := by
    cases i with
    | none => exact hpos₀ x hx t
    | some b => exact hpos b x hx.1 t
  have hrper (i : Option I) (x : B) : Function.Periodic (fun t => r i (x, t)) 1 := by
    cases i with
    | none => exact hper₀ x
    | some b => exact hper b x
  have hrmom (i : Option I) (x : B) (hx : x ∈ O i) :
      (∫ t in 0..1, r i (x, t) • augment (p x t)) = augment (c x) := by
    cases i with
    | none => exact hmom₀ x hx
    | some b => exact hmom b x hx.1
  have hcover : K ⊆ ⋃ i, O i := by
    intro b hbK
    by_cases hbU : b ∈ U
    · exact mem_iUnion.mpr ⟨none, hbU⟩
    · have hbC : b ∉ C := fun h => hbU (hCU h)
      exact mem_iUnion.mpr ⟨some ⟨b, hbK, hbU⟩, hbW ⟨b, hbK, hbU⟩, hbC⟩
  obtain ⟨V, hV, hKV, σ, hσ, hσpos, hσper, hσmom, heq⟩ :=
    compact_patch_densities hp O hO r hr hrpos hrper hrmom hK hcover
  refine ⟨V, hV, hKV, σ, hσ, hσpos, hσper, hσmom, ?_⟩
  intro b hb t
  apply heq b hb.1 t (ρ₀ (b, t))
  intro i hi
  cases i with
  | none => rfl
  | some x => exact False.elim (hi.2 hb.2)
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def arcX (a t : ℝ) : ℝ := (1 - (a * Real.cos t) ^ 2) / (1 + (a * Real.cos t) ^ 2)
public def arcY (a t : ℝ) : ℝ := (2 * (a * Real.cos t)) / (1 + (a * Real.cos t) ^ 2)
public def density (a t : ℝ) : ℝ := (1 + (a * Real.cos t) ^ 2) / (1 + a ^ 2 / 2)
lemma arcDen_pos (a t : ℝ) : 0 < 1 + (a * Real.cos t) ^ 2 := by positivity
lemma densityDen_pos (a : ℝ) : 0 < 1 + a ^ 2 / 2 := by positivity
lemma arc_unit (a t : ℝ) : arcX a t ^ 2 + arcY a t ^ 2 = 1 := by
  unfold arcX arcY
  field_simp [(arcDen_pos a t).ne']
  ring
lemma density_pos (a t : ℝ) : 0 < density a t :=
  div_pos (arcDen_pos a t) (densityDen_pos a)
lemma density_mul_arcX (a t : ℝ) :
    density a t * arcX a t = (1 - (a * Real.cos t) ^ 2) / (1 + a ^ 2 / 2) := by
  unfold density arcX
  field_simp [(arcDen_pos a t).ne', (densityDen_pos a).ne']
lemma density_mul_arcY (a t : ℝ) :
    density a t * arcY a t = 2 * a * Real.cos t / (1 + a ^ 2 / 2) := by
  unfold density arcY
  field_simp [(arcDen_pos a t).ne', (densityDen_pos a).ne']
@[simp] lemma arcX_zero (t : ℝ) : arcX 0 t = 1 := by simp [arcX]
@[simp] lemma arcY_zero (t : ℝ) : arcY 0 t = 0 := by simp [arcY]
@[simp] lemma density_zero (t : ℝ) : density 0 t = 1 := by simp [density]
lemma arcX_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => arcX z.1 z.2) := by
  exact (contDiff_const.sub ((contDiff_fst.mul contDiff_snd.cos).pow 2)).div
    (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2))
    (fun z => (arcDen_pos z.1 z.2).ne')
lemma arcY_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => arcY z.1 z.2) := by
  exact (contDiff_const.mul (contDiff_fst.mul contDiff_snd.cos)).div
    (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2))
    (fun z => (arcDen_pos z.1 z.2).ne')
lemma density_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => density z.1 z.2) := by
  exact (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2)).div
    (contDiff_const.add (contDiff_fst.pow 2 |>.div_const 2))
    (fun z => (densityDen_pos z.1).ne')
lemma arcX_periodic (a : ℝ) : Function.Periodic (arcX a) (2 * Real.pi) := by
  intro t
  simp only [arcX, Real.cos_add_two_pi]
lemma arcY_periodic (a : ℝ) : Function.Periodic (arcY a) (2 * Real.pi) := by
  intro t
  simp only [arcY, Real.cos_add_two_pi]
lemma density_periodic (a : ℝ) : Function.Periodic (density a) (2 * Real.pi) := by
  intro t
  simp only [density, Real.cos_add_two_pi]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open MeasureTheory
namespace ClosedSurfaceR4.CollarVelocity
public def circleMean (f : ℝ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t in 0..2 * Real.pi, f t
lemma integral_cos_period : (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t) = 0 := by
  rw [integral_cos]
  simp
lemma integral_cos_sq_period : (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp
lemma integral_arc_den (a : ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, 1 + (a * Real.cos t) ^ 2) =
      2 * Real.pi * (1 + a ^ 2 / 2) := by
  simp only [mul_pow]
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1 : ℝ))
    (g := fun t : ℝ => a ^ 2 * Real.cos t ^ 2) intervalIntegrable_const
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_sq_period]
  simp only [sub_zero, smul_eq_mul, mul_one]
  ring
lemma integral_arc_num (a : ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, 1 - (a * Real.cos t) ^ 2) =
      2 * Real.pi * (1 - a ^ 2 / 2) := by
  simp only [mul_pow]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
    (g := fun t : ℝ => a ^ 2 * Real.cos t ^ 2) intervalIntegrable_const
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_sq_period]
  simp only [sub_zero, smul_eq_mul, mul_one]
  ring
lemma mean_density (a : ℝ) : circleMean (density a) = 1 := by
  unfold circleMean density
  rw [intervalIntegral.integral_div, integral_arc_den]
  field_simp [(densityDen_pos a).ne', Real.pi_ne_zero]
lemma mean_density_arcX (a : ℝ) :
    circleMean (fun t => density a t * arcX a t) = (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2) := by
  unfold circleMean
  simp_rw [density_mul_arcX]
  rw [intervalIntegral.integral_div, integral_arc_num]
  field_simp [(densityDen_pos a).ne', Real.pi_ne_zero]
lemma mean_density_arcY (a : ℝ) : circleMean (fun t => density a t * arcY a t) = 0 := by
  unfold circleMean
  simp_rw [density_mul_arcY]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_cos_period]
  simp
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
namespace ClosedSurfaceR4.CollarVelocity
public def amplitude (R v a : ℝ) : ℝ := Real.sqrt 2 * a / (R + v)
lemma amplitude_sq (R v a : ℝ) : amplitude R v a ^ 2 = 2 * a ^ 2 / (R + v) ^ 2 := by
  unfold amplitude
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
theorem calibrated_mean {R v a : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hquad : R ^ 2 = v ^ 2 + a ^ 2) :
    circleMean (fun t => density (amplitude R v a) t * arcX (amplitude R v a) t) = v / R := by
  rw [mean_density_arcX, amplitude_sq]
  have hp : R + v ≠ 0 := ne_of_gt (add_pos hR hv)
  have hd : (R + v) ^ 2 + a ^ 2 ≠ 0 := by positivity
  have heq : (1 - 2 * a ^ 2 / (R + v) ^ 2 / 2) /
      (1 + 2 * a ^ 2 / (R + v) ^ 2 / 2) =
      ((R + v) ^ 2 - a ^ 2) / ((R + v) ^ 2 + a ^ 2) := by
    field_simp
  rw [heq]
  have hn : (R + v) ^ 2 - a ^ 2 = 2 * v * (R + v) := by nlinarith
  have hd' : (R + v) ^ 2 + a ^ 2 = 2 * R * (R + v) := by nlinarith
  rw [hn, hd']
  field_simp
lemma circleMean_const_mul (c : ℝ) (f : ℝ → ℝ) :
    circleMean (fun t => c * f t) = c * circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_const_mul]
  ring
theorem calibrated_velocity_means {R v a : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hquad : R ^ 2 = v ^ 2 + a ^ 2) :
    circleMean (fun t => density (amplitude R v a) t * (R * arcX (amplitude R v a) t)) = v ∧
    circleMean (fun t => density (amplitude R v a) t * (R * arcY (amplitude R v a) t)) = 0 := by
  constructor
  · simp_rw [mul_left_comm _ R]
    rw [circleMean_const_mul, calibrated_mean hR hv hquad]
    field_simp
  · simp_rw [mul_left_comm _ R]
    rw [circleMean_const_mul, mean_density_arcY, mul_zero]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def clock (a t : ℝ) : ℝ := t + a ^ 2 / (2 * (2 + a ^ 2)) * Real.sin (2 * t)
lemma density_eq (a t : ℝ) :
    density a t = 1 + a ^ 2 / (2 + a ^ 2) * Real.cos (2 * t) := by
  rw [Real.cos_two_mul]
  unfold density
  have h : 2 + a ^ 2 ≠ 0 := by positivity
  field_simp [(densityDen_pos a).ne', h]
  ring
lemma hasDerivAt_clock (a t : ℝ) : HasDerivAt (clock a) (density a t) t := by
  have hs := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  have h := (hasDerivAt_id t).add (hs.const_mul (a ^ 2 / (2 * (2 + a ^ 2))))
  change HasDerivAt (fun t => t + a ^ 2 / (2 * (2 + a ^ 2)) * Real.sin (2 * t)) _ t
  have h' : HasDerivAt (fun t => t + a ^ 2 / (2 * (2 + a ^ 2)) * Real.sin (2 * t))
      (1 + a ^ 2 / (2 * (2 + a ^ 2)) * (Real.cos (2 * t) * (2 * 1))) t := h
  refine h'.congr_deriv ?_
  rw [density_eq]
  have hd : 2 + a ^ 2 ≠ 0 := by positivity
  field_simp [hd]
lemma clock_strictMono (a : ℝ) : StrictMono (clock a) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_clock a t).deriv]
  exact density_pos a t
lemma clock_continuous (a : ℝ) : Continuous (clock a) :=
  (show Differentiable ℝ (clock a) from fun t => (hasDerivAt_clock a t).differentiableAt).continuous
lemma clock_period (a t : ℝ) : clock a (t + 2 * Real.pi) = clock a t + 2 * Real.pi := by
  unfold clock
  rw [show 2 * (t + 2 * Real.pi) = (2 * t + 2 * Real.pi) + 2 * Real.pi by ring]
  rw [Real.sin_add_two_pi, Real.sin_add_two_pi]
  ring
lemma clock_displacement_bound (a t : ℝ) :
    |clock a t - t| ≤ |a ^ 2 / (2 * (2 + a ^ 2))| := by
  unfold clock
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
lemma clock_surjective (a : ℝ) : Function.Surjective (clock a) := by
  let C := |a ^ 2 / (2 * (2 + a ^ 2))|
  have hlo (t : ℝ) : t - C ≤ clock a t := by
    have h := (abs_le.mp (clock_displacement_bound a t)).1
    dsimp [C]
    linarith
  have hhi (t : ℝ) : clock a t ≤ t + C := by
    have h := (abs_le.mp (clock_displacement_bound a t)).2
    dsimp [C]
    linarith
  apply (clock_continuous a).surjective
  · apply tendsto_atTop_mono hlo
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-C) tendsto_id
  · exact tendsto_atBot_mono hhi (tendsto_atBot_add_const_right atBot C tendsto_id)
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ClosedSurfaceR4.CollarVelocity
lemma clock_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => clock z.1 z.2) := by
  apply contDiff_snd.add
  apply ContDiff.mul
  · exact (contDiff_fst.pow 2).div
      (contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2)))
      (fun z => by positivity)
  · exact (contDiff_const.mul contDiff_snd).sin
public def inverseClock (a θ : ℝ) : ℝ := Function.invFun (clock a) θ
@[simp] lemma clock_inverseClock (a θ : ℝ) : clock a (inverseClock a θ) = θ :=
  Function.rightInverse_invFun (clock_surjective a) θ
@[simp] lemma inverseClock_clock (a t : ℝ) : inverseClock a (clock a t) = t :=
  Function.leftInverse_invFun (clock_strictMono a).injective t
@[simp] lemma clock_zero (a : ℝ) : clock a 0 = 0 := by simp [clock]
@[simp] lemma inverseClock_zero (a : ℝ) : inverseClock a 0 = 0 := by
  simpa only [clock_zero] using inverseClock_clock a 0
lemma inverseClock_period (a θ : ℝ) :
    inverseClock a (θ + 2 * Real.pi) = inverseClock a θ + 2 * Real.pi := by
  apply (clock_strictMono a).injective
  rw [clock_inverseClock, clock_period, clock_inverseClock]
private def equation_CollarVelocityInverse (z : (ℝ × ℝ) × ℝ) : ℝ := clock z.1.1 z.2 - z.1.2
private lemma equation_smooth : ContDiff ℝ ∞ equation_CollarVelocityInverse := by
  exact (clock_smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
private lemma equation_partial_CollarVelocityInverse (a θ t : ℝ) :
    fderiv ℝ equation_CollarVelocityInverse ((a, θ), t) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ (density a t) := by
  have he := equation_smooth.differentiable (by norm_num)
  have hi : HasFDerivAt (fun s : ℝ => ((a, θ), s))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) t := by
    exact hasFDerivAt_prodMk_right (a, θ) t
  have hcomp := he.differentiableAt.hasFDerivAt.comp t hi
  have hderiv := ((hasDerivAt_clock a t).sub_const θ).hasFDerivAt
  exact hcomp.unique hderiv
private lemma equation_partial_invertible_CollarVelocityInverse (a θ t : ℝ) :
    (fderiv ℝ equation_CollarVelocityInverse ((a, θ), t) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  rw [equation_partial_CollarVelocityInverse]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (density a t)⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, (density_pos a t).ne']
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, (density_pos a t).ne']
lemma inverseClock_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => inverseClock z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let u : (ℝ × ℝ) × ℝ := (z, inverseClock z.1 z.2)
  have hc := equation_smooth.contDiffAt (x := u)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi := equation_partial_invertible_CollarVelocityInverse z.1 z.2 (inverseClock z.1 z.2)
  have hs := hc.contDiffAt_implicitFunction hn hi
  have he := hc.eventually_apply_implicitFunction hn hi
  have heq : (fun w : ℝ × ℝ => inverseClock w.1 w.2) =ᶠ[𝓝 z]
      hc.implicitFunction hn hi := by
    filter_upwards [he] with w hw
    apply (clock_strictMono w.1).injective
    rw [clock_inverseClock]
    change clock w.1 (hc.implicitFunction hn hi w) - w.2 =
      clock z.1 (inverseClock z.1 z.2) - z.2 at hw
    rw [clock_inverseClock, sub_self] at hw
    exact (sub_eq_zero.mp hw).symm
  exact hs.congr_of_eventuallyEq heq
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def reparamX (a θ : ℝ) : ℝ := arcX a (inverseClock a θ)
public def reparamY (a θ : ℝ) : ℝ := arcY a (inverseClock a θ)
lemma reparamX_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => reparamX z.1 z.2) :=
  arcX_smooth.comp (contDiff_fst.prodMk inverseClock_smooth)
lemma reparamY_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => reparamY z.1 z.2) :=
  arcY_smooth.comp (contDiff_fst.prodMk inverseClock_smooth)
lemma reparam_unit (a θ : ℝ) : reparamX a θ ^ 2 + reparamY a θ ^ 2 = 1 :=
  arc_unit a (inverseClock a θ)
lemma reparamX_periodic (a : ℝ) : Function.Periodic (reparamX a) (2 * Real.pi) := by
  intro θ
  simp only [reparamX, inverseClock_period]
  exact arcX_periodic a _
lemma reparamY_periodic (a : ℝ) : Function.Periodic (reparamY a) (2 * Real.pi) := by
  intro θ
  simp only [reparamY, inverseClock_period]
  exact arcY_periodic a _
@[simp] lemma reparamX_zero (θ : ℝ) : reparamX 0 θ = 1 := arcX_zero _
@[simp] lemma reparamY_zero (θ : ℝ) : reparamY 0 θ = 0 := arcY_zero _
lemma mean_reparam (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    circleMean (fun θ => f (inverseClock a θ)) =
      circleMean (fun t => density a t * f t) := by
  have hi : Continuous (inverseClock a) :=
    (inverseClock_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hd : Continuous (density a) :=
    (density_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 2 * Real.pi) (f := clock a) (f' := density a)
    (g := fun θ => f (inverseClock a θ))
    (fun t _ => hasDerivAt_clock a t) hd.continuousOn (hf.comp hi)
  have hend : clock a (2 * Real.pi) = 2 * Real.pi := by
    simpa using clock_period a 0
  simp only [Function.comp_apply, inverseClock_clock, clock_zero, hend] at hsub
  unfold circleMean
  rw [← hsub]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _
lemma mean_reparamX (a : ℝ) :
    circleMean (reparamX a) = (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2) := by
  exact (mean_reparam a
    (arcX_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous).trans (mean_density_arcX a)
lemma mean_reparamY (a : ℝ) : circleMean (reparamY a) = 0 := by
  exact (mean_reparam a
    (arcY_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous).trans (mean_density_arcY a)
theorem reparametrized_velocity_means {R v a : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hquad : R ^ 2 = v ^ 2 + a ^ 2) :
    circleMean (fun θ => R * reparamX (amplitude R v a) θ) = v ∧
    circleMean (fun θ => R * reparamY (amplitude R v a) θ) = 0 := by
  constructor
  · rw [circleMean_const_mul]
    have h := mean_reparam (amplitude R v a) (f := arcX (amplitude R v a))
      (arcX_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
    change circleMean (reparamX (amplitude R v a)) = _ at h
    rw [h, calibrated_mean hR hv hquad]
    field_simp
  · rw [circleMean_const_mul, mean_reparamY, mul_zero]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def baseAngle (a t : ℝ) : ℝ := 2 * Real.arctan (a * Real.cos t)
public def angle (a θ : ℝ) : ℝ := baseAngle a (inverseClock a θ)
lemma baseAngle_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => baseAngle z.1 z.2) :=
  contDiff_const.mul ((contDiff_fst.mul contDiff_snd.cos).arctan)
lemma angle_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => angle z.1 z.2) :=
  baseAngle_smooth.comp (contDiff_fst.prodMk inverseClock_smooth)
lemma cos_baseAngle (a t : ℝ) : Real.cos (baseAngle a t) = arcX a t := by
  rw [baseAngle, Real.cos_two_mul, Real.cos_sq_arctan]
  unfold arcX
  field_simp [(arcDen_pos a t).ne']
  ring
lemma sin_baseAngle (a t : ℝ) : Real.sin (baseAngle a t) = arcY a t := by
  rw [baseAngle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  unfold arcY
  have hs : Real.sqrt (1 + (a * Real.cos t) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (arcDen_pos a t)).ne'
  field_simp [hs]
  rw [Real.sq_sqrt (by positivity)]
lemma cos_angle (a θ : ℝ) : Real.cos (angle a θ) = reparamX a θ :=
  cos_baseAngle a (inverseClock a θ)
lemma sin_angle (a θ : ℝ) : Real.sin (angle a θ) = reparamY a θ :=
  sin_baseAngle a (inverseClock a θ)
lemma hasDerivAt_baseAngle (a t : ℝ) :
    HasDerivAt (baseAngle a) (-2 * a * Real.sin t / (1 + (a * Real.cos t) ^ 2)) t := by
  have h' : HasDerivAt (baseAngle a)
      (2 * (1 / (1 + (a * Real.cos t) ^ 2) * (a * -Real.sin t))) t :=
    ((Real.hasDerivAt_cos t).const_mul a).arctan.const_mul 2
  refine h'.congr_deriv ?_
  field_simp [(arcDen_pos a t).ne']
lemma hasDerivAt_inverseClock (a θ : ℝ) :
    HasDerivAt (inverseClock a) (density a (inverseClock a θ))⁻¹ θ := by
  have hi : Differentiable ℝ (inverseClock a) :=
    (inverseClock_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hc := (hasDerivAt_clock a (inverseClock a θ)).comp θ (hi θ).hasDerivAt
  have hid : (fun x => clock a (inverseClock a x)) = id := by funext x; simp
  change HasDerivAt (fun x => clock a (inverseClock a x)) _ θ at hc
  rw [hid] at hc
  have heq : density a (inverseClock a θ) * deriv (inverseClock a) θ = 1 :=
    hc.unique (hasDerivAt_id θ)
  refine (hi θ).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (density_pos a (inverseClock a θ)).ne'
  rw [mul_inv_cancel₀ (density_pos a (inverseClock a θ)).ne', heq]
lemma deriv_angle (a θ : ℝ) :
    deriv (angle a) θ =
      (-2 * a * Real.sin (inverseClock a θ) /
        (1 + (a * Real.cos (inverseClock a θ)) ^ 2)) *
          (density a (inverseClock a θ))⁻¹ :=
  ((hasDerivAt_baseAngle a (inverseClock a θ)).comp θ
    (hasDerivAt_inverseClock a θ)).deriv
lemma deriv_angle_eq_zero_iff {a θ : ℝ} (ha : a ≠ 0) :
    deriv (angle a) θ = 0 ↔ Real.sin (inverseClock a θ) = 0 := by
  rw [deriv_angle]
  simp [(density_pos a (inverseClock a θ)).ne', (arcDen_pos a (inverseClock a θ)).ne', ha]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
namespace ClosedSurfaceR4.CollarVelocity
lemma clock_of_sin_eq_zero (a : ℝ) {t : ℝ} (ht : Real.sin t = 0) : clock a t = t := by
  simp [clock, Real.sin_two_mul, ht]
lemma inverseClock_of_sin_eq_zero (a : ℝ) {t : ℝ} (ht : Real.sin t = 0) :
    inverseClock a t = t := by
  apply (clock_strictMono a).injective
  rw [clock_inverseClock, clock_of_sin_eq_zero a ht]
lemma sin_inverseClock_eq_zero_iff (a θ : ℝ) :
    Real.sin (inverseClock a θ) = 0 ↔ Real.sin θ = 0 := by
  constructor
  · intro h
    have ht := clock_of_sin_eq_zero a h
    rw [clock_inverseClock] at ht
    rwa [ht]
  · intro h
    rwa [inverseClock_of_sin_eq_zero a h]
lemma deriv_angle_eq_zero_iff_sin {a θ : ℝ} (ha : a ≠ 0) :
    deriv (angle a) θ = 0 ↔ Real.sin θ = 0 :=
  (deriv_angle_eq_zero_iff ha).trans (sin_inverseClock_eq_zero_iff a θ)
theorem angle_two_turns {a θ : ℝ} (ha : a ≠ 0) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    deriv (angle a) θ = 0 ↔ θ = 0 ∨ θ = Real.pi := by
  rw [deriv_angle_eq_zero_iff_sin ha]
  constructor
  · intro h
    by_cases hp : θ < Real.pi
    · left
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos, hθ.1]) hp).mp h
    · right
      have hs : Real.sin (θ - Real.pi) = 0 := by
        simp [Real.sin_sub, h]
      have hz := (Real.sin_eq_zero_iff_of_lt_of_lt
        (x := θ - Real.pi) (by linarith [Real.pi_pos]) (by linarith [hθ.2])).mp hs
      linarith
  · rintro (rfl | rfl) <;> simp
@[simp] lemma angle_zero (a : ℝ) : angle a 0 = 2 * Real.arctan a := by
  simp [angle, baseAngle]
lemma angle_pi (a : ℝ) : angle a Real.pi = -2 * Real.arctan a := by
  rw [angle, inverseClock_of_sin_eq_zero a Real.sin_pi]
  simp [baseAngle, Real.arctan_neg]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def blendedAngle (a A s h t : ℝ) : ℝ :=
  h + (1 - s) * baseAngle a t + s * (A * Real.cos t)
lemma hasDerivAt_blendedAngle (a A s h t : ℝ) :
    HasDerivAt (blendedAngle a A s h)
      (-Real.sin t * ((1 - s) * (2 * a / (1 + (a * Real.cos t) ^ 2)) + s * A)) t := by
  have hd := (((hasDerivAt_baseAngle a t).const_mul (1 - s)).add
    (((Real.hasDerivAt_cos t).const_mul A).const_mul s)).const_add h
  have heq : (fun x => h + ((fun y => (1 - s) * baseAngle a y) + fun y => s * (A * Real.cos y)) x) =
      blendedAngle a A s h := by
    funext u; simp only [blendedAngle, Pi.add_apply]; ring
  rw [heq] at hd
  exact hd.congr_deriv (by ring)
lemma blended_speed_positive {a A s : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    0 < (1 - s) * (2 * a / (1 + (a * Real.cos t) ^ 2)) + s * A := by
  have hd : 0 < 2 * a / (1 + (a * Real.cos t) ^ 2) :=
    div_pos (by positivity) (arcDen_pos a t)
  by_cases hz : s = 0
  · simpa only [hz, sub_zero, one_mul, zero_mul, add_zero] using hd
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs1) hd.le) (mul_pos (lt_of_le_of_ne hs (Ne.symm hz)) hA)
lemma blended_deriv_eq_zero_iff {a A s : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (h t : ℝ) :
    deriv (blendedAngle a A s h) t = 0 ↔ Real.sin t = 0 := by
  rw [(hasDerivAt_blendedAngle a A s h t).deriv]
  simp [(blended_speed_positive ha hA hs hs1 t).ne']
lemma blendedAngle_zero (a A s h : ℝ) :
    blendedAngle a A s h 0 = h + ((1 - s) * (2 * Real.arctan a) + s * A) := by
  simp [blendedAngle, baseAngle]
  ring
lemma blendedAngle_pi (a A s h : ℝ) :
    blendedAngle a A s h Real.pi = h - ((1 - s) * (2 * Real.arctan a) + s * A) := by
  simp [blendedAngle, baseAngle, Real.arctan_neg]
  ring
lemma interior_angle_covers {A β : ℝ} (hA : Real.pi ≤ A)
    (hβ : β ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, A * Real.cos t = β := by
  have hAp : 0 < A := lt_of_lt_of_le Real.pi_pos hA
  have hl : -1 ≤ β / A := (le_div_iff₀ hAp).2 (by linarith [hβ.1])
  have hu : β / A ≤ 1 := (div_le_iff₀ hAp).2 (by linarith [hβ.2])
  refine ⟨Real.arccos (β / A), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  rw [Real.cos_arccos hl hu]
  field_simp
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.LoopDensity
public def circleBump (φ : ContDiffBump (0 : ℝ)) (c t : ℝ) : ℝ :=
  φ (Real.sin (Real.pi * (t - c)))
lemma circleBump_smooth (φ : ContDiffBump (0 : ℝ)) (c : ℝ) :
    ContDiff ℝ ∞ (circleBump φ c) :=
  φ.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sin)
lemma circleBump_periodic (φ : ContDiffBump (0 : ℝ)) (c : ℝ) :
    Function.Periodic (circleBump φ c) 1 := by
  intro t
  unfold circleBump
  rw [show Real.pi * (t + 1 - c) = Real.pi * (t - c) + Real.pi by ring]
  rw [Real.sin_add_pi, φ.neg]
lemma circleBump_at_center (φ : ContDiffBump (0 : ℝ)) (c : ℝ) : circleBump φ c c = 1 := by
  simp only [circleBump, sub_self, mul_zero, Real.sin_zero]
  exact φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
private lemma sine_nonzero {c t : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ≠ c) : Real.sin (Real.pi * (t - c)) ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt]
  · exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hne)
  · have h : -1 < t - c := by linarith [hc.2, ht.1]
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
  · have h : t - c < 1 := by linarith [hc.1, ht.2]
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
theorem exists_localized_bump {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {V : Set ℝ} (hV : IsOpen V) (hcV : c ∈ V) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Function.Periodic ψ 1 ∧
      (∀ t, 0 ≤ ψ t) ∧ (∫ t in 0..1, ψ t) = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ∉ V → ψ t = 0 := by
  let K := Icc (0 : ℝ) 1 \ V
  have hK : IsCompact K := isCompact_Icc.diff hV
  have hf : Continuous (fun t : ℝ => |Real.sin (Real.pi * (t - c))|) := by fun_prop
  have hr : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K, r ≤ |Real.sin (Real.pi * (t - c))| := by
    by_cases hne : K.Nonempty
    · obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      refine ⟨|Real.sin (Real.pi * (t - c))|, abs_pos.mpr ?_, hmin⟩
      apply sine_nonzero hc ht.1
      intro heq
      exact ht.2 (heq ▸ hcV)
    · exact ⟨1, zero_lt_one, fun t ht => (hne ⟨t, ht⟩).elim⟩
  obtain ⟨r, hr, hbound⟩ := hr
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let f := circleBump φ c
  have hfs : ContDiff ℝ ∞ f := circleBump_smooth φ c
  have hfn (t : ℝ) : 0 ≤ f t := φ.nonneg
  have hfc : f c = 1 := circleBump_at_center φ c
  have hfi : 0 < ∫ t in 0..1, f t :=
    intervalIntegral.integral_pos zero_lt_one hfs.continuous.continuousOn
      (fun t _ => hfn t) ⟨c, ⟨hc.1.le, hc.2.le⟩, by rw [hfc]; norm_num⟩
  let ψ : ℝ → ℝ := fun t => f t / ∫ s in 0..1, f s
  refine ⟨ψ, hfs.div_const _, ?_, ?_, ?_, ?_⟩
  · intro t
    change f (t + 1) / _ = f t / _
    exact congrArg (fun x : ℝ => x / ∫ s in 0..1, f s) (circleBump_periodic φ c t)
  · intro t
    exact div_nonneg (hfn t) hfi.le
  · change (∫ t in 0..1, f t / _) = 1
    rw [intervalIntegral.integral_div, div_self hfi.ne']
  · intro t ht htV
    have hz : f t = 0 := by
      apply φ.zero_of_le_dist
      change r / 2 ≤ dist (Real.sin (Real.pi * (t - c))) 0
      rw [Real.dist_eq, sub_zero]
      exact (by linarith : r / 2 ≤ r).trans (hbound t ⟨ht, htV⟩)
    change f t / _ = 0
    rw [hz, zero_div]
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.LoopDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem exists_bump_average_near {f : ℝ → E} (hf : Continuous f)
    {c ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Function.Periodic ψ 1 ∧
      (∀ t, 0 ≤ ψ t) ∧ (∫ t in 0..1, ψ t) = 1 ∧
      ‖(∫ t in 0..1, ψ t • f t) - f c‖ < ε := by
  let V := f ⁻¹' ball (f c) (ε / 2)
  have hV : IsOpen V := isOpen_ball.preimage hf
  have hcV : c ∈ V := mem_ball_self (by positivity)
  obtain ⟨ψ, hψ, hper, hnonneg, hmass, hsupp⟩ := exists_localized_bump hc hV hcV
  refine ⟨ψ, hψ, hper, hnonneg, hmass, ?_⟩
  have hconst : Continuous (fun t => ψ t • f c) := hψ.continuous.smul continuous_const
  have hprod : Continuous (fun t => ψ t • f t) := hψ.continuous.smul hf
  have heq : (∫ t in 0..1, ψ t • f t) - f c =
      ∫ t in 0..1, ψ t • (f t - f c) := by
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub (hprod.intervalIntegrable _ _)
      (hconst.intervalIntegrable _ _), intervalIntegral.integral_smul_const, hmass, one_smul]
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖ψ t • (f t - f c)‖ ≤ ψ t * (ε / 2) := by
    by_cases hz : ψ t = 0
    · simp [hz]
    · have htV : t ∈ V := by
        by_contra h
        exact hz (hsupp t ht h)
      have hd : ‖f t - f c‖ < ε / 2 := by
        simpa only [V, mem_preimage, mem_ball, dist_eq_norm] using htV
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
      exact mul_le_mul_of_nonneg_left hd.le (hnonneg t)
  rw [heq]
  calc
    _ ≤ ∫ t in 0..1, ψ t * (ε / 2) := by
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall (fun t ht => hb t ⟨ht.1.le, ht.2⟩))
        ((hψ.continuous.mul_const (ε / 2)).intervalIntegrable _ _)
    _ = ε / 2 := by rw [intervalIntegral.integral_mul_const, hmass, one_mul]
    _ < ε := by linarith
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.LoopDensity
public abbrev Columns := Fin 3 → Moments
public def columnOperator (C : Columns) : Moments →L[ℝ] Moments :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (C i)
lemma columnOperator_smooth : ContDiff ℝ ∞ columnOperator := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight (contDiff_apply ℝ Moments i)
lemma momentMap_eq_columnOperator (p : ℝ → Plane) (ψ : Fin 3 → ℝ → ℝ) :
    momentMap p ψ = columnOperator (fun i => column p (ψ i)) := rfl
theorem select_positive_moment_bumps {p : ℝ → Plane} (hp : Continuous p)
    {t : Fin 3 → ℝ} (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    {c : Plane} {w : Moments}
    (hM : (columnOperator (fun i => augment (p (t i)))).IsInvertible)
    (hw : ∀ i, 0 < w i)
    (hbary : columnOperator (fun i => augment (p (t i))) w = augment c) :
    ∃ ψ : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i, Function.Periodic (ψ i) 1) ∧ (∀ i x, 0 ≤ ψ i x) ∧
      (∀ i, (∫ x in 0..1, ψ i x) = 1) ∧
      ∃ ε : ℝ, 0 < ε ∧ (momentMap p ψ).IsInvertible ∧
        ∀ i, 0 < weights p ψ ε c i := by
  let C₀ : Columns := fun i => augment (p (t i))
  let W : Columns × ℝ → Moments := fun z =>
    (columnOperator z.1).inverse (augment c - z.2 • background p)
  have hsource : ContDiff ℝ ∞ (fun z : Columns × ℝ => augment c - z.2 • background p) :=
    contDiff_const.sub (contDiff_snd.smul contDiff_const)
  have hi : ContDiffAt ℝ ∞ (fun z : Columns × ℝ => (columnOperator z.1).inverse) (C₀, 0) :=
    hM.contDiffAt_map_inverse.comp (C₀, 0)
      (columnOperator_smooth.comp contDiff_fst).contDiffAt
  have hW : ContDiffAt ℝ ∞ W (C₀, 0) := hi.clm_apply hsource.contDiffAt
  have hW₀ : W (C₀, 0) = w := by
    change (columnOperator C₀).inverse (augment c - (0 : ℝ) • background p) = w
    rw [zero_smul, sub_zero, ← hbary, hM.inverse_apply_self]
  have hnearM : ∀ᶠ z : Columns × ℝ in 𝓝 (C₀, 0), (columnOperator z.1).IsInvertible :=
    (columnOperator_smooth.comp contDiff_fst).continuous.continuousAt.eventually (oai_inv_nhds hM)
  have hnearW : ∀ᶠ z : Columns × ℝ in 𝓝 (C₀, 0), ∀ i, 0 < W z i := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.comp hW.continuousAt).eventually_const_lt
      (by change 0 < W (C₀, 0) i; rw [hW₀]; exact hw i)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hnearM.and hnearW)
  have hchoose (i : Fin 3) := exists_bump_average_near (augment_continuous.comp hp) (ht i) hδ
  choose ψ hψ hper hn hm hclose using hchoose
  let C : Columns := fun i => column p (ψ i)
  have hC : ‖C - C₀‖ < δ := by
    apply (pi_norm_lt_iff hδ).mpr
    intro i
    exact hclose i
  have hz : (C, δ / 2) ∈ ball (C₀, 0) δ := by
    rw [mem_ball, Prod.dist_eq]
    apply max_lt
    · simpa only [dist_eq_norm] using hC
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ / 2)]
      linarith
  have hgood := hball hz
  exact ⟨ψ, hψ, hper, hn, hm, δ / 2, by positivity, hgood.1, hgood.2⟩
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open scoped Matrix BigOperators
namespace ClosedSurfaceR4.LoopDensity
public def triangle (e : Plane) : Fin 3 → Plane :=
  ![e, ![-e 0 / 2 - Real.sqrt 3 / 2 * e 1, -e 1 / 2 + Real.sqrt 3 / 2 * e 0],
    ![-e 0 / 2 + Real.sqrt 3 / 2 * e 1, -e 1 / 2 - Real.sqrt 3 / 2 * e 0]]
public def triangleWeights (r : ℝ) : Moments := ![(1 + 2 * r) / 3, (1 - r) / 3, (1 - r) / 3]
lemma triangleWeights_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (i : Fin 3) :
    0 < triangleWeights r i := by
  fin_cases i <;> simp [triangleWeights] <;> linarith
lemma triangle_barycenter (e : Plane) (r : ℝ) :
    columnOperator (fun i => augment (triangle e i)) (triangleWeights r) = augment (r • e) := by
  ext i
  fin_cases i <;>
    simp [columnOperator, triangle, triangleWeights, augment, Fin.sum_univ_three] <;> ring
lemma triangle_determinant {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    Matrix.det (Matrix.of (fun i j : Fin 3 => augment (triangle e j) i)) = 3 * Real.sqrt 3 / 2 := by
  calc
    _ = (3 * Real.sqrt 3 / 2) * (e 0 ^ 2 + e 1 ^ 2) := by
      rw [Matrix.det_fin_three (Matrix.of (fun i j : Fin 3 => augment (triangle e j) i))]
      simp [triangle, augment, Matrix.cons_val_two, Fin.isValue]
      ring
    _ = _ := by rw [he, mul_one]
lemma triangle_invertible {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    (columnOperator (fun i => augment (triangle e i))).IsInvertible := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => augment (triangle e j) i)
  have hd : IsUnit M.det := by
    rw [triangle_determinant he]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hd
  have heval (x : Moments) : M.mulVec x = columnOperator (fun i => augment (triangle e i)) x := by
    ext i
    simp [M, Matrix.mulVec, dotProduct, columnOperator, mul_comm]
  have hi : Function.Injective (columnOperator (fun i => augment (triangle e i))) := by
    intro x y h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hm)
    simpa only [heval] using h
  have hs := LinearMap.surjective_of_injective
    (f := (columnOperator (fun i => augment (triangle e i))).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩
lemma triangle_unit {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (i : Fin 3) :
    (triangle e i) 0 ^ 2 + (triangle e i) 1 ^ 2 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · exact he
  · change (-e 0 / 2 - Real.sqrt 3 / 2 * e 1) ^ 2 +
      (-e 1 / 2 + Real.sqrt 3 / 2 * e 0) ^ 2 = 1
    ring_nf
    rw [hs]
    nlinarith [he]
  · change (-e 0 / 2 + Real.sqrt 3 / 2 * e 1) ^ 2 +
      (-e 1 / 2 - Real.sqrt 3 / 2 * e 0) ^ 2 = 1
    ring_nf
    rw [hs]
    nlinarith [he]
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.LoopDensity
lemma radial_representation {c : Plane} (hc : c 0 ^ 2 + c 1 ^ 2 < 1) :
    ∃ (r : ℝ) (e : Plane), 0 ≤ r ∧ r < 1 ∧ e 0 ^ 2 + e 1 ^ 2 = 1 ∧ c = r • e := by
  let r := Real.sqrt (c 0 ^ 2 + c 1 ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = c 0 ^ 2 + c 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : r < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hc
  by_cases hz : r = 0
  · have hc0 : c 0 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by nlinarith
    refine ⟨0, ![1, 0], le_rfl, zero_lt_one, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [hc0, hc1]
  · let e : Plane := fun i => c i / r
    refine ⟨r, e, hr, hr1, ?_, ?_⟩
    · change (c 0 / r) ^ 2 + (c 1 / r) ^ 2 = 1
      field_simp
      nlinarith [hr2]
    · ext i
      change c i = r * (c i / r)
      field_simp
lemma unit_direction_angle {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    ∃ β ∈ Icc (-Real.pi) Real.pi, Real.cos β = e 0 ∧ Real.sin β = e 1 := by
  let z : ℂ := ⟨e 0, e 1⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (e 0 ^ 2 + e 1 ^ 2) = 1
    rw [he, Real.sqrt_one]
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.LoopDensity
public def interiorPath (A h t : ℝ) : Plane :=
  ![Real.cos (h + A * Real.cos (2 * Real.pi * t)),
    Real.sin (h + A * Real.cos (2 * Real.pi * t))]
lemma interiorPath_continuous (A h : ℝ) : Continuous (interiorPath A h) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t => Real.cos (h + A * Real.cos (2 * Real.pi * t)))
    fun_prop
  · change Continuous (fun t => Real.sin (h + A * Real.cos (2 * Real.pi * t)))
    fun_prop
theorem interiorPath_covers {A h : ℝ} (hA : Real.pi + |h| < A)
    {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, interiorPath A h t = e := by
  obtain ⟨β, hβ, hcos, hsin⟩ := unit_direction_angle he
  have hAp : 0 < A := lt_of_lt_of_le Real.pi_pos (by linarith [abs_nonneg h])
  have hlo : -1 < (β - h) / A := (lt_div_iff₀ hAp).mpr (by linarith [le_abs_self h, hβ.1])
  have hhi : (β - h) / A < 1 := (div_lt_iff₀ hAp).mpr (by linarith [neg_abs_le h, hβ.2])
  let x := Real.arccos ((β - h) / A)
  have hx0 : 0 < x := Real.arccos_pos.mpr hhi
  have hxπ : x < Real.pi := Real.arccos_lt_pi.mpr hlo
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨x / (2 * Real.pi), ⟨div_pos hx0 hp, (div_lt_one hp).mpr (by linarith [Real.pi_pos])⟩, ?_⟩
  have hcancel : 2 * Real.pi * (x / (2 * Real.pi)) = x := by field_simp
  have hcx : Real.cos x = (β - h) / A := Real.cos_arccos hlo.le hhi.le
  have harg : h + A * ((β - h) / A) = β := by field_simp; ring
  ext i
  fin_cases i <;> simp [interiorPath, hcancel, hcx, harg, hcos, hsin]
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.LoopDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem positive_density_near_of_circle_coverage
    {p : B → ℝ → Plane} {c : B → Plane}
    (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2)) (hc : ContDiff ℝ ∞ c)
    {b₀ : B} (hc₀ : c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1)
    (hcover : ∀ e : Plane, e 0 ^ 2 + e 1 ^ 2 = 1 → ∃ t ∈ Ioo (0 : ℝ) 1, p b₀ t = e) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ) ∧
      (∀ b ∈ U, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      ∀ b ∈ U, (∫ t in 0..1, ρ (b, t) • augment (p b t)) = augment (c b) := by
  obtain ⟨r, e, hr, hr1, he, hce⟩ := radial_representation hc₀
  choose t ht hpt using fun i : Fin 3 => hcover (triangle e i) (triangle_unit he i)
  have hcols : (fun i => augment (p b₀ (t i))) = fun i => augment (triangle e i) := by
    funext i
    rw [hpt i]
  have hM : (columnOperator (fun i => augment (p b₀ (t i)))).IsInvertible := by
    rw [hcols]
    exact triangle_invertible he
  have hbary : columnOperator (fun i => augment (p b₀ (t i))) (triangleWeights r) = augment (c b₀) := by
    rw [hcols, triangle_barycenter, ← hce]
  have hp₀ : Continuous (p b₀) := hp.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ, hψ, hper, hn, _hm, ε, hε, hMψ, hw⟩ :=
    select_positive_moment_bumps hp₀ ht hM (triangleWeights_pos hr hr1) hbary
  exact exists_positive_density_near hp hc hψ hn hper hε hMψ hw
omit [FiniteDimensional ℝ B] in
lemma interiorPath_smooth {A h : B → ℝ} (hA : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun z : B × ℝ => interiorPath (A z.1) (h z.1) z.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : B × ℝ =>
      Real.cos (h z.1 + A z.1 * Real.cos (2 * Real.pi * z.2)))
    exact ((hh.comp contDiff_fst).add ((hA.comp contDiff_fst).mul
      (contDiff_const.mul contDiff_snd).cos)).cos
  · change ContDiff ℝ ∞ (fun z : B × ℝ =>
      Real.sin (h z.1 + A z.1 * Real.cos (2 * Real.pi * z.2)))
    exact ((hh.comp contDiff_fst).add ((hA.comp contDiff_fst).mul
      (contDiff_const.mul contDiff_snd).cos)).sin
theorem interior_positive_density_near {A h : B → ℝ} {c : B → Plane}
    (hA : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ h) (hc : ContDiff ℝ ∞ c)
    {b₀ : B} (hmargin : Real.pi + |h b₀| < A b₀)
    (hc₀ : c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ) ∧
      (∀ b ∈ U, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      ∀ b ∈ U, (∫ t in 0..1, ρ (b, t) • augment (interiorPath (A b) (h b) t)) = augment (c b) := by
  exact positive_density_near_of_circle_coverage (interiorPath_smooth hA hh) hc hc₀
    (fun e he => interiorPath_covers hmargin he)
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open scoped Matrix BigOperators
namespace ClosedSurfaceR4.LoopDensity
public def arcTriangle (q s : ℝ) : Fin 3 → Plane := ![![1, 0], ![q, s], ![q, -s]]
public def arcWeights (q m : ℝ) : Moments :=
  ![(m - q) / (1 - q), (1 - m) / (2 * (1 - q)), (1 - m) / (2 * (1 - q))]
lemma arcWeights_pos {q m : ℝ} (hqm : q < m) (hm : m < 1) (i : Fin 3) :
    0 < arcWeights q m i := by
  have hq : 0 < 1 - q := by linarith
  have hnum : 0 < m - q := sub_pos.mpr hqm
  have hm' : 0 < 1 - m := sub_pos.mpr hm
  fin_cases i
  · exact div_pos hnum hq
  · exact div_pos hm' (mul_pos (by norm_num) hq)
  · exact div_pos hm' (mul_pos (by norm_num) hq)
lemma arcTriangle_barycenter {q m : ℝ} (hq : q ≠ 1) (s : ℝ) :
    columnOperator (fun i => augment (arcTriangle q s i)) (arcWeights q m) = augment ![m, 0] := by
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  ext i
  fin_cases i <;> simp [columnOperator, arcTriangle, arcWeights, augment, Fin.sum_univ_three] <;>
    field_simp [hd] <;> ring
lemma arcTriangle_invertible {q s : ℝ} (hq : q ≠ 1) (hs : s ≠ 0) :
    (columnOperator (fun i => augment (arcTriangle q s i))).IsInvertible := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (fun i j => augment (arcTriangle q s j) i)
  have hdet : M.det = 2 * s * (1 - q) := by
    rw [Matrix.det_fin_three M]
    simp [M, arcTriangle, augment, Matrix.cons_val_two, Fin.isValue]
    ring
  have hd : M.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (sub_ne_zero.mpr (Ne.symm hq))
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have heval (x : Moments) : M.mulVec x = columnOperator (fun i => augment (arcTriangle q s i)) x := by
    ext i
    simp [M, Matrix.mulVec, dotProduct, columnOperator, mul_comm]
  have hi : Function.Injective (columnOperator (fun i => augment (arcTriangle q s i))) := by
    intro x y h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    simpa only [heval] using h
  have hsurj := LinearMap.surjective_of_injective
    (f := (columnOperator (fun i => augment (arcTriangle q s i))).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hsurj⟩).toContinuousLinearEquiv, rfl⟩
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.LoopDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem positive_density_near_of_arc_coverage
    {p : B → ℝ → Plane} {c : B → Plane}
    (hp : ContDiff ℝ ∞ (fun z : B × ℝ => p z.1 z.2)) (hc : ContDiff ℝ ∞ c)
    {b₀ : B} {m A : ℝ} (hc₀ : c b₀ = ![m, 0]) (hm : -1 < m) (hm1 : m < 1)
    (hA : Real.arccos m < A)
    (hcover : ∀ β ∈ Ioo (-A) A,
      ∃ t ∈ Ioo (0 : ℝ) 1, p b₀ t = ![Real.cos β, Real.sin β]) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ) ∧
      (∀ b ∈ U, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      ∀ b ∈ U, (∫ t in 0..1, ρ (b, t) • augment (p b t)) = augment (c b) := by
  let β := (Real.arccos m + min A Real.pi) / 2
  have hmin : Real.arccos m < min A Real.pi :=
    lt_min hA (Real.arccos_lt_pi.mpr hm)
  have hβlo : Real.arccos m < β := by dsimp [β]; linarith
  have hβhi : β < min A Real.pi := by dsimp [β]; linarith
  have hβpos : 0 < β := lt_of_le_of_lt (Real.arccos_nonneg m) hβlo
  have hβA : β < A := lt_of_lt_of_le hβhi (min_le_left _ _)
  have hβπ : β < Real.pi := lt_of_lt_of_le hβhi (min_le_right _ _)
  have hcos : Real.cos β < m := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg m) hβπ.le hβlo
    rwa [Real.cos_arccos hm.le hm1.le] at hh
  have hAp : 0 < A := lt_trans hβpos hβA
  obtain ⟨t₀, ht₀, hp₀⟩ := hcover 0 (by constructor <;> linarith)
  obtain ⟨t₁, ht₁, hp₁⟩ := hcover β ⟨by linarith, hβA⟩
  obtain ⟨t₂, ht₂, hp₂⟩ := hcover (-β) ⟨by linarith, by linarith⟩
  let t : Fin 3 → ℝ := ![t₀, t₁, t₂]
  have ht (i : Fin 3) : t i ∈ Ioo (0 : ℝ) 1 := by
    fin_cases i
    · exact ht₀
    · exact ht₁
    · exact ht₂
  have hpt (i : Fin 3) : p b₀ (t i) = arcTriangle (Real.cos β) (Real.sin β) i := by
    fin_cases i
    · simpa [t, arcTriangle] using hp₀
    · exact hp₁
    · simpa [t, arcTriangle, Real.cos_neg, Real.sin_neg] using hp₂
  have hcols : (fun i => augment (p b₀ (t i))) =
      fun i => augment (arcTriangle (Real.cos β) (Real.sin β) i) := by
    funext i
    rw [hpt]
  have hq : Real.cos β ≠ 1 := ne_of_lt (lt_trans hcos hm1)
  have hM : (columnOperator (fun i => augment (p b₀ (t i)))).IsInvertible := by
    rw [hcols]
    exact arcTriangle_invertible hq (Real.sin_pos_of_pos_of_lt_pi hβpos hβπ).ne'
  have hbary : columnOperator (fun i => augment (p b₀ (t i)))
      (arcWeights (Real.cos β) m) = augment (c b₀) := by
    rw [hcols, arcTriangle_barycenter hq, hc₀]
  have hpcont : Continuous (p b₀) := hp.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ, hψ, hper, hn, _hmass, ε, hε, hMψ, hw⟩ :=
    select_positive_moment_bumps hpcont ht hM (arcWeights_pos hcos hm1) hbary
  exact exists_positive_density_near hp hc hψ hn hper hε hMψ hw
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def blendedPath (a A s h t : ℝ) : LoopDensity.Plane :=
  ![Real.cos (blendedAngle a A s h (2 * Real.pi * t)),
    Real.sin (blendedAngle a A s h (2 * Real.pi * t))]
lemma blendedPath_periodic (a A s h : ℝ) : Function.Periodic (blendedPath a A s h) 1 := by
  intro t
  simp [blendedPath, blendedAngle, baseAngle, mul_add, Real.cos_add_two_pi]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma blendedPath_smooth {a A s h : B → ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun z : B × ℝ => blendedPath (a z.1) (A z.1) (s z.1) (h z.1) z.2) := by
  have hangle : ContDiff ℝ ∞ (fun z : B × ℝ =>
      blendedAngle (a z.1) (A z.1) (s z.1) (h z.1) (2 * Real.pi * z.2)) := by
    have hb : ContDiff ℝ ∞ (fun z : B × ℝ => baseAngle (a z.1) (2 * Real.pi * z.2)) :=
      baseAngle_smooth.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    exact ((hh.comp contDiff_fst).add
      ((contDiff_const.sub (hs.comp contDiff_fst)).mul hb)).add
        ((hs.comp contDiff_fst).mul ((hA.comp contDiff_fst).mul
          (contDiff_const.mul contDiff_snd).cos))
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hangle.cos
  · exact hangle.sin
lemma blendedPath_covers {a A s β : ℝ}
    (hβ : β ∈ Ioo (-((1 - s) * (2 * Real.arctan a) + s * A))
      ((1 - s) * (2 * Real.arctan a) + s * A)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, blendedPath a A s 0 t = ![Real.cos β, Real.sin β] := by
  have hf : Continuous (blendedAngle a A s 0) := by
    unfold blendedAngle baseAngle
    fun_prop
  have hmem : β ∈ Icc (blendedAngle a A s 0 Real.pi) (blendedAngle a A s 0 0) := by
    rw [blendedAngle_pi, blendedAngle_zero]
    simpa only [zero_add, zero_sub] using ⟨hβ.1.le, hβ.2.le⟩
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' Real.pi_pos.le hf.continuousOn hmem
  have hu0 : 0 < u := by
    by_contra hn
    have hz : u = 0 := le_antisymm (le_of_not_gt hn) hu.1
    rw [hz, blendedAngle_zero, zero_add] at heq
    linarith [hβ.2]
  have huπ : u < Real.pi := by
    by_contra hn
    have hz : u = Real.pi := le_antisymm hu.2 (le_of_not_gt hn)
    rw [hz, blendedAngle_pi, zero_sub] at heq
    linarith [hβ.1]
  refine ⟨u / (2 * Real.pi), ⟨div_pos hu0 (by positivity), ?_⟩, ?_⟩
  · apply (div_lt_one (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Real.pi_pos]
  · have hsimp : 2 * Real.pi * (u / (2 * Real.pi)) = u := by field_simp
    simp only [blendedPath, hsimp, heq]
lemma collar_mean_arc_margin {a : ℝ} (ha : 0 < a) :
    Real.arccos ((1 - a ^ 2 / 2) / (1 + a ^ 2 / 2)) < 2 * Real.arctan a := by
  have hd : 0 < 1 + a ^ 2 := by positivity
  have hd' : 0 < 1 + a ^ 2 / 2 := by positivity
  have hsq : 0 < a ^ 2 := sq_pos_of_pos ha
  have hcos : Real.cos (2 * Real.arctan a) = (1 - a ^ 2) / (1 + a ^ 2) := by
    simpa [baseAngle, arcX] using cos_baseAngle a 0
  have hlt : (1 - a ^ 2) / (1 + a ^ 2) < (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2) := by
    apply (div_lt_div_iff₀ hd hd').mpr
    nlinarith
  have hangle0 : 0 ≤ 2 * Real.arctan a := by
    have := Real.arctan_pos.mpr ha
    positivity
  have hangleπ : 2 * Real.arctan a ≤ Real.pi := by
    have := Real.arctan_lt_pi_div_two a
    linarith
  have hm1 : (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2) ≤ 1 := by
    apply (div_le_one hd').mpr
    linarith
  have hleft : -1 ≤ Real.cos (2 * Real.arctan a) := Real.neg_one_le_cos _
  have hh := Real.arccos_lt_arccos hleft (hcos ▸ hlt) hm1
  rwa [Real.arccos_cos hangle0 hangleπ] at hh
theorem blended_positive_density_near [FiniteDimensional ℝ B]
    {a A s h : B → ℝ} {c : B → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) (hc : ContDiff ℝ ∞ c)
    {b₀ : B} (ha₀ : 0 < a b₀) (hA₀ : 2 * Real.arctan (a b₀) ≤ A b₀)
    (hs₀ : s b₀ ∈ Icc (0 : ℝ) 1) (hh₀ : h b₀ = 0)
    (hc₀ : c b₀ = ![(1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2), 0]) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ) ∧
      (∀ b ∈ U, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      ∀ b ∈ U, (∫ t in 0..1, ρ (b, t) •
        LoopDensity.augment (blendedPath (a b) (A b) (s b) (h b) t)) = LoopDensity.augment (c b) := by
  have hd : 0 < 1 + a b₀ ^ 2 / 2 := by positivity
  have hsq : 0 < a b₀ ^ 2 := sq_pos_of_pos ha₀
  have hml : -1 < (1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2) := by
    apply (lt_div_iff₀ hd).mpr
    linarith
  have hmu : (1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2) < 1 := by
    apply (div_lt_one hd).mpr
    linarith
  have hamplitude : 2 * Real.arctan (a b₀) ≤
      (1 - s b₀) * (2 * Real.arctan (a b₀)) + s b₀ * A b₀ := by
    nlinarith [mul_nonneg hs₀.1 (sub_nonneg.mpr hA₀)]
  apply LoopDensity.positive_density_near_of_arc_coverage (blendedPath_smooth ha hA hs hh)
    hc hc₀ hml hmu (lt_of_lt_of_le (collar_mean_arc_margin ha₀) hamplitude)
  intro β hβ
  rw [hh₀]
  exact blendedPath_covers hβ
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open CovarianceCorrector SmoothPeriodicCalculus
public def unitX (a t : ℝ) : ℝ := reparamX a (2 * Real.pi * t)
public def unitY (a t : ℝ) : ℝ := reparamY a (2 * Real.pi * t)
lemma unitX_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => unitX z.1 z.2) :=
  reparamX_smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma unitY_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => unitY z.1 z.2) :=
  reparamY_smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma unitX_periodic (a : ℝ) : Function.Periodic (unitX a) 1 := by
  intro t
  unfold unitX
  rw [mul_add, mul_one]
  exact reparamX_periodic a _
lemma unitY_periodic (a : ℝ) : Function.Periodic (unitY a) 1 := by
  intro t
  unfold unitY
  rw [mul_add, mul_one]
  exact reparamY_periodic a _
public def loopX (a : ℝ) : C(Period, ℝ) :=
  bundle (unitX a) (unitX_periodic a)
    ((unitX_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous)
public def loopY (a : ℝ) : C(Period, ℝ) :=
  bundle (unitY a) (unitY_periodic a)
    ((unitY_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous)
@[simp] lemma loopX_apply (a t : ℝ) : loopX a (t : Period) = unitX a t := rfl
@[simp] lemma loopY_apply (a t : ℝ) : loopY a (t : Period) = unitY a t := rfl
lemma integral_rescale (f : ℝ → ℝ) :
    (∫ t in 0..1, f (2 * Real.pi * t)) = circleMean f := by
  rw [intervalIntegral.integral_comp_mul_left f (by positivity)]
  simp only [mul_zero, mul_one, smul_eq_mul, circleMean]
lemma average_loopX (a : ℝ) :
    average (loopX a) = (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2) := by
  rw [average, ← PeriodicPrimitive.integral_lift_eq_haar]
  change (∫ t in 0..1, reparamX a (2 * Real.pi * t)) = _
  rw [integral_rescale, mean_reparamX]
lemma average_loopY (a : ℝ) : average (loopY a) = 0 := by
  rw [average, ← PeriodicPrimitive.integral_lift_eq_haar]
  change (∫ t in 0..1, reparamY a (2 * Real.pi * t)) = _
  rw [integral_rescale, mean_reparamY]
lemma average_calibrated_loopX {R v a : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hquad : R ^ 2 = v ^ 2 + a ^ 2) :
    average (loopX (amplitude R v a)) = v / R := by
  rw [average_loopX, ← mean_density_arcX]
  exact calibrated_mean hR hv hquad
lemma loop_unit (a : ℝ) (t : Period) : loopX a t ^ 2 + loopY a t ^ 2 = 1 := by
  induction t using QuotientAddGroup.induction_on
  exact reparam_unit a _
@[simp] lemma loopX_zero (t : Period) : loopX 0 t = 1 := by
  induction t using QuotientAddGroup.induction_on
  exact reparamX_zero _
@[simp] lemma loopY_zero (t : Period) : loopY 0 t = 0 := by
  induction t using QuotientAddGroup.induction_on
  exact reparamY_zero _
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def unitDensity (a t : ℝ) : ℝ := density a (2 * Real.pi * t)
lemma unitDensity_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => unitDensity z.1 z.2) :=
  density_smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma unitDensity_pos (a t : ℝ) : 0 < unitDensity a t := density_pos a _
lemma unitDensity_periodic (a : ℝ) : Function.Periodic (unitDensity a) 1 := by
  intro t
  unfold unitDensity
  rw [mul_add, mul_one]
  exact density_periodic a _
@[simp] lemma unitDensity_zero (t : ℝ) : unitDensity 0 t = 1 := density_zero _
lemma blendedPath_collar (a A t : ℝ) :
    blendedPath a A 0 0 t = ![arcX a (2 * Real.pi * t), arcY a (2 * Real.pi * t)] := by
  simp [blendedPath, blendedAngle, cos_baseAngle, sin_baseAngle]
lemma collar_density_moments (a A : ℝ) :
    (∫ t in 0..1, unitDensity a t • LoopDensity.augment (blendedPath a A 0 0 t)) =
      LoopDensity.augment ![(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2), 0] := by
  let f : ℝ → LoopDensity.Moments := fun t =>
    unitDensity a t • LoopDensity.augment (blendedPath a A 0 0 t)
  have hp : Continuous (blendedPath a A 0 0) := by
    have hang : Continuous (blendedAngle a A 0 0) := by
      unfold blendedAngle baseAngle
      fun_prop
    have hscaled : Continuous (fun t : ℝ => blendedAngle a A 0 0 (2 * Real.pi * t)) :=
      hang.comp (continuous_const.mul continuous_id)
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp hscaled
    · exact Real.continuous_sin.comp hscaled
  have hρ : Continuous (unitDensity a) :=
    unitDensity_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous f :=
    hρ.smul (LoopDensity.augment_continuous.comp hp)
  have heval (i : Fin 3) : (∫ t in 0..1, f t) i = ∫ t in 0..1, f t i :=
    ((ContinuousLinearMap.proj i : LoopDensity.Moments →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 1)).symm
  change (∫ t in 0..1, f t) = _
  ext i
  rw [heval]
  fin_cases i
  · change (∫ t in 0..1, unitDensity a t * 1) = 1
    simp only [mul_one, unitDensity]
    rw [integral_rescale, mean_density]
  · change (∫ t in 0..1, unitDensity a t * (blendedPath a A 0 0 t) 0) = _
    simp only [blendedPath_collar, Matrix.cons_val_zero, unitDensity]
    exact (integral_rescale (fun u => density a u * arcX a u)).trans (mean_density_arcX a)
  · change (∫ t in 0..1, unitDensity a t * (blendedPath a A 0 0 t) 1) = 0
    simp only [blendedPath_collar, Matrix.cons_val_one, Matrix.cons_val_zero, unitDensity]
    exact (integral_rescale (fun u => density a u * arcY a u)).trans (mean_density_arcY a)
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem blended_density_near_interior
    {a A s h : B → ℝ} {c : B → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) (hc : ContDiff ℝ ∞ c)
    {b₀ : B} (hs₀ : s b₀ = 1) (hA₀ : Real.pi + |h b₀| < A b₀)
    (hc₀ : c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ) ∧
      (∀ b ∈ U, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      ∀ b ∈ U, (∫ t in 0..1, ρ (b, t) •
        LoopDensity.augment (blendedPath (a b) (A b) (s b) (h b) t)) = LoopDensity.augment (c b) := by
  apply LoopDensity.positive_density_near_of_circle_coverage
    (blendedPath_smooth ha hA hs hh) hc hc₀
  intro e he
  obtain ⟨t, ht, hpt⟩ := LoopDensity.interiorPath_covers hA₀ he
  exact ⟨t, ht, by simpa [blendedPath, blendedAngle, hs₀, LoopDensity.interiorPath] using hpt⟩
theorem blended_density_compact
    {a A s h : B → ℝ} {c : B → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) (hc : ContDiff ℝ ∞ c)
    {U C K : Set B} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U) (hK : IsCompact K)
    (hcollar : ∀ b ∈ U, s b = 0 ∧ h b = 0 ∧
      c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0])
    (hrest : ∀ b ∈ K \ U,
      (0 < a b ∧ 2 * Real.arctan (a b) ≤ A b ∧ s b ∈ Icc (0 : ℝ) 1 ∧ h b = 0 ∧
        c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0]) ∨
      (s b = 1 ∧ Real.pi + |h b| < A b ∧ c b 0 ^ 2 + c b 1 ^ 2 < 1)) :
    ∃ V : Set B, IsOpen V ∧ K ⊆ V ∧ ∃ ρ : B × ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (V ×ˢ univ) ∧
      (∀ b ∈ V, ∀ t, 0 < ρ (b, t)) ∧
      (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
      (∀ b ∈ V, (∫ t in 0..1, ρ (b, t) •
        LoopDensity.augment (blendedPath (a b) (A b) (s b) (h b) t)) = LoopDensity.augment (c b)) ∧
      ∀ b ∈ V ∩ C, ∀ t, ρ (b, t) = unitDensity (a b) t := by
  apply LoopDensity.positive_density_compact_preserving (blendedPath_smooth ha hA hs hh)
    hU hC hCU hK (fun z => unitDensity (a z.1) z.2)
  · exact (unitDensity_smooth.comp ((ha.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  · intro b _ t
    exact unitDensity_pos _ _
  · intro b
    exact unitDensity_periodic (a b)
  · intro b hb
    obtain ⟨hsb, hhb, hcb⟩ := hcollar b hb
    simp only [hsb, hhb, hcb]
    exact collar_density_moments _ _
  · intro b hb
    rcases hrest b hb with ht | hi
    · exact blended_positive_density_near ha hA hs hh hc ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
    · exact blended_density_near_interior ha hA hs hh hc hi.1 hi.2.1 hi.2.2
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem shifted_density_compact {a A s : B → ℝ} {c : B → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    {K : Set B} (hK : IsCompact K)
    (hshape : ∀ b ∈ K,
      (0 < a b ∧ 2 * Real.arctan (a b) ≤ A b ∧ s b ∈ Icc (0 : ℝ) 1 ∧
        c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0]) ∨
      (s b = 1 ∧ Real.pi < A b ∧ c b 0 ^ 2 + c b 1 ^ 2 < 1)) :
    ∃ W : Set B, IsOpen W ∧ K ⊆ W ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ ρ : (B × ℝ) × ℝ → ℝ,
        ContDiffOn ℝ ∞ ρ ((W ×ˢ Metric.ball (0 : ℝ) ε) ×ˢ univ) ∧
        (∀ b ∈ W, ∀ h, |h| < ε → ∀ t, 0 < ρ ((b, h), t)) ∧
        (∀ b h, Function.Periodic (fun t => ρ ((b, h), t)) 1) ∧
        ∀ b ∈ W, ∀ h, |h| < ε →
          (∫ t in 0..1, ρ ((b, h), t) •
            LoopDensity.augment (blendedPath (a b) (A b) (s b) h t)) =
              LoopDensity.augment (c b) := by
  classical
  let a' : B × ℝ → ℝ := fun p => a p.1
  let A' : B × ℝ → ℝ := fun p => A p.1
  let s' : B × ℝ → ℝ := fun p => s p.1
  let c' : B × ℝ → LoopDensity.Plane := fun p => c p.1
  have ha' : ContDiff ℝ ∞ a' := ha.comp contDiff_fst
  have hA' : ContDiff ℝ ∞ A' := hA.comp contDiff_fst
  have hs' : ContDiff ℝ ∞ s' := hs.comp contDiff_fst
  have hc' : ContDiff ℝ ∞ c' := hc.comp contDiff_fst
  let J := {p : B × ℝ // p ∈ K ×ˢ ({0} : Set ℝ)}
  have hlocal (p : J) : ∃ V : Set (B × ℝ), IsOpen V ∧ p.val ∈ V ∧
      ∃ ρ : (B × ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ ρ (V ×ˢ univ) ∧
        (∀ b ∈ V, ∀ t, 0 < ρ (b, t)) ∧
        (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
        ∀ b ∈ V, (∫ t in 0..1, ρ (b, t) • LoopDensity.augment
          (blendedPath (a' b) (A' b) (s' b) b.2 t)) = LoopDensity.augment (c' b) := by
    have hp0 : p.val.2 = 0 := p.property.2
    rcases hshape p.val.1 p.property.1 with ht | hi
    · exact blended_positive_density_near ha' hA' hs' contDiff_snd hc'
        ht.1 ht.2.1 ht.2.2.1 hp0 ht.2.2.2
    · apply blended_density_near_interior ha' hA' hs' contDiff_snd hc' hi.1 _ hi.2.2
      simpa only [hp0, abs_zero, add_zero] using hi.2.1
  choose V hV hpV ρ hρ hpos hper hmom using hlocal
  have hcover : K ×ˢ ({0} : Set ℝ) ⊆ ⋃ p : J, V p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpV ⟨p, hp⟩⟩
  obtain ⟨U, hU, hKU, σ, hσ, hσpos, hσper, hσmom, _⟩ :=
    LoopDensity.compact_patch_densities
      (blendedPath_smooth ha' hA' hs' contDiff_snd) V hV ρ hρ hpos hper hmom
      (hK.prod isCompact_singleton) hcover
  obtain ⟨W, Z, hW, hZ, hKW, h0Z, hWZ⟩ :=
    generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨ε, hε, hεZ⟩ := Metric.isOpen_iff.mp hZ 0 (h0Z (mem_singleton 0))
  have htube : W ×ˢ Metric.ball (0 : ℝ) ε ⊆ U :=
    (prod_mono Subset.rfl hεZ).trans hWZ
  refine ⟨W, hW, hKW, ε, hε, σ, hσ.mono (prod_mono htube Subset.rfl), ?_, ?_, ?_⟩
  · intro b hb h hh t
    exact hσpos (b, h) (htube ⟨hb, by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh⟩) t
  · intro b h
    exact hσper (b, h)
  · intro b hb h hh
    exact hσmom (b, h) (htube ⟨hb, by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh⟩)
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem small_shift_density {a A s : B → ℝ} {c : B → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    {K : Set B} (hK : IsCompact K)
    (hshape : ∀ b ∈ K,
      (0 < a b ∧ 2 * Real.arctan (a b) ≤ A b ∧ s b ∈ Icc (0 : ℝ) 1 ∧
        c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0]) ∨
      (s b = 1 ∧ Real.pi < A b ∧ c b 0 ^ 2 + c b 1 ^ 2 < 1)) :
    ∃ W : Set B, IsOpen W ∧ K ⊆ W ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ h : B → ℝ, ContDiff ℝ ∞ h → (∀ b, |h b| < ε) →
        ∃ σ : B × ℝ → ℝ, ContDiffOn ℝ ∞ σ (W ×ˢ univ) ∧
          (∀ b ∈ W, ∀ t, 0 < σ (b, t)) ∧
          (∀ b, Function.Periodic (fun t => σ (b, t)) 1) ∧
          (∀ b ∈ W, (∫ t in 0..1, σ (b, t)) = 1) ∧
          ∀ b ∈ W, (∫ t in 0..1, σ (b, t) •
            blendedPath (a b) (A b) (s b) (h b) t) = c b := by
  obtain ⟨W, hW, hKW, ε, hε, ρ, hρ, hpos, hper, hmom⟩ :=
    shifted_density_compact ha hA hs hc hK hshape
  refine ⟨W, hW, hKW, ε, hε, ?_⟩
  intro h hh hsmall
  let σ : B × ℝ → ℝ := fun z => ρ ((z.1, h z.1), z.2)
  have hσ : ContDiffOn ℝ ∞ σ (W ×ˢ univ) := by
    apply hρ.comp
      (((contDiff_fst.prodMk (hh.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn)
    intro z hz
    exact ⟨⟨hz.1, by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Function.comp_apply] using hsmall z.1⟩, hz.2⟩
  have hσpos (b : B) (hb : b ∈ W) (t : ℝ) : 0 < σ (b, t) :=
    hpos b hb (h b) (hsmall b) t
  have hσmom (b : B) (hb : b ∈ W) :
      (∫ t in 0..1, σ (b, t) •
        LoopDensity.augment (blendedPath (a b) (A b) (s b) (h b) t)) =
          LoopDensity.augment (c b) := hmom b hb (h b) (hsmall b)
  have hσboth (b : B) (hb : b ∈ W) := LoopDensity.mass_and_mean
    (LocalPeriodicCalculus.smooth_slice hW hσ hb).continuous
    ((blendedPath_smooth ha hA hs hh).continuous.comp
      (continuous_const.prodMk continuous_id)) (hσmom b hb)
  exact ⟨σ, hσ, hσpos, (fun b => hper b (h b)),
    (fun b hb => (hσboth b hb).1), (fun b hb => (hσboth b hb).2)⟩
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.TransverseSmallFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma supported_quotient_smooth {χ d : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hd : ContDiff ℝ ∞ d)
    (hne : ∀ x ∈ tsupport χ, d x ≠ 0) :
    ContDiff ℝ ∞ (fun x => χ x / d x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.div hd.contDiffAt (hne x hx)
  · have hz : χ =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hx
    have he : (fun y => χ y / d y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hz] with y hy
      rw [hy, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
omit [NormedSpace ℝ E] in
lemma supported_quotient_support (χ d : E → ℝ) :
    tsupport (fun x => χ x / d x) ⊆ tsupport χ := by
  simpa only [div_eq_mul_inv] using
    (tsupport_mul_subset_left (f := χ) (g := fun x => (d x)⁻¹))
omit [NormedSpace ℝ E] in
lemma supported_quotient_compact {χ d : E → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun x => χ x / d x) := by
  exact hχ.of_isClosed_subset (isClosed_tsupport _) (supported_quotient_support χ d)
omit [NormedSpace ℝ E] in
lemma supported_quotient_cancel {χ d : E → ℝ}
    (hne : ∀ x ∈ tsupport χ, d x ≠ 0) (x : E) : (χ x / d x) * d x = χ x := by
  by_cases hd : d x = 0
  · have hx : x ∉ tsupport χ := fun h => hne x h hd
    rw [image_eq_zero_of_notMem_tsupport hx, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ hd
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff
namespace ClosedSurfaceR4.TransverseSmallFunction
public def cutoff : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
lemma cutoff_zero : cutoff 0 = 1 :=
  cutoff.one_of_mem_closedBall (mem_closedBall_self cutoff.rIn_pos.le)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def correction (f g : E → ℝ) (δ : ℝ) (x : E) : ℝ :=
  f x * g x * cutoff (f x / δ)
lemma correction_smooth {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (δ : ℝ) :
    ContDiff ℝ ∞ (correction f g δ) :=
  (hf.mul hg).mul (cutoff.contDiff.comp (hf.div_const δ))
lemma correction_hasFDerivAt {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hf0 : f x = 0) (δ : ℝ) :
    HasFDerivAt (correction f g δ) (g x • fderiv ℝ f x) x := by
  have hcd : Differentiable ℝ (cutoff : ℝ → ℝ) :=
    (cutoff.contDiff : ContDiff ℝ ∞ (cutoff : ℝ → ℝ)).differentiable (by simp)
  have hdiv : DifferentiableAt ℝ (fun y => f y / δ) x := by
    simpa only [div_eq_mul_inv] using hf.mul_const δ⁻¹
  have hc : DifferentiableAt ℝ (fun y => cutoff (f y / δ)) x :=
    DifferentiableAt.comp x (g := (cutoff : ℝ → ℝ)) (f := fun y => f y / δ)
      (hcd (f x / δ)) hdiv
  have hd := (hf.hasFDerivAt.mul hg.hasFDerivAt).mul hc.hasFDerivAt
  convert! hd using 1
  simp only [Pi.mul_apply, hf0, zero_div, cutoff_zero, zero_mul, zero_smul, zero_add, one_smul]
lemma correction_derivative {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hf0 : f x = 0)
    (δ : ℝ) (v : E) :
    fderiv ℝ (correction f g δ) x v = g x * fderiv ℝ f x v := by
  rw [(correction_hasFDerivAt hf hg hf0 δ).fderiv]
  rfl
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma correction_abs_le {f g : E → ℝ} {δ G : ℝ} (hδ : 0 < δ) (hG : 0 ≤ G)
    (hg : ∀ x, |g x| ≤ G) (x : E) : |correction f g δ x| ≤ δ * G := by
  by_cases hz : cutoff (f x / δ) = 0
  · simp only [correction, hz, mul_zero, abs_zero]
    exact mul_nonneg hδ.le hG
  have hmem : f x / δ ∈ ball (0 : ℝ) cutoff.rOut := by
    rw [← cutoff.support_eq]
    exact hz
  have hr : |f x / δ| < 1 := by
    change dist (f x / δ) 0 < 1 at hmem
    simpa only [Real.dist_eq, sub_zero] using hmem
  have hf : |f x| ≤ δ := by
    rw [abs_div, abs_of_pos hδ] at hr
    exact ((div_lt_one hδ).mp hr).le
  have hc : |cutoff (f x / δ)| ≤ 1 := by
    rw [abs_of_nonneg cutoff.nonneg]
    exact cutoff.le_one
  calc
    |correction f g δ x| = |f x| * |g x| * |cutoff (f x / δ)| := by
      simp only [correction, abs_mul]
    _ ≤ δ * G * 1 := mul_le_mul (mul_le_mul hf (hg x) (abs_nonneg _) hδ.le)
      hc (abs_nonneg _) (mul_nonneg hδ.le hG)
    _ = δ * G := mul_one _
omit [NormedSpace ℝ E] in
lemma correction_support (f g : E → ℝ) (δ : ℝ) :
    tsupport (correction f g δ) ⊆ tsupport g := by
  change tsupport ((f * g) * (fun x => cutoff (f x / δ))) ⊆ tsupport g
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_right
omit [NormedSpace ℝ E] in
lemma correction_compactSupport (f : E → ℝ) {g : E → ℝ} (hg : HasCompactSupport g) (δ : ℝ) :
    HasCompactSupport (correction f g δ) := by
  change HasCompactSupport ((f * g) * (fun x => cutoff (f x / δ)))
  exact hg.mul_left.mul_right
theorem exists_small_correction {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {G ε : ℝ} (hG : 0 ≤ G) (hgb : ∀ x, |g x| ≤ G) (hε : 0 < ε) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ tsupport H ⊆ tsupport g ∧
      (∀ x, |H x| < ε) ∧
      ∀ x, f x = 0 → fderiv ℝ H x = g x • fderiv ℝ f x := by
  let δ := ε / (G + 1)
  have hden : 0 < G + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hδG : δ * G < ε := by
    change ε / (G + 1) * G < ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  refine ⟨correction f g δ, correction_smooth hf hg δ, correction_support f g δ,
    (fun x => lt_of_le_of_lt (correction_abs_le hδ hG hgb x) hδG), ?_⟩
  intro x hx
  exact (correction_hasFDerivAt (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x) hx δ).fderiv
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.TransverseSmallFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]
theorem finite_small_correction {f g : ι → E → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgc : ∀ i, HasCompactSupport (g i)) {K : Set E}
    (hz : ∀ i x, x ∈ K → x ∈ tsupport (g i) → f i x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      tsupport H ⊆ ⋃ i, tsupport (g i) ∧ (∀ x, |H x| < ε) ∧
      ∀ x ∈ K, fderiv ℝ H x = ∑ i, g i x • fderiv ℝ (f i) x := by
  classical
  let e := ε / ((Fintype.card ι : ℝ) + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have he : 0 < e := div_pos hε hden
  have hbound (i : ι) : ∃ G : ℝ, 0 ≤ G ∧ ∀ x, |g i x| ≤ G := by
    obtain ⟨A, hA⟩ := (hg i).continuous.bounded_above_of_compact_support (hgc i)
    refine ⟨max 0 A, le_max_left _ _, ?_⟩
    intro x
    have hx : |g i x| ≤ A := by simpa only [Real.norm_eq_abs] using hA x
    exact hx.trans (le_max_right _ _)
  choose G hG hb using hbound
  choose H hH hHs hHe hHd using fun i => exists_small_correction (hf i) (hg i) (hG i) (hb i) he
  let F : E → ℝ := fun x => ∑ i, H i x
  have hFs : tsupport F ⊆ ⋃ i, tsupport (g i) := by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hn (i : ι) : x ∉ tsupport (H i) := by
        intro hh
        exact hnot (mem_iUnion.mpr ⟨i, hHs i hh⟩)
      have hFx : F x = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport (hn i)
      exact hx hFx
    · exact isClosed_iUnion_of_finite (fun i => isClosed_tsupport (g i))
  have hFc : HasCompactSupport F :=
    (isCompact_iUnion fun i => hgc i).of_isClosed_subset (isClosed_tsupport F) hFs
  refine ⟨F, ContDiff.sum (fun i _ => hH i), hFc, hFs, ?_, ?_⟩
  · intro x
    have hsum : |F x| ≤ (Fintype.card ι : ℝ) * e := by
      calc
        |F x| ≤ ∑ i, |H i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, e := Finset.sum_le_sum (fun i _ => (hHe i x).le)
        _ = (Fintype.card ι : ℝ) * e := by simp
    apply lt_of_le_of_lt hsum
    change (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  · intro x hx
    change fderiv ℝ (fun y => ∑ i, H i y) x = _
    rw [fderiv_fun_sum (fun i _ => (hH i).differentiable (by simp) x)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hgi : x ∈ tsupport (g i)
    · exact hHd i x (hz i x hx hgi)
    · have hHi : x ∉ tsupport (H i) := fun hh => hgi (hHs i hh)
      rw [fderiv_of_notMem_tsupport ℝ hHi, image_eq_zero_of_notMem_tsupport hgi, zero_smul]
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.TransverseSmallFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]
theorem exists_prescribed_transverse_derivative
    {f χ : ι → E → ℝ} {T : E → ℝ} {K : Set E} (v : E)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (hT : ContDiff ℝ ∞ T)
    (hden : ∀ i x, x ∈ tsupport (χ i) → fderiv ℝ (f i) x v ≠ 0)
    (hzero : ∀ i x, x ∈ K → x ∈ tsupport (χ i) → f i x = 0)
    (hpartition : ∀ x ∈ K, T x ≠ 0 → (∑ i, χ i x) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      tsupport H ⊆ ⋃ i, tsupport (χ i) ∧ (∀ x, |H x| < ε) ∧
      ∀ x ∈ K, fderiv ℝ H x v = T x := by
  let d : ι → E → ℝ := fun i x => fderiv ℝ (f i) x v
  let g : ι → E → ℝ := fun i x => (χ i x * T x) / d i x
  have hd (i : ι) : ContDiff ℝ ∞ (d i) :=
    ((hf i).fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp (i : ι) : tsupport (g i) ⊆ tsupport (χ i) := by
    exact (supported_quotient_support (fun x => χ i x * T x) (d i)).trans
      tsupport_mul_subset_left
  have hg (i : ι) : ContDiff ℝ ∞ (g i) := by
    apply supported_quotient_smooth ((hχ i).mul hT) (hd i)
    intro x hx
    exact hden i x (tsupport_mul_subset_left hx)
  have hgc (i : ι) : HasCompactSupport (g i) :=
    supported_quotient_compact (hχc i |>.mul_right)
  have hcoef (i : ι) (x : E) : g i x * d i x = χ i x * T x := by
    exact supported_quotient_cancel (χ := fun y => χ i y * T y) (d := d i)
      (fun y hy => hden i y (tsupport_mul_subset_left hy)) x
  obtain ⟨H, hH, hHc, hHs, hHsmall, hHd⟩ := finite_small_correction hf hg hgc
    (fun i x hx hs => hzero i x hx (hsupp i hs)) hε
  refine ⟨H, hH, hHc, hHs.trans (iUnion_mono hsupp), hHsmall, ?_⟩
  intro x hx
  rw [hHd x hx]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  change (∑ i, g i x * d i x) = T x
  simp_rw [hcoef]
  rw [← Finset.sum_mul]
  by_cases hTx : T x = 0
  · simp [hTx]
  · rw [hpartition x hx hTx, one_mul]
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.TransverseSmallFunction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem compact_transverse_correction {K O : Set E} {T : E → ℝ} (v : E)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hT : ContDiff ℝ ∞ T)
    (hlocal : ∀ p ∈ K ∩ tsupport T, ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ K ∩ U, f x = 0) ∧
        ∀ x ∈ U, fderiv ℝ f x v ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ O ∧
      (∀ x, |H x| < ε) ∧ ∀ x ∈ K, fderiv ℝ H x v = T x := by
  classical
  let I := {p : E // p ∈ K ∩ tsupport T}
  have hl (p : I) := hlocal p.val p.property
  choose U hU hpU f hf hzero hden using hl
  let W : I → Set E := fun p => (U p ∩ O) ∩ Metric.ball p.val 1
  have hW (p : I) : IsOpen (W p) := ((hU p).inter hO).inter Metric.isOpen_ball
  have hpW (p : I) : p.val ∈ W p :=
    ⟨⟨hpU p, hKO p.property.1⟩, Metric.mem_ball_self zero_lt_one⟩
  have hcover : K ∩ tsupport T ⊆ ⋃ p : I, W p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩
  have hC : IsCompact (K ∩ tsupport T) := hK.inter_right (isClosed_tsupport T)
  obtain ⟨J, hJ⟩ := hC.elim_finite_subcover W hW hcover
  have hcJ : K ∩ tsupport T ⊆ ⋃ p : J, W p.val := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨χ, hχs⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E))
    hC.isClosed (fun p : J => W p.val) (fun p => hW p.val) hcJ
  have hχ (p : J) : ContDiff ℝ ∞ (χ p) := (χ p).contMDiff.contDiff
  have hχc (p : J) : HasCompactSupport (χ p) := by
    apply (isCompact_closedBall p.val.val 1).of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp (hχs p hx).2).le
  obtain ⟨H, hH, hHc, hHs, hHb, hHd⟩ := exists_prescribed_transverse_derivative
    (f := fun p : J => f p.val) (χ := fun p : J => χ p) (K := K) v
    (fun p => hf p.val) hχ hχc hT
    (fun p x hx => hden p.val x (hχs p hx).1.1)
    (fun p x hx hs => hzero p.val x ⟨hx, (hχs p hs).1.1⟩)
    (fun x hx hTx => by
      simpa only [finsum_eq_sum_of_fintype] using
        χ.sum_eq_one ⟨hx, subset_tsupport T (Function.mem_support.mpr hTx)⟩) hε
  refine ⟨H, hH, hHc, ?_, hHb, hHd⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hHs hx)
  exact (hχs p hp).1.2
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.TransverseSmallFunction
public abbrev Base := ℝ × ℝ
public def pointCorrection (p : Base) (φ : ContDiffBump p) (B : ℝ) (x : Base) : ℝ :=
  B * (x.2 - p.2) * φ x
lemma pointCorrection_smooth (p : Base) (φ : ContDiffBump p) (B : ℝ) :
    ContDiff ℝ ∞ (pointCorrection p φ B) :=
  (contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul φ.contDiff
lemma pointCorrection_support (p : Base) (φ : ContDiffBump p) (B : ℝ) :
    tsupport (pointCorrection p φ B) ⊆ closedBall p φ.rOut := by
  rw [← φ.tsupport_eq]
  exact tsupport_mul_subset_right
lemma pointCorrection_compact (p : Base) (φ : ContDiffBump p) (B : ℝ) :
    HasCompactSupport (pointCorrection p φ B) := by
  exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (by rw [φ.tsupport_eq]; exact pointCorrection_support p φ B)
lemma pointCorrection_derivative {p x : Base} (φ : ContDiffBump p) (B : ℝ)
    (hx : x ∈ ball p φ.rIn) :
    fderiv ℝ (pointCorrection p φ B) x (0, 1) = B := by
  have he : pointCorrection p φ B =ᶠ[𝓝 x] (fun y : Base => B * (y.2 - p.2)) := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hx] with y hy
    simp only [pointCorrection, hy, Pi.one_apply, mul_one]
  rw [he.fderiv_eq]
  have hd : HasFDerivAt (fun y : Base => B * (y.2 - p.2))
      (B • (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    (hasFDerivAt_snd.sub_const p.2).const_mul B
  rw [hd.fderiv]
  simp
lemma pointCorrection_abs_le (p : Base) (φ : ContDiffBump p) (B : ℝ) (x : Base) :
    |pointCorrection p φ B x| ≤ |B| * φ.rOut := by
  by_cases hz : φ x = 0
  · simp only [pointCorrection, hz, mul_zero, abs_zero]
    exact mul_nonneg (abs_nonneg _) φ.rOut_pos.le
  have hmem : x ∈ ball p φ.rOut := by
    rw [← φ.support_eq]
    exact hz
  have hdist : dist x p < φ.rOut := hmem
  have hcoord : |x.2 - p.2| ≤ dist x p := by
    simpa only [dist_eq_norm, Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (x - p)
  have hφ : |φ x| ≤ 1 := by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
  calc
    |pointCorrection p φ B x| = |B| * |x.2 - p.2| * |φ x| := by simp only [pointCorrection, abs_mul]
    _ ≤ |B| * φ.rOut * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
      (hcoord.trans hdist.le) (abs_nonneg B)) hφ (abs_nonneg _)
        (mul_nonneg (abs_nonneg B) φ.rOut_pos.le)
    _ = |B| * φ.rOut := mul_one _
theorem exists_special_point_correction {p : Base} {U : Set Base}
    (hU : IsOpen U) (hpU : p ∈ U) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Base → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ U ∧
      (∀ x, |H x| < ε) ∧ ∃ V : Set Base, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ x ∈ V, fderiv ℝ H x (0, 1) = B := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU p hpU
  let δ := min (r / 2) (ε / (|B| + 1))
  have hden : 0 < |B| + 1 := by positivity
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε hden)
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let φ : ContDiffBump p := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hball : closedBall p δ ⊆ U := by
    intro x hx
    exact hrU ((mem_ball).mpr (lt_of_le_of_lt hx hδr))
  have hsmall : |B| * δ < ε := by
    have hb : |B| * (ε / (|B| + 1)) < ε := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg B)) hb
  refine ⟨pointCorrection p φ B, pointCorrection_smooth p φ B,
    pointCorrection_compact p φ B, (pointCorrection_support p φ B).trans hball,
    (fun x => lt_of_le_of_lt (pointCorrection_abs_le p φ B x) hsmall),
    ball p φ.rIn, isOpen_ball, mem_ball_self φ.rIn_pos, ?_, ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall φ.rIn_lt_rOut.le)).trans hball
  · exact fun x hx => pointCorrection_derivative φ B hx
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.TransverseSmallFunction
theorem exists_finite_special_correction {ι : Type*} [Fintype ι]
    (p : ι → Base) (hp : Function.Injective p) {U : Set Base}
    (hU : IsOpen U) (hpU : ∀ i, p i ∈ U) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Base → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ U ∧
      (∀ x, |H x| < ε) ∧ ∃ V : Set Base, IsOpen V ∧ (∀ i, p i ∈ V) ∧ V ⊆ U ∧
        ∀ x ∈ V, fderiv ℝ H x (0, 1) = B := by
  classical
  obtain ⟨W, hW, hdisj⟩ := (Set.finite_range p).t2_separation
  let e := ε / ((Fintype.card ι : ℝ) + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have he : 0 < e := div_pos hε hden
  have hlocal (i : ι) := exists_special_point_correction
    ((hW (p i)).2.inter hU) ⟨(hW (p i)).1, hpU i⟩ B he
  choose H hH hHc hHs hHb V hVo hpV hVU hVD using hlocal
  let F : Base → ℝ := fun x => ∑ i, H i x
  have hFs : tsupport F ⊆ ⋃ i, tsupport (H i) := by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hz : F x = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport (fun hi => hnot (mem_iUnion.mpr ⟨i, hi⟩))
      exact hx hz
    · exact isClosed_iUnion_of_finite (fun i => isClosed_tsupport (H i))
  have hFc : HasCompactSupport F :=
    (isCompact_iUnion (fun i => hHc i)).of_isClosed_subset (isClosed_tsupport F) hFs
  have hFU : tsupport F ⊆ U := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFs hx)
    exact (hHs i hi).2
  refine ⟨F, ContDiff.sum (fun i _ => hH i), hFc, hFU, ?_, ⋃ i, V i,
    isOpen_iUnion hVo, (fun i => mem_iUnion.mpr ⟨i, hpV i⟩), ?_, ?_⟩
  · intro x
    have hsum : |F x| ≤ (Fintype.card ι : ℝ) * e := by
      calc
        |F x| ≤ ∑ i, |H i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, e := Finset.sum_le_sum (fun i _ => (hHb i x).le)
        _ = (Fintype.card ι : ℝ) * e := by simp
    apply lt_of_le_of_lt hsum
    change (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hVU i hi).2
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change fderiv ℝ (fun y => ∑ j, H j y) x (0, 1) = B
    rw [fderiv_fun_sum (fun j _ => (hH j).differentiable (by simp) x), sum_apply]
    rw [Finset.sum_eq_single i]
    · exact hVD i x hi
    · intro j _ hji
      have hxWi : x ∈ W (p i) := (hVU i hi).1
      have hd : Disjoint (W (p i)) (W (p j)) :=
        hdisj (mem_range_self i) (mem_range_self j) (fun hij => hji (hp hij).symm)
      have hnot : x ∉ tsupport (H j) := fun hh =>
        (Set.disjoint_left.mp hd) hxWi (hHs j hh).1
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      rfl
    · simp
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.TransverseSmallFunction
theorem finite_exceptional_transverse_correction {K O P : Set Base}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ U : Set Base, IsOpen U ∧ p ∈ U ∧
      ∃ f : Base → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ K ∩ U, f x = 0) ∧
        ∀ x ∈ U, fderiv ℝ f x (0, 1) ≠ 0)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Base → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ O ∧
      (∀ x, |H x| < ε) ∧ ∀ x ∈ K, fderiv ℝ H x (0, 1) = B := by
  classical
  let : Fintype P := hP.fintype
  obtain ⟨H₀, hH₀, hH₀c, hH₀s, hH₀b, V, hV, hPV, _, hH₀d⟩ :=
    exists_finite_special_correction (fun p : P => p.val) Subtype.val_injective hO
      (fun p => hKO (hPK p.property)) B (half_pos hε)
  let T : Base → ℝ := fun x => B - fderiv ℝ H₀ x (0, 1)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_const.sub (((hH₀.fderiv_right (by simp)).clm_apply contDiff_const))
  have hTV (p : Base) (hp : p ∈ V) : p ∉ tsupport T := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hV.mem_nhds hp] with x hx
    change B - fderiv ℝ H₀ x (0, 1) = 0
    rw [hH₀d x hx, sub_self]
  have hl (p : Base) (hp : p ∈ K ∩ tsupport T) :=
    hlocal p ⟨hp.1, fun hpp => hTV p (hPV ⟨p, hpp⟩) hp.2⟩
  obtain ⟨H₁, hH₁, hH₁c, hH₁s, hH₁b, hH₁d⟩ :=
    compact_transverse_correction (0, 1) hK hO hKO hT hl (half_pos hε)
  refine ⟨fun x => H₀ x + H₁ x, hH₀.add hH₁, ?_, ?_, ?_, ?_⟩
  · exact (hH₀c.union hH₁c).of_isClosed_subset (isClosed_tsupport _) (tsupport_add H₀ H₁)
  · exact (tsupport_add H₀ H₁).trans (union_subset hH₀s hH₁s)
  · intro x
    calc
      |H₀ x + H₁ x| ≤ |H₀ x| + |H₁ x| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hH₀b x) (hH₁b x)
      _ = ε := add_halves ε
  · intro x hx
    rw [fderiv_fun_add (hH₀.differentiable (by simp) x)
      (hH₁.differentiable (by simp) x), add_apply, hH₁d x hx]
    change fderiv ℝ H₀ x (0, 1) + (B - fderiv ℝ H₀ x (0, 1)) = B
    ring
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.TransverseSmallFunction
lemma localize_defining_function {K U : Set Base} {p : Base} {f : Base → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ K ∩ U, f x = 0) (hd : fderiv ℝ f p (0, 1) ≠ 0) :
    ∃ W : Set Base, IsOpen W ∧ p ∈ W ∧
      ∃ F : Base → ℝ, ContDiff ℝ ∞ F ∧ (∀ x ∈ K ∩ W, F x = 0) ∧
        ∀ x ∈ W, fderiv ℝ F x (0, 1) ≠ 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU p hp
  let φ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs : tsupport φ ⊆ U := by
    rw [φ.tsupport_eq]
    exact fun x hx => hrU (lt_of_le_of_lt hx (by change r / 2 < r; linarith))
  let F : Base → ℝ := fun x => φ x * f x
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact φ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hs hx)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change φ y * f y = 0
      rw [show φ y = 0 from hy, zero_mul]
  have he : F =ᶠ[𝓝 p] f := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball (mem_ball_self φ.rIn_pos)] with x hx
    change φ x * f x = f x
    rw [show φ x = 1 from hx, one_mul]
  have hFp : fderiv ℝ F p (0, 1) ≠ 0 := by rw [he.fderiv_eq]; exact hd
  let N : Set Base := {x | fderiv ℝ F x (0, 1) ≠ 0}
  have hdF : ContDiff ℝ ∞ (fun x => fderiv ℝ F x (0, 1)) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hN : IsOpen N := isOpen_ne.preimage hdF.continuous
  refine ⟨ball p φ.rIn ∩ N, isOpen_ball.inter hN, ⟨mem_ball_self φ.rIn_pos, hFp⟩,
    F, hF, ?_, fun x hx => hx.2⟩
  intro x hx
  have hxU : x ∈ U := hrU (lt_trans hx.2.1 (by change r / 4 < r; linarith))
  change φ x * f x = 0
  rw [hz x ⟨hx.1, hxU⟩, mul_zero]
theorem small_value_prescribed_derivative {K O P : Set Base}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ U : Set Base, IsOpen U ∧ p ∈ U ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ K ∩ U, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Base → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ O ∧
      (∀ x, |H x| < ε) ∧ ∀ x ∈ K, fderiv ℝ H x (0, 1) = B := by
  apply finite_exceptional_transverse_correction hK hO hKO hP hPK _ B hε
  intro p hp
  obtain ⟨U, hU, hpU, f, hf, hz, hd⟩ := hlocal p hp
  exact localize_defining_function hU hpU hf hz hd
end ClosedSurfaceR4.TransverseSmallFunction
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PositiveDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ρ : B × ℝ → ℝ} {U : Set B}
lemma hasDerivAt_inverseClock (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1) {b : B} (hb : b ∈ U) (θ : ℝ) :
    HasDerivAt (inverseClock ρ b) (ρ (b, inverseClock ρ b θ))⁻¹ θ := by
  have hi : Differentiable ℝ (inverseClock ρ b) :=
    (LocalPeriodicCalculus.smooth_slice hU
      (inverseClock_smoothOn hU hρ hpos hper hmass) hb).differentiable (by simp)
  have hc := (hasDerivAt_clock hU hρ hb (inverseClock ρ b θ)).comp θ (hi θ).hasDerivAt
  have hid : (fun x => clock ρ b (inverseClock ρ b x)) = id :=
    funext (clock_inverseClock hU hρ hper hmass hb)
  change HasDerivAt (fun x => clock ρ b (inverseClock ρ b x)) _ θ at hc
  rw [hid] at hc
  have heq : ρ (b, inverseClock ρ b θ) * deriv (inverseClock ρ b) θ = 1 :=
    hc.unique (hasDerivAt_id θ)
  refine (hi θ).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (hpos b hb (inverseClock ρ b θ)).ne'
  rw [mul_inv_cancel₀ (hpos b hb (inverseClock ρ b θ)).ne', heq]
lemma deriv_reparametrize_eq_zero_iff
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {F : B × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {b : B} (hb : b ∈ U) (θ : ℝ) :
    deriv (fun t => reparametrize ρ F (b, t)) θ = 0 ↔
      deriv (fun t => F (b, t)) (inverseClock ρ b θ) = 0 := by
  have hf := (LocalPeriodicCalculus.smooth_slice hU hF hb).differentiable (by simp)
  have hd := (hf (inverseClock ρ b θ)).hasDerivAt.comp θ
    (hasDerivAt_inverseClock hU hρ hpos hper hmass hb θ)
  change deriv ((fun t => F (b, t)) ∘ inverseClock ρ b) θ = 0 ↔ _
  rw [hd.deriv]
  simp [(hpos b hb (inverseClock ρ b θ)).ne']
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem spatial_derivative_at_turn
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {F : B × ℝ → E} (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {b : B} (hb : b ∈ U) (θ : ℝ)
    (hzero : fderiv ℝ F (b, inverseClock ρ b θ) (0, 1) = 0) (v : B) :
    fderiv ℝ (fun x => reparametrize ρ F (x, θ)) b v =
      fderiv ℝ (fun x => F (x, inverseClock ρ b θ)) b v := by
  have hInv : ContDiffAt ℝ ∞ (fun z : B × ℝ => inverseClock ρ z.1 z.2) (b, θ) :=
    (inverseClock_smoothOn hU hρ hpos hper hmass).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hb, mem_univ θ⟩)
  have hi : DifferentiableAt ℝ (fun x => inverseClock ρ x θ) b :=
    (hInv.comp b (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  have hF' : DifferentiableAt ℝ F (b, inverseClock ρ b θ) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩)).differentiableAt (by simp)
  have hd := hF'.hasFDerivAt.comp b ((hasFDerivAt_id b).prodMk hi.hasFDerivAt)
  have hf := hF'.hasFDerivAt.comp b (hasFDerivAt_prodMk_left (𝕜 := ℝ) b (inverseClock ρ b θ))
  simp only [id_eq] at hd
  change fderiv ℝ (F ∘ fun x => (x, inverseClock ρ x θ)) b v =
    fderiv ℝ (F ∘ fun x => (x, inverseClock ρ b θ)) b v
  rw [hd.fderiv, hf.fderiv]
  change fderiv ℝ F (b, inverseClock ρ b θ)
    (v, fderiv ℝ (fun x => inverseClock ρ x θ) b v) =
      fderiv ℝ F (b, inverseClock ρ b θ) (v, 0)
  rw [show (v, fderiv ℝ (fun x => inverseClock ρ x θ) b v) =
    (v, 0) + (fderiv ℝ (fun x => inverseClock ρ x θ) b v) • (0, 1) by simp]
  rw [map_add, map_smul, hzero, smul_zero, add_zero]
end ClosedSurfaceR4.PositiveDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def unitAngle (a A s h t : ℝ) : ℝ := blendedAngle a A s h (2 * Real.pi * t)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma unitAngle_smooth {a A s h : B → ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun z : B × ℝ => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2) := by
  have hb : ContDiff ℝ ∞ (fun z : B × ℝ => baseAngle (a z.1) (2 * Real.pi * z.2)) :=
    baseAngle_smooth.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  exact ((hh.comp contDiff_fst).add
    ((contDiff_const.sub (hs.comp contDiff_fst)).mul hb)).add
      ((hs.comp contDiff_fst).mul ((hA.comp contDiff_fst).mul
        (contDiff_const.mul contDiff_snd).cos))
lemma unitAngle_deriv_zero_iff {a A s : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hs : s ∈ Icc (0 : ℝ) 1) (h t : ℝ) :
    deriv (unitAngle a A s h) t = 0 ↔ Real.sin (2 * Real.pi * t) = 0 := by
  have hd := (hasDerivAt_blendedAngle a A s h (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  change deriv ((blendedAngle a A s h) ∘ fun u => 2 * Real.pi * u) t = 0 ↔ _
  rw [hd.deriv]
  have hspeed := (blended_speed_positive ha hA hs.1 hs.2 (2 * Real.pi * t)).ne'
  simp [hspeed, Real.pi_ne_zero]
lemma unit_sin_zero_iff {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Real.sin (2 * Real.pi * t) = 0 ↔ t = 0 ∨ t = 1 / 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hperiod : 2 * Real.pi * t ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨mul_nonneg hp.le ht.1, by nlinarith [ht.2]⟩
  have hzero := (deriv_angle_eq_zero_iff_sin (a := 1) (θ := 2 * Real.pi * t) one_ne_zero).symm.trans
    (angle_two_turns (a := 1) one_ne_zero hperiod)
  rw [hzero]
  constructor
  · rintro (hz | hz)
    · left; nlinarith
    · right; nlinarith [Real.pi_pos]
  · rintro (rfl | rfl)
    · simp
    · right; ring
variable [FiniteDimensional ℝ B] {ρ : B × ℝ → ℝ} {U : Set B}
omit [FiniteDimensional ℝ B] in
lemma inverseClock_mem_period (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {b : B} (hb : b ∈ U) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    PositiveDensity.inverseClock ρ b θ ∈ Ico (0 : ℝ) 1 := by
  have hm := PositiveDensity.clock_strictMono hU hρ hpos hb
  have hi := PositiveDensity.clock_inverseClock hU hρ hper hmass hb θ
  have hc1 : PositiveDensity.clock ρ b 1 = 1 := hmass b hb
  constructor
  · apply hm.le_iff_le.mp
    simpa only [PositiveDensity.clock_zero, hi] using hθ.1
  · apply hm.lt_iff_lt.mp
    rw [hi, hc1]
    exact hθ.2
theorem reparametrized_two_turns
    {a A s h : B → ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h)
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {b : B} (hb : b ∈ U) (hab : 0 < a b) (hAb : 0 < A b)
    (hsb : s b ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    deriv (fun t => PositiveDensity.reparametrize ρ
      (fun z => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b, t)) θ = 0 ↔
      θ = 0 ∨ θ = PositiveDensity.clock ρ b (1 / 2) := by
  rw [PositiveDensity.deriv_reparametrize_eq_zero_iff hU hρ hpos hper hmass
    (unitAngle_smooth ha hA hs hh).contDiffOn hb θ]
  change deriv (unitAngle (a b) (A b) (s b) (h b)) (PositiveDensity.inverseClock ρ b θ) = 0 ↔ _
  rw [unitAngle_deriv_zero_iff hab hAb hsb,
    unit_sin_zero_iff (inverseClock_mem_period hU hρ hpos hper hmass hb hθ)]
  constructor
  · rintro (hz | hz)
    · left
      have hi := PositiveDensity.clock_inverseClock hU hρ hper hmass hb θ
      simpa only [hz, PositiveDensity.clock_zero] using hi.symm
    · right
      have hi := PositiveDensity.clock_inverseClock hU hρ hper hmass hb θ
      simpa only [hz] using hi.symm
  · rintro (rfl | rfl)
    · left
      have hi := PositiveDensity.inverseClock_clock hU hρ hpos hb 0
      simpa only [PositiveDensity.clock_zero] using hi
    · exact Or.inr (PositiveDensity.inverseClock_clock hU hρ hpos hb (1 / 2))
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
public def blendedAmplitude (a A s : ℝ) : ℝ := (1 - s) * (2 * Real.arctan a) + s * A
lemma unitAngle_zero (a A s h : ℝ) :
    unitAngle a A s h 0 = h + blendedAmplitude a A s := by
  simpa only [unitAngle, mul_zero, blendedAmplitude] using blendedAngle_zero a A s h
lemma unitAngle_half (a A s h : ℝ) :
    unitAngle a A s h (1 / 2) = h - blendedAmplitude a A s := by
  have he : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  simpa only [unitAngle, he, blendedAmplitude] using blendedAngle_pi a A s h
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma blendedAmplitude_smooth {a A s : B → ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (fun x => blendedAmplitude (a x) (A x) (s x)) :=
  ((contDiff_const.sub hs).mul (contDiff_const.mul ha.arctan)).add (hs.mul hA)
lemma unitAngle_angular_zero {a A s h : B → ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h) (b : B) {t : ℝ}
    (ht : Real.sin (2 * Real.pi * t) = 0) :
    fderiv ℝ (fun z : B × ℝ => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2)
      (b, t) (0, 1) = 0 := by
  have hd := (hasDerivAt_blendedAngle (a b) (A b) (s b) (h b) (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  have hf := SmoothPeriodicCalculus.angle_hasDerivAt (unitAngle_smooth ha hA hs hh) b t
  have he := hf.unique hd
  simpa only [ht, neg_zero, zero_mul, SmoothPeriodicCalculus.angleDerivative] using he
variable [FiniteDimensional ℝ B] {ρ : B × ℝ → ℝ} {U : Set B}
theorem reparametrized_spatial_turns {a A s h : B → ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h)
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {b : B} (hb : b ∈ U) (v : B) :
    let F := fun z : B × ℝ => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2
    let amp := fun x => blendedAmplitude (a x) (A x) (s x)
    fderiv ℝ (fun x => PositiveDensity.reparametrize ρ F (x, 0)) b v =
      fderiv ℝ h b v + fderiv ℝ amp b v ∧
    fderiv ℝ (fun x => PositiveDensity.reparametrize ρ F
      (x, PositiveDensity.clock ρ b (1 / 2))) b v =
      fderiv ℝ h b v - fderiv ℝ amp b v := by
  dsimp only
  let F := fun z : B × ℝ => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2
  let amp := fun x => blendedAmplitude (a x) (A x) (s x)
  have hF : ContDiff ℝ ∞ F := unitAngle_smooth ha hA hs hh
  have hamp : ContDiff ℝ ∞ amp := blendedAmplitude_smooth ha hA hs
  have hi₀ : PositiveDensity.inverseClock ρ b 0 = 0 := by
    simpa only [PositiveDensity.clock_zero] using
      PositiveDensity.inverseClock_clock hU hρ hpos hb 0
  have hi₁ := PositiveDensity.inverseClock_clock hU hρ hpos hb (1 / 2)
  have hz₀ : fderiv ℝ F (b, PositiveDensity.inverseClock ρ b 0) (0, 1) = 0 := by
    rw [hi₀]
    exact unitAngle_angular_zero ha hA hs hh b (by simp)
  have hz₁ : fderiv ℝ F
      (b, PositiveDensity.inverseClock ρ b (PositiveDensity.clock ρ b (1 / 2))) (0, 1) = 0 := by
    rw [hi₁]
    apply unitAngle_angular_zero ha hA hs hh b
    have he : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [he, Real.sin_pi]
  have hd₀ := PositiveDensity.spatial_derivative_at_turn hU hρ hpos hper hmass
    hF.contDiffOn hb 0 hz₀ v
  have hd₁ := PositiveDensity.spatial_derivative_at_turn hU hρ hpos hper hmass
    hF.contDiffOn hb (PositiveDensity.clock ρ b (1 / 2)) hz₁ v
  rw [hi₀] at hd₀
  rw [hi₁] at hd₁
  have he₀ : (fun x => F (x, 0)) = (fun x => h x + amp x) :=
    funext (fun x => unitAngle_zero (a x) (A x) (s x) (h x))
  have he₁ : (fun x => F (x, 1 / 2)) = (fun x => h x - amp x) :=
    funext (fun x => unitAngle_half (a x) (A x) (s x) (h x))
  rw [he₀, fderiv_fun_add (hh.differentiable (by simp) b)
    (hamp.differentiable (by simp) b), add_apply] at hd₀
  rw [he₁, fderiv_fun_sub (hh.differentiable (by simp) b)
    (hamp.differentiable (by simp) b), sub_apply] at hd₁
  exact ⟨hd₀, hd₁⟩
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open TransverseSmallFunction
theorem exists_small_turn_function {K O P : Set Base}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ U : Set Base, IsOpen U ∧ p ∈ U ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ K ∩ U, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {a A s : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) (T : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ∧
      (∀ x, |h x| < ε) ∧ ∀ x ∈ K,
        T < fderiv ℝ (fun y => h y + blendedAmplitude (a y) (A y) (s y)) x (0, 1) ∧
        T < fderiv ℝ (fun y => h y - blendedAmplitude (a y) (A y) (s y)) x (0, 1) := by
  let amp := fun y => blendedAmplitude (a y) (A y) (s y)
  have hamp : ContDiff ℝ ∞ amp := blendedAmplitude_smooth ha hA hs
  have hD : Continuous (fun x => fderiv ℝ amp x (0, 1)) :=
    ((hamp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨h, hh, hhc, hhs, hhb, hhd⟩ := small_value_prescribed_derivative
    hK hO hKO hP hPK hlocal (M + T + 1) hε
  refine ⟨h, hh, hhc, hhs, hhb, ?_⟩
  intro x hx
  have hb : |fderiv ℝ amp x (0, 1)| ≤ M := hM x hx
  have hlow := (abs_le.mp hb).1
  have hupp := (abs_le.mp hb).2
  have hp := hhd x hx
  have hd₁ := fderiv_fun_add (hh.differentiable (by simp) x)
    (hamp.differentiable (by simp) x)
  have hd₂ := fderiv_fun_sub (hh.differentiable (by simp) x)
    (hamp.differentiable (by simp) x)
  constructor
  · change T < fderiv ℝ (fun y => h y + amp y) x (0, 1)
    rw [hd₁, add_apply, hp]
    linarith
  · change T < fderiv ℝ (fun y => h y - amp y) x (0, 1)
    rw [hd₂, sub_apply, hp]
    linarith
theorem large_turns_after_reparametrization
    {a A s h : Base → ℝ} {K U : Set Base} {T : ℝ}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hh : ContDiff ℝ ∞ h)
    (hU : IsOpen U) (hKU : K ⊆ U) {ρ : Base × ℝ → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    (hlarge : ∀ x ∈ K,
      T < fderiv ℝ (fun y => h y + blendedAmplitude (a y) (A y) (s y)) x (0, 1) ∧
      T < fderiv ℝ (fun y => h y - blendedAmplitude (a y) (A y) (s y)) x (0, 1)) :
    let F := fun z : Base × ℝ => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2
    ∀ x ∈ K,
      T < fderiv ℝ (fun y => PositiveDensity.reparametrize ρ F (y, 0)) x (0, 1) ∧
      T < fderiv ℝ (fun y => PositiveDensity.reparametrize ρ F
        (y, PositiveDensity.clock ρ x (1 / 2))) x (0, 1) := by
  intro F x hx
  obtain ⟨hd₁, hd₂⟩ := reparametrized_spatial_turns ha hA hs hh hU hρ hpos hper hmass
    (hKU hx) (0, 1)
  obtain ⟨h₁, h₂⟩ := hlarge x hx
  rw [fderiv_fun_add (hh.differentiable (by simp) x)
    ((blendedAmplitude_smooth ha hA hs).differentiable (by simp) x), add_apply] at h₁
  rw [fderiv_fun_sub (hh.differentiable (by simp) x)
    ((blendedAmplitude_smooth ha hA hs).differentiable (by simp) x), sub_apply] at h₂
  exact ⟨hd₁.symm ▸ h₁, hd₂.symm ▸ h₂⟩
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open TransverseSmallFunction
public def normalizedAngle (ρ : Base × ℝ → ℝ) (a A s h : Base → ℝ) : Base × ℝ → ℝ :=
  PositiveDensity.reparametrize ρ
    (fun z => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2)
lemma unitAngle_periodic (a A s h : ℝ) : Function.Periodic (unitAngle a A s h) 1 := by
  intro t
  simp [unitAngle, blendedAngle, baseAngle, mul_add, Real.cos_add_two_pi]
theorem controlled_interior_loop {K L O P : Set Base}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ U : Set Base, IsOpen U ∧ p ∈ U ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ K ∩ U, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {a A s : Base → ℝ} {c : Base → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    (hapos : ∀ b ∈ K, 0 < a b)
    (hshape : ∀ b ∈ L,
      (0 < a b ∧ 2 * Real.arctan (a b) ≤ A b ∧ s b ∈ Icc (0 : ℝ) 1 ∧
        c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0]) ∨
      (s b = 1 ∧ Real.pi < A b ∧ c b 0 ^ 2 + c b 1 ^ 2 < 1))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ∧
      (∀ x, |h x| < ε) ∧ ∃ W : Set Base, IsOpen W ∧ L ⊆ W ∧
      ∃ ρ : Base × ℝ → ℝ, ContDiffOn ℝ ∞ ρ (W ×ˢ univ) ∧
        (∀ b ∈ W, ∀ t, 0 < ρ (b, t)) ∧
        (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
        (∀ b ∈ W, (∫ t in 0..1, ρ (b, t)) = 1) ∧
        ContDiffOn ℝ ∞ (normalizedAngle ρ a A s h) (W ×ˢ univ) ∧
        (∀ b ∈ W, Function.Periodic (fun t => normalizedAngle ρ a A s h (b, t)) 1) ∧
        (∀ b ∈ W, (∫ t in 0..1,
          ![Real.cos (normalizedAngle ρ a A s h (b, t)),
            Real.sin (normalizedAngle ρ a A s h (b, t))]) = c b) ∧
        (∀ b ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
          deriv (fun t => normalizedAngle ρ a A s h (b, t)) θ = 0 ↔
            θ = 0 ∨ θ = PositiveDensity.clock ρ b (1 / 2)) ∧
        ∀ b ∈ K,
          T < fderiv ℝ (fun x => normalizedAngle ρ a A s h (x, 0)) b (0, 1) ∧
          T < fderiv ℝ (fun x => normalizedAngle ρ a A s h
            (x, PositiveDensity.clock ρ b (1 / 2))) b (0, 1) := by
  obtain ⟨W, hW, hKW, δ, hδ, hdensity⟩ := small_shift_density ha hA hs hc hL hshape
  obtain ⟨h, hh, hhc, hhs, hhb, hhlarge⟩ := exists_small_turn_function
    hK hO hKO hP hPK hlocal ha hA hs T (lt_min hε hδ)
  have hhδ : ∀ b, |h b| < δ := fun b => lt_of_lt_of_le (hhb b) (min_le_right _ _)
  obtain ⟨ρ, hρ, hpos, hper, hmass, hmean⟩ := hdensity h hh hhδ
  have hα := PositiveDensity.reparametrize_smoothOn hW hρ hpos
    (fun b _ => hper b) hmass (unitAngle_smooth ha hA hs hh).contDiffOn
  have hp := blendedPath_smooth ha hA hs hh
  have hqmean (b : Base) (hb : b ∈ W) :
      (∫ t in 0..1, PositiveDensity.reparametrize ρ
        (fun z => blendedPath (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b, t)) = c b :=
    (PositiveDensity.reparametrize_mean hW hρ hpos (fun b _ => hper b)
      hmass hp.contDiffOn hb).trans (hmean b hb)
  refine ⟨h, hh, hhc, hhs, (fun x => lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W, hW, hKW, ρ, hρ, hpos, hper, hmass, hα, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact PositiveDensity.reparametrize_periodic hW hρ hpos (fun b _ => hper b)
      hmass (fun b _ => unitAngle_periodic (a b) (A b) (s b) (h b)) hb
  · intro b hb
    exact hqmean b hb
  · intro b hb θ hθ
    have hAb : 0 < A b := by
      rcases hshape b (hKL hb) with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb : s b ∈ Icc (0 : ℝ) 1 := by
      rcases hshape b (hKL hb) with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one, le_rfl⟩
    exact reparametrized_two_turns ha hA hs hh hW hρ hpos
      (fun b _ => hper b) hmass (hKW (hKL hb)) (hapos b hb) hAb hsb hθ
  · exact large_turns_after_reparametrization ha hA hs hh hW (hKL.trans hKW) hρ hpos
      (fun b _ => hper b) hmass hhlarge
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
namespace ClosedSurfaceR4.LoopDensity
lemma augmented_moments {ρ : ℝ → ℝ} {p : ℝ → Plane} {c : Plane}
    (hρ : Continuous ρ) (hp : Continuous p)
    (hmass : (∫ t in 0..1, ρ t) = 1)
    (hmean : (∫ t in 0..1, ρ t • p t) = c) :
    (∫ t in 0..1, ρ t • augment (p t)) = augment c := by
  have hi : IntervalIntegrable (fun t => ρ t • augment (p t)) MeasureTheory.volume 0 1 :=
    (hρ.smul (augment_continuous.comp hp)).intervalIntegrable 0 1
  have hpi : IntervalIntegrable (fun t => ρ t • p t) MeasureTheory.volume 0 1 :=
    (hρ.smul hp).intervalIntegrable 0 1
  have hc (i : Fin 2) : (∫ t in 0..1, (ρ t • p t) i) = c i := by
    have he := congrArg (fun x : Plane => x i) hmean
    have hev : (∫ t in 0..1, ρ t • p t) i = ∫ t in 0..1, (ρ t • p t) i :=
      ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).intervalIntegral_comp_comm hpi).symm
    rwa [hev] at he
  ext i
  have hev : (∫ t in 0..1, ρ t • augment (p t)) i =
      ∫ t in 0..1, (ρ t • augment (p t)) i :=
    ((ContinuousLinearMap.proj i : Moments →L[ℝ] ℝ).intervalIntegral_comp_comm hi).symm
  rw [hev]
  fin_cases i
  · simpa [augment] using hmass
  · simpa [augment] using hc 0
  · simpa [augment] using hc 1
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
private lemma path_continuous (a A s h : ℝ) : Continuous (blendedPath a A s h) := by
  have hb : Continuous (fun t : ℝ => baseAngle a (2 * Real.pi * t)) := by
    unfold baseAngle
    fun_prop
  have hg : Continuous (fun t : ℝ => blendedAngle a A s h (2 * Real.pi * t)) := by
    unfold blendedAngle
    fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp hg
  · exact Real.continuous_sin.comp hg
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
theorem small_shift_collar_density {a A s : B → ℝ} {c : B → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    {U C K : Set B} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U) (hK : IsCompact K)
    (hcollar : ∀ b ∈ U, s b = 0 ∧ c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0])
    (hrest : ∀ b ∈ K \ U,
      (0 < a b ∧ 2 * Real.arctan (a b) ≤ A b ∧ s b ∈ Icc (0 : ℝ) 1 ∧
        c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0]) ∨
      (s b = 1 ∧ Real.pi < A b ∧ c b 0 ^ 2 + c b 1 ^ 2 < 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : B → ℝ, ContDiff ℝ ∞ h →
      (∀ b, |h b| < ε) → (∀ b ∈ U, h b = 0) →
      ∃ V : Set B, IsOpen V ∧ K ⊆ V ∧ ∃ ρ : B × ℝ → ℝ,
        ContDiffOn ℝ ∞ ρ (V ×ˢ univ) ∧
        (∀ b ∈ V, ∀ t, 0 < ρ (b, t)) ∧
        (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
        (∀ b ∈ V, (∫ t in 0..1, ρ (b, t) •
          LoopDensity.augment (blendedPath (a b) (A b) (s b) (h b) t)) =
            LoopDensity.augment (c b)) ∧
        ∀ b ∈ V ∩ C, ∀ t, ρ (b, t) = unitDensity (a b) t := by
  obtain ⟨W, hW, hKW, ε, hε, hsol⟩ := small_shift_density ha hA hs hc (hK.diff hU) hrest
  refine ⟨ε, hε, ?_⟩
  intro h hh hsmall hzero
  obtain ⟨σ, hσ, hσpos, hσper, hσmass, hσmean⟩ := hsol h hh hsmall
  apply LoopDensity.positive_density_compact_preserving
    (blendedPath_smooth ha hA hs hh) hU hC hCU hK (fun z => unitDensity (a z.1) z.2)
  · exact (unitDensity_smooth.comp ((ha.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  · intro b _ t
    exact unitDensity_pos _ _
  · intro b
    exact unitDensity_periodic (a b)
  · intro b hb
    obtain ⟨hsb, hcb⟩ := hcollar b hb
    simp only [hsb, hzero b hb, hcb]
    exact collar_density_moments _ _
  · intro b hb
    refine ⟨W, hW, hKW hb, σ, hσ, hσpos, hσper, ?_⟩
    intro x hx
    exact LoopDensity.augmented_moments (ρ := fun t => σ (x, t))
      (p := fun t => blendedPath (a x) (A x) (s x) (h x) t) (c := c x)
      (LocalPeriodicCalculus.smooth_slice hW hσ hx).continuous (path_continuous (a x) (A x) (s x) (h x))
      (hσmass x hx) (hσmean x hx)
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open TransverseSmallFunction
theorem controlled_collar_loop {K L O P U C : Set Base}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOU : Disjoint O U)
    (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ U : Set Base, IsOpen U ∧ p ∈ U ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ K ∩ U, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {a A s : Base → ℝ} {c : Base → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    (hapos : ∀ b ∈ K, 0 < a b)
    (hcollar : ∀ b ∈ U, s b = 0 ∧ c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0])
    (hshape : ∀ b ∈ L \ U,
      (0 < a b ∧ 2 * Real.arctan (a b) ≤ A b ∧ s b ∈ Icc (0 : ℝ) 1 ∧
        c b = ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2), 0]) ∨
      (s b = 1 ∧ Real.pi < A b ∧ c b 0 ^ 2 + c b 1 ^ 2 < 1))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ∧
      (∀ x, |h x| < ε) ∧ ∃ W : Set Base, IsOpen W ∧ L ⊆ W ∧
      ∃ ρ : Base × ℝ → ℝ, ContDiffOn ℝ ∞ ρ (W ×ˢ univ) ∧
        (∀ b ∈ W, ∀ t, 0 < ρ (b, t)) ∧
        (∀ b, Function.Periodic (fun t => ρ (b, t)) 1) ∧
        (∀ b ∈ W, (∫ t in 0..1, ρ (b, t)) = 1) ∧
        (∀ b ∈ W ∩ C, ∀ t, ρ (b, t) = unitDensity (a b) t) ∧
        ContDiffOn ℝ ∞ (normalizedAngle ρ a A s h) (W ×ˢ univ) ∧
        (∀ b ∈ W, Function.Periodic (fun t => normalizedAngle ρ a A s h (b, t)) 1) ∧
        (∀ b ∈ W, (∫ t in 0..1,
          ![Real.cos (normalizedAngle ρ a A s h (b, t)),
            Real.sin (normalizedAngle ρ a A s h (b, t))]) = c b) ∧
        (∀ b ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
          deriv (fun t => normalizedAngle ρ a A s h (b, t)) θ = 0 ↔
            θ = 0 ∨ θ = PositiveDensity.clock ρ b (1 / 2)) ∧
        ∀ b ∈ K,
          T < fderiv ℝ (fun x => normalizedAngle ρ a A s h (x, 0)) b (0, 1) ∧
          T < fderiv ℝ (fun x => normalizedAngle ρ a A s h
            (x, PositiveDensity.clock ρ b (1 / 2))) b (0, 1) := by
  obtain ⟨δ, hδ, hdensity⟩ := small_shift_collar_density ha hA hs hc hU hC hCU hL hcollar hshape
  obtain ⟨h, hh, hhc, hhs, hhb, hhlarge⟩ := exists_small_turn_function
    hK hO hKO hP hPK hlocal ha hA hs T (lt_min hε hδ)
  have hhδ : ∀ b, |h b| < δ := fun b => lt_of_lt_of_le (hhb b) (min_le_right _ _)
  have hzero : ∀ b ∈ U, h b = 0 := by
    intro b hb
    by_contra hn
    exact Set.disjoint_left.mp hOU
      (hhs (subset_tsupport h (Function.mem_support.mpr hn))) hb
  obtain ⟨W, hW, hKW, ρ, hρ, hpos, hper, hmom, hfixed⟩ := hdensity h hh hhδ hzero
  have hboth (b : Base) (hb : b ∈ W) := LoopDensity.mass_and_mean
    (LocalPeriodicCalculus.smooth_slice hW hρ hb).continuous
    ((blendedPath_smooth ha hA hs hh).continuous.comp
      (continuous_const.prodMk continuous_id)) (hmom b hb)
  have hmass : ∀ b ∈ W, (∫ t in 0..1, ρ (b, t)) = 1 := fun b hb => (hboth b hb).1
  have hmean : ∀ b ∈ W, (∫ t in 0..1, ρ (b, t) •
      blendedPath (a b) (A b) (s b) (h b) t) = c b := fun b hb => (hboth b hb).2
  have hnotU (b : Base) (hb : b ∈ K) : b ∉ U :=
    fun hu => Set.disjoint_left.mp hOU (hKO hb) hu
  have hα := PositiveDensity.reparametrize_smoothOn hW hρ hpos
    (fun b _ => hper b) hmass (unitAngle_smooth ha hA hs hh).contDiffOn
  have hp := blendedPath_smooth ha hA hs hh
  have hqmean (b : Base) (hb : b ∈ W) :
      (∫ t in 0..1, PositiveDensity.reparametrize ρ
        (fun z => blendedPath (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b, t)) = c b :=
    (PositiveDensity.reparametrize_mean hW hρ hpos (fun b _ => hper b)
      hmass hp.contDiffOn hb).trans (hmean b hb)
  refine ⟨h, hh, hhc, hhs, (fun x => lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W, hW, hKW, ρ, hρ, hpos, hper, hmass, hfixed, hα, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact PositiveDensity.reparametrize_periodic hW hρ hpos (fun b _ => hper b)
      hmass (fun b _ => unitAngle_periodic (a b) (A b) (s b) (h b)) hb
  · intro b hb
    exact hqmean b hb
  · intro b hb θ hθ
    have hAb : 0 < A b := by
      rcases hshape b ⟨hKL hb, hnotU b hb⟩ with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb : s b ∈ Icc (0 : ℝ) 1 := by
      rcases hshape b ⟨hKL hb, hnotU b hb⟩ with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one, le_rfl⟩
    exact reparametrized_two_turns ha hA hs hh hW hρ hpos
      (fun b _ => hper b) hmass (hKW (hKL hb)) (hapos b hb) hAb hsb hθ
  · exact large_turns_after_reparametrization ha hA hs hh hW (hKL.trans hKW) hρ hpos
      (fun b _ => hper b) hmass hhlarge
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open RealModes TransverseSmallFunction
public abbrev JetBase := Base × RealTwoJet
public def jetSection (F : RField 4) (x : Base) : JetBase := (x, realTwoJet F x)
lemma jetSection_smooth {F : RField 4} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jetSection F) := contDiff_id.prodMk (contDiff_realTwoJet hF)
public def jetAngle (ρ : JetBase × ℝ → ℝ) (a A s h : JetBase → ℝ) : JetBase × ℝ → ℝ :=
  PositiveDensity.reparametrize ρ
    (fun z => unitAngle (a z.1) (A z.1) (s z.1) (h z.1) z.2)
lemma jetAngle_on_section (F : RField 4) (ρ : JetBase × ℝ → ℝ)
    (a A s : JetBase → ℝ) (h : Base → ℝ) (x : Base) (t : ℝ) :
    jetAngle ρ a A s (fun z => h z.1) (jetSection F x, t) =
      normalizedAngle (PositiveDensity.pullbackDensity ρ (jetSection F))
        (a ∘ jetSection F) (A ∘ jetSection F) (s ∘ jetSection F) h (x, t) := rfl
theorem controlled_jet_loop {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {K O P : Set Base} {L U C : Set JetBase}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : MapsTo (jetSection F) K L)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hOU : ∀ j ∈ U, j.1 ∉ O)
    (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {a A s : JetBase → ℝ} {c : JetBase → LoopDensity.Plane}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    (hapos : ∀ x ∈ K, 0 < a (jetSection F x))
    (hcollar : ∀ j ∈ U, s j = 0 ∧ c j = ![(1 - a j ^ 2 / 2) / (1 + a j ^ 2 / 2), 0])
    (hshape : ∀ j ∈ L \ U,
      (0 < a j ∧ 2 * Real.arctan (a j) ≤ A j ∧ s j ∈ Icc (0 : ℝ) 1 ∧
        c j = ![(1 - a j ^ 2 / 2) / (1 + a j ^ 2 / 2), 0]) ∨
      (s j = 1 ∧ Real.pi < A j ∧ c j 0 ^ 2 + c j 1 ^ 2 < 1))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ∧
      (∀ x, |h x| < ε) ∧ ∃ W : Set JetBase, IsOpen W ∧ L ⊆ W ∧
      ∃ ρ : JetBase × ℝ → ℝ, ContDiffOn ℝ ∞ ρ (W ×ˢ univ) ∧
        (∀ j ∈ W, ∀ t, 0 < ρ (j, t)) ∧
        (∀ j, Function.Periodic (fun t => ρ (j, t)) 1) ∧
        (∀ j ∈ W, (∫ t in 0..1, ρ (j, t)) = 1) ∧
        (∀ j ∈ W ∩ C, ∀ t, ρ (j, t) = unitDensity (a j) t) ∧
        ContDiffOn ℝ ∞ (jetAngle ρ a A s (fun j => h j.1)) (W ×ˢ univ) ∧
        (∀ j ∈ W, Function.Periodic (fun t => jetAngle ρ a A s (fun j => h j.1) (j, t)) 1) ∧
        (∀ j ∈ W, (∫ t in 0..1,
          ![Real.cos (jetAngle ρ a A s (fun j => h j.1) (j, t)),
            Real.sin (jetAngle ρ a A s (fun j => h j.1) (j, t))]) = c j) ∧
        (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
          deriv (fun t => jetAngle ρ a A s (fun j => h j.1) (jetSection F x, t)) θ = 0 ↔
            θ = 0 ∨ θ = PositiveDensity.clock ρ (jetSection F x) (1 / 2)) ∧
        ∀ x ∈ K,
          T < fderiv ℝ (fun y => jetAngle ρ a A s (fun j => h j.1) (jetSection F y, 0)) x (0, 1) ∧
          T < fderiv ℝ (fun y => jetAngle ρ a A s (fun j => h j.1)
            (jetSection F y, PositiveDensity.clock ρ (jetSection F x) (1 / 2))) x (0, 1) := by
  have hσ := jetSection_smooth hF
  have haσ := ha.comp hσ
  have hAσ := hA.comp hσ
  have hsσ := hs.comp hσ
  obtain ⟨δ, hδ, hdensity⟩ := small_shift_collar_density ha hA hs hc hU hC hCU hL hcollar hshape
  obtain ⟨h, hh, hhc, hhs, hhb, hlarge⟩ := exists_small_turn_function
    hK hO hKO hP hPK hlocal haσ hAσ hsσ T (lt_min hε hδ)
  let H : JetBase → ℝ := fun j => h j.1
  have hH : ContDiff ℝ ∞ H := hh.comp contDiff_fst
  have hHδ : ∀ j, |H j| < δ := fun j => lt_of_lt_of_le (hhb j.1) (min_le_right _ _)
  have hHz : ∀ j ∈ U, H j = 0 := by
    intro j hj
    by_contra hn
    exact hOU j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  obtain ⟨W, hW, hLW, ρ, hρ, hpos, hper, hmom, hfixed⟩ := hdensity H hH hHδ hHz
  have hboth (j : JetBase) (hj : j ∈ W) := LoopDensity.mass_and_mean
    (LocalPeriodicCalculus.smooth_slice hW hρ hj).continuous
    ((blendedPath_smooth ha hA hs hH).continuous.comp
      (continuous_const.prodMk continuous_id)) (hmom j hj)
  have hmass : ∀ j ∈ W, (∫ t in 0..1, ρ (j, t)) = 1 := fun j hj => (hboth j hj).1
  have hα := PositiveDensity.reparametrize_smoothOn hW hρ hpos
    (fun j _ => hper j) hmass (unitAngle_smooth ha hA hs hH).contDiffOn
  let Wσ := (jetSection F) ⁻¹' W
  have hWσ : IsOpen Wσ := hW.preimage hσ.continuous
  have hKWσ : K ⊆ Wσ := fun x hx => hLW (hKL hx)
  let ρσ := PositiveDensity.pullbackDensity ρ (jetSection F)
  have hρσ : ContDiffOn ℝ ∞ ρσ (Wσ ×ˢ univ) :=
    PositiveDensity.pullbackDensity_smoothOn hρ hσ.contDiffOn (fun _ hx => hx)
  have hposσ : ∀ x ∈ Wσ, ∀ t, 0 < ρσ (x, t) := fun x hx t => hpos _ hx t
  have hperσ : ∀ x ∈ Wσ, Function.Periodic (fun t => ρσ (x, t)) 1 :=
    fun x _ => hper (jetSection F x)
  have hmassσ : ∀ x ∈ Wσ, (∫ t in 0..1, ρσ (x, t)) = 1 := fun x hx => hmass _ hx
  refine ⟨h, hh, hhc, hhs, (fun x => lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W, hW, hLW, ρ, hρ, hpos, hper, hmass, hfixed, hα, ?_, ?_, ?_, ?_⟩
  · exact fun j hj => PositiveDensity.reparametrize_periodic hW hρ hpos
      (fun j _ => hper j) hmass (fun j _ => unitAngle_periodic (a j) (A j) (s j) (H j)) hj
  · intro j hj
    exact (PositiveDensity.reparametrize_mean hW hρ hpos (fun j _ => hper j) hmass
      (blendedPath_smooth ha hA hs hH).contDiffOn hj).trans (hboth j hj).2
  · intro x hx θ hθ
    have hnotU : jetSection F x ∉ U := fun hj => hOU _ hj (hKO hx)
    have hAb : 0 < A (jetSection F x) := by
      rcases hshape _ ⟨hKL hx, hnotU⟩ with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb : s (jetSection F x) ∈ Icc (0 : ℝ) 1 := by
      rcases hshape _ ⟨hKL hx, hnotU⟩ with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one, le_rfl⟩
    simpa only [jetAngle_on_section, ρσ, normalizedAngle, PositiveDensity.clock_pullback] using reparametrized_two_turns
      haσ hAσ hsσ hh hWσ hρσ hposσ hperσ hmassσ (hKWσ hx) (hapos x hx) hAb hsb hθ
  · simpa only [jetAngle_on_section, ρσ, normalizedAngle, PositiveDensity.clock_pullback] using large_turns_after_reparametrization
      haσ hAσ hsσ hh hWσ hKWσ hρσ hposσ hperσ hmassσ hlarge
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem scalar_collar_data {C L U : Set E} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U)
    {β : E → ℝ} {c : E → LoopDensity.Plane}
    (hβ : ContDiffOn ℝ ∞ β U)
    (hβpos : ∀ x ∈ (L \ C) ∩ U, 0 < β x)
    (hcal : ∀ x ∈ U, c x = ![(1 - β x ^ 2 / 2) / (1 + β x ^ 2 / 2), 0])
    (hinterior : ∀ x ∈ L \ C, c x 0 ^ 2 + c x 1 ^ 2 < 1) :
    ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ W ⊆ U ∧
      ∃ b s : E → ℝ, ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ s ∧
        (∀ x, s x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ L \ W, 0 < b x) ∧
        (∀ x ∈ W, b x = β x ∧ s x = 0 ∧
          c x = ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2), 0]) ∧
        (∀ x ∈ L \ W,
          (0 < b x ∧ 2 * Real.arctan (b x) ≤ Real.pi + 1 ∧
            s x ∈ Icc (0 : ℝ) 1 ∧
            c x = ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2), 0]) ∨
          (s x = 1 ∧ Real.pi < Real.pi + 1 ∧ c x 0 ^ 2 + c x 1 ^ 2 < 1)) := by
  obtain ⟨W, hW, hCW, hWU, φ, χ, hφ, hχ, _, _, hφr, hχr,
    hχs, hφs, hφone, hχone⟩ := nested_compact_cutoffs hC hU hCU
  let b : E → ℝ := fun x => χ x * β x + (1 - χ x)
  let s : E → ℝ := fun x => 1 - φ x
  have hb : ContDiff ℝ ∞ b :=
    (supported_local_mul hU hχ hβ hχs).add (contDiff_const.sub hχ)
  have hs : ContDiff ℝ ∞ s := contDiff_const.sub hφ
  have hsr (x : E) : s x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := hφr x
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hnc (x : E) (hx : x ∈ L \ W) : x ∈ L \ C :=
    ⟨hx.1, fun hc => hx.2 (hCW hc)⟩
  have hbp (x : E) (hx : x ∈ L \ W) : 0 < b x := by
    obtain ⟨hl, hu⟩ := hχr x
    by_cases hz : χ x = 0
    · simp [b, hz]
    · have hxp : x ∈ U := hχs (subset_tsupport χ (Function.mem_support.mpr hz))
      have hp := hβpos x ⟨hnc x hx, hxp⟩
      have hχp : 0 < χ x := lt_of_le_of_ne hl (Ne.symm hz)
      dsimp [b]
      exact add_pos_of_pos_of_nonneg (mul_pos hχp hp) (sub_nonneg.mpr hu)
  have hwb (x : E) (hx : x ∈ W) : b x = β x := by
    have hφnz : φ x ≠ 0 := by rw [hφone x hx]; norm_num
    have hχx := hχone x (subset_tsupport φ (Function.mem_support.mpr hφnz))
    simp [b, hχx]
  refine ⟨W, hW, hCW, hWU, b, s, hb, hs, hsr, hbp, ?_, ?_⟩
  · intro x hx
    exact ⟨hwb x hx, by simp [s, hφone x hx], by rw [hwb x hx]; exact hcal x (hWU hx)⟩
  · intro x hx
    by_cases hfull : s x = 1
    · exact Or.inr ⟨hfull, by linarith, hinterior x (hnc x hx)⟩
    · have hφnz : φ x ≠ 0 := by intro hz; exact hfull (by simp [s, hz])
      have hxs := subset_tsupport φ (Function.mem_support.mpr hφnz)
      have hbx : b x = β x := by simp [b, hχone x hxs]
      refine Or.inl ⟨hbp x hx, ?_, hsr x, ?_⟩
      · linarith [Real.arctan_lt_pi_div_two (b x)]
      · rw [hbx]
        exact hcal x (hφs hxs)
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
lemma calibrated_rational_mean {R v a : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hquad : R ^ 2 = v ^ 2 + a ^ 2) :
    (1 - amplitude R v a ^ 2 / 2) / (1 + amplitude R v a ^ 2 / 2) = v / R := by
  rw [← mean_density_arcX]
  exact calibrated_mean hR hv hquad
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem calibrated_collar_data {C L U Ω : Set E}
    (hC : IsCompact C) (hL : IsCompact L) (hCL : C ⊆ L)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    {R u v a : E → ℝ} (hR : ContDiffOn ℝ ∞ R Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (ha : ContDiffOn ℝ ∞ a Ω)
    (hRp : ∀ x ∈ Ω, 0 < R x)
    (hquad : ∀ x ∈ Ω, R x ^ 2 = u x ^ 2 + v x ^ 2 + a x ^ 2)
    (hup : ∀ x ∈ U, 0 < u x) (hvz : ∀ x ∈ U, v x = 0)
    (hap : ∀ x ∈ L \ C, 0 < a x) :
    ∃ c : E → LoopDensity.Plane, ContDiff ℝ ∞ c ∧
      ∃ V : Set E, IsOpen V ∧ L ⊆ V ∧ V ⊆ Ω ∧
      (∀ x ∈ V, c x = ![u x / R x, v x / R x]) ∧
      ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ W ⊆ U ∧
        ∃ b s : E → ℝ, ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ s ∧
          (∀ x, s x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ L \ W, 0 < b x) ∧
          (∀ x ∈ W, b x = amplitude (R x) (u x) (a x) ∧ s x = 0 ∧
            c x = ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2), 0]) ∧
          (∀ x ∈ L \ W,
            (0 < b x ∧ 2 * Real.arctan (b x) ≤ Real.pi + 1 ∧
              s x ∈ Icc (0 : ℝ) 1 ∧
              c x = ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2), 0]) ∨
            (s x = 1 ∧ Real.pi < Real.pi + 1 ∧ c x 0 ^ 2 + c x 1 ^ 2 < 1)) := by
  let target : E → LoopDensity.Plane := fun x => ![u x / R x, v x / R x]
  have htarget : ContDiffOn ℝ ∞ target Ω := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact hu.div hR (fun x hx => (hRp x hx).ne')
    · exact hv.div hR (fun x hx => (hRp x hx).ne')
  obtain ⟨V, hV, hLV, hVΩ, c, hc, hct⟩ := compact_smooth_extension hL hΩ hLΩ htarget
  let U' := U ∩ V
  have hU' : IsOpen U' := hU.inter hV
  have hCU' : C ⊆ U' := fun x hx => ⟨hCU hx, hLV (hCL hx)⟩
  have hβ : ContDiffOn ℝ ∞ (fun x => amplitude (R x) (u x) (a x)) U' := by
    exact (contDiffOn_const.mul (ha.mono (inter_subset_left.trans hUΩ))).div
      ((hR.add hu).mono (inter_subset_left.trans hUΩ))
      (fun x hx => (add_pos (hRp x (hUΩ hx.1)) (hup x hx.1)).ne')
  have hβp : ∀ x ∈ (L \ C) ∩ U', 0 < amplitude (R x) (u x) (a x) := by
    intro x hx
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hap x hx.1))
      (add_pos (hRp x (hUΩ hx.2.1)) (hup x hx.2.1))
  have hcal : ∀ x ∈ U', c x =
      ![(1 - amplitude (R x) (u x) (a x) ^ 2 / 2) /
        (1 + amplitude (R x) (u x) (a x) ^ 2 / 2), 0] := by
    intro x hx
    rw [hct hx.2]
    have hq : R x ^ 2 = u x ^ 2 + a x ^ 2 := by
      simpa [hvz x hx.1] using hquad x (hUΩ hx.1)
    rw [calibrated_rational_mean (hRp x (hUΩ hx.1)) (hup x hx.1) hq]
    simp [target, hvz x hx.1]
  have hi : ∀ x ∈ L \ C, c x 0 ^ 2 + c x 1 ^ 2 < 1 := by
    intro x hx
    rw [hct (hLV hx.1)]
    change (u x / R x) ^ 2 + (v x / R x) ^ 2 < 1
    have hr := hRp x (hLΩ hx.1)
    have hq := hquad x (hLΩ hx.1)
    have ha' := hap x hx
    rw [div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos hr)]
    nlinarith [sq_pos_of_pos ha']
  obtain ⟨W, hW, hCW, hWU', b, s, hb, hs, hsr, hbp, hw, hshape⟩ :=
    scalar_collar_data hC hU' hCU' hβ hβp hcal hi
  exact ⟨c, hc, V, hV, hLV, hVΩ, hct, W, hW, hCW,
    hWU'.trans inter_subset_left, b, s, hb, hs, hsr, hbp, hw, hshape⟩
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open RealModes TransverseSmallFunction
theorem calibrated_jet_angle {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {K O P : Set Base} {C L U Ω : Set JetBase}
    (hK : IsCompact K) (hC : IsCompact C) (hL : IsCompact L)
    (hCL : C ⊆ L) (hKL : MapsTo (jetSection F) K L)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOU : ∀ j ∈ U, j.1 ∉ O)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {R u v a : JetBase → ℝ} (hR : ContDiffOn ℝ ∞ R Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (ha : ContDiffOn ℝ ∞ a Ω) (hRp : ∀ j ∈ Ω, 0 < R j)
    (hquad : ∀ j ∈ Ω, R j ^ 2 = u j ^ 2 + v j ^ 2 + a j ^ 2)
    (hup : ∀ j ∈ U, 0 < u j) (hvz : ∀ j ∈ U, v j = 0)
    (hap : ∀ j ∈ L \ C, 0 < a j) (T : ℝ) :
    ∃ Z : Set JetBase, IsOpen Z ∧ L ⊆ Z ∧ Z ⊆ Ω ∧
      ∃ α : JetBase × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
        (∀ j ∈ Z, Function.Periodic (fun t => α (j, t)) 1) ∧
        (∀ j ∈ Z, (∫ t in 0..1, ![Real.cos (α (j, t)), Real.sin (α (j, t))]) =
          ![u j / R j, v j / R j]) ∧
        (∃ W : Set JetBase, IsOpen W ∧ C ⊆ W ∧ W ⊆ U ∧
          ∀ j ∈ W, a j = 0 → ∀ t, α (j, t) = 0) ∧
        ∃ τ : Base → ℝ,
          (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
            deriv (fun t => α (jetSection F x, t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
          ∀ x ∈ K,
            T < fderiv ℝ (fun y => α (jetSection F y, 0)) x (0, 1) ∧
            T < fderiv ℝ (fun y => α (jetSection F y, τ x)) x (0, 1) := by
  obtain ⟨c, hc, V₀, hV₀, hLV₀, hV₀Ω, hcL, W, hW, hCW, hWU, b, s, hb, hs,
    _, hbp, hw, hshape⟩ := calibrated_collar_data hC hL hCL hU hΩ hCU hUΩ hLΩ
      hR hu hv ha hRp hquad hup hvz hap
  have hOW : ∀ j ∈ W, j.1 ∉ O := fun j hj => hOU j (hWU hj)
  have hbK : ∀ x ∈ K, 0 < b (jetSection F x) := by
    intro x hx
    exact hbp _ ⟨hKL hx, fun hj => hOW _ hj (hKO hx)⟩
  obtain ⟨h, _, _, hhs, _, V, hV, hLV, ρ, _, _, _, _, _, hα, hper, hmean,
    hturn, hlarge⟩ := controlled_jet_loop hF hK hL hKL hO hKO hOW hW hC.isClosed hCW
      hP hPK hlocal hb (A := fun _ => Real.pi + 1) contDiff_const hs hc hbK
      (fun j hj => ⟨(hw j hj).2.1, (hw j hj).2.2⟩) hshape T (by norm_num : (0 : ℝ) < 1)
  let α := jetAngle ρ b (fun _ => Real.pi + 1) s (fun j => h j.1)
  have hz (j : JetBase) (hj : j ∈ W) : h j.1 = 0 := by
    by_contra hn
    exact hOW j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  refine ⟨V ∩ V₀, hV.inter hV₀, subset_inter hLV hLV₀,
    inter_subset_right.trans hV₀Ω, α,
    hα.mono (prod_mono inter_subset_left (Subset.rfl)), ?_, ?_, ?_,
    (fun x => PositiveDensity.clock ρ (jetSection F x) (1 / 2)), hturn, hlarge⟩
  · exact fun j hj => hper j hj.1
  · intro j hj
    exact (hmean j hj.1).trans (hcL j hj.2)
  · refine ⟨W, hW, hCW, hWU, ?_⟩
    intro j hj haz t
    have hbz : b j = 0 := by rw [(hw j hj).1]; simp [amplitude, haz]
    simp [α, jetAngle, PositiveDensity.reparametrize, unitAngle,
      blendedAngle, baseAngle, hbz, (hw j hj).2.1, hz j hj]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open TransverseSmallFunction
theorem calibrated_controlled_angle {C K L U Ω P : Set Base}
    (hC : IsCompact C) (hK : IsCompact K) (hL : IsCompact L)
    (hCL : C ⊆ L) (hKL : K ⊆ L) (hKU : Disjoint K (closure U))
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {R u v a : Base → ℝ} (hR : ContDiffOn ℝ ∞ R Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (ha : ContDiffOn ℝ ∞ a Ω)
    (hRp : ∀ x ∈ Ω, 0 < R x)
    (hquad : ∀ x ∈ Ω, R x ^ 2 = u x ^ 2 + v x ^ 2 + a x ^ 2)
    (hup : ∀ x ∈ U, 0 < u x) (hvz : ∀ x ∈ U, v x = 0)
    (hap : ∀ x ∈ L \ C, 0 < a x) (T : ℝ) :
    ∃ Z : Set Base, IsOpen Z ∧ L ⊆ Z ∧ Z ⊆ Ω ∧
      ∃ α : Base × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
        (∀ x ∈ Z, Function.Periodic (fun t => α (x, t)) 1) ∧
        (∀ x ∈ Z, (∫ t in 0..1, ![Real.cos (α (x, t)), Real.sin (α (x, t))]) =
          ![u x / R x, v x / R x]) ∧
        (∃ W : Set Base, IsOpen W ∧ C ⊆ W ∧ W ⊆ U ∧
          ∀ x ∈ W, a x = 0 → ∀ t, α (x, t) = 0) ∧
        ∃ τ : Base → ℝ,
          (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
            deriv (fun t => α (x, t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
          ∀ x ∈ K, T < fderiv ℝ (fun y => α (y, 0)) x (0, 1) ∧
            T < fderiv ℝ (fun y => α (y, τ x)) x (0, 1) := by
  obtain ⟨c, hc, V₀, hV₀, hLV₀, hV₀Ω, hcL, W, hW, hCW, hWU, b, s, hb, hs, _, hbp, hw, hshape⟩ :=
    calibrated_collar_data hC hL hCL hU hΩ hCU hUΩ hLΩ hR hu hv ha hRp hquad hup hvz hap
  let O := Ω \ closure W
  have hO : IsOpen O := hΩ.sdiff isClosed_closure
  have hKO : K ⊆ O := by
    intro x hx
    exact ⟨hLΩ (hKL hx), fun hxw => Set.disjoint_left.mp hKU hx (closure_mono hWU hxw)⟩
  have hOW : Disjoint O W := by
    apply Set.disjoint_left.mpr
    exact fun _ hx hw' => hx.2 (subset_closure hw')
  have hpos : ∀ x ∈ K, 0 < b x := by
    intro x hx
    exact hbp x ⟨hKL hx, fun hw' => Set.disjoint_left.mp hOW (hKO hx) hw'⟩
  obtain ⟨h, hh, _, hhs, _, V, hV, hLV, ρ, hρ, _, _, _, _, hα, hper, hmean,
    hturn, hlarge⟩ := controlled_collar_loop hK hL hKL hO hKO hOW hW hC.isClosed hCW
      hP hPK hlocal hb (a := b) (A := fun _ => Real.pi + 1) contDiff_const hs hc hpos
      (fun x hx => ⟨(hw x hx).2.1, (hw x hx).2.2⟩) hshape T (by norm_num : (0 : ℝ) < 1)
  let α := normalizedAngle ρ b (fun _ => Real.pi + 1) s h
  have hz (x : Base) (hx : x ∈ W) : h x = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp hOW
      (hhs (subset_tsupport h (Function.mem_support.mpr hn))) hx
  refine ⟨V ∩ V₀, hV.inter hV₀, subset_inter hLV hLV₀, inter_subset_right.trans hV₀Ω,
    α, hα.mono (prod_mono inter_subset_left (Subset.rfl)), ?_, ?_, ?_,
    (fun x => PositiveDensity.clock ρ x (1 / 2)), hturn, hlarge⟩
  · exact fun x hx => hper x hx.1
  · intro x hx
    exact (hmean x hx.1).trans (hcL x hx.2)
  · refine ⟨W, hW, hCW, hWU, ?_⟩
    intro x hx haz t
    have hbz : b x = 0 := by rw [(hw x hx).1]; simp [amplitude, haz]
    simp [α, normalizedAngle, PositiveDensity.reparametrize, unitAngle,
      blendedAngle, baseAngle, hbz, (hw x hx).2.1, hz x hx]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes TransverseSmallFunction
lemma scaled_coordinates_reconstruct {e₁ e₂ v : Vec} {R : ℝ} (hR : R ≠ 0)
    (hr : planeLift e₁ e₂ (planeCoordinates e₁ e₂ v) = v) :
    R • planeLift e₁ e₂ ![(v ⬝ᵥ e₁) / R, (v ⬝ᵥ e₂) / R] = v := by
  calc
    _ = planeLift e₁ e₂ (planeCoordinates e₁ e₂ v) := by
      ext i
      simp only [planeLift_apply, planeCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
    _ = v := hr
theorem geometric_controlled_velocity {C₀ K L U Ω P : Set Base}
    (hC₀ : IsCompact C₀) (hK : IsCompact K) (hL : IsCompact L)
    (hCL : C₀ ⊆ L) (hKL : K ⊆ L) (hKU : Disjoint K (closure U))
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C₀ ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {X Y C v e₁ e₂ : Base → Vec} {a : Base → ℝ}
    (hv : ContDiffOn ℝ ∞ v Ω) (he₁ : ContDiffOn ℝ ∞ e₁ Ω)
    (he₂ : ContDiffOn ℝ ∞ e₂ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hD : ∀ x ∈ Ω, gramDet (Y x) (C x) ≠ 0)
    (hframe : ∀ x ∈ Ω, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hvproj : ∀ x ∈ Ω, v x = realNormalPart (Y x) (C x) (X x))
    (hcollar : ∀ x ∈ U, v x ≠ 0 ∧ e₁ x = normalize (v x))
    (hn : ∀ x ∈ Ω, v x ≠ 0 ∨ a x ≠ 0)
    (hap : ∀ x ∈ L \ C₀, 0 < a x) (T : ℝ) :
    ∃ Z : Set Base, IsOpen Z ∧ L ⊆ Z ∧ Z ⊆ Ω ∧
      ∃ α : Base × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
        (∀ x ∈ Z, Function.Periodic (fun t => α (x, t)) 1) ∧
        ∃ V : Base × ℝ → Vec, ContDiffOn ℝ ∞ V (Z ×ˢ univ) ∧
          (∀ z, V z = velocityRadius (v z.1) (a z.1) • direction (e₁ z.1) (e₂ z.1) (α z)) ∧
          (∀ x ∈ Z, (∫ t in 0..1, V (x, t)) = v x) ∧
          (∀ x ∈ Z, ∀ t, V (x, t) ⬝ᵥ V (x, t) = v x ⬝ᵥ v x + a x ^ 2) ∧
          (∀ x ∈ Z, ∀ t,
            (X x - v x + V (x, t)) ⬝ᵥ (X x - v x + V (x, t)) = X x ⬝ᵥ X x + a x ^ 2 ∧
            (X x - v x + V (x, t)) ⬝ᵥ Y x = X x ⬝ᵥ Y x) ∧
          (∃ W : Set Base, IsOpen W ∧ C₀ ⊆ W ∧ W ⊆ U ∧
            ∀ x ∈ W, a x = 0 → ∀ t, V (x, t) = v x) ∧
          ∃ τ : Base → ℝ,
            (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
              deriv (fun t => α (x, t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
            ∀ x ∈ K, T < fderiv ℝ (fun y => α (y, 0)) x (0, 1) ∧
              T < fderiv ℝ (fun y => α (y, τ x)) x (0, 1) := by
  let R := fun x => velocityRadius (v x) (a x)
  let u := fun x => v x ⬝ᵥ e₁ x
  let w := fun x => v x ⬝ᵥ e₂ x
  have hR := velocityRadius_smoothOn hv ha hn
  have hRp : ∀ x ∈ Ω, 0 < R x := fun x hx => velocityRadius_pos (hn x hx)
  have hvperp (x : Base) (hx : x ∈ Ω) : Y x ⬝ᵥ v x = 0 ∧ C x ⬝ᵥ v x = 0 := by
    rw [hvproj x hx]
    exact realNormalPart_perp (Y x) (C x) (X x) (hD x hx)
  have hreconstruct (x : Base) (hx : x ∈ Ω) :
      planeLift (e₁ x) (e₂ x) (planeCoordinates (e₁ x) (e₂ x) (v x)) = v x := by
    obtain ⟨h1, h2, h12, hy1, hc1, hy2, hc2⟩ := hframe x hx
    exact plane_coordinates_reconstruct (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
  have hquad (x : Base) (hx : x ∈ Ω) : R x ^ 2 = u x ^ 2 + w x ^ 2 + a x ^ 2 := by
    obtain ⟨h1, h2, h12, hy1, hc1, hy2, hc2⟩ := hframe x hx
    have hlen := plane_coordinates_length (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
    change velocityRadius (v x) (a x) ^ 2 = _
    rw [velocityRadius_sq, ← hlen]
  have huc (x : Base) (hx : x ∈ U) : 0 < u x ∧ w x = 0 := by
    exact collar_coordinates (hcollar x hx).1 (hcollar x hx).2 (hframe x (hUΩ hx)).2.2.1
  obtain ⟨Z, hZ, hLZ, hZΩ, α, hα, hper, hmean, ⟨W, hW, hCW, hWU, hzero⟩, τ, ht, hlarge⟩ :=
    CollarVelocity.calibrated_controlled_angle hC₀ hK hL hCL hKL hKU hU hΩ hCU hUΩ hLΩ
      hP hPK hlocal hR (dot_smoothOn hv he₁) (dot_smoothOn hv he₂) ha hRp hquad
      (fun x hx => (huc x hx).1) (fun x hx => (huc x hx).2) hap T
  let V : Base × ℝ → Vec := fun z => R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs : ContDiffOn ℝ ∞ V (Z ×ˢ univ) :=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1))))
  have hVl (x : Base) (hx : x ∈ Z) (t : ℝ) :
      V (x, t) ⬝ᵥ V (x, t) = v x ⬝ᵥ v x + a x ^ 2 := by
    obtain ⟨h1, h2, h12, _, _, _, _⟩ := hframe x (hZΩ hx)
    exact (planeLift_scaled_length (p := ![Real.cos (α (x, t)), Real.sin (α (x, t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (x, t))) (R x)).trans
      (velocityRadius_sq (v x) (a x))
  refine ⟨Z, hZ, hLZ, hZΩ, α, hα, hper, V, hVs, (fun _ => rfl), ?_, hVl, ?_,
    ⟨W, hW, hCW, hWU, ?_⟩, τ, ht, hlarge⟩
  · intro x hx
    have hcont := (LocalPeriodicCalculus.smooth_slice hZ hα hx).continuous
    have hp : Continuous (fun t => ![Real.cos (α (x, t)), Real.sin (α (x, t))]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp hcont
      · exact Real.continuous_sin.comp hcont
    exact (planeLift_mean (e₁ x) (e₂ x) (R x) hp (hmean x hx)).trans
      (scaled_coordinates_reconstruct (hRp x (hZΩ hx)).ne' (hreconstruct x (hZΩ hx)))
  · intro x hx t
    have hf := hframe x (hZΩ hx)
    have hpY : Y x ⬝ᵥ V (x, t) = 0 := by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction, dotProduct_add, dotProduct_smul, hf.2.2.2.1, hf.2.2.2.2.2.1]
    have hpC : C x ⬝ᵥ V (x, t) = 0 := by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction, dotProduct_add, dotProduct_smul, hf.2.2.2.2.1, hf.2.2.2.2.2.2]
    have hq := real_leading_metric (hD x (hZΩ hx)) hpY hpC (by rw [← hvproj x (hZΩ hx)]; exact hVl x hx t)
    simpa only [leadingTangent, ← hvproj x (hZΩ hx)] using hq
  · intro x hx haz t
    change R x • direction (e₁ x) (e₂ x) (α (x, t)) = v x
    rw [hzero x hx haz t]
    simp only [direction, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    change velocityRadius (v x) (a x) • e₁ x = v x
    rw [haz, (hcollar x (hWU hx)).2]
    simpa only [velocityRadius, zero_pow (by decide : 2 ≠ 0), add_zero] using
      norm_smul_normalize (hcollar x (hWU hx)).1
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes TransverseSmallFunction
theorem geometric_jet_velocity {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {K O P : Set Base} {C₀ L U Ω : Set CollarVelocity.JetBase}
    (hC₀ : IsCompact C₀) (hK : IsCompact K) (hL : IsCompact L)
    (hCL : C₀ ⊆ L) (hKL : MapsTo (CollarVelocity.jetSection F) K L)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOU : ∀ j ∈ U, j.1 ∉ O)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C₀ ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {X Y C v e₁ e₂ : CollarVelocity.JetBase → Vec} {a : CollarVelocity.JetBase → ℝ}
    (hv : ContDiffOn ℝ ∞ v Ω) (he₁ : ContDiffOn ℝ ∞ e₁ Ω)
    (he₂ : ContDiffOn ℝ ∞ e₂ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hD : ∀ x ∈ Ω, gramDet (Y x) (C x) ≠ 0)
    (hframe : ∀ x ∈ Ω, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hvproj : ∀ x ∈ Ω, v x = realNormalPart (Y x) (C x) (X x))
    (hcollar : ∀ x ∈ U, v x ≠ 0 ∧ e₁ x = normalize (v x))
    (hn : ∀ x ∈ Ω, v x ≠ 0 ∨ a x ≠ 0)
    (hap : ∀ x ∈ L \ C₀, 0 < a x) (T : ℝ) :
    ∃ Z : Set CollarVelocity.JetBase, IsOpen Z ∧ L ⊆ Z ∧ Z ⊆ Ω ∧
      ∃ α : CollarVelocity.JetBase × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
        (∀ x ∈ Z, Function.Periodic (fun t => α (x, t)) 1) ∧
        ∃ V : CollarVelocity.JetBase × ℝ → Vec, ContDiffOn ℝ ∞ V (Z ×ˢ univ) ∧
          (∀ z, V z = velocityRadius (v z.1) (a z.1) • direction (e₁ z.1) (e₂ z.1) (α z)) ∧
          (∀ x ∈ Z, (∫ t in 0..1, V (x, t)) = v x) ∧
          (∀ x ∈ Z, ∀ t, V (x, t) ⬝ᵥ V (x, t) = v x ⬝ᵥ v x + a x ^ 2) ∧
          (∀ x ∈ Z, ∀ t,
            (X x - v x + V (x, t)) ⬝ᵥ (X x - v x + V (x, t)) = X x ⬝ᵥ X x + a x ^ 2 ∧
            (X x - v x + V (x, t)) ⬝ᵥ Y x = X x ⬝ᵥ Y x) ∧
          (∃ W : Set CollarVelocity.JetBase, IsOpen W ∧ C₀ ⊆ W ∧ W ⊆ U ∧
            ∀ x ∈ W, a x = 0 → ∀ t, V (x, t) = v x) ∧
          ∃ τ : Base → ℝ,
            (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
              deriv (fun t => α (CollarVelocity.jetSection F x, t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
            ∀ x ∈ K, T < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y, 0)) x (0, 1) ∧
              T < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y, τ x)) x (0, 1) := by
  let R := fun x => velocityRadius (v x) (a x)
  let u := fun x => v x ⬝ᵥ e₁ x
  let w := fun x => v x ⬝ᵥ e₂ x
  have hR := velocityRadius_smoothOn hv ha hn
  have hRp : ∀ x ∈ Ω, 0 < R x := fun x hx => velocityRadius_pos (hn x hx)
  have hvperp (x : CollarVelocity.JetBase) (hx : x ∈ Ω) : Y x ⬝ᵥ v x = 0 ∧ C x ⬝ᵥ v x = 0 := by
    rw [hvproj x hx]
    exact realNormalPart_perp (Y x) (C x) (X x) (hD x hx)
  have hreconstruct (x : CollarVelocity.JetBase) (hx : x ∈ Ω) :
      planeLift (e₁ x) (e₂ x) (planeCoordinates (e₁ x) (e₂ x) (v x)) = v x := by
    obtain ⟨h1, h2, h12, hy1, hc1, hy2, hc2⟩ := hframe x hx
    exact plane_coordinates_reconstruct (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
  have hquad (x : CollarVelocity.JetBase) (hx : x ∈ Ω) : R x ^ 2 = u x ^ 2 + w x ^ 2 + a x ^ 2 := by
    obtain ⟨h1, h2, h12, hy1, hc1, hy2, hc2⟩ := hframe x hx
    have hlen := plane_coordinates_length (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
    change velocityRadius (v x) (a x) ^ 2 = _
    rw [velocityRadius_sq, ← hlen]
  have huc (x : CollarVelocity.JetBase) (hx : x ∈ U) : 0 < u x ∧ w x = 0 := by
    exact collar_coordinates (hcollar x hx).1 (hcollar x hx).2 (hframe x (hUΩ hx)).2.2.1
  obtain ⟨Z, hZ, hLZ, hZΩ, α, hα, hper, hmean, ⟨W, hW, hCW, hWU, hzero⟩, τ, ht, hlarge⟩ :=
    CollarVelocity.calibrated_jet_angle hF hK hC₀ hL hCL hKL hO hKO hOU hU hΩ hCU hUΩ hLΩ
      hP hPK hlocal hR (dot_smoothOn hv he₁) (dot_smoothOn hv he₂) ha hRp hquad
      (fun x hx => (huc x hx).1) (fun x hx => (huc x hx).2) hap T
  let V : CollarVelocity.JetBase × ℝ → Vec := fun z => R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs : ContDiffOn ℝ ∞ V (Z ×ˢ univ) :=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1))))
  have hVl (x : CollarVelocity.JetBase) (hx : x ∈ Z) (t : ℝ) :
      V (x, t) ⬝ᵥ V (x, t) = v x ⬝ᵥ v x + a x ^ 2 := by
    obtain ⟨h1, h2, h12, _, _, _, _⟩ := hframe x (hZΩ hx)
    exact (planeLift_scaled_length (p := ![Real.cos (α (x, t)), Real.sin (α (x, t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (x, t))) (R x)).trans
      (velocityRadius_sq (v x) (a x))
  refine ⟨Z, hZ, hLZ, hZΩ, α, hα, hper, V, hVs, (fun _ => rfl), ?_, hVl, ?_,
    ⟨W, hW, hCW, hWU, ?_⟩, τ, ht, hlarge⟩
  · intro x hx
    have hcont := (LocalPeriodicCalculus.smooth_slice hZ hα hx).continuous
    have hp : Continuous (fun t => ![Real.cos (α (x, t)), Real.sin (α (x, t))]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp hcont
      · exact Real.continuous_sin.comp hcont
    exact (planeLift_mean (e₁ x) (e₂ x) (R x) hp (hmean x hx)).trans
      (scaled_coordinates_reconstruct (hRp x (hZΩ hx)).ne' (hreconstruct x (hZΩ hx)))
  · intro x hx t
    have hf := hframe x (hZΩ hx)
    have hpY : Y x ⬝ᵥ V (x, t) = 0 := by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction, dotProduct_add, dotProduct_smul, hf.2.2.2.1, hf.2.2.2.2.2.1]
    have hpC : C x ⬝ᵥ V (x, t) = 0 := by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction, dotProduct_add, dotProduct_smul, hf.2.2.2.2.1, hf.2.2.2.2.2.2]
    have hq := real_leading_metric (hD x (hZΩ hx)) hpY hpC (by rw [← hvproj x (hZΩ hx)]; exact hVl x hx t)
    simpa only [leadingTangent, ← hvproj x (hZΩ hx)] using hq
  · intro x hx haz t
    change R x • direction (e₁ x) (e₂ x) (α (x, t)) = v x
    rw [hzero x hx haz t]
    simp only [direction, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    change velocityRadius (v x) (a x) • e₁ x = v x
    rw [haz, (hcollar x (hWU hx)).2]
    simpa only [velocityRadius, zero_pow (by decide : 2 ≠ 0), add_zero] using
      norm_smul_normalize (hcollar x (hWU hx)).1
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceJetCoordinates
open RealModes SmallModes WeightedEstimates
public def baseEquiv : JetPolynomial.Base ≃L[ℝ] Base :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
@[simp] lemma baseEquiv_apply (p : JetPolynomial.Base) : baseEquiv p = (p 0, p 1) := rfl
@[simp] lemma baseEquiv_zero : baseEquiv (JetPolynomial.coordinateVector 0) = dx := by
  simp [baseEquiv_apply, JetPolynomial.coordinateVector, dx]
@[simp] lemma baseEquiv_one : baseEquiv (JetPolynomial.coordinateVector 1) = dy := by
  simp [baseEquiv_apply, JetPolynomial.coordinateVector, dy]
public def decode (J : JetPolynomial.LowJet) : CollarVelocity.JetBase :=
  ((J (.inl 0), J (.inl 1)), fun i a =>
    J (.inr (![1, 2, 3, 4, 6] i, a)))
lemma decode_smooth : ContDiff ℝ ∞ decode := by
  apply ContDiff.prodMk
  · exact (ContinuousLinearMap.proj (.inl 0) : JetPolynomial.LowJet →L[ℝ] ℝ).contDiff.prodMk
      (ContinuousLinearMap.proj (.inl 1) : JetPolynomial.LowJet →L[ℝ] ℝ).contDiff
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro a
    exact (ContinuousLinearMap.proj (.inr (![1, 2, 3, 4, 6] i, a)) :
      JetPolynomial.LowJet →L[ℝ] ℝ).contDiff
lemma directional_chart (f : Base → ℝ) (hf : ContDiff ℝ ∞ f) (w : List (Fin 2)) :
    iteratedDirectional (w.map JetPolynomial.coordinateVector) (f ∘ baseEquiv) =
      (iteratedDirectional (w.map (fun i => baseEquiv (JetPolynomial.coordinateVector i))) f) ∘ baseEquiv := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, iteratedDirectional]
    rw [ih]
    funext p
    have hs : ContDiff ℝ ∞
        (iteratedDirectional (w.map (fun i => baseEquiv (JetPolynomial.coordinateVector i))) f) :=
      contDiffOn_univ.mp (contDiffOn_iteratedDirectional isOpen_univ hf.contDiffOn _)
    rw [fderiv_comp p (hs.differentiable (by simp) _) baseEquiv.differentiableAt,
      baseEquiv.fderiv, ContinuousLinearMap.comp_apply]
    rfl
lemma directional_component {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (w : List Base) (a : Fin 4) :
    iteratedDirectional w (fun p => F p a) = fun p => iteratedDirectional w F p a := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [iteratedDirectional]
    rw [ih]
    funext p
    have hs : ContDiff ℝ ∞ (iteratedDirectional w F) :=
      contDiffOn_univ.mp (contDiffOn_iteratedDirectional isOpen_univ hF.contDiffOn w)
    rw [fderiv_apply (hs.differentiable (by simp) p) a]
    rfl
theorem decode_lowJet {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : JetPolynomial.Base) :
    decode (JetPolynomial.lowJet (F ∘ baseEquiv) p) = CollarVelocity.jetSection F (baseEquiv p) := by
  apply Prod.ext
  · rfl
  · funext i a
    change JetPolynomial.jet (F ∘ baseEquiv) (JetPolynomial.lowWord (![1, 2, 3, 4, 6] i)) a p =
      realTwoJet F (baseEquiv p) i a
    have he (w : List (Fin 2)) : JetPolynomial.jet (F ∘ baseEquiv) w a p =
        iteratedDirectional (w.map (fun j => baseEquiv (JetPolynomial.coordinateVector j))) F (baseEquiv p) a := by
      change iteratedDirectional (w.map JetPolynomial.coordinateVector)
        ((fun q => F q a) ∘ baseEquiv) p = _
      rw [directional_chart _ (contDiff_pi.mp hF a) w, Function.comp_apply, directional_component hF]
    rw [he]
    fin_cases i <;> simp [JetPolynomial.lowWord, realTwoJet, iteratedDirectional, coordDeriv,
      JetPolynomial.coordinateVector, dx, dy] <;> rfl
end ClosedSurfaceR4.SurfaceJetCoordinates
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetVelocityCoordinates
open RealModes JetPolynomial
public abbrev Euclidean := EuclideanSpace ℝ (Fin 4)
public def toEuclidean : RVec 4 ≃L[ℝ] Euclidean := spaceCoordinates.symm
lemma inner_toEuclidean (v w : RVec 4) :
    inner ℝ (toEuclidean v) (toEuclidean w) = v ⬝ᵥ w := by
  simpa [toEuclidean] using (spaceCoordinates_dot (spaceCoordinates.symm v)
    (spaceCoordinates.symm w)).symm
lemma gram_toEuclidean (v w : RVec 4) :
    PeriodicCorrector.gramDet (toEuclidean v) (toEuclidean w) =
      NormalFrame.gramDet v w := by
  simp only [PeriodicCorrector.gramDet, NormalFrame.gramDet, inner_toEuclidean]
public def slot (i : Fin 7) (J : LowJet) : RVec 4 := fun a => J (.inr (i, a))
lemma slot_smooth (i : Fin 7) : ContDiff ℝ ∞ (slot i) := by
  apply contDiff_pi.mpr
  intro a
  exact (ContinuousLinearMap.proj (.inr (i, a)) : LowJet →L[ℝ] ℝ).contDiff
lemma slot_decode_x (J : LowJet) : (SurfaceJetCoordinates.decode J).2 0 = slot 1 J := rfl
lemma slot_decode_y (J : LowJet) : (SurfaceJetCoordinates.decode J).2 1 = slot 2 J := rfl
lemma slot_decode_yy (J : LowJet) : (SurfaceJetCoordinates.decode J).2 4 = slot 6 J := rfl
lemma slot_y_derivative {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (p : JetPolynomial.Base) :
    fderiv ℝ (fun q => slot 2 (lowJet G q)) p (coordinateVector 1) = slot 6 (lowJet G p) := by
  funext a
  have hs := (slot_smooth 2).comp (lowJet_smooth hG)
  have he := congrArg (fun L : JetPolynomial.Base →L[ℝ] ℝ => L (coordinateVector 1))
    (fderiv_apply (hs.differentiable (by simp) p) a)
  calc
    _ = fderiv ℝ (fun q => lowJet G q (.inr (2, a))) p (coordinateVector 1) := he.symm
    _ = lowDerivative G 1 p (.inr (2, a)) := lowJet_coordinate_derivative G 1 _ p
    _ = slot 6 (lowJet G p) a := rfl
lemma euclidean_y_derivative {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (p : JetPolynomial.Base) :
    fderiv ℝ (fun q => toEuclidean (slot 2 (lowJet G q))) p (coordinateVector 1) =
      toEuclidean (slot 6 (lowJet G p)) := by
  have hs := (slot_smooth 2).comp (lowJet_smooth hG)
  have hd := (toEuclidean.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _ = toEuclidean (fderiv ℝ (fun q => slot 2 (lowJet G q)) p (coordinateVector 1)) :=
      congrArg (fun L : JetPolynomial.Base →L[ℝ] Euclidean => L (coordinateVector 1)) hd
    _ = _ := congrArg toEuclidean (slot_y_derivative hG p)
lemma tangential_part_perp (X Y C w : RVec 4)
    (hY : Y ⬝ᵥ w = 0) (hC : C ⬝ᵥ w = 0) :
    (X - realNormalPart Y C X) ⬝ᵥ w = 0 := by
  simp only [realNormalPart, sub_dotProduct, smul_dotProduct, hY, hC,
    smul_eq_mul, mul_zero, sub_zero, sub_self]
end ClosedSurfaceR4.JetVelocityCoordinates
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates CovarianceCorrector
open LocalPeriodicExpansion LocalPeriodicCalculus
public def normal (J : LowJet) : RVec 4 := realNormalPart (slot 2 J) (slot 6 J) (slot 1 J)
public def tangent (J : LowJet) : RVec 4 := slot 1 J - normal J
public structure Loop (O : TopologicalSpace.Opens LowJet) where
  amplitude : LowJet → ℝ
  smoothAmplitude : ContDiffOn ℝ ∞ amplitude O
  velocity : LowJet × ℝ → RVec 4
  smoothVelocity : ContDiffOn ℝ ∞ velocity (O ×ˢ univ)
  periodic : ∀ J ∈ O, Function.Periodic (fun t => velocity (J, t)) 1
  gram_ne : ∀ J ∈ O, NormalFrame.gramDet (slot 2 J) (slot 6 J) ≠ 0
  nonzero : ∀ J ∈ O, normal J ≠ 0 ∨ amplitude J ≠ 0
  perpY : ∀ J ∈ O, ∀ t, slot 2 J ⬝ᵥ velocity (J, t) = 0
  perpC : ∀ J ∈ O, ∀ t, slot 6 J ⬝ᵥ velocity (J, t) = 0
  length : ∀ J ∈ O, ∀ t, velocity (J, t) ⬝ᵥ velocity (J, t) =
    normal J ⬝ᵥ normal J + amplitude J ^ 2
  mean : ∀ J ∈ O, (∫ t in 0..1, velocity (J, t)) = normal J
namespace Loop
variable {O : TopologicalSpace.Opens LowJet} (l : Loop O)
include l in
lemma smoothNormal : ContDiffOn ℝ ∞ normal O := by
  intro J hJ
  exact (contDiffAt_realNormalPart (slot_smooth 2).contDiffAt
    (slot_smooth 6).contDiffAt (slot_smooth 1).contDiffAt (l.gram_ne J hJ)).contDiffWithinAt
include l in
lemma smoothTangent : ContDiffOn ℝ ∞ tangent O := (slot_smooth 1).contDiffOn.sub l.smoothNormal
public def q (J : LowJet) : ℝ := normal J ⬝ᵥ normal J + l.amplitude J ^ 2
lemma smoothQ : ContDiffOn ℝ ∞ l.q O :=
  (VelocityFrame.dot_smoothOn l.smoothNormal l.smoothNormal).add (l.smoothAmplitude.pow 2)
lemma q_pos {J : LowJet} (hJ : J ∈ O) : 0 < l.q J := by
  exact Real.sqrt_pos.mp (VelocityFrame.velocityRadius_pos (l.nonzero J hJ))
public def euclideanVelocity : LowJet → C(Period, Euclidean) :=
  bundleOn (fun z => JetVelocityCoordinates.toEuclidean (l.velocity z)) O O.isOpen
    (JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn l.smoothVelocity)
    (fun J hJ t => congrArg JetVelocityCoordinates.toEuclidean (l.periodic J hJ t))
lemma euclideanVelocity_apply {J : LowJet} (hJ : J ∈ O) (t : ℝ) :
    l.euclideanVelocity J (t : Period) = JetVelocityCoordinates.toEuclidean (l.velocity (J, t)) :=
  bundleOn_apply _ _ _ _ _ hJ t
lemma euclideanVelocity_smooth :
    ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => l.euclideanVelocity z.1 (z.2 : Period))
      (O ×ˢ univ) := bundleOn_smooth _ _ _ _ _
lemma euclideanVelocity_mean {J : LowJet} (hJ : J ∈ O) :
    average (l.euclideanVelocity J) = JetVelocityCoordinates.toEuclidean (normal J) := by
  rw [average, ← PeriodicPrimitive.integral_lift_eq_haar]
  simp only [l.euclideanVelocity_apply hJ]
  have hi : IntervalIntegrable (fun t => l.velocity (J, t)) MeasureTheory.volume 0 1 :=
    (smooth_slice O.isOpen l.smoothVelocity hJ).continuous.intervalIntegrable 0 1
  exact (JetVelocityCoordinates.toEuclidean.toContinuousLinearMap.intervalIntegral_comp_comm hi).trans
    (congrArg JetVelocityCoordinates.toEuclidean (l.mean J hJ))
lemma euclideanVelocity_length {J : LowJet} (hJ : J ∈ O) (t : Period) :
    inner ℝ (l.euclideanVelocity J t) (l.euclideanVelocity J t) = l.q J := by
  refine Quotient.inductionOn' t ?_
  intro t
  rw [l.euclideanVelocity_apply hJ, inner_toEuclidean]
  exact l.length J hJ t
public def plane (J : LowJet) : Submodule ℝ Euclidean :=
  LinearMap.ker (innerSL ℝ (JetVelocityCoordinates.toEuclidean (slot 2 J))).toLinearMap ⊓
    LinearMap.ker (innerSL ℝ (JetVelocityCoordinates.toEuclidean (slot 6 J))).toLinearMap
lemma mem_plane {J : LowJet} {w : Euclidean} :
    w ∈ plane J ↔ inner ℝ (JetVelocityCoordinates.toEuclidean (slot 2 J)) w = 0 ∧
      inner ℝ (JetVelocityCoordinates.toEuclidean (slot 6 J)) w = 0 := Iff.rfl
lemma tangent_perp {J : LowJet} {w : Euclidean} (hw : w ∈ plane J) :
    inner ℝ (JetVelocityCoordinates.toEuclidean (tangent J)) w = 0 := by
  obtain ⟨hy, hc⟩ := mem_plane.mp hw
  have hw' : JetVelocityCoordinates.toEuclidean (JetVelocityCoordinates.toEuclidean.symm w) = w := JetVelocityCoordinates.toEuclidean.apply_symm_apply w
  rw [← hw', inner_toEuclidean] at hy hc ⊢
  exact tangential_part_perp _ _ _ _ hy hc
public def geometry {S : TopologicalSpace.Opens JetPolynomial.Base}
    (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) : Geometry (E := Euclidean) S (coordinateVector 1) where
  plane p := plane (lowJet G p)
  Y p := JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G p))
  C p := JetVelocityCoordinates.toEuclidean (slot 6 (lowJet G p))
  X₀ p := JetVelocityCoordinates.toEuclidean (tangent (lowJet G p))
  smoothY := (JetVelocityCoordinates.toEuclidean.contDiff.comp ((slot_smooth 2).comp (lowJet_smooth hG))).contDiffOn
  smoothC := (JetVelocityCoordinates.toEuclidean.contDiff.comp ((slot_smooth 6).comp (lowJet_smooth hG))).contDiffOn
  smoothX₀ := JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn
    (l.smoothTangent.comp (lowJet_smooth hG).contDiffOn hGO)
  derivativeY p _ := euclidean_y_derivative hG p
  gram_ne p hp := by rw [gram_toEuclidean]; exact l.gram_ne _ (hGO hp)
  perpY _ _ _ hw := (mem_plane.mp hw).1
  perpC _ _ _ hw := (mem_plane.mp hw).2
  perpX₀ _ _ _ hw := tangent_perp hw
  V := Family.ofLocal (fun p => l.euclideanVelocity (lowJet G p))
    (l.euclideanVelocity_smooth.comp
      ((lowJet_smooth hG).contDiffOn.comp contDiffOn_fst (fun z _ => mem_univ z.1)
        |>.prodMk contDiffOn_snd) (fun z hz => ⟨hGO hz.1, mem_univ z.2⟩))
  V_mem p hp t := by
    rw [Family.ofLocal_apply _ _ hp]
    refine Quotient.inductionOn' t ?_
    intro t
    rw [l.euclideanVelocity_apply (hGO hp)]
    apply mem_plane.mpr
    constructor
    · rw [inner_toEuclidean]; exact l.perpY _ (hGO hp) t
    · rw [inner_toEuclidean]; exact l.perpC _ (hGO hp) t
  q p := l.q (lowJet G p)
  smoothq := l.smoothQ.comp (lowJet_smooth hG).contDiffOn hGO
  q_pos _ hp := l.q_pos (hGO hp)
  circle p hp t := by
    rw [Family.ofLocal_apply _ _ hp]
    exact l.euclideanVelocity_length (hGO hp) t
end Loop
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates SurfaceJetCoordinates
public def jetDomain (Ω : TopologicalSpace.Opens CollarVelocity.JetBase) :
    TopologicalSpace.Opens LowJet :=
  ⟨decode ⁻¹' Ω, Ω.isOpen.preimage decode_smooth.continuous⟩
public def Loop.ofGeometric {Ω : TopologicalSpace.Opens CollarVelocity.JetBase}
    {a : CollarVelocity.JetBase → ℝ} {V : CollarVelocity.JetBase × ℝ → RVec 4}
    (ha : ContDiffOn ℝ ∞ a Ω) (hV : ContDiffOn ℝ ∞ V (Ω ×ˢ univ))
    (hper : ∀ j ∈ Ω, Function.Periodic (fun t => V (j, t)) 1)
    (hD : ∀ j ∈ Ω, NormalFrame.gramDet (j.2 1) (j.2 4) ≠ 0)
    (hn : ∀ j ∈ Ω, realNormalPart (j.2 1) (j.2 4) (j.2 0) ≠ 0 ∨ a j ≠ 0)
    (hy : ∀ j ∈ Ω, ∀ t, j.2 1 ⬝ᵥ V (j, t) = 0)
    (hc : ∀ j ∈ Ω, ∀ t, j.2 4 ⬝ᵥ V (j, t) = 0)
    (hlen : ∀ j ∈ Ω, ∀ t, V (j, t) ⬝ᵥ V (j, t) =
      realNormalPart (j.2 1) (j.2 4) (j.2 0) ⬝ᵥ
        realNormalPart (j.2 1) (j.2 4) (j.2 0) + a j ^ 2)
    (hm : ∀ j ∈ Ω, (∫ t in 0..1, V (j, t)) = realNormalPart (j.2 1) (j.2 4) (j.2 0)) :
    Loop (jetDomain Ω) where
  amplitude := a ∘ decode
  smoothAmplitude := ha.comp decode_smooth.contDiffOn (fun _ hJ => hJ)
  velocity z := V (decode z.1, z.2)
  smoothVelocity := hV.comp
    ((decode_smooth.contDiffOn.comp contDiffOn_fst (fun z _ => mem_univ z.1)).prodMk
      contDiffOn_snd) (fun _ hz => ⟨hz.1, hz.2⟩)
  periodic J hJ := hper (decode J) hJ
  gram_ne J hJ := hD (decode J) hJ
  nonzero J hJ := hn (decode J) hJ
  perpY J hJ := hy (decode J) hJ
  perpC J hJ := hc (decode J) hJ
  length J hJ := hlen (decode J) hJ
  mean J hJ := hm (decode J) hJ
lemma actual_jet_mem {Ω : TopologicalSpace.Opens CollarVelocity.JetBase}
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : JetPolynomial.Base}
    (hp : CollarVelocity.jetSection F (baseEquiv p) ∈ Ω) :
    lowJet (F ∘ baseEquiv) p ∈ jetDomain Ω := by
  change decode (lowJet (F ∘ baseEquiv) p) ∈ Ω
  rwa [decode_lowJet hF]
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates SurfaceJetCoordinates
open VelocityFrame NormalFrame TransverseSmallFunction
public def jetNormal (j : CollarVelocity.JetBase) : Vec :=
  realNormalPart (j.2 1) (j.2 4) (j.2 0)
lemma jetSlot_smooth (i : Fin 5) :
    ContDiff ℝ ∞ (fun j : CollarVelocity.JetBase => j.2 i) :=
  (ContinuousLinearMap.proj i : RealTwoJet →L[ℝ] Vec).contDiff.comp contDiff_snd
lemma jetNormal_smooth {Ω : Set CollarVelocity.JetBase}
    (hD : ∀ j ∈ Ω, gramDet (j.2 1) (j.2 4) ≠ 0) :
    ContDiffOn ℝ ∞ jetNormal Ω := by
  intro j hj
  exact (contDiffAt_realNormalPart (jetSlot_smooth 1).contDiffAt
    (jetSlot_smooth 4).contDiffAt (jetSlot_smooth 0).contDiffAt (hD j hj)).contDiffWithinAt
theorem constructed_surface_loop {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {K O P : Set SmallModes.Base} {C₀ L U Ω : Set CollarVelocity.JetBase}
    (hC₀ : IsCompact C₀) (hK : IsCompact K) (hL : IsCompact L)
    (hCL : C₀ ⊆ L) (hKL : MapsTo (CollarVelocity.jetSection F) K L)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOU : ∀ j ∈ U, j.1 ∉ O)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C₀ ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0, 1) ≠ 0)
    {e₁ e₂ : CollarVelocity.JetBase → Vec} {a : CollarVelocity.JetBase → ℝ}
    (he₁ : ContDiffOn ℝ ∞ e₁ Ω) (he₂ : ContDiffOn ℝ ∞ e₂ Ω)
    (ha : ContDiffOn ℝ ∞ a Ω) (hD : ∀ j ∈ Ω, gramDet (j.2 1) (j.2 4) ≠ 0)
    (hframe : ∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
      j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0)
    (hcollar : ∀ j ∈ U, jetNormal j ≠ 0 ∧ e₁ j = normalize (jetNormal j))
    (hn : ∀ j ∈ Ω, jetNormal j ≠ 0 ∨ a j ≠ 0)
    (hap : ∀ j ∈ L \ C₀, 0 < a j) (T : ℝ) :
    ∃ Z : TopologicalSpace.Opens CollarVelocity.JetBase, L ⊆ Z ∧ (Z : Set _) ⊆ Ω ∧
      ∃ l : Loop (jetDomain Z), (∀ J, l.amplitude J = a (decode J)) ∧
        (∃ W : Set CollarVelocity.JetBase, IsOpen W ∧ C₀ ⊆ W ∧ W ⊆ U ∧
          ∀ J, decode J ∈ W → a (decode J) = 0 → ∀ t, l.velocity (J, t) = normal J) ∧
        ∃ α : CollarVelocity.JetBase × ℝ → ℝ,
          ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
          (∀ j ∈ Z, Function.Periodic (fun t => α (j, t)) 1) ∧
          (∀ J t, l.velocity (J, t) = velocityRadius (normal J) (a (decode J)) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J, t))) ∧
          ∃ τ : SmallModes.Base → ℝ,
            (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
              deriv (fun t => α (CollarVelocity.jetSection F x, t)) θ = 0 ↔
                θ = 0 ∨ θ = τ x) ∧
            ∀ x ∈ K,
              T < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y, 0)) x (0, 1) ∧
              T < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y, τ x)) x (0, 1) := by
  obtain ⟨Z, hZ, hLZ, hZΩ, α, hα, hper, V, hVs, hV, hm, hlen, _,
    ⟨W, hW, hCW, hWU, hzero⟩, τ, hturn, hlarge⟩ := geometric_jet_velocity (X := fun j => j.2 0) (Y := fun j => j.2 1)
      (C := fun j => j.2 4) (v := jetNormal) hF
      hC₀ hK hL hCL hKL hO hKO hOU hU hΩ hCU hUΩ hLΩ hP hPK hlocal
      (jetNormal_smooth hD) he₁ he₂ ha hD hframe (fun _ _ => rfl) hcollar hn hap T
  have hVp : ∀ j ∈ Z, Function.Periodic (fun t => V (j, t)) 1 := by
    intro j hj
    have he : (fun t => V (j, t)) =
        (fun θ => velocityRadius (jetNormal j) (a j) • direction (e₁ j) (e₂ j) θ) ∘
          (fun t => α (j, t)) := funext (fun t => hV (j, t))
    rw [he]
    exact (hper j hj).comp _
  have hVy : ∀ j ∈ Z, ∀ t, j.2 1 ⬝ᵥ V (j, t) = 0 := by
    intro j hj t
    rw [hV (j, t), dotProduct_smul]
    simp [direction, dotProduct_add, dotProduct_smul, (hframe j (hZΩ hj)).2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.1]
  have hVc : ∀ j ∈ Z, ∀ t, j.2 4 ⬝ᵥ V (j, t) = 0 := by
    intro j hj t
    rw [hV (j, t), dotProduct_smul]
    simp [direction, dotProduct_add, dotProduct_smul, (hframe j (hZΩ hj)).2.2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.2]
  let Z' : TopologicalSpace.Opens CollarVelocity.JetBase := ⟨Z, hZ⟩
  let l : Loop (jetDomain Z') := Loop.ofGeometric (ha.mono hZΩ) hVs hVp
    (fun j hj => hD j (hZΩ hj)) (fun j hj => hn j (hZΩ hj)) hVy hVc hlen hm
  refine ⟨Z', hLZ, hZΩ, l, (fun _ => rfl), ⟨W, hW, hCW, hWU, ?_⟩,
    α, hα, hper, ?_, τ, hturn, hlarge⟩
  · intro J hJ haz t
    exact hzero (decode J) hJ haz t
  · intro J t
    exact hV (decode J, t)
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry
public abbrev GeometricJet := CollarVelocity.JetBase
public def jetTangentGram (j : GeometricJet) : ℝ := gramDet (j.2 0) (j.2 1)
public def jetAccelerationCoefficients (j : GeometricJet) : Base :=
  (((j.2 1 ⬝ᵥ j.2 1)*(j.2 0 ⬝ᵥ j.2 4)-(j.2 0 ⬝ᵥ j.2 1)*(j.2 1 ⬝ᵥ j.2 4))/jetTangentGram j,
   ((j.2 0 ⬝ᵥ j.2 0)*(j.2 1 ⬝ᵥ j.2 4)-(j.2 0 ⬝ᵥ j.2 1)*(j.2 0 ⬝ᵥ j.2 4))/jetTangentGram j)
public def jetSecondNormal (j : GeometricJet) : Vec := realNormalPart (j.2 0) (j.2 1) (j.2 4)
public def jetProjectedPreferred (n : Base → Vec) (j : GeometricJet) : Vec :=
  realNormalPart (j.2 0) (j.2 1) (n j.1)
public def jetPreferred (n : Base → Vec) (j : GeometricJet) : Vec :=
  normalize (jetProjectedPreferred n j)
private lemma jetDot_smooth (a b : Fin 5) :
    ContDiff ℝ ∞ (fun j : GeometricJet => j.2 a ⬝ᵥ j.2 b) := by
  unfold dotProduct
  apply ContDiff.sum
  intro k _
  exact ((contDiff_apply ℝ ℝ k).comp (jetSlot_smooth a)).mul
    ((contDiff_apply ℝ ℝ k).comp (jetSlot_smooth b))
lemma jetTangentGram_smooth : ContDiff ℝ ∞ jetTangentGram := by
  exact ((jetDot_smooth 0 0).mul
    (jetDot_smooth 1 1)).sub
      ((jetDot_smooth 0 1).pow 2)
lemma jetAccelerationCoefficients_smoothAt {j : GeometricJet}
    (hj : jetTangentGram j ≠ 0) : ContDiffAt ℝ ∞ jetAccelerationCoefficients j := by
  have hd (a b : Fin 5) : ContDiffAt ℝ ∞ (fun z : GeometricJet => z.2 a ⬝ᵥ z.2 b) j :=
    (jetDot_smooth a b).contDiffAt
  exact (((hd 1 1).mul (hd 0 4)).sub ((hd 0 1).mul (hd 1 4))).div
      jetTangentGram_smooth.contDiffAt hj |>.prodMk
    ((((hd 0 0).mul (hd 1 4)).sub ((hd 0 1).mul (hd 0 4))).div
      jetTangentGram_smooth.contDiffAt hj)
lemma jetSecondNormal_smoothAt {j : GeometricJet} (hj : jetTangentGram j ≠ 0) :
    ContDiffAt ℝ ∞ jetSecondNormal j :=
  contDiffAt_realNormalPart (jetSlot_smooth 0).contDiffAt (jetSlot_smooth 1).contDiffAt
    (jetSlot_smooth 4).contDiffAt hj
lemma jetProjectedPreferred_smoothAt {n : Base → Vec} {j : GeometricJet}
    (hn : ContDiffAt ℝ ∞ n j.1) (hj : jetTangentGram j ≠ 0) :
    ContDiffAt ℝ ∞ (jetProjectedPreferred n) j :=
  contDiffAt_realNormalPart (jetSlot_smooth 0).contDiffAt (jetSlot_smooth 1).contDiffAt
    (hn.comp j contDiffAt_fst) hj
lemma jetPreferred_smoothAt {n : Base → Vec} {j : GeometricJet}
    (hn : ContDiffAt ℝ ∞ n j.1) (hj : jetTangentGram j ≠ 0)
    (hproj : jetProjectedPreferred n j ≠ 0) :
    ContDiffAt ℝ ∞ (jetPreferred n) j :=
  normalize_smoothAt (jetProjectedPreferred_smoothAt hn hj) hproj
lemma jetAcceleration_decomposition (j : GeometricJet) :
    j.2 4 = (jetAccelerationCoefficients j).1 • j.2 0 +
      (jetAccelerationCoefficients j).2 • j.2 1 + jetSecondNormal j := by
  unfold jetAccelerationCoefficients jetSecondNormal realNormalPart jetTangentGram
  abel
lemma realNormalPart_eq_self {X Y n : Vec} (hX : X ⬝ᵥ n = 0) (hY : Y ⬝ᵥ n = 0) :
    realNormalPart X Y n = n := by
  simp [realNormalPart,hX,hY]
lemma jetPreferred_on_section {F n : Base → Vec} {p : Base}
    (hX : coordDeriv dx F p ⬝ᵥ n p = 0) (hY : coordDeriv dy F p ⬝ᵥ n p = 0)
    (hn : n p ⬝ᵥ n p = 1) : jetPreferred n (CollarVelocity.jetSection F p) = n p := by
  change normalize (realNormalPart (coordDeriv dx F p) (coordDeriv dy F p) (n p)) = n p
  rw [realNormalPart_eq_self hX hY,normalize_of_unit hn]
lemma jetAccelerationCoefficients_on_section {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : Base) : jetAccelerationCoefficients (CollarVelocity.jetSection F p) =
      metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p) 2 := by
  rw [induced_connection_yy hF p]
  rfl
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry
public def preferredJetDomain (U : Set Base) (n : Base → Vec) : Set GeometricJet :=
  {j | j.1 ∈ U ∧ jetTangentGram j ≠ 0 ∧
    (jetAccelerationCoefficients j).1 < 0 ∧ jetProjectedPreferred n j ≠ 0}
lemma preferredJetDomain_open {U : Set Base} (hU : IsOpen U) {n : Base → Vec}
    (hn : ContDiffOn ℝ ∞ n U) : IsOpen (preferredJetDomain U n) := by
  rw [isOpen_iff_mem_nhds]
  intro j hj
  have hp := hn.contDiffAt (hU.mem_nhds hj.1)
  have hu := (hU.preimage continuous_fst).mem_nhds hj.1
  have hD := jetTangentGram_smooth.continuous.continuousAt.eventually_ne hj.2.1
  have hmu := (jetAccelerationCoefficients_smoothAt hj.2.1).fst.continuousAt.eventually
    (gt_mem_nhds hj.2.2.1)
  have hproj := (jetProjectedPreferred_smoothAt hp hj.2.1).continuousAt.eventually_ne hj.2.2.2
  filter_upwards [hu,hD,hmu,hproj] with k hk hd hm hp
  exact ⟨hk,hd,hm,hp⟩
lemma preferredJetDomain_geometry {U : Set Base} {n : Base → Vec}
    {j : GeometricJet} (hj : j ∈ preferredJetDomain U n) :
    gramDet (j.2 0) (j.2 1) ≠ 0 ∧ (jetAccelerationCoefficients j).1 < 0 ∧
      j.2 0 ⬝ᵥ jetSecondNormal j = 0 ∧ j.2 1 ⬝ᵥ jetSecondNormal j = 0 ∧
      j.2 4 = (jetAccelerationCoefficients j).1 • j.2 0 +
        (jetAccelerationCoefficients j).2 • j.2 1 + jetSecondNormal j ∧
      j.2 0 ⬝ᵥ jetPreferred n j = 0 ∧ j.2 1 ⬝ᵥ jetPreferred n j = 0 ∧
      jetPreferred n j ⬝ᵥ jetPreferred n j = 1 := by
  have hB := realNormalPart_perp (j.2 0) (j.2 1) (j.2 4) hj.2.1
  have hN := realNormalPart_perp (j.2 0) (j.2 1) (n j.1) hj.2.1
  exact ⟨hj.2.1,hj.2.2.1,hB.1,hB.2,jetAcceleration_decomposition j,
    dot_normalize_zero hN.1,dot_normalize_zero hN.2,normalize_unit hj.2.2.2⟩
lemma actual_jet_mem_preferred_domain {F n : Base → Vec}
    (hF : ContDiff ℝ ∞ F) {U : Set Base} {p : Base} (hp : p ∈ U)
    (hI : Function.Injective (fderiv ℝ F p))
    (hN : coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy) :
    CollarVelocity.jetSection F p ∈ preferredJetDomain U n := by
  have hmu : (jetAccelerationCoefficients (CollarVelocity.jetSection F p)).1 < 0 := by
    rw [jetAccelerationCoefficients_on_section hF]
    rw [coordinateMetricHessian_fst_dy] at hHess
    exact neg_pos.mp hHess
  have hpN : jetProjectedPreferred n (CollarVelocity.jetSection F p) = n p := by
    exact realNormalPart_eq_self hN.1 hN.2.1
  refine ⟨hp,gramDet_ne_zero_of_injective _ hI,hmu,?_⟩
  rw [hpN]
  intro hz
  have hh := hN.2.2
  rw [hz] at hh
  norm_num at hh
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry
lemma preferredJetDomain_velocity_gram {U : Set Base} {n : Base → Vec}
    {j : GeometricJet} (hj : j ∈ preferredJetDomain U n) :
    gramDet (j.2 1) (j.2 4) ≠ 0 := by
  obtain ⟨hD,hmu,hXB,hYB,hC,_,_,_⟩ := preferredJetDomain_geometry hj
  exact (velocity_gram_pos hD hmu.ne hXB hYB hC).ne'
theorem exists_preferred_jet_frame {F n : Base → Vec}
    (hF : ContDiff ℝ ∞ F) {U C₀ : Set Base} (hU : IsOpen U)
    (hn : ContDiffOn ℝ ∞ n U) (hC₀ : IsCompact C₀) (hCU : C₀ ⊆ U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (hboundary : ∀ p ∈ C₀, realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p) :
    ∃ W : Set GeometricJet, IsOpen W ∧ CollarVelocity.jetSection F '' C₀ ⊆ W ∧
      W ⊆ preferredJetDomain U n ∧
      ∃ e₁ e₂ : GeometricJet → Vec,
        ContDiffOn ℝ ∞ e₁ (preferredJetDomain U n) ∧
        ContDiffOn ℝ ∞ e₂ (preferredJetDomain U n) ∧
        (∀ j ∈ preferredJetDomain U n,
          e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
          j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧
          j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) ∧
        (∀ j ∈ W, jetNormal j ≠ 0 ∧ e₁ j = normalize (jetNormal j)) := by
  let Ω := preferredJetDomain U n
  have hΩ : IsOpen Ω := preferredJetDomain_open hU hn
  have hmem (p : Base) (hp : p ∈ U) : CollarVelocity.jetSection F p ∈ Ω :=
    actual_jet_mem_preferred_domain hF hp (hI p hp) (hN p hp) (hHess p hp)
  have hK : IsCompact (CollarVelocity.jetSection F '' C₀) :=
    hC₀.image (CollarVelocity.jetSection_smooth hF).continuous
  have hKΩ : CollarVelocity.jetSection F '' C₀ ⊆ Ω := by
    rintro _ ⟨p,hp,rfl⟩
    exact hmem p (hCU hp)
  have hBn : ContDiffOn ℝ ∞ jetSecondNormal Ω :=
    fun j hj => (jetSecondNormal_smoothAt hj.2.1).contDiffWithinAt
  have hNn : ContDiffOn ℝ ∞ (jetPreferred n) Ω := by
    intro j hj
    exact (jetPreferred_smoothAt (hn.contDiffAt (hU.mem_nhds hj.1)) hj.2.1 hj.2.2.2).contDiffWithinAt
  have hb : ∀ j ∈ CollarVelocity.jetSection F '' C₀,
      jetSecondNormal j ≠ 0 ∧ normalize (jetSecondNormal j) ≠ -jetPreferred n j := by
    rintro _ ⟨p,hp,rfl⟩
    have he : jetSecondNormal (CollarVelocity.jetSection F p) = realSecondForm F dy dy p := rfl
    rw [he,jetPreferred_on_section (hN p (hCU hp)).1 (hN p (hCU hp)).2.1 (hN p (hCU hp)).2.2]
    exact hboundary p hp
  obtain ⟨W,hW,hKW,hWΩ,e₁,e₂,he₁,he₂,hframe,hfirst⟩ := exists_projected_collar_frame
    hK hΩ hKΩ (jetSlot_smooth 0).contDiffOn (jetSlot_smooth 1).contDiffOn
    (jetSlot_smooth 4).contDiffOn hBn hNn
    (fun j hj => preferredJetDomain_geometry hj) hb
  refine ⟨W,hW,hKW,hWΩ,e₁,e₂,he₁,he₂,hframe,?_⟩
  intro j hj
  have he : e₁ j = normalize (jetNormal j) := hfirst j hj
  refine ⟨?_,he⟩
  intro hz
  have hu := (hframe j (hWΩ hj)).1
  rw [he,hz] at hu
  norm_num [VelocityFrame.normalize] at hu
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry
public def supportedJetDomain (U : Set Base) (n : Base → Vec) (a : Base → ℝ) : Set GeometricJet :=
  {j | j ∈ preferredJetDomain U n ∧ (jetNormal j ≠ 0 ∨ a j.1 ≠ 0)}
lemma supportedJetDomain_open {U : Set Base} (hU : IsOpen U) {n : Base → Vec}
    (hn : ContDiffOn ℝ ∞ n U) {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsOpen (supportedJetDomain U n a) := by
  have hΩ := preferredJetDomain_open hU hn
  rw [isOpen_iff_mem_nhds]
  intro j hj
  have hjΩ := hj.1
  have hv : ContDiffAt ℝ ∞ jetNormal j :=
    contDiffAt_realNormalPart (jetSlot_smooth 1).contDiffAt (jetSlot_smooth 4).contDiffAt
      (jetSlot_smooth 0).contDiffAt (preferredJetDomain_velocity_gram hjΩ)
  have hamp : ContinuousAt (fun j : GeometricJet => a j.1) j :=
    (ha.continuous.comp continuous_fst).continuousAt
  rcases hj.2 with hv0 | ha0
  · filter_upwards [hΩ.mem_nhds hjΩ,hv.continuousAt.eventually_ne hv0] with k hk hvk
    exact ⟨hk,Or.inl hvk⟩
  · filter_upwards [hΩ.mem_nhds hjΩ,hamp.eventually_ne ha0] with k hk hak
    exact ⟨hk,Or.inr hak⟩
lemma actual_jet_mem_supported_domain {F n : Base → Vec}
    (hF : ContDiff ℝ ∞ F) {a : Base → ℝ} {U : Set Base} {p : Base} (hp : p ∈ U)
    (hI : Function.Injective (fderiv ℝ F p))
    (hN : coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (hboundary : a p = 0 → realSecondForm F dy dy p ≠ 0) :
    CollarVelocity.jetSection F p ∈ supportedJetDomain U n a := by
  have hj := actual_jet_mem_preferred_domain hF hp hI hN hHess
  refine ⟨hj,?_⟩
  by_cases ha : a p = 0
  · left
    have hg := preferredJetDomain_velocity_gram hj
    have hgeom := preferredJetDomain_geometry hj
    have hb := hboundary ha
    have hproj := projected_normal_ne_zero hgeom.1 hgeom.2.1.ne hgeom.2.2.1 hgeom.2.2.2.1
      hgeom.2.2.2.2.1 hgeom.2.2.1 hgeom.2.2.2.1 hb
    have he := projected_second_form hg hgeom.2.2.2.2.1
    intro hv
    apply hproj
    rw [he]
    change -((jetAccelerationCoefficients (CollarVelocity.jetSection F p)).1) •
      jetNormal (CollarVelocity.jetSection F p) = 0
    rw [hv,smul_zero]
  · exact Or.inr ha
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry SurfaceJetCoordinates
theorem actual_supported_surface_loop {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {T U K P : Set Base} (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 → realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p)
    (hK : IsCompact K) (hKT : K ⊆ T) (haK : ∀ p ∈ K, 0 < a p)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0,1) ≠ 0) (turn : ℝ) :
    ∃ Z : TopologicalSpace.Opens GeometricJet, CollarVelocity.jetSection F '' T ⊆ Z ∧
      ∃ e₁ e₂ : GeometricJet → Vec,
        ContDiffOn ℝ ∞ e₁ Z ∧ ContDiffOn ℝ ∞ e₂ Z ∧
        (∀ j ∈ Z, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
          j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) ∧
      ∃ l : Loop (jetDomain Z),
        (∀ J, l.amplitude J = a (decode J).1) ∧
        (∃ W : Set GeometricJet, IsOpen W ∧
          CollarVelocity.jetSection F '' {p ∈ T | a p = 0} ⊆ W ∧
          ∀ J, decode J ∈ W → a (decode J).1 = 0 → ∀ t, l.velocity (J,t) = normal J) ∧
        ∃ α : GeometricJet × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
          (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
          (∀ J t, l.velocity (J,t) = velocityRadius (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))) ∧
          ∃ τ : Base → ℝ,
            (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
              deriv (fun t => α (CollarVelocity.jetSection F x,t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
            ∀ x ∈ K,
              turn < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y,0)) x dy ∧
              turn < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y,τ x)) x dy := by
  let C₀ : Set Base := {p ∈ T | a p = 0}
  have hC : IsCompact C₀ := hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hCU : C₀ ⊆ U := fun _ hp => hTU hp.1
  obtain ⟨W,hW,hCW,hWΩ,e₁,e₂,he₁,he₂,hframe,hcollar⟩ := exists_preferred_jet_frame
    hF hU hn hC hCU hI hN hHess (fun p hp => hboundary p hp.1 hp.2)
  let Ω := supportedJetDomain U n a
  have hΩ : IsOpen Ω := supportedJetDomain_open hU hn ha
  let L := CollarVelocity.jetSection F '' T
  let Cj := CollarVelocity.jetSection F '' C₀
  have hL : IsCompact L := hT.image (CollarVelocity.jetSection_smooth hF).continuous
  have hCj : IsCompact Cj := hC.image (CollarVelocity.jetSection_smooth hF).continuous
  have hLΩ : L ⊆ Ω := by
    rintro _ ⟨p,hp,rfl⟩
    exact actual_jet_mem_supported_domain hF (hTU hp) (hI p (hTU hp))
      (hN p (hTU hp)) (hHess p (hTU hp)) (fun h => (hboundary p hp h).1)
  obtain ⟨O,hO,hKO,_,hOpos⟩ := CollarVelocity.compact_open_thickening hK
    (isOpen_lt continuous_const ha.continuous) haK
  let V : Set GeometricJet := W ∩ ((Prod.fst ⁻¹' closure O)ᶜ ∩ Ω)
  have hV : IsOpen V := hW.inter ((isClosed_closure.preimage continuous_fst).isOpen_compl.inter hΩ)
  have hCV : Cj ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hCW (mem_image_of_mem _ hp),?_,hLΩ (mem_image_of_mem _ hp.1)⟩
    change p ∉ closure O
    intro hx
    have := hOpos hx
    change 0 < a p at this
    rw [hp.2] at this
    exact lt_irrefl _ this
  have hAmp : ∀ j ∈ L \ Cj, 0 < a j.1 := by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL : Cj ⊆ L := image_mono (fun _ hp => hp.1)
  have hKL : MapsTo (CollarVelocity.jetSection F) K L :=
    fun _ hx => mem_image_of_mem _ (hKT hx)
  have hVΩ : V ⊆ Ω := fun _ hj => hj.2.2
  have he1 : ContDiffOn ℝ ∞ e₁ Ω := he₁.mono (fun _ hj => hj.1)
  have he2 : ContDiffOn ℝ ∞ e₂ Ω := he₂.mono (fun _ hj => hj.1)
  have hfr := fun j (hj : j ∈ Ω) => hframe j hj.1
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,τ,hturn,hlarge⟩ := constructed_surface_loop
    hF hCj hK hL hCL hKL hO hKO
    (fun j hj hjo => hj.2.1 (subset_closure hjo))
    hV hΩ hCV hVΩ hLΩ hP hPK hlocal he1 he2
    (ha.comp contDiff_fst).contDiffOn
    (fun j hj => preferredJetDomain_velocity_gram hj.1) hfr
    (fun j hj => hcollar j hj.1) (fun j hj => hj.2) hAmp turn
  refine ⟨Z,hLZ,e₁,e₂,he1.mono hZΩ,he2.mono hZΩ,
    (fun j hj => hfr j (hZΩ hj)),l,hl,?_,α,hα,hper,hvel,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',_,hzero'⟩ := hzero
  exact ⟨W',hW',hCW',hzero'⟩
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry SurfaceJetCoordinates
theorem actual_supported_surface_loop_fixed_frame {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {T U K P : Set Base} (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 → realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p)
    (hK : IsCompact K) (hKT : K ⊆ T) (haK : ∀ p ∈ K, 0 < a p)
    (hP : P.Finite) (hPK : P ⊆ K)
    (hlocal : ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
        fderiv ℝ f p (0,1) ≠ 0) :
    ∃ Ω : TopologicalSpace.Opens GeometricJet, CollarVelocity.jetSection F '' T ⊆ Ω ∧
      (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a ∧
      ∃ e₁ e₂ : GeometricJet → Vec,
        ContDiffOn ℝ ∞ e₁ Ω ∧ ContDiffOn ℝ ∞ e₂ Ω ∧
        (∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
          j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) ∧
      ∀ turn : ℝ, ∃ Z : TopologicalSpace.Opens GeometricJet,
        CollarVelocity.jetSection F '' T ⊆ Z ∧ (Z : Set GeometricJet) ⊆ Ω ∧
      ∃ l : Loop (jetDomain Z),
        (∀ J, l.amplitude J = a (decode J).1) ∧
        (∃ W : Set GeometricJet, IsOpen W ∧
          CollarVelocity.jetSection F '' {p ∈ T | a p = 0} ⊆ W ∧
          ∀ J, decode J ∈ W → a (decode J).1 = 0 → ∀ t, l.velocity (J,t) = normal J) ∧
        ∃ α : GeometricJet × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
          (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
          (∀ J t, l.velocity (J,t) = velocityRadius (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))) ∧
          ∃ τ : Base → ℝ,
            (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
              deriv (fun t => α (CollarVelocity.jetSection F x,t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
            ∀ x ∈ K,
              turn < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y,0)) x dy ∧
              turn < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y,τ x)) x dy := by
  let C₀ : Set Base := {p ∈ T | a p = 0}
  have hC : IsCompact C₀ := hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hCU : C₀ ⊆ U := fun _ hp => hTU hp.1
  obtain ⟨W,hW,hCW,hWΩ,e₁,e₂,he₁,he₂,hframe,hcollar⟩ := exists_preferred_jet_frame
    hF hU hn hC hCU hI hN hHess (fun p hp => hboundary p hp.1 hp.2)
  let Ω := supportedJetDomain U n a
  have hΩ : IsOpen Ω := supportedJetDomain_open hU hn ha
  let L := CollarVelocity.jetSection F '' T
  let Cj := CollarVelocity.jetSection F '' C₀
  have hL : IsCompact L := hT.image (CollarVelocity.jetSection_smooth hF).continuous
  have hCj : IsCompact Cj := hC.image (CollarVelocity.jetSection_smooth hF).continuous
  have hLΩ : L ⊆ Ω := by
    rintro _ ⟨p,hp,rfl⟩
    exact actual_jet_mem_supported_domain hF (hTU hp) (hI p (hTU hp))
      (hN p (hTU hp)) (hHess p (hTU hp)) (fun h => (hboundary p hp h).1)
  obtain ⟨O,hO,hKO,_,hOpos⟩ := CollarVelocity.compact_open_thickening hK
    (isOpen_lt continuous_const ha.continuous) haK
  let V : Set GeometricJet := W ∩ ((Prod.fst ⁻¹' closure O)ᶜ ∩ Ω)
  have hV : IsOpen V := hW.inter ((isClosed_closure.preimage continuous_fst).isOpen_compl.inter hΩ)
  have hCV : Cj ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hCW (mem_image_of_mem _ hp),?_,hLΩ (mem_image_of_mem _ hp.1)⟩
    change p ∉ closure O
    intro hx
    have := hOpos hx
    change 0 < a p at this
    rw [hp.2] at this
    exact lt_irrefl _ this
  have hAmp : ∀ j ∈ L \ Cj, 0 < a j.1 := by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL : Cj ⊆ L := image_mono (fun _ hp => hp.1)
  have hKL : MapsTo (CollarVelocity.jetSection F) K L :=
    fun _ hx => mem_image_of_mem _ (hKT hx)
  have hVΩ : V ⊆ Ω := fun _ hj => hj.2.2
  have he1 : ContDiffOn ℝ ∞ e₁ Ω := he₁.mono (fun _ hj => hj.1)
  have he2 : ContDiffOn ℝ ∞ e₂ Ω := he₂.mono (fun _ hj => hj.1)
  have hfr := fun j (hj : j ∈ Ω) => hframe j hj.1
  refine ⟨⟨Ω,hΩ⟩,hLΩ,Subset.rfl,e₁,e₂,he1,he2,hfr,?_⟩
  intro turn
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,τ,hturn,hlarge⟩ := constructed_surface_loop
    hF hCj hK hL hCL hKL hO hKO
    (fun j hj hjo => hj.2.1 (subset_closure hjo))
    hV hΩ hCV hVΩ hLΩ hP hPK hlocal he1 he2
    (ha.comp contDiff_fst).contDiffOn
    (fun j hj => preferredJetDomain_velocity_gram hj.1) hfr
    (fun j hj => hcollar j hj.1) (fun j hj => hj.2) hAmp turn
  refine ⟨Z,hLZ,hZΩ,l,hl,?_,α,hα,hper,hvel,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',_,hzero'⟩ := hzero
  exact ⟨W',hW',hCW',hzero'⟩
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_circular_family_threshold_local {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hC : ContDiffOn ℝ ∞ C U)
    (hR : ContDiffOn ℝ ∞ R U) (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hframe : ∀ x ∈ U, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hRpos : ∀ x ∈ U, 0 < R x) (d : E) :
    ∃ sLo sHi D : ℝ, 0 < sLo ∧ 0 < sHi ∧ 0 ≤ D ∧
      ∀ H : ℝ, 0 ≤ H → ∃ Λ : ℝ, 0 < Λ ∧
      ∀ V : Set E, IsOpen V → K ⊆ V → V ⊆ U →
      ∀ α : E × ℝ → ℝ, ContDiffOn ℝ ∞ α (V ×ˢ univ) →
      ∀ x ∈ K, ∀ t : ℝ,
      let J := circularFamilyProfile Q X Y C R e₁ e₂ α d (x,t)
      J ∈ regularBoundaryProfiles ∧
      sLo ≤ profileCoefficients J 0 ∧ profileCoefficients J 0 ≤ sHi ∧
      |profileCoefficients J 1| ≤ D ∧
      (Λ < fderiv ℝ α (x,t) (d,0) → H+2 < |profileCoefficients J 2|) := by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩ := compact_circular_profile_threshold
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe hRpos d
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hprofile⟩ := hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro V hV hKV _ α hα x hx t
  have hxU := hKU hx
  have hαat : DifferentiableAt ℝ α (x,t) :=
    (hα.contDiffAt ((hV.prod isOpen_univ).mem_nhds
      (show (x,t) ∈ V ×ˢ univ from ⟨hKV hx,mem_univ t⟩))).differentiableAt (by simp)
  have hαslice : DifferentiableAt ℝ (fun y => α (y,t)) x :=
    hαat.comp x (differentiableAt_id.prodMk (differentiableAt_const t))
  have heq := circularFamilyProfile_spatial (X := X) (Y := Y) (C := C)
    ((hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) hαat d
  dsimp only
  rw [heq]
  obtain ⟨hreg,hlo,hhi,hd,hlarge⟩ := hprofile (fun y => α (y,t)) x hx hαslice
    (fderiv ℝ α (x,t) (0,1))
  refine ⟨hreg,hlo,hhi,hd,?_⟩
  intro hderiv
  apply hlarge
  rw [fderiv_slice_first hαat]
  exact hderiv
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation
public def surfaceCircularProfile (F : Base → Vec) (a : Base → ℝ)
    (e₁ e₂ : GeometricJet → Vec) (α : GeometricJet × ℝ → ℝ) : Base × ℝ → BoundaryProfile :=
  circularFamilyProfile
    (fun x => coordDeriv dx F x - jetNormal (CollarVelocity.jetSection F x))
    (coordDeriv dx F) (coordDeriv dy F) (coordDeriv dy (coordDeriv dy F))
    (fun x => velocityRadius (jetNormal (CollarVelocity.jetSection F x)) (a x))
    (e₁ ∘ CollarVelocity.jetSection F) (e₂ ∘ CollarVelocity.jetSection F)
    (fun z => α (CollarVelocity.jetSection F z.1,z.2)) dy
theorem compact_surface_circular_threshold {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {U K : Set Base} {Ω : TopologicalSpace.Opens GeometricJet}
    (hΩ : (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a)
    (hK : IsCompact K) (hKΩ : CollarVelocity.jetSection F '' K ⊆ Ω)
    {e₁ e₂ : GeometricJet → Vec} (h₁ : ContDiffOn ℝ ∞ e₁ Ω) (h₂ : ContDiffOn ℝ ∞ e₂ Ω)
    (hframe : ∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
      j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) :
    ∃ sLo sHi D : ℝ, 0 < sLo ∧ 0 < sHi ∧ 0 ≤ D ∧
      ∀ H : ℝ, 0 ≤ H → ∃ Λ : ℝ, 0 < Λ ∧
      ∀ Z : TopologicalSpace.Opens GeometricJet, CollarVelocity.jetSection F '' K ⊆ Z →
        (Z : Set GeometricJet) ⊆ Ω →
      ∀ α : GeometricJet × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) →
      ∀ x ∈ K, ∀ t : ℝ,
        let J := surfaceCircularProfile F a e₁ e₂ α (x,t)
        J ∈ regularBoundaryProfiles ∧
        sLo ≤ profileCoefficients J 0 ∧ profileCoefficients J 0 ≤ sHi ∧
        |profileCoefficients J 1| ≤ D ∧
        (Λ < fderiv ℝ (fun z => α (CollarVelocity.jetSection F z.1,z.2)) (x,t) (dy,0) →
          H+2 < |profileCoefficients J 2|) := by
  let V : Set Base := CollarVelocity.jetSection F ⁻¹' Ω
  have hσ := CollarVelocity.jetSection_smooth hF
  have hV : IsOpen V := Ω.isOpen.preimage hσ.continuous
  have hKV : K ⊆ V := fun x hx => hKΩ (mem_image_of_mem _ hx)
  have hmaps : MapsTo (CollarVelocity.jetSection F) V Ω := fun _ hx => hx
  have hD : ∀ x ∈ V, gramDet (coordDeriv dy F x) (coordDeriv dy (coordDeriv dy F) x) ≠ 0 :=
    fun x hx => preferredJetDomain_velocity_gram (hΩ hx).1
  have hv : ContDiffOn ℝ ∞ (fun x => jetNormal (CollarVelocity.jetSection F x)) V :=
    (jetNormal_smooth (fun j hj => preferredJetDomain_velocity_gram (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero : ∀ x ∈ V, jetNormal (CollarVelocity.jetSection F x) ≠ 0 ∨ a x ≠ 0 :=
    fun _ hx => (hΩ hx).2
  have hR := velocityRadius_smoothOn hv ha.contDiffOn hnonzero
  have hx := (contDiff_real_coordDeriv hF dx).contDiffOn (s := V)
  have hy := (contDiff_real_coordDeriv hF dy).contDiffOn (s := V)
  have hc := (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy).contDiffOn (s := V)
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩ := compact_circular_family_threshold_local
    hV hK hKV (hx.sub hv) hx hy hc hR
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hD
    (fun x hx => hframe (CollarVelocity.jetSection F x) hx)
    (fun x hx => velocityRadius_pos (hnonzero x hx)) dy
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hbound⟩ := hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro Z hKZ hZΩ α hα x hx t
  let W : Set Base := CollarVelocity.jetSection F ⁻¹' Z
  have hW : IsOpen W := Z.isOpen.preimage hσ.continuous
  have hKW : K ⊆ W := fun x hx => hKZ (mem_image_of_mem _ hx)
  have hWV : W ⊆ V := fun _ hx => hZΩ hx
  have hα' : ContDiffOn ℝ ∞ (fun z : Base × ℝ => α (CollarVelocity.jetSection F z.1,z.2))
      (W ×ˢ univ) :=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  exact hbound W hW hKW hWV _ hα' x hx t
lemma surfaceCircularProfile_turn_iff {F n : Base → Vec} {a : Base → ℝ}
    {U : Set Base} {Ω : Set GeometricJet} (hΩ : Ω ⊆ supportedJetDomain U n a)
    {e₁ e₂ : GeometricJet → Vec}
    (hframe : ∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
      j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0)
    (α : GeometricJet × ℝ → ℝ) {x : Base} (hx : CollarVelocity.jetSection F x ∈ Ω) (t : ℝ) :
    profileCoefficients (surfaceCircularProfile F a e₁ e₂ α (x,t)) 3 = 0 ↔
      fderiv ℝ (fun z => α (CollarVelocity.jetSection F z.1,z.2)) (x,t) (0,1) = 0 := by
  exact circularFamilyProfile_turn_iff _ _ _ _ _ _ _ _ _ _ _
    (preferredJetDomain_velocity_gram (hΩ hx).1)
    (velocityRadius_pos (hΩ hx).2).ne' (hframe _ hx)
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation
lemma surfaceCircularProfile_smoothOn {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {U : Set Base} {Ω Z : TopologicalSpace.Opens GeometricJet}
    (hΩ : (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a)
    (hZΩ : (Z : Set GeometricJet) ⊆ Ω)
    {e₁ e₂ : GeometricJet → Vec} (h₁ : ContDiffOn ℝ ∞ e₁ Ω) (h₂ : ContDiffOn ℝ ∞ e₂ Ω)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ)) :
    ContDiffOn ℝ ∞ (surfaceCircularProfile F a e₁ e₂ α)
      ((CollarVelocity.jetSection F ⁻¹' Z) ×ˢ univ) := by
  let V : Set Base := CollarVelocity.jetSection F ⁻¹' Z
  have hσ := CollarVelocity.jetSection_smooth hF
  have hV : IsOpen V := Z.isOpen.preimage hσ.continuous
  have hmaps : MapsTo (CollarVelocity.jetSection F) V Ω := fun _ hx => hZΩ hx
  have hD : ∀ x ∈ V, gramDet (coordDeriv dy F x) (coordDeriv dy (coordDeriv dy F) x) ≠ 0 :=
    fun x hx => preferredJetDomain_velocity_gram (hΩ (hZΩ hx)).1
  have hv : ContDiffOn ℝ ∞ (fun x => jetNormal (CollarVelocity.jetSection F x)) V :=
    (jetNormal_smooth (fun j hj => preferredJetDomain_velocity_gram (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero : ∀ x ∈ V, jetNormal (CollarVelocity.jetSection F x) ≠ 0 ∨ a x ≠ 0 :=
    fun _ hx => (hΩ (hZΩ hx)).2
  have hR := velocityRadius_smoothOn hv ha.contDiffOn hnonzero
  have hx := (contDiff_real_coordDeriv hF dx).contDiffOn (s := V)
  have hy := (contDiff_real_coordDeriv hF dy).contDiffOn (s := V)
  have hc := (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy).contDiffOn (s := V)
  have hα' : ContDiffOn ℝ ∞ (fun z : Base × ℝ => α (CollarVelocity.jetSection F z.1,z.2))
      (V ×ˢ univ) :=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  exact circularFamilyProfile_smoothOn hV (hx.sub hv) hx hy hc hR
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hα' hD dy
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedFDeriv_zero_on_closure {F : A → E} (hF : ContDiff ℝ ∞ F)
    {O : Set A} (hO : IsOpen O) (hz : ∀ p ∈ O, F p = 0) (n : ℕ) :
    Set.EqOn (iteratedFDeriv ℝ n F) (fun _ => 0) (closure O) := by
  have ho : Set.EqOn (iteratedFDeriv ℝ n F) (fun _ => 0) O := by
    intro p hp
    have he : F =ᶠ[𝓝 p] (fun _ : A => (0 : E)) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact hz q hq
    have hd := (he.iteratedFDeriv ℝ n).eq_of_nhds
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using hd
  exact ho.closure (hF.continuous_iteratedFDeriv (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) continuous_const
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedFDeriv_zero_on_local_closure {F : A → E} {O U : Set A}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hO : IsOpen O) (hOU : O ⊆ U) (hz : ∀ p ∈ O, F p = 0) (n : ℕ) :
    EqOn (iteratedFDeriv ℝ n F) (fun _ => 0) (closure O ∩ U) := by
  have he : EqOn (iteratedFDeriv ℝ n F) (fun _ => 0) O := by
    intro p hp
    have hg : F =ᶠ[𝓝 p] (fun _ : A => (0 : E)) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact hz q hq
    have hd := (hg.iteratedFDeriv ℝ n).eq_of_nhds
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using hd
  have hc : ContinuousOn (iteratedFDeriv ℝ n F) U := by
    apply (hF.continuousOn_iteratedFDerivWithin (m := n) (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro p hp
    exact (iteratedFDerivWithin_of_isOpen n hU hp).symm
  exact he.of_subset_closure (hc.mono inter_subset_right) continuousOn_const
    (fun p hp => ⟨subset_closure hp, hOU hp⟩) inter_subset_left
theorem fderiv_eq_on_local_closure {F G : A → E} {O U : Set A}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hO : IsOpen O) (hOU : O ⊆ U) (heq : EqOn F G O) :
    EqOn (fderiv ℝ F) (fderiv ℝ G) (closure O ∩ U) := by
  have he : EqOn (fderiv ℝ F) (fderiv ℝ G) O := by
    intro p hp
    have hg : F =ᶠ[𝓝 p] G := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact heq hq
    exact hg.fderiv_eq
  have hcF := (hF.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  have hcG := (hG.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  exact he.of_subset_closure (hcF.mono inter_subset_right) (hcG.mono inter_subset_right)
    (fun p hp => ⟨subset_closure hp, hOU hp⟩) inter_subset_left
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
lemma leadingNormal_at_projection (X Y C : Vec) :
    leadingNormal X Y C (realNormalPart Y C X) = realNormalPart X Y C := by
  simp only [leadingNormal, leadingTangent, sub_add_cancel]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem boundary_normal_match {Q X Y C e₁ e₂ : E → Vec} {R α : E → ℝ} {O U : Set E}
    (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hX : ContDiffOn ℝ ∞ X U)
    (hR : ContDiffOn ℝ ∞ R U) (h₁ : ContDiffOn ℝ ∞ e₁ U)
    (h₂ : ContDiffOn ℝ ∞ e₂ U) (hα : ContDiffOn ℝ ∞ α U)
    (hproj : ∀ x ∈ U, Q x = X x - realNormalPart (Y x) (C x) (X x))
    (hext : ∀ x ∈ O, Q x + R x • direction (e₁ x) (e₂ x) (α x) = X x)
    {x : E} (hx : x ∈ closure O ∩ U) (d : E)
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0) :
    frozenFirst Q X Y C R e₁ e₂ d (x, α x) =
      fderiv ℝ X x d ⬝ᵥ normalize (realNormalPart (X x) (Y x) (C x)) ∧
    frozenSize X Y C R e₁ e₂ (x, α x) =
      Real.sqrt (realNormalPart (X x) (Y x) (C x) ⬝ᵥ
        realNormalPart (X x) (Y x) (C x)) := by
  let T : E → Vec := fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)
  have hT : ContDiffOn ℝ ∞ T U :=
    hQ.add (hR.smul ((hα.cos.smul h₁).add (hα.sin.smul h₂)))
  have hEq : EqOn T X (closure O ∩ U) :=
    (show EqOn T X O from hext).of_subset_closure
      (hT.continuousOn.mono inter_subset_right) (hX.continuousOn.mono inter_subset_right)
      (fun y hy => ⟨subset_closure hy, hOU hy⟩) inter_subset_left
  have hV : R x • direction (e₁ x) (e₂ x) (α x) = realNormalPart (Y x) (C x) (X x) := by
    have he := hEq hx
    change Q x + R x • direction (e₁ x) (e₂ x) (α x) = X x at he
    rw [hproj x hx.2] at he
    have he' := congrArg (fun z => z - (X x - realNormalPart (Y x) (C x) (X x))) he
    simpa only [add_sub_cancel_left, sub_sub_cancel] using he'
  have hN : frozenNormal X Y C R e₁ e₂ (x, α x) =
      normalize (realNormalPart (X x) (Y x) (C x)) := by
    change normalize (leadingNormal (X x) (Y x) (C x) _) = _
    rw [hV, leadingNormal_at_projection]
  constructor
  · have hd := actual_first_eq_frozen (X := X) (d := d)
      ((hQ.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((hR.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((h₁.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((h₂.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((hα.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp)) hframe
    rw [← hd, hN]
    exact congrArg (fun A : E →L[ℝ] Vec => A d ⬝ᵥ normalize (realNormalPart (X x) (Y x) (C x)))
      (fderiv_eq_on_local_closure hU hT hX hO hOU hext hx)
  · change Real.sqrt (leadingNormal (X x) (Y x) (C x) _ ⬝ᵥ
      leadingNormal (X x) (Y x) (C x) _) = _
    rw [hV, leadingNormal_at_projection]
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma velocityRadius_normalize_jet {v : E → Vec} {a : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ ∞ v x) (ha : ContDiffAt ℝ ∞ a x)
    (hn : v x ≠ 0) (hax : a x = 0) :
    velocityRadius (v x) (a x) • normalize (v x) = v x ∧
      fderiv ℝ (fun y => velocityRadius (v y) (a y) • normalize (v y)) x = fderiv ℝ v x := by
  have hs : ContDiffAt ℝ ∞ (fun y => v y ⬝ᵥ v y) x :=
    ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have ha2 : HasFDerivAt (fun y => a y^2) (0 : E →L[ℝ] ℝ) x := by
    simpa [hax] using (ha.differentiableAt (by simp)).hasFDerivAt.pow 2
  have hspos : 0 < v x ⬝ᵥ v x := dot_self_pos hn
  have hrad := (hs.differentiableAt (by simp)).hasFDerivAt.add ha2
  have hrad' := hrad.sqrt (by simpa [hax] using hspos.ne')
  have hnorm := (hs.differentiableAt (by simp)).hasFDerivAt.sqrt hspos.ne'
  have hunit := (normalize_smoothAt hv hn).differentiableAt (by simp)
  constructor
  · simpa only [velocityRadius,hax,zero_pow (by decide : 2 ≠ 0),add_zero] using norm_smul_normalize hn
  · have hsame : fderiv ℝ (fun y => velocityRadius (v y) (a y) • normalize (v y)) x =
        fderiv ℝ (fun y => Real.sqrt (v y ⬝ᵥ v y) • normalize (v y)) x := by
      change fderiv ℝ ((fun y => velocityRadius (v y) (a y)) • (fun y => normalize (v y))) x =
        fderiv ℝ ((fun y => Real.sqrt (v y ⬝ᵥ v y)) • (fun y => normalize (v y))) x
      calc
        _ = _ := (hrad'.smul hunit.hasFDerivAt).fderiv
        _ = _ := by
          simpa [hax,velocityRadius] using (hnorm.smul hunit.hasFDerivAt).fderiv.symm
    have he : (fun y => Real.sqrt (v y ⬝ᵥ v y) • normalize (v y)) =ᶠ[𝓝 x] v := by
      filter_upwards [hv.continuousAt.eventually_ne hn] with y hy
      exact norm_smul_normalize hy
    exact hsame.trans he.fderiv_eq
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zero_amplitude_boundary_coefficients {X Y C v e₁ e₂ : E → Vec} {a : E → ℝ} {x : E}
    (hX : ContDiffAt ℝ ∞ X x) (hv : ContDiffAt ℝ ∞ v x) (ha : ContDiffAt ℝ ∞ a x)
    (h₁ : ContDiffAt ℝ ∞ e₁ x) (h₂ : ContDiffAt ℝ ∞ e₂ x)
    (hn : v x ≠ 0) (hax : a x = 0)
    (he₁ : e₁ =ᶠ[𝓝 x] fun y => normalize (v y))
    (hproj : v x = realNormalPart (Y x) (C x) (X x))
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (d : E) :
    frozenFirst (X-v) X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂ d (x,0) =
      fderiv ℝ X x d ⬝ᵥ normalize (realNormalPart (X x) (Y x) (C x)) ∧
    frozenSize X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂ (x,0) =
      Real.sqrt (realNormalPart (X x) (Y x) (C x) ⬝ᵥ realNormalPart (X x) (Y x) (C x)) := by
  let R := fun y => velocityRadius (v y) (a y)
  have hs : ContDiffAt ℝ ∞ (fun y => v y ⬝ᵥ v y) x :=
    ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hR : ContDiffAt ℝ ∞ R x := (hs.add (ha.pow 2)).sqrt (by
    simpa [hax] using (dot_self_pos hn).ne')
  have hjet := velocityRadius_normalize_jet hv ha hn hax
  have hV : R x • direction (e₁ x) (e₂ x) 0 = realNormalPart (Y x) (C x) (X x) := by
    simpa only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,
      he₁.eq_of_nhds,← hproj] using hjet.1
  have hsmall : (fun y => R y • e₁ y) =ᶠ[𝓝 x] (fun y => R y • normalize (v y)) := by
    filter_upwards [he₁] with y hy
    rw [hy]
  have hd : fderiv ℝ (fun y => R y • e₁ y) x = fderiv ℝ v x :=
    hsmall.fderiv_eq.trans hjet.2
  have hT : fderiv ℝ (fun y => X y-v y + R y • direction (e₁ y) (e₂ y) 0) x = fderiv ℝ X x := by
    simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
    rw [fderiv_fun_add (f := fun y => X y-v y) (g := fun y => R y • e₁ y) ((hX.sub hv).differentiableAt (by simp))
      ((hR.smul h₁).differentiableAt (by simp)),
      fderiv_fun_sub (hX.differentiableAt (by simp)) (hv.differentiableAt (by simp)),hd,sub_add_cancel]
  have hN : frozenNormal X Y C R e₁ e₂ (x,0) =
      normalize (realNormalPart (X x) (Y x) (C x)) := by
    change normalize (leadingNormal (X x) (Y x) (C x) _) = _
    rw [hV,leadingNormal_at_projection]
  constructor
  · have hf := actual_first_eq_frozen (Q := X-v) (X := X) (Y := Y) (C := C) (R := R)
      (e₁ := e₁) (e₂ := e₂) (α := fun _ => 0) (d := d)
      ((hX.sub hv).differentiableAt (by simp)) (hR.differentiableAt (by simp))
      (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)) (differentiableAt_const 0) hframe
    rw [← hf,hN]
    exact congrArg (fun A : E →L[ℝ] Vec => A d ⬝ᵥ normalize (realNormalPart (X x) (Y x) (C x))) hT
  · change Real.sqrt (leadingNormal (X x) (Y x) (C x) _ ⬝ᵥ
      leadingNormal (X x) (Y x) (C x) _) = _
    rw [hV,leadingNormal_at_projection]
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped Topology
namespace ClosedSurfaceR4.CollarVelocity
variable {E A : Type*} [TopologicalSpace E] [T2Space E]
  [TopologicalSpace A]
theorem compact_collar_positive {K C Ω : Set E} {J : Set A}
    (hK : IsCompact K) (hC : IsClosed C) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hJ : IsCompact J) {F : E × A → ℝ} (hF : ContinuousOn F (Ω ×ˢ univ))
    (hpos : ∀ x ∈ K ∩ C, ∀ t ∈ J, 0 < F (x, t)) :
    ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧
      ∀ x ∈ K ∩ W, ∀ t ∈ J, 0 < F (x, t) := by
  let O : Set (E × A) := (Ω ×ˢ univ) ∩ F ⁻¹' Ioi 0
  have hO : IsOpen O := hF.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  have hKC : IsCompact (K ∩ C) := hK.inter_right hC
  have hsub : (K ∩ C) ×ˢ J ⊆ O := by
    intro z hz
    exact ⟨⟨hKΩ hz.1.1, mem_univ _⟩, hpos z.1 hz.1 z.2 hz.2⟩
  obtain ⟨N, V, hN, _, hKN, hJV, hNV⟩ := generalized_tube_lemma hKC hJ hO hsub
  let W := (K \ N)ᶜ
  have hW : IsOpen W := (hK.isClosed.sdiff hN).isOpen_compl
  refine ⟨W, hW, ?_, ?_⟩
  · intro x hx hbad
    exact hbad.2 (hKN ⟨hbad.1, hx⟩)
  · intro x hx t ht
    have hxN : x ∈ N := by
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩
    exact (hNV ⟨hxN, hJV ht⟩).2
theorem compact_collar_positive_small_shift {K C Ω : Set E} {J : Set A}
    (hK : IsCompact K) (hC : IsClosed C) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hJ : IsCompact J) {F : E × (A × ℝ) → ℝ}
    (hF : ContinuousOn F (Ω ×ˢ univ))
    (hpos : ∀ x ∈ K ∩ C, ∀ t ∈ J, 0 < F (x, (t, 0))) :
    ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K ∩ W, ∀ t ∈ J, ∀ h : ℝ, |h| < ε → 0 < F (x, (t, h)) := by
  let O : Set (E × (A × ℝ)) := (Ω ×ˢ univ) ∩ F ⁻¹' Ioi 0
  have hO : IsOpen O := hF.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  have hKC : IsCompact (K ∩ C) := hK.inter_right hC
  have hsub : (K ∩ C) ×ˢ (J ×ˢ ({0} : Set ℝ)) ⊆ O := by
    intro z hz
    have h0 : z.2.2 = 0 := hz.2.2
    refine ⟨⟨hKΩ hz.1.1, mem_univ _⟩, ?_⟩
    rw [show z = (z.1, (z.2.1, 0)) from Prod.ext rfl (Prod.ext rfl h0)]
    exact hpos z.1 hz.1 z.2.1 hz.2.1
  obtain ⟨N, V, hN, hV, hKN, hJV, hNV⟩ :=
    generalized_tube_lemma hKC (hJ.prod isCompact_singleton) hO hsub
  obtain ⟨A₀, I, _, hI, hJA, h0I, hAI⟩ :=
    generalized_tube_lemma hJ isCompact_singleton hV hJV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI 0 (h0I (mem_singleton 0))
  let W := (K \ N)ᶜ
  refine ⟨W, (hK.isClosed.sdiff hN).isOpen_compl, ?_, ε, hε, ?_⟩
  · intro x hx hbad
    exact hbad.2 (hKN ⟨hbad.1, hx⟩)
  · intro x hx t ht h hh
    have hxN : x ∈ N := by
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩
    have hhI : h ∈ I := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hh)
    exact (hNV ⟨hxN, hAI ⟨hJA ht, hhI⟩⟩).2
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def normalInvariant (D S : E × ℝ → ℝ) (b c k : E → ℝ) (z : E × ℝ) : ℝ :=
  (D z * b z.1 + S z * c z.1) ^ 2 + k z.1 * b z.1 ^ 2
lemma normalInvariant_smoothOn {D S : E × ℝ → ℝ} {b c k : E → ℝ} {Ω : Set E}
    (hD : ContDiffOn ℝ ∞ D (Ω ×ˢ univ)) (hS : ContDiffOn ℝ ∞ S (Ω ×ˢ univ))
    (hb : ContDiffOn ℝ ∞ b Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hk : ContDiffOn ℝ ∞ k Ω) :
    ContDiffOn ℝ ∞ (normalInvariant D S b c k) (Ω ×ˢ univ) := by
  have hbf : ContDiffOn ℝ ∞ (fun z : E × ℝ => b z.1) (Ω ×ˢ univ) :=
    hb.comp contDiffOn_fst (fun z hz => hz.1)
  have hcf : ContDiffOn ℝ ∞ (fun z : E × ℝ => c z.1) (Ω ×ˢ univ) :=
    hc.comp contDiffOn_fst (fun z hz => hz.1)
  have hkf : ContDiffOn ℝ ∞ (fun z : E × ℝ => k z.1) (Ω ×ˢ univ) :=
    hk.comp contDiffOn_fst (fun z hz => hz.1)
  exact (((hD.mul hbf).add (hS.mul hcf)).pow 2).add (hkf.mul (hbf.pow 2))
theorem boundary_invariant_collar {K C Ω : Set E} {J : Set ℝ}
    (hK : IsCompact K) (hC : IsClosed C) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hJ : IsCompact J) {D S β : E × ℝ → ℝ} {b c k : E → ℝ}
    (hD : ContDiffOn ℝ ∞ D (Ω ×ˢ univ)) (hS : ContDiffOn ℝ ∞ S (Ω ×ˢ univ))
    (hβ : ContDiffOn ℝ ∞ β (Ω ×ˢ univ))
    (hb : ContDiffOn ℝ ∞ b Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    (hzero : ∀ x ∈ K ∩ C, ∀ t ∈ J, β (x, t) = 0)
    (hboundary : ∀ x ∈ K ∩ C, 0 < normalInvariant D S b c k (x, 0)) :
    ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K ∩ W, ∀ t ∈ J, ∀ h : ℝ, |h| < ε →
        0 < normalInvariant D S b c k (x, β (x, t) + h) := by
  let A : Set (E × (ℝ × ℝ)) := Ω ×ˢ univ
  have hp : ContDiffOn ℝ ∞ (fun z : E × (ℝ × ℝ) => (z.1, z.2.1)) A :=
    contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd (fun _ _ => mem_univ _))
  have hb' : ContDiffOn ℝ ∞ (fun z : E × (ℝ × ℝ) => β (z.1, z.2.1)) A :=
    hβ.comp hp (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hh : ContDiffOn ℝ ∞ (fun z : E × (ℝ × ℝ) => z.2.2) A :=
    contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)
  have hshift : ContDiffOn ℝ ∞
      (fun z : E × (ℝ × ℝ) => (z.1, β (z.1, z.2.1) + z.2.2)) A :=
    contDiffOn_fst.prodMk (hb'.add hh)
  have hF : ContDiffOn ℝ ∞
      (fun z : E × (ℝ × ℝ) => normalInvariant D S b c k
        (z.1, β (z.1, z.2.1) + z.2.2)) A :=
    (normalInvariant_smoothOn hD hS hb hc hk).comp hshift
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  apply compact_collar_positive_small_shift hK hC hΩ hKΩ hJ hF.continuousOn
  intro x hx t ht
  simpa only [hzero x hx t ht, add_zero] using hboundary x hx
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes CollarVelocity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem zero_amplitude_invariant_collar {K C₀ Ω : Set E}
    (hK : IsCompact K) (hC₀ : IsClosed C₀) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {X Y C v e₁ e₂ : E → Vec} {a b c k : E → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (h₁ : ContDiffOn ℝ ∞ e₁ Ω) (h₂ : ContDiffOn ℝ ∞ e₂ Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hk : ContDiffOn ℝ ∞ k Ω)
    (hD : ∀ x ∈ Ω, gramDet (Y x) (C x) ≠ 0)
    (hn : ∀ x ∈ Ω, v x ≠ 0 ∨ a x ≠ 0)
    (hproj : ∀ x ∈ Ω, v x = realNormalPart (Y x) (C x) (X x))
    (hframe : ∀ x ∈ Ω, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hzero : ∀ x ∈ C₀, a x = 0)
    (hadapt : ∀ x ∈ K ∩ C₀, e₁ =ᶠ[𝓝 x] fun y => normalize (v y))
    (d : E)
    (hboundary : ∀ x ∈ K ∩ C₀,
      0 < ((fderiv ℝ X x d ⬝ᵥ normalize (realNormalPart (X x) (Y x) (C x))) * b x +
        Real.sqrt (realNormalPart (X x) (Y x) (C x) ⬝ᵥ
          realNormalPart (X x) (Y x) (C x)) * c x)^2 + k x * b x^2) :
    ∃ W : Set E, IsOpen W ∧ C₀ ⊆ W ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K ∩ W, ∀ θ : ℝ, |θ| < ε →
        0 < normalInvariant
          (frozenFirst (X-v) X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂ d)
          (frozenSize X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂) b c k (x,θ) := by
  have hR := velocityRadius_smoothOn hv ha hn
  obtain ⟨hfirst,hsize⟩ := frozen_coefficients_smoothOn hΩ (hX.sub hv) hX hY hC hR h₁ h₂
    hD hframe (fun x hx => (velocityRadius_pos (hn x hx)).ne') d
  have hbound : ∀ x ∈ K ∩ C₀, 0 < normalInvariant
      (frozenFirst (X-v) X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂ d)
      (frozenSize X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂) b c k (x,0) := by
    intro x hx
    have hxΩ := hKΩ hx.1
    have hxnb := hΩ.mem_nhds hxΩ
    have hn0 : v x ≠ 0 := (hn x hxΩ).resolve_right (not_not_intro (hzero x hx.2))
    obtain ⟨hf,hs⟩ := zero_amplitude_boundary_coefficients (hX.contDiffAt hxnb)
      (hv.contDiffAt hxnb) (ha.contDiffAt hxnb) (h₁.contDiffAt hxnb) (h₂.contDiffAt hxnb)
      hn0 (hzero x hx.2) (hadapt x hx) (hproj x hxΩ) (hframe x hxΩ) d
    change 0 < (_ * b x + _ * c x)^2 + k x * b x^2
    rw [hf,hs]
    exact hboundary x hx
  obtain ⟨W,hW,hCW,ε,hε,hcol⟩ := boundary_invariant_collar (J := {0})
    (D := frozenFirst (X-v) X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂ d)
    (S := frozenSize X Y C (fun y => velocityRadius (v y) (a y)) e₁ e₂)
    (β := fun _ => 0) hK hC₀ hΩ hKΩ (isCompact_singleton)
    hfirst hsize contDiffOn_const hb hc hk (fun _ _ _ _ => rfl) hbound
  refine ⟨W,hW,hCW,ε,hε,?_⟩
  intro x hx θ hθ
  simpa only [zero_add] using hcol x hx 0 (mem_singleton 0) θ hθ
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation CollarVelocity
public def surfaceFrozenFirst (F : Base → Vec) (a : Base → ℝ) (e₁ e₂ : GeometricJet → Vec) : Base × ℝ → ℝ :=
  frozenFirst (fun x => coordDeriv dx F x-jetNormal (jetSection F x))
    (coordDeriv dx F) (coordDeriv dy F) (coordDeriv dy (coordDeriv dy F))
    (fun x => velocityRadius (jetNormal (jetSection F x)) (a x))
    (e₁ ∘ jetSection F) (e₂ ∘ jetSection F) dy
public def surfaceFrozenSize (F : Base → Vec) (a : Base → ℝ) (e₁ e₂ : GeometricJet → Vec) : Base × ℝ → ℝ :=
  frozenSize (coordDeriv dx F) (coordDeriv dy F) (coordDeriv dy (coordDeriv dy F))
    (fun x => velocityRadius (jetNormal (jetSection F x)) (a x))
    (e₁ ∘ jetSection F) (e₂ ∘ jetSection F)
theorem surface_zero_amplitude_collar {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {U K C₀ : Set Base} {Ω : TopologicalSpace.Opens GeometricJet}
    (hΩ : (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a)
    (hK : IsCompact K) (hKΩ : jetSection F '' K ⊆ Ω) (hC₀ : IsClosed C₀)
    (hzero : ∀ x ∈ C₀, a x = 0)
    {e₁ e₂ : GeometricJet → Vec} (h₁ : ContDiffOn ℝ ∞ e₁ Ω) (h₂ : ContDiffOn ℝ ∞ e₂ Ω)
    (hframe : ∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
      j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0)
    {B : Set GeometricJet} (hB : IsOpen B) (hCB : jetSection F '' C₀ ⊆ B)
    (hBadapt : ∀ j ∈ B, e₁ j = normalize (jetNormal j))
    {b c k : Base → ℝ}
    (hb : ContDiffOn ℝ ∞ b (jetSection F ⁻¹' Ω))
    (hc : ContDiffOn ℝ ∞ c (jetSection F ⁻¹' Ω))
    (hk : ContDiffOn ℝ ∞ k (jetSection F ⁻¹' Ω))
    (hboundary : ∀ x ∈ K ∩ C₀,
      0 < ((coordDeriv dy (coordDeriv dx F) x ⬝ᵥ normalize (realSecondForm F dy dy x)) * b x +
        Real.sqrt (realSecondForm F dy dy x ⬝ᵥ realSecondForm F dy dy x) * c x)^2 + k x*b x^2) :
    ∃ W : Set Base, IsOpen W ∧ C₀ ⊆ W ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K ∩ W, ∀ θ : ℝ, |θ| < ε →
        0 < normalInvariant (surfaceFrozenFirst F a e₁ e₂) (surfaceFrozenSize F a e₁ e₂) b c k (x,θ) := by
  let V : Set Base := jetSection F ⁻¹' Ω
  have hσ := jetSection_smooth hF
  have hV : IsOpen V := Ω.isOpen.preimage hσ.continuous
  have hKV : K ⊆ V := fun x hx => hKΩ (mem_image_of_mem _ hx)
  have hmaps : MapsTo (jetSection F) V Ω := fun _ hx => hx
  have hD : ∀ x ∈ V, gramDet (coordDeriv dy F x) (coordDeriv dy (coordDeriv dy F) x) ≠ 0 :=
    fun x hx => preferredJetDomain_velocity_gram (hΩ hx).1
  have hv : ContDiffOn ℝ ∞ (fun x => jetNormal (jetSection F x)) V :=
    (jetNormal_smooth (fun j hj => preferredJetDomain_velocity_gram (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero : ∀ x ∈ V, jetNormal (jetSection F x) ≠ 0 ∨ a x ≠ 0 :=
    fun _ hx => (hΩ hx).2
  have hx := (contDiff_real_coordDeriv hF dx).contDiffOn (s := V)
  have hy := (contDiff_real_coordDeriv hF dy).contDiffOn (s := V)
  have hyy := (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy).contDiffOn (s := V)
  apply zero_amplitude_invariant_collar hK hC₀ hV hKV hx hy hyy hv ha.contDiffOn
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hb hc hk hD hnonzero
    (fun _ _ => rfl) (fun x hx => hframe (jetSection F x) hx) hzero
  · intro x hxc
    filter_upwards [(hB.preimage hσ.continuous).mem_nhds (hCB (mem_image_of_mem _ hxc.2))] with y hy
    exact hBadapt _ hy
  · exact hboundary
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
namespace ClosedSurfaceR4
lemma finite_positive_lower {ι : Type*} [Finite ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ f i by
    obtain ⟨δ,hδ,h⟩ := this Finset.univ
    exact ⟨δ,hδ,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    refine ⟨min (f i) δ,lt_min (hf i) hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h j hj)
lemma finite_positive_upper {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ i, f i ≤ H := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ H : ℝ, 0 < H ∧ ∀ i ∈ s, f i ≤ H by
    obtain ⟨H,hH,h⟩ := this Finset.univ
    exact ⟨H,hH,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨H,hH,h⟩ := ih
    refine ⟨max (f i) H,hH.trans_le (le_max_right _ _),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (h j hj).trans (le_max_right _ _)
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance operatorFrameFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance operatorFrameFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance operatorFrameDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance operatorFrameDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance operatorFrameSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance operatorFrameSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def tensorOperatorFrame (i : B.centers) (p : M)
    (T : CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) : TensorFiber →L[ℝ] TensorFiber :=
  ((B.tensorTriv i).continuousLinearMapAt ℝ p).comp (T.comp ((B.tensorTriv i).symmL ℝ p))
lemma tensorOperatorFrame_invertible_iff (i : B.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source)
    (T : CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) :
    (B.tensorOperatorFrame i p T).IsInvertible ↔ T.IsInvertible := by
  let e := (B.tensorTriv i).continuousLinearEquivAt ℝ p (B.tensorTriv_domain i hp)
  have he : B.tensorOperatorFrame i p T =
      (e : CovariantTwoTensor p →L[ℝ] TensorFiber).comp
        (T.comp (e.symm : TensorFiber →L[ℝ] CovariantTwoTensor p)) := by
    simp only [e,Trivialization.coe_continuousLinearEquivAt_eq',Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  rw [he,ContinuousLinearMap.isInvertible_equiv_comp,ContinuousLinearMap.isInvertible_comp_equiv]
lemma tensorOperatorFrame_inverse_apply (i : B.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source)
    (T : CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (H : CovariantTwoTensor p) :
    (B.tensorOperatorFrame i p T).inverse ((B.tensorTriv i).continuousLinearMapAt ℝ p H) =
      (B.tensorTriv i).continuousLinearMapAt ℝ p (T.inverse H) := by
  let e := (B.tensorTriv i).continuousLinearEquivAt ℝ p (B.tensorTriv_domain i hp)
  have he : B.tensorOperatorFrame i p T =
      (e : CovariantTwoTensor p →L[ℝ] TensorFiber).comp
        (T.comp (e.symm : TensorFiber →L[ℝ] CovariantTwoTensor p)) := by
    simp only [e,Trivialization.coe_continuousLinearEquivAt_eq',Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  have hec : (e : CovariantTwoTensor p →L[ℝ] TensorFiber) =
      (B.tensorTriv i).continuousLinearMapAt ℝ p :=
    Trivialization.coe_continuousLinearEquivAt_eq' _ _
  rw [he, ← hec]
  change ((e : CovariantTwoTensor p →L[ℝ] TensorFiber).comp
    (T.comp (e.symm : TensorFiber →L[ℝ] CovariantTwoTensor p))).inverse (e H) = e (T.inverse H)
  simp only [ContinuousLinearMap.inverse_equiv_comp,ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
lemma primitiveCoefficient_inverse_in_frame
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) {p : M} (hp : p ∈ (chart (i : M)).source)
    (T : CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (H : CovariantTwoTensor p) (j : Fin 3) :
    B.primitiveCoefficientField P (i,j) p (T.inverse H) =
      (P i (chart (i : M) p)).Q j (fiberToThree
        ((B.tensorOperatorFrame i p T).inverse ((B.tensorTriv i).continuousLinearMapAt ℝ p H))) := by
  rw [B.tensorOperatorFrame_inverse_apply i hp T H]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance conjugateFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance conjugateFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {ι : Type*} [Fintype ι]
lemma completedPrimitiveOperator_conjugate (e f : TensorFiber →L[ℝ] TensorFiber)
    (q : ι → TensorFiber →L[ℝ] ℝ) (w : ι → ℝ)
    (v v' : ι → Plane →L[ℝ] ℝ)
    (hef : ∀ H, e (f H) = H)
    (hf : ∀ H, tensorSymmetrizer (f H) = f (tensorSymmetrizer H))
    (hv : ∀ a, e ((v a).smulRight (v a)) = (v' a).smulRight (v' a)) :
    e.comp ((completedPrimitiveOperator q w v).comp f) =
      completedPrimitiveOperator (fun a => (q a).comp f) w v' := by
  apply ContinuousLinearMap.ext
  intro H
  simp only [ContinuousLinearMap.comp_apply,completedPrimitiveOperator_apply,
    finitePrimitiveOperator_apply,map_sub,map_add,map_sum,map_smul,hf,hef,hv]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance frameAlgebraFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance frameAlgebraFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance frameAlgebraDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance frameAlgebraDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance frameAlgebraSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance frameAlgebraSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
local instance frameAlgebraSectionGroup (p : M) : AddCommGroup (CovariantTwoTensor p) :=
  (frameAlgebraSectionNormed p).toAddCommGroup
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
lemma tensor_frame_symmetrizer (i : B.centers) {p : M} (hp : p ∈ (chart (i : M)).source)
    (H : TensorFiber) :
    (B.tensorTriv i).continuousLinearMapAt ℝ p (tensorSymmetrizer H) =
      tensorSymmetrizer ((B.tensorTriv i).continuousLinearMapAt ℝ p H) := by
  change B.bundleComponent B.tensorTriv i (fun _ => (show TensorFiber from tensorSymmetrizer H)) p =
    tensorSymmetrizer (B.bundleComponent B.tensorTriv i (fun _ => (show TensorFiber from H)) p)
  ext v w
  erw [B.tensorComponent_apply i _ hp,tensorSymmetrizer_apply,tensorSymmetrizer_apply,
    B.tensorComponent_apply i _ hp,B.tensorComponent_apply i _ hp]
  rfl
lemma tensor_inverse_frame_symmetrizer (i : B.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source) (H : TensorFiber) :
    tensorSymmetrizer ((B.tensorTriv i).symmL ℝ p H) =
      (B.tensorTriv i).symmL ℝ p (tensorSymmetrizer H) := by
  have hd := B.tensorTriv_domain i hp
  have h := B.tensor_frame_symmetrizer i hp ((B.tensorTriv i).symmL ℝ p H)
  erw [(B.tensorTriv i).continuousLinearMapAt_symmL hd] at h
  have hh := congrArg ((B.tensorTriv i).symmL ℝ p) h
  erw [(B.tensorTriv i).symmL_continuousLinearMapAt hd] at hh
  exact hh
public def covectorFrame (i : B.centers) (p : M) (v : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  v.comp ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p)
public def coefficientFrame (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) (a : B.centers × Fin 3) (p : M) : TensorFiber →L[ℝ] ℝ :=
  (B.primitiveCoefficientField P a p).comp ((B.tensorTriv i).symmL ℝ p)
lemma tensor_frame_square (i : B.centers) {p : M} (hp : p ∈ (chart (i : M)).source)
    (v : Plane →L[ℝ] ℝ) :
    (B.tensorTriv i).continuousLinearMapAt ℝ p (v.smulRight v) =
      (B.covectorFrame i p v).smulRight (B.covectorFrame i p v) := by
  ext x y
  have ht : p ∈ (trivializationAt Plane (TangentSpace planeModel) (i : M)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  have h := B.tensorComponent_apply i (fun _ => v.smulRight v) hp x y
  change (B.tensorTriv i).continuousLinearMapAt ℝ p (v.smulRight v) x y = _ at h
  change (B.tensorTriv i).continuousLinearMapAt ℝ p (v.smulRight v) x y =
    v ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p x) *
      v ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p y)
  erw [(trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL_apply (R := ℝ) ht,
    (trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL_apply (R := ℝ) ht]
  exact h
lemma primitiveFullOperator_frame
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (i : B.centers) {p : M} (hp : p ∈ (chart (i : M)).source) :
    B.tensorOperatorFrame i p (B.primitiveFullOperator P psi phi p) =
      completedPrimitiveOperator (fun a => B.coefficientFrame P i a p)
        (fun a => psi a p) (fun a => B.covectorFrame i p (B.primitivePhaseCovector phi a p)) := by
  let e : TensorFiber →L[ℝ] TensorFiber := (B.tensorTriv i).continuousLinearMapAt ℝ p
  let f : TensorFiber →L[ℝ] TensorFiber := (B.tensorTriv i).symmL ℝ p
  have hef (H : TensorFiber) : e (f H) = H :=
    (B.tensorTriv i).continuousLinearMapAt_symmL (B.tensorTriv_domain i hp) H
  have hf (H : TensorFiber) : tensorSymmetrizer (f H) = f (tensorSymmetrizer H) :=
    B.tensor_inverse_frame_symmetrizer i hp H
  have hv (a : B.centers × Fin 3) :
      e ((B.primitivePhaseCovector phi a p).smulRight (B.primitivePhaseCovector phi a p)) =
        (B.covectorFrame i p (B.primitivePhaseCovector phi a p)).smulRight
          (B.covectorFrame i p (B.primitivePhaseCovector phi a p)) :=
    B.tensor_frame_square i hp _
  exact completedPrimitiveOperator_conjugate e f
    (fun a => B.primitiveCoefficientField P a p) (fun a => psi a p)
    (fun a => B.primitivePhaseCovector phi a p) _ hef hf hv
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m7 : Prop := ∀ {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : A → E}, ContDiff ℝ ∞ F → ∀ {O : Set A}, IsOpen O → (∀ p ∈ O, F p = 0) → ∀ (n : ℕ), Set.EqOn (iteratedFDeriv ℝ n F) (fun _ => 0) (closure O)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m7
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 => h a0 a1 a2 a3 a4 a5 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
