import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance polynomialAtlasMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialAtlasMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialAtlasMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialAtlasMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialAtlasMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialAtlasMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlasMean_polynomial_majorants
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (L : ℕ) (p : ℕ → ℕ) (c G : ℕ → ℝ)
    (hc : ∀ m, 1 ≤ c m) (hG : ∀ m, 1 ≤ G m)
    (D E : ℕ → ℝ) (hD : ∀ m, 1 ≤ D m) (hE : ∀ m, 0 ≤ E m)
    (hd : ∀ m (i : A.centers) (f : Base → A.centers → TensorFiber) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (D m*C) (A.tensorPlaneRead i (A.tensorDecode f)))
    (he : ∀ m (f : A.centers → SmallModes.Base → Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (f i)) →
      A.TensorWeightedBound s m (E m*C) (A.tensorPlaneRestore f)) :
    ∀ r : ℝ, 0 ≤ r →
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ η : ℝ, 0 < η →
      ∀ μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor,
      (∀ i f, ContDiff ℝ ∞ f → InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        ContDiff ℝ ∞ (μ i f)) →
      (∀ i m C f, 1 ≤ C → ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (η * polynomialMeanProfile p c G m C) (μ i f)) →
      (∀ i m C D f g, 1 ≤ C → 0 ≤ D → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) D (f-g) →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (polynomialMeanProfile p c G m C * η * D) (μ i f - μ i g)) →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator (A.atlasMean μ)))
        (polynomialMeanProfile (fun m => 2*p m+2) (fun m => 1+c m)
          (transportedMeanGeometry L G D E))
        (polynomialMeanProfile (fun m => 2*p m+2) (fun m => 1+c m)
          (transportedMeanGeometry L G D E)) := by
  have hB (m : ℕ) (C : ℝ) (_hC : 1 ≤ C) : 1 ≤ polynomialMeanProfile p c G m C := by
    apply one_le_mul_of_one_le_of_one_le (hc m)
    apply one_le_pow₀
    exact (hG m).trans (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 C)))
  intro r hr
  obtain ⟨hball,β,κ,hβ,hκ,hm⟩ := A.atlasMean_majorants_explicit reference href L
    (polynomialMeanProfile p c G) (polynomialMeanProfile p c G) hB hB D E hD hE hd he r hr
  subst β κ
  refine ⟨hball,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  apply (hm hs hs1 η hη μ hsm hv hdiff).mono_majorants
  · intro m C hC
    simpa only [polynomialMeanProfile, transportedMeanGeometry] using
      polynomialMeanProfile_value_transport_bound (p m) (zero_le_one.trans (hc m))
        (hG m) (hD (m+L)) (hE m) hC
  · intro m C hC
    simpa only [polynomialMeanProfile, transportedMeanGeometry] using
      polynomialMeanProfile_transport_bound (p m) (zero_le_one.trans (hc m))
        (hG m) (hD (m+L)) (hE m) hC
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial
variable {n : ℕ} {G : Field n} {U : Set Base}
lemma perturbedFreeMode_zero (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (V : SupportedField (F := Ambient n) K) (q : ℕ) :
    (perturbedFreeMode τ hG h K hKU 0 V q : Field n) = modeApprox τ G V (fun _ => 0) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have he : (fun p => conjugatedD τ G
        (perturbedFreeMode τ hG h K hKU 0 V q) p) =
        residual τ G (fun _ => 0) (modeApprox τ G V (fun _ => 0) q) := by
      rw [ih]
      funext p
      simp only [residual, sub_zero]
    funext p
    change (perturbedFreeMode τ hG h K hKU 0 V q) p -
      initialAmplitude τ G (fun _ => 0)
        (fun y => conjugatedD τ G (perturbedFreeMode τ hG h K hKU 0 V q) y + 0 - 0) p = _
    simp only [add_zero, sub_zero, he]
    rw [show (perturbedFreeMode τ hG h K hKU 0 V q) p =
      modeApprox τ G V (fun _ => 0) q p from congrFun ih p]
    rfl
lemma perturbedFreeLM_zero (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (V : SupportedField (F := Ambient n) K) (q : ℕ) :
    (perturbedFreeLM τ hG h K hKU 0 q V : Field n) = modeApprox τ G V (fun _ => 0) q := by
  rw [perturbedFreeLM_apply]
  exact perturbedFreeMode_zero τ hG h K hKU V q
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.RealModes
open SmallModes
open JetPolynomial (SupportedField)
variable {F : RField 4} {U : Set Base}
lemma normalizedPerturbedMean_zero (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (q : ℕ) (b : SupportedField (F := ℝ) K) (v w p : Base) :
    normalizedPerturbedMean δ τ hF h K hKU 0 q b v w p =
      normalizedMeanError δ τ F b q v w p := by
  have he := perturbedFreeLM_zero τ (contDiff_complexify hF) (h.complexDomain hF)
    K hKU (supportedFreeSeed δ τ hF h K hKU b) q
  change δ⁻¹ ^ 2 *
    (QuadraticMean.zeroPair
      (gradientAmplitude τ (perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF)
        K hKU 0 q (supportedFreeSeed δ τ hF h K hKU b)) v p)
      (gradientAmplitude τ (perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF)
        K hKU 0 q (supportedFreeSeed δ τ hF h K hKU b)) w p) -
      QuadraticMean.zeroPair (leadingDerivative τ (freeSeed δ τ b F) v p)
        (leadingDerivative τ (freeSeed δ τ b F) w p)) = _
  rw [he]
  simp only [normalizedMeanError, modeMeanError, inv_pow]
  rfl
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P 0 G hG φ K τ s)
lemma operator_unperturbed : c.operator = 0 :=
  phaseChartPolynomialOperator_zero c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
    c.smoothPhase τ c.e c.smoothForward c.smoothInverse c.supportChart
lemma metricMeanInChart_unperturbed (δ : ℝ) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) :
    c.metricMeanInChart δ q b = meanTensor δ τ c.realMap b q := by
  funext y k
  unfold metricMeanInChart
  rw [c.operator_unperturbed]
  exact normalizedPerturbedMean_zero δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) q b (firstDirection k) (secondDirection k) y
lemma combinedMeanField_unperturbed (δ : ℝ) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) (x : SmallModes.Base) :
    c.combinedMeanField δ q b x = c.e.source.indicator
      (fun p => pullbackField c.e p (meanTensor δ τ c.realMap b q (c.e p))) x := by
  have hz : c.polynomialMeanField δ q b = 0 := by
    ext y k
    change normalizedPolynomialMean (P k) δ 0 G φ (c.originalFreeSeed δ q b) τ 0 y = 0
    simp [normalizedPolynomialMean, quadraticMeanCoefficient, conjugated]
  change c.metricMeanField δ q b x + (pushSupported planeCoordinateIsometry K (c.polynomialMeanField δ q b)) x = _
  rw [hz]
  change c.metricMeanField δ q b x + (0 : Tensor) = _
  rw [add_zero, metricMeanField_apply, c.metricMeanInChart_unperturbed]
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes RootMean WeightedEstimates FiniteMean
namespace ChartedMeanData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0}
    {c : PolynomialSolveData P 0 G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
lemma mean_unperturbed (d : ChartedMeanData c r ρ R reference) (hρ : 0 < ρ)
    (hs : 0 < (s : ℝ)) (δ : ℝ) (q : ℕ) {f : SmallModes.Base → Tensor}
    (hf : ContDiffOn ℝ ∞ f c.e.source) (hball : InTrialBall c.e.source reference r f) :
    d.mean hρ δ q f = c.e.source.indicator
      (meanTerm δ s c.realMap d.cutoff d.form c.e c.e.symm q (τ/s) f) := by
  have hamp : (d.amplitude hρ f : SmallModes.Base → ℝ) =
      phaseAmplitude d.cutoff (coefficient d.form c.e.symm f) :=
    funext (c.trialAmplitude_apply d.cutoff d.form d.localBounds hρ hf hball)
  funext x
  rw [mean, c.combinedMeanField_unperturbed]
  simp only [hamp]
  apply congrArg (fun a : SmallModes.Base → Tensor => c.e.source.indicator a x)
  funext y
  simp only [meanTerm, div_mul_cancel₀ τ hs.ne']
end ChartedMeanData
theorem polynomial_charted_metric_mean (q : ℕ) :
    ∃ (p : ℕ → ℕ) (C : ℕ → ℝ), (∀ m, 1 ≤ C m) ∧
    ∀ {n : ℕ} {P : Fin 3 → Fin n → Expression} {τ : ℝ}
      {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
      {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P 0 G hG φ K τ s)
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference),
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ J : ℕ → ℝ, (∀ m, 1 ≤ J m) →
      (∀ m, ρ⁻¹ ≤ J m ∧ d.budgets.inv (m+q+2) ≤ J m ∧
        d.budgets.forms (m+q+2) ≤ J m ∧ d.budgets.psi (m+q+2) ≤ J m ∧
        d.budgets.mode (m+q+2) ≤ J m ∧ d.budgets.normal (m+q+2) ≤ J m ∧
        d.budgets.chi m ≤ J m ∧ d.budgets.pull m ≤ J m) →
      ∀ δ : ℝ, 0 < δ →
      MeanBounds univ s reference r (q+2) (rescaledMean (τ/s) (d.mean hρ δ q))
        (polynomialMeanProfile p C J) (polynomialMeanProfile p C J) := by
  obtain ⟨p,C,hC,hm⟩ := polynomial_local_mean_majorants q
  refine ⟨p,C,hC,?_⟩
  intro n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 J hJ hbounds δ hδ
  have hη : 0 < τ/(s : ℝ) := div_pos hτ hs
  have hη1 : τ/(s : ℝ) ≤ 1 := (div_le_one₀ hs).mpr hτs
  have hl := hm d.localBounds d.budgets hs hs1 hρ J hJ hbounds δ hδ
  apply rescaledMean_bounds uniqueDiffOn_univ hη _ _ _ hl.B_pos hl.K_pos
  · intro f _ _
    exact (c.combinedMeanField δ q (d.amplitude hρ f)).contDiff.contDiffOn
  · intro m A f hA hf hball hbf
    have hfs := hf.mono (subset_univ c.e.source)
    have hb := fun x (_hx : x ∈ c.e.source) => hball x (mem_univ x)
    have hv := hl.value _ hη hη1 m A f hA hfs hb (hbf.restrict_open c.e.open_source)
    have heq := d.mean_unperturbed hρ hs δ q hfs hb
    have hv' : WeightedBound c.e.source s m ((τ/s)*polynomialMeanProfile p C J m A)
        (d.mean hρ δ q f) := by
      rw [heq]
      exact hv.congr (fun x hx => indicator_of_mem hx _)
    apply hv'.extend_support c.e.open_source
      ((c.combinedMeanField δ q (d.amplitude hρ f)).tsupport_subset.trans c.supportChart)
    exact mul_nonneg hη.le (zero_le_one.trans (hl.B_pos m A hA))
  · intro m A D f g hA hD hf hg hballf hballg hbf hbg hbd
    have hfs := hf.mono (subset_univ c.e.source)
    have hgs := hg.mono (subset_univ c.e.source)
    have hballf' := fun x (_hx : x ∈ c.e.source) => hballf x (mem_univ x)
    have hballg' := fun x (_hx : x ∈ c.e.source) => hballg x (mem_univ x)
    have hv := hl.difference _ hη hη1 m A D f g hA hD hfs hgs hballf' hballg'
      (hbf.restrict_open c.e.open_source) (hbg.restrict_open c.e.open_source)
      (hbd.restrict_open c.e.open_source)
    have heqf := d.mean_unperturbed hρ hs δ q hfs hballf'
    have heqg := d.mean_unperturbed hρ hs δ q hgs hballg'
    have hv' : WeightedBound c.e.source s m (polynomialMeanProfile p C J m A*(τ/s)*D)
        (d.mean hρ δ q f-d.mean hρ δ q g) := by
      rw [heqf, heqg]
      exact hv.congr (fun x hx => by simp only [Pi.sub_apply, indicator_of_mem hx])
    have hsupport : tsupport (d.mean hρ δ q f-d.mean hρ δ q g) ⊆ c.e.source :=
      (tsupport_sub _ _).trans (union_subset
        ((c.combinedMeanField δ q (d.amplitude hρ f)).tsupport_subset.trans c.supportChart)
        ((c.combinedMeanField δ q (d.amplitude hρ g)).tsupport_subset.trans c.supportChart))
    exact hv'.extend_support c.e.open_source hsupport
      (mul_nonneg (mul_nonneg (zero_le_one.trans (hl.K_pos m A hA)) hη.le) hD)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes RootMean WeightedEstimates FiniteMean
theorem polynomial_charted_metric_mean_family (q : ℕ) :
    ∃ (p : ℕ → ℕ) (C : ℕ → ℝ), (∀ m, 1 ≤ C m) ∧
    ∀ {ι : Type*} [Fintype ι] {n : ℕ} {P : Fin 3 → Fin n → Expression} {τ : ℝ}
      {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
      {K : ι → Compacts Base} {s : ℝ≥0}
      (c : ∀ i, PolynomialSolveData P 0 G hG (φ i) (K i) τ s)
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference),
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ J : ℕ → ℝ, (∀ m, 1 ≤ J m) → (∀ m, (Fintype.card ι : ℝ) ≤ J m) →
      (∀ i m, ρ⁻¹ ≤ J m ∧ (d i).budgets.inv (m+q+2) ≤ J m ∧
        (d i).budgets.forms (m+q+2) ≤ J m ∧ (d i).budgets.psi (m+q+2) ≤ J m ∧
        (d i).budgets.mode (m+q+2) ≤ J m ∧ (d i).budgets.normal (m+q+2) ≤ J m ∧
        (d i).budgets.chi m ≤ J m ∧ (d i).budgets.pull m ≤ J m) →
      ∀ δ : ℝ, 0 < δ →
      MeanBounds univ s reference r (q+2)
        (rescaledMean (τ/s) (chartedFamilyMean d hρ δ q))
        (polynomialMeanProfile p C J) (polynomialMeanProfile p C J) := by
  classical
  obtain ⟨p,C,hC,hm⟩ := polynomial_charted_metric_mean q
  refine ⟨fun m => p m+1,fun m => 1+C m,fun m => by linarith [hC m],?_⟩
  intro ι _ n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 J hJ hcard hb δ hδ
  have hlocal (i : ι) := hm (c i) (d i) hρ hτ hs hτs hs1 J hJ (hb i) δ hδ
  have hfamily := polynomial_finite_mean_family uniqueDiffOn_univ hs.le
    (reference := reference) (r := r) (L := q+2) (Finset.univ : Finset ι)
    (fun i => rescaledMean (τ/s) ((d i).mean hρ δ q)) p C J
    (fun m => zero_le_one.trans (hC m)) hJ (by simpa using hcard)
    (fun i _ => hlocal i)
  have he : rescaledMean (τ/s) (chartedFamilyMean d hρ δ q) =
      (fun θ f x => ∑ i ∈ (Finset.univ : Finset ι),
        rescaledMean (τ/s) ((d i).mean hρ δ q) θ f x) := by
    funext θ f x k
    simp [rescaledMean, chartedFamilyMean, Finset.mul_sum]
  rw [he]
  exact hfamily
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
public def meanGeometryEnvelope (q : ℕ) (H B : ℕ → ℝ) (m : ℕ) : ℝ :=
  1+H m+B (m+q+2)+B m
lemma meanGeometryEnvelope_growth (q : ℕ) (H B : ℕ → ℝ → ℝ)
    (hH : ∀ m, HasPolynomialBound (H m)) (hB : ∀ m, HasPolynomialBound (B m))
    (m : ℕ) : HasPolynomialBound (fun x =>
      meanGeometryEnvelope q (fun k => H k x) (fun k => B k x) m) :=
  (((polynomialBound_const zero_le_one).add (hH m)).add (hB (m+q+2))).add (hB m)
theorem polynomial_mean_family_from_budgets (q : ℕ) :
    ∃ (p : ℕ → ℕ) (C : ℕ → ℝ), (∀ m, 1 ≤ C m) ∧
    ∀ {ι : Type*} [Fintype ι] {n : ℕ} {P : Fin 3 → Fin n → Expression} {τ : ℝ}
      {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
      {K : ι → Compacts Base} {s : ℝ≥0}
      (c : ∀ i, PolynomialSolveData P 0 G hG (φ i) (K i) τ s)
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference),
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ H B : ℕ → ℝ, (∀ m, 1 ≤ H m) → (∀ m, 0 ≤ B m) →
      (∀ m, (Fintype.card ι : ℝ) ≤ H m ∧ ρ⁻¹ ≤ H m) →
      (∀ i m, (d i).budgets.inv m ≤ B m ∧ (d i).budgets.chi m ≤ B m ∧
        (d i).budgets.forms m ≤ B m ∧ (d i).budgets.pull m ≤ B m ∧
        (d i).budgets.psi m ≤ B m ∧ (d i).budgets.normal m ≤ B m ∧
        (d i).budgets.mode m ≤ B m) →
      ∀ δ : ℝ, 0 < δ → MeanBounds univ s reference r (q+2)
        (rescaledMean (τ/s) (chartedFamilyMean d hρ δ q))
        (polynomialMeanProfile p C (meanGeometryEnvelope q H B))
        (polynomialMeanProfile p C (meanGeometryEnvelope q H B)) := by
  obtain ⟨p,C,hC,hmean⟩ := polynomial_charted_metric_mean_family q
  refine ⟨p,C,hC,?_⟩
  intro ι _ n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 H B hH hB hHB hb δ hδ
  have henv (m : ℕ) : 1 ≤ meanGeometryEnvelope q H B m ∧
      H m ≤ meanGeometryEnvelope q H B m ∧
      B (m+q+2) ≤ meanGeometryEnvelope q H B m ∧
      B m ≤ meanGeometryEnvelope q H B m := by
    dsimp [meanGeometryEnvelope]
    have h₀ := hB m
    have h₁ := hB (m+q+2)
    have h₂ := hH m
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  apply hmean c d hρ hτ hs hτs hs1 (meanGeometryEnvelope q H B)
    (fun m => (henv m).1) (fun m => (hHB m).1.trans (henv m).2.1) _ δ hδ
  intro i m
  obtain ⟨hi,hχ,hQ,hpull,hψ,hn,hm⟩ := hb i (m+q+2)
  obtain ⟨_,hχ₀,_,hpull₀,_,_,_⟩ := hb i m
  exact ⟨(hHB m).2.trans (henv m).2.1,
    hi.trans (henv m).2.2.1,hQ.trans (henv m).2.2.1,
    hψ.trans (henv m).2.2.1,hm.trans (henv m).2.2.1,
    hn.trans (henv m).2.2.1,hχ₀.trans (henv m).2.2.2,hpull₀.trans (henv m).2.2.2⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates FiniteMean
local instance polynomialFiniteMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialFiniteMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialFiniteMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialFiniteMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialFiniteMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialFiniteMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_finite_atlas_mean (q : ℕ) :
    ∃ (p : ℕ → ℕ) (C D E : ℕ → ℝ),
      (∀ m, 1 ≤ C m) ∧ (∀ m, 1 ≤ D m) ∧ (∀ m, 0 ≤ E m) ∧
    ∀ (reference : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (reference x)) →
    ∀ r : ℝ, 0 ≤ r → ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
      {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
      {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {ρ R : ℝ}
      (d : ∀ i j, ChartedMeanData (c i j) (A.tensorReadBallConstant*r) ρ R (A.tensorPlaneRead i reference)),
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ H B : ℕ → ℝ, (∀ m, 1 ≤ H m) → (∀ m, 0 ≤ B m) →
      (∀ i m, (Fintype.card (ι i) : ℝ) ≤ H m ∧ ρ⁻¹ ≤ H m) →
      (∀ i j m, (d i j).budgets.inv m ≤ B m ∧ (d i j).budgets.chi m ≤ B m ∧
        (d i j).budgets.forms m ≤ B m ∧ (d i j).budgets.pull m ≤ B m ∧
        (d i j).budgets.psi m ≤ B m ∧ (d i j).budgets.normal m ≤ B m ∧
        (d i j).budgets.mode m ≤ B m) →
      ∀ δ : ℝ, 0 < δ → MeanBounds univ s (A.tensorEncode reference) r (q+2)
        (rescaledMean (τ/s) (A.tensorMeanOperator
          (A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q))))
        (polynomialMeanProfile (fun m => 2*p m+2) (fun m => 1+C m)
          (transportedMeanGeometry (q+2) (meanGeometryEnvelope q H B) D E))
        (polynomialMeanProfile (fun m => 2*p m+2) (fun m => 1+C m)
          (transportedMeanGeometry (q+2) (meanGeometryEnvelope q H B) D E)) := by
  classical
  obtain ⟨p,C,hC,hmean⟩ := polynomial_mean_family_from_budgets q
  choose D hD hd using A.tensorPlaneRead_decode_bound
  choose E hE he using A.tensorPlaneRestore_bound
  refine ⟨p,C,D,E,hC,hD,hE,?_⟩
  intro reference href r hr ι _ n P G hG φ K τ s c ρ R d hρ hτ hs hτs hs1 H B hH hB hHB hb δ hδ
  have henv (m : ℕ) : 1 ≤ meanGeometryEnvelope q H B m := by
    dsimp [meanGeometryEnvelope]
    linarith [hH m,hB m,hB (m+q+2)]
  have hlocal (i : A.centers) := hmean (c i) (d i) hρ hτ hs hτs hs1 H B hH hB (hHB i) (hb i) δ hδ
  have hg := (A.atlasMean_polynomial_majorants reference href (q+2) p C
    (meanGeometryEnvelope q H B) hC henv D E hD hE hd he r hr).2 (s := (s : ℝ))
  have hη : 0 < τ/(s : ℝ) := div_pos hτ hs
  have hη1 : τ/(s : ℝ) ≤ 1 := (div_le_one₀ hs).mpr hτs
  apply hg hs hs1 (τ/s) hη (fun i => chartedFamilyMean (d i) hρ δ q)
  · intro i f hf hball
    have hh := (hlocal i).smooth (τ/s) hη hη1 f hf.contDiffOn hball
    rw [rescaledMean_self hη.ne'] at hh
    exact contDiffOn_univ.mp hh
  · intro i m C₀ f hC₀ hf hball hbf
    have hh := (hlocal i).value (τ/s) hη hη1 m C₀ f hC₀ hf.contDiffOn hball hbf
    rwa [rescaledMean_self hη.ne'] at hh
  · intro i m C₀ D₀ f g hC₀ hD₀ hf hg hballf hballg hbf hbg hdiff
    have hh := (hlocal i).difference (τ/s) hη hη1 m C₀ D₀ f g hC₀ hD₀
      hf.contDiffOn hg.contDiffOn hballf hballg hbf hbg hdiff
    rwa [rescaledMean_self hη.ne'] at hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean RealModes WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance polynomialTensorMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialTensorMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialTensorMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialTensorMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialTensorMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialTensorMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_tensor_mean_threshold (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hG : ∀ m, HasPolynomialBound (G m)) (hH : ∀ m, HasPolynomialBound (H m)) (steps : ℕ) :
    ∃ d : ℕ, ∃ E : ℝ, 1 ≤ E ∧ ∀ x : ℝ, 1 ≤ x →
      ∀ {s : ℝ}, 0 < s → ∀ reference f : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (f y)) →
      ∀ r₀ r : ℝ, r₀ < r →
      (∀ y, ‖A.tensorEncode f y-A.tensorEncode reference y‖ ≤ r₀) →
      (∀ m, 1 ≤ H m x) → (∀ m, A.TensorWeightedBound s m (H m x) f) →
      ∀ η : ℝ, 0 < η → η ≤ min 1 ((r-r₀)/(2*(E*x^d))) →
      ∀ T : (∀ y : M, CovariantTwoTensor y) → ∀ y : M, CovariantTwoTensor y,
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator T))
        (polynomialMeanProfile p C (fun m => G m x))
        (polynomialMeanProfile p C (fun m => G m x)) →
      ∀ j ≤ steps,
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
          (fun y => TotalSpace.mk' TensorFiber y (A.tensorMeanTrial f T j y)) ∧
        InTrialBall univ (A.tensorEncode reference) r (A.tensorEncode (A.tensorMeanTrial f T j)) ∧
        (∀ m, A.TensorWeightedBound s m (polynomialMeanSize L p C G H j m x)
          (A.tensorMeanTrial f T j)) ∧
        (∀ m, A.TensorWeightedBound s m (polynomialMeanDifference L p C G H j m x*η^(j+1))
          (A.tensorMeanTrial f T j+T (A.tensorMeanTrial f T j)-f)) := by
  obtain ⟨d,E,hE,hvalue⟩ := polynomialMean_threshold_budget L p C G H hC hG hH steps
  refine ⟨d,E,hE,?_⟩
  intro x hx s hs reference f hf r₀ r hgap hnear hH1 hbound η hη hsmall T hT j hj
  have henc := A.tensorEncode_smooth hf
  have hh := finite_substitution_with_threshold uniqueDiffOn_univ hs.le hgap hT hH1 henc.contDiffOn
    (fun y _ => hnear y)
    (fun m => A.tensorEncode_bound hf hs (zero_le_one.trans (hH1 m)) (hbound m)) steps
    (mul_pos (zero_lt_one.trans_le hE) (pow_pos (zero_lt_one.trans_le hx) d)) (hvalue x hx)
  obtain ⟨ha,hb,hc,hd⟩ := hh.2 η hη hsmall j hj
  rw [trial_rescaledMean hη.ne'] at ha hb hc hd
  rw [rescaledMean_self hη.ne'] at hd
  have htrial : ContDiff ℝ ∞ (fixedTrial (A.tensorEncode f) (A.tensorMeanOperator T) j) :=
    contDiffOn_univ.mp ha
  have hη1 : η ≤ 1 := hsmall.trans (min_le_left _ _)
  have hmean : ContDiff ℝ ∞ (A.tensorMeanOperator T
      (fixedTrial (A.tensorEncode f) (A.tensorMeanOperator T) j)) := by
    have h := hT.smooth η hη hη1 _ ha hb
    rw [rescaledMean_self hη.ne'] at h
    exact contDiffOn_univ.mp h
  have hres : ContDiff ℝ ∞ (A.tensorEncode
      (A.tensorMeanTrial f T j+T (A.tensorMeanTrial f T j)-f)) := by
    rw [A.tensorEncode_meanResidual]
    exact (htrial.add hmean).sub henc
  refine ⟨A.tensorDecode_smooth htrial,?_,?_,?_⟩
  · rw [A.tensorEncode_meanTrial]
    exact hb
  · intro m
    apply A.tensorBound_of_encode (by rw [A.tensorEncode_meanTrial]; exact htrial) hs.le
      (zero_le_one.trans (sizeBound_ge_one hH1 hT.B_pos j m))
    rw [A.tensorEncode_meanTrial]
    exact hc m
  · intro m
    apply A.tensorBound_of_encode hres hs.le
      (mul_nonneg (differenceBound_nonneg hH1 hT.B_pos hT.K_pos j m) (pow_nonneg hη.le _))
    rw [A.tensorEncode_meanResidual]
    exact hd m
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean RealModes
local instance polynomialFiniteTrialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialFiniteTrialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialFiniteTrialDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialFiniteTrialDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialFiniteTrialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialFiniteTrialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_finite_atlas_trial (q : ℕ) (B H Y : ℕ → ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) (hH : ∀ m, HasPolynomialBound (H m))
    (hY : ∀ m, HasPolynomialBound (Y m)) :
    ∃ e : ℕ, ∃ E : ℝ, ∃ S T : ℕ → ℝ → ℝ, 1 ≤ E ∧
      (∀ m, HasPolynomialBound (S m)) ∧ (∀ m, HasPolynomialBound (T m)) ∧
    ∀ x : ℝ, 1 ≤ x →
    ∀ (reference : ∀ y : M, CovariantTwoTensor y),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (reference y)) →
    ∀ r : ℝ, 0 < r → ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
      {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
      {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {ρ R : ℝ}
      (d : ∀ i j, ChartedMeanData (c i j) (A.tensorReadBallConstant*r) ρ R
        (A.tensorPlaneRead i reference)),
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, 1 ≤ H m x) → (∀ m, 1 ≤ Y m x) →
      (∀ i m, (Fintype.card (ι i) : ℝ) ≤ H m x ∧ ρ⁻¹ ≤ H m x) →
      (∀ i j m, (d i j).budgets.inv m ≤ B m x ∧ (d i j).budgets.chi m ≤ B m x ∧
        (d i j).budgets.forms m ≤ B m x ∧ (d i j).budgets.pull m ≤ B m x ∧
        (d i j).budgets.psi m ≤ B m x ∧ (d i j).budgets.normal m ≤ B m x ∧
        (d i j).budgets.mode m ≤ B m x) →
      (τ/s) ≤ min 1 ((r-r/2)/(2*(E*x^e))) →
      ∀ f : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (f y)) →
      (∀ y v w, f y v w = f y w v) →
      (∀ y, ‖A.tensorEncode f y-A.tensorEncode reference y‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (Y m x) f) →
      ∀ δ : ℝ, 0 < δ → ∃ u : ∀ y : M, CovariantTwoTensor y,
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
          (fun y => TotalSpace.mk' TensorFiber y (u y)) ∧
        (∀ y v w, u y v w = u y w v) ∧
        FiniteMean.InTrialBall univ (A.tensorEncode reference) r (A.tensorEncode u) ∧
        (∀ i, FiniteMean.InTrialBall univ (A.tensorPlaneRead i reference)
          (A.tensorReadBallConstant*r) (A.tensorPlaneRead i u)) ∧
        (∀ m, A.TensorWeightedBound s m (S m x) u) ∧
        (∀ m, A.TensorWeightedBound s m (T m x*(τ/s)^(q+1))
          (u+A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q) u-f)) := by
  classical
  obtain ⟨p,C,D,E,hC,hD,hE,hmean⟩ := A.polynomial_finite_atlas_mean q
  let p' := fun m => 2*p m+2
  let C' := fun m => 1+C m
  let Z := fun m x => transportedMeanGeometry (q+2)
    (meanGeometryEnvelope q (fun j => H j x) (fun j => B j x)) D E m
  have hC' (m : ℕ) : 0 ≤ C' m := by dsimp [C']; linarith [hC m]
  have hZ (m : ℕ) : HasPolynomialBound (Z m) :=
    transportedMeanGeometry_growth (q+2)
      (fun m x => meanGeometryEnvelope q (fun j => H j x) (fun j => B j x) m)
      (fun m _ => D m) (fun m _ => E m)
      (meanGeometryEnvelope_growth q H B hH hB)
      (fun m => polynomialBound_const (zero_le_one.trans (hD m)))
      (fun m => polynomialBound_const (hE m)) m
  obtain ⟨e,A₀,hA₀,htrial⟩ := A.polynomial_tensor_mean_threshold (q+2) p' C' Z Y hC' hZ hY q
  let S := polynomialMeanSize (q+2) p' C' Z Y q
  let T := polynomialMeanDifference (q+2) p' C' Z Y q
  have hS (m : ℕ) : HasPolynomialBound (S m) :=
    polynomialMeanSize_growth (q+2) p' C' Z Y hC' hZ hY q m
  have hT (m : ℕ) : HasPolynomialBound (T m) :=
    polynomialMeanDifference_growth (q+2) p' C' Z Y hC' hZ hY q m
  refine ⟨e,A₀,S,T,hA₀,hS,hT,?_⟩
  intro x hx reference href r hr ι _ n P G hG φ K τ s c ρ R d hρ hτ hs hτs hs1
    hHx hYx hcard hbud hsmall f hf hsym hnear hsize δ hδ
  have hBx (m : ℕ) : 0 ≤ B m x := by
    obtain ⟨_,_,_,hh⟩ := hB m
    exact (hh x hx).1
  let μ := A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q)
  have hm := hmean reference href r hr.le d hρ hτ hs hτs hs1
    (fun m => H m x) (fun m => B m x) hHx hBx hcard hbud δ hδ
  have ht := htrial x hx hs reference f hf (r/2) r (by linarith)
    hnear hYx hsize (τ/s) (div_pos hτ hs) hsmall μ hm q le_rfl
  let u := A.tensorMeanTrial f μ q
  have hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun y => TotalSpace.mk' TensorFiber y (u y)) := ht.1
  have hb := ht.2.1
  have hlocal (i : A.centers) := A.tensorReadBallConstant_ball reference href
    (A.tensorEncode u) r hr.le (A.tensorEncode_smooth hu) hb i
  simp only [A.tensorDecode_encode] at hlocal
  exact ⟨u,hu,A.tensorMeanTrial_symmetric f μ hsym
    (fun v _ => A.atlasMean_symmetric _ v) q,hb,hlocal,ht.2.2.1,ht.2.2.2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial PhaseMean RealModes
local instance polynomialTensorReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialTensorReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialTensorReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialTensorReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialTensorReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialTensorReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_tensor_read_budget (B : ℕ → ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) :
    ∃ R : ℕ → ℝ → ℝ, (∀ m, HasPolynomialBound (R m)) ∧
      (∀ m x, 1 ≤ x → 1 ≤ R m x ∧ B m x ≤ R m x) ∧
    ∀ x : ℝ, 1 ≤ x → ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ u : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (u y)) →
      (∀ m, A.TensorWeightedBound s m (B m x) u) →
      ∀ i m, WeightedEstimates.WeightedBound univ s m (R m x) (A.tensorPlaneRead i u) := by
  classical
  choose D hD hread using A.tensorPlaneRead_decode_bound
  let R := fun m x => 1+B m x+D m*B m x
  have hR (m : ℕ) : HasPolynomialBound (R m) :=
    ((polynomialBound_const zero_le_one).add (hB m)).add
      ((polynomialBound_const (zero_le_one.trans (hD m))).mul (hB m))
  have hB0 (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 0 ≤ B m x := by
    obtain ⟨_,_,_,hh⟩ := hB m
    exact (hh x hx).1
  refine ⟨R,hR,?_,?_⟩
  · intro m x hx
    have hb := hB0 m x hx
    have hd := zero_le_one.trans (hD m)
    dsimp [R]
    constructor <;> nlinarith
  · intro x hx s hs hs1 u hu hb i m
    have he := A.tensorEncode_bound hu hs (hB0 m x hx) (hb m)
    have hh := hread m i (A.tensorEncode u) s (B m x) hs hs1 (hB0 m x hx)
      (A.tensorEncode_smooth hu) he
    rw [A.tensorDecode_encode] at hh
    apply hh.mono_const
    dsimp [R]
    linarith [hB0 m x hx]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance gridIncrementProfileFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridIncrementProfileFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridIncrementProfileDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridIncrementProfileDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridIncrementProfileSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridIncrementProfileSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
open PhaseGeometry PhaseGrid
local instance {s : A.centers → Finset Index} : DecidableEq (A.GridPhaseIndex s) := Classical.decEq _
theorem grid_free_forced_increment (V : Finset SmallModes.Base)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε κ b D₀ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hb : 0 < b)
    (FJ C J N B : ℕ → ℝ → ℝ)
    (hFJ : ∀ m, RealModes.HasPolynomialBound (FJ m))
    (hFJ1 : ∀ m x, 1 ≤ x → 1 ≤ FJ m x)
    (hC : ∀ m, RealModes.HasPolynomialBound (C m))
    (hJ : ∀ m, RealModes.HasPolynomialBound (J m))
    (hN : ∀ m, RealModes.HasPolynomialBound (N m))
    (hB : ∀ m, RealModes.HasPolynomialBound (B m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x)
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q : ℕ) :
    ∃ α β γ ζ : ℕ → ℝ → ℝ, ∃ D : ℕ → ℝ,
      (∀ m, RealModes.HasPolynomialBound (α m)) ∧
      (∀ m, RealModes.HasPolynomialBound (β m)) ∧
      (∀ m, RealModes.HasPolynomialBound (γ m)) ∧
      (∀ m, RealModes.HasPolynomialBound (ζ m)) ∧ (∀ m, 0 ≤ D m) ∧
      ∀ (h : ℝ) (a : A.centers → Finset Index)
        (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
        (w : AtlasCellPhase (ι := A.centers) → ℝ),
      (∀ l, 1 ≤ w l) →
      (∀ l : A.GridPhaseIndex a, w (A.gridPhaseLabel l) • ξ (A.gridPhaseLabel l) ∈ V) →
      ∀ n : ℕ, Fintype.card (A.GridPhaseIndex a) ≤ n → ∀ x : ℝ, 1 ≤ x →
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F),
      (∀ l p, atlasActive (fun i : A.centers => (i : M)) A.weight a h l p →
        atlasGram F (l.1 : M) p ≠ 0 ∧ atlasSecondTensor F (l.1 : M) p ≠ 0 ∧
        ε*‖atlasSecondTensor F (l.1 : M) p‖ ≤
          ‖secondQuadratic (atlasSecondTensor F (l.1 : M) p) (-(ξ l).2,(ξ l).1)‖) →
      AtlasPairMargins (fun i : A.centers => (i : M)) A.weight a h κ ξ w F →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) y)) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead k F) y))⁻¹‖ ≤ D₀) →
      ∀ {φ : ∀ i, ((a i) × Fin 3) → JetPolynomial.Base → ℝ}
        {τ : ℝ} {s : ℝ≥0}
        {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
          (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j)
          (A.cellChartCompact i (a i) h j.1.val) τ s}
        {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
        (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)),
      (∀ i j, φ i j = phaseLinear (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
        planeCoordinateIsometry) →
      (∀ i j, (c i j).C = (fun m => C m x) ∧ (c i j).J = (fun m => J m x) ∧
        ∀ m, (c i j).D m = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, ρ⁻¹ ≤ B m x) →
      (∀ i j m, (d i j).budgets.inv m ≤ B m x ∧ (d i j).budgets.forms m ≤ B m x ∧
        (d i j).budgets.psi m ≤ B m x ∧ (d i j).budgets.normal m ≤ N m x) →
      (∀ k m j, j ≤ m+3 → WeightedEstimates.WeightedBound univ 1 j
        (FJ m x/(s : ℝ)^(j-2)) (spaceCoordinates ∘ A.vectorPlaneRead k F)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ τ → ∀ u : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (u y)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ i m, WeightedEstimates.WeightedBound univ s m (B m x) (A.tensorPlaneRead i u)) →
      ∀ H : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (H y)) →
      ∀ Rm : ℕ → ℝ,
      (∀ m, A.TensorWeightedBound τ m (Rm m)
        (A.finiteAtlasFreeMean d hρ δ q u-δ^2 • H)) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound τ m
          ((α m x*(n : ℝ)+β m x*((n : ℝ)+2*(n : ℝ)^2))*(δ*τ)) U) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1)*(ζ m x*(n : ℝ)*(δ*τ)+γ m x*((n : ℝ)+2*(n : ℝ)^2)*δ^2)+Rm m+
            D m*(2*(α (m+1) x*(n : ℝ))*(β (m+1) x*((n : ℝ)+2*(n : ℝ)^2))+
              (β (m+1) x*((n : ℝ)+2*(n : ℝ)^2))^2)*(δ^3/τ))
          (inducedTensor (F+U)-inducedTensor F-δ^2 • H)) := by
  classical
  obtain ⟨Af,Rf,hAf,hRf,hfree⟩ := A.polynomial_atlas_free_profile q C J N B hC hJ hN hB hC1 hB1
  obtain ⟨e,E,hE,hquad⟩ := A.grid_free_quadratic_correction V houter hε hκ hb
    FJ C J N B hFJ hFJ1 hC hJ hN hB hC1 hB1 q
  choose D hD hinc using A.finite_atlas_increment_bound
  let L := ‖spaceCoordinates.symm.toContinuousLinearMap‖
  let α := fun m x => L*Af m x
  let γ := fun m x => E m*x^(e m)
  let β := fun m x => L*γ m x
  have hL : 0 ≤ L := norm_nonneg _
  have hα (m : ℕ) : RealModes.HasPolynomialBound (α m) :=
    (RealModes.polynomialBound_const hL).mul (hAf m)
  have hγ (m : ℕ) : RealModes.HasPolynomialBound (γ m) :=
    (RealModes.polynomialBound_const (zero_le_one.trans (hE m))).mul
      (RealModes.polynomialBound_id.pow (e m))
  have hβ (m : ℕ) : RealModes.HasPolynomialBound (β m) :=
    (RealModes.polynomialBound_const hL).mul (hγ m)
  refine ⟨α,β,γ,Rf,D,hα,hβ,hγ,hRf,hD,?_⟩
  intro h a ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal hgram
    φ τ s c r ρ R reference d hφ hc hρ hτ hs hτs hs1 hρB hbud hFjets δ hδ hδτ u hu hball hbu
    H hH Rm hRm
  have hτ1 : τ ≤ 1 := hτs.trans hs1
  have hK (i : A.centers) (j : (a i) × Fin 3) :
      (modeSupport (A.cellChartCompact i (a i) h j.1.val) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    Set.image_mono (A.cellChartCompact_subset i (a i) h j.1.val)
  have hcard (i : A.centers) : Fintype.card ((a i) × Fin 3) ≤ n :=
    (Fintype.card_le_of_injective (fun j : (a i) × Fin 3 => (⟨i,j⟩ : A.GridPhaseIndex a))
      (by intro j k he; exact eq_of_heq (Sigma.mk.inj he).2)).trans hn
  have hfr := hfree x hx n hcard F hF d hc hρ hτ hs hτs hs1 hK hρB hbud
    δ hδ.le u hu hball hbu
  obtain ⟨W,hW,hWb,hWe⟩ := hquad h a ξ w hw hV n hn x hx F hF hlocal hpairs
    hImm hnormal hgram d hφ hc hρ hτ hs hτs hs1 hρB hbud hFjets δ hδ.le u hu hball hbu
  let U₀ := spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u
  let V₀ := spaceCoordinates.symm ∘ W
  have hU₀ : ContMDiff planeModel spaceModel ∞ U₀ :=
    spaceCoordinates.symm.contDiff.contMDiff.comp (A.finiteAtlasFreeOscillation_smooth d hρ δ q u)
  have hV₀ : ContMDiff planeModel spaceModel ∞ V₀ :=
    spaceCoordinates.symm.contDiff.contMDiff.comp hW
  have hUb (m : ℕ) : A.WeightedBound τ m (α m x*(n : ℝ)*(δ*τ)) U₀ := by
    have hh := A.weightedBound_clm spaceCoordinates.symm.toContinuousLinearMap
      (A.finiteAtlasFreeOscillation_smooth d hρ δ q u) hτ.le (hfr m).1
    convert hh using 1
    · dsimp [α,L]
      ring
    · rfl
  have hVb (m : ℕ) : A.WeightedBound τ m
      (β m x*((n : ℝ)+2*(n : ℝ)^2)*δ^2) V₀ := by
    have hh := A.weightedBound_clm spaceCoordinates.symm.toContinuousLinearMap hW hτ.le (hWb m)
    convert hh using 1
    · dsimp [β,γ,L]
      ring
    · rfl
  have hα0 (m : ℕ) : 0 ≤ α m x := by
    obtain ⟨_,_,_,hh⟩ := hα m
    exact (hh x hx).1
  have hβ0 (m : ℕ) : 0 ≤ β m x := by
    obtain ⟨_,_,_,hh⟩ := hβ m
    exact (hh x hx).1
  refine ⟨U₀+V₀,hU₀.add hV₀,?_,?_⟩
  · intro m
    have hδsq : δ^2 ≤ δ*τ := by nlinarith
    have hVb' : A.WeightedBound τ m
        (β m x*((n : ℝ)+2*(n : ℝ)^2)*(δ*τ)) V₀ :=
      fun i => (hVb m i).mono_const (mul_le_mul_of_nonneg_left hδsq (mul_nonneg (hβ0 m) (by positivity)))
    have hh := A.weightedBound_add hU₀ hV₀ hτ.le (hUb m) hVb'
    convert hh using 1
    ring
  · intro m
    have hh := hinc m d hρ δ q u hK F V₀ hF hV₀ H hH hτ hτ1 hδ hδτ
      (α (m+1) x*(n : ℝ)) (β (m+1) x*((n : ℝ)+2*(n : ℝ)^2))
      ((τ/s)^(q+1)*(Rf m x*(n : ℝ)*(δ*τ)))
      ((τ/s)^(q+1)*(γ m x*((n : ℝ)+2*(n : ℝ)^2)*δ^2)) (Rm m)
      (mul_nonneg (hα0 _) (Nat.cast_nonneg _)) (mul_nonneg (hβ0 _) (by positivity))
      (hUb (m+1)) (hVb (m+1)) (hfr m).2
      (by convert hWe m using 1; dsimp [γ]; ring) (hRm m)
    convert hh using 1
    ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance gridAdjustedIncrementFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridAdjustedIncrementFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridAdjustedIncrementDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridAdjustedIncrementDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridAdjustedIncrementSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridAdjustedIncrementSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
open PhaseGeometry PhaseGrid
local instance {s : A.centers → Finset Index} : DecidableEq (A.GridPhaseIndex s) := Classical.decEq _
theorem grid_adjusted_increment (g : SmoothMetric M) (V : Finset SmallModes.Base)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε κ b D₀ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hb : 0 < b)
    (FJ C J B Y : ℕ → ℝ → ℝ) (H : ℝ → ℝ)
    (hFJ : ∀ m, RealModes.HasPolynomialBound (FJ m))
    (hFJ1 : ∀ m x, 1 ≤ x → 1 ≤ FJ m x)
    (hC : ∀ m, RealModes.HasPolynomialBound (C m))
    (hJ : ∀ m, RealModes.HasPolynomialBound (J m))
    (hB : ∀ m, RealModes.HasPolynomialBound (B m))
    (hY : ∀ m, RealModes.HasPolynomialBound (Y m)) (hH : RealModes.HasPolynomialBound H)
    (hH1 : ∀ x, 1 ≤ x → 1 ≤ H x) (hY1 : ∀ m x, 1 ≤ x → 1 ≤ Y m x)
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x)
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q : ℕ) :
    ∃ e : ℕ, ∃ E : ℝ, ∃ P Q : ℕ → ℝ → ℝ, 1 ≤ E ∧
      (∀ m, RealModes.HasPolynomialBound (P m)) ∧
      (∀ m, RealModes.HasPolynomialBound (Q m)) ∧
      ∀ (h : ℝ) (a : A.centers → Finset Index)
        (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
        (w : AtlasCellPhase (ι := A.centers) → ℝ),
      (∀ l, 1 ≤ w l) →
      (∀ l : A.GridPhaseIndex a, w (A.gridPhaseLabel l) • ξ (A.gridPhaseLabel l) ∈ V) →
      ∀ n : ℕ, Fintype.card (A.GridPhaseIndex a) ≤ n → ∀ x : ℝ, 1 ≤ x → (n : ℝ) ≤ H x → ∀ r : ℝ, 0 < r →
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F),
      (∀ l p, atlasActive (fun i : A.centers => (i : M)) A.weight a h l p →
        atlasGram F (l.1 : M) p ≠ 0 ∧ atlasSecondTensor F (l.1 : M) p ≠ 0 ∧
        ε*‖atlasSecondTensor F (l.1 : M) p‖ ≤
          ‖secondQuadratic (atlasSecondTensor F (l.1 : M) p) (-(ξ l).2,(ξ l).1)‖) →
      AtlasPairMargins (fun i : A.centers => (i : M)) A.weight a h κ ξ w F →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) y)) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead k F) y))⁻¹‖ ≤ D₀) →
      ∀ {φ : ∀ i, ((a i) × Fin 3) → JetPolynomial.Base → ℝ}
        {τ : ℝ} {s : ℝ≥0}
        {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
          (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j)
          (A.cellChartCompact i (a i) h j.1.val) τ s}
        {ρ R : ℝ}
        (d : ∀ i j, ChartedMeanData (c i j) (A.tensorReadBallConstant*r) ρ R (A.tensorPlaneRead i g.inner)),
      (∀ i j, φ i j = phaseLinear (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
        planeCoordinateIsometry) →
      (∀ i j, (c i j).C = (fun m => C m x) ∧ (c i j).J = (fun m => J m x) ∧
        ∀ m, (c i j).D m = 0) →
      ∀ _hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, ρ⁻¹ ≤ B m x) →
      ρ⁻¹ ≤ H x →
      (∀ i j m, (d i j).budgets.inv m ≤ B m x ∧ (d i j).budgets.chi m ≤ B m x ∧
        (d i j).budgets.forms m ≤ B m x ∧ (d i j).budgets.pull m ≤ B m x ∧
        (d i j).budgets.psi m ≤ B m x ∧ (d i j).budgets.normal m ≤ B m x ∧
        (d i j).budgets.mode m ≤ B m x) →
      (∀ k m j, j ≤ m+3 → WeightedEstimates.WeightedBound univ 1 j
        (FJ m x/(s : ℝ)^(j-2)) (spaceCoordinates ∘ A.vectorPlaneRead k F)) →
      (hh : 0 < h) →
      (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆
        coverRegion (a i) h) →
      ∀ Qb : ∀ i, (a i) → PhaseBasis,
      (∀ i k j, coordinatePhase (φ i (k,j)) = phaseLinear (w (i,k.val,j) • (Qb i k).ξ j)) →
      (∀ i k j y, y ∈ (c i (k,j)).e.source → (d i (k,j)).cutoff ((c i (k,j)).e y) =
        supportedCellCutoff (A.supportedPlaneWeight i) hh (hcover i) k.val y / w (i,k.val,j)) →
      (∀ i k j y, y ∈ (c i (k,j)).e.source →
        (d i (k,j)).form ((c i (k,j)).e y) = (Qb i k).Q j) →
      (∀ i k j, tsupport (supportedCellCutoff (A.supportedPlaneWeight i) hh (hcover i) k.val) ⊆
        (c i (k,j)).e.source) →
      (τ/s) ≤ min 1 ((r-r/2)/(2*(E*x^e))) →
      ∀ f : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (f y)) →
      (∀ y v v', f y v v' = f y v' v) →
      (∀ y, ‖A.tensorEncode f y-A.tensorEncode g.inner y‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (Y m x) f) →
      ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound τ m (P m x*(δ*τ)) U) ∧
        (∀ m, A.TensorWeightedBound τ m (Q m x*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (F+U)-inducedTensor F-δ^2 • f)) := by
  classical
  obtain ⟨e,E,S,T,hE,hS,hT,htrial⟩ :=
    A.polynomial_finite_atlas_trial q B (fun _ => H) Y hB (fun _ => hH) hY
  obtain ⟨Rb,hRb,hRb1,hread⟩ := A.polynomial_tensor_read_budget S hS
  let B' := fun m x => 1+B m x+Rb m x
  have hB' (m : ℕ) : RealModes.HasPolynomialBound (B' m) :=
    ((RealModes.polynomialBound_const zero_le_one).add (hB m)).add (hRb m)
  have hB'1 (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ B' m x := by
    have hb := hB1 m x hx
    have hr := (hRb1 m x hx).1
    dsimp [B']; linarith
  have hBB' (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : B m x ≤ B' m x := by
    have hr := (hRb1 m x hx).1
    dsimp [B']; linarith
  have hRB' (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : Rb m x ≤ B' m x := by
    have hb := hB1 m x hx
    dsimp [B']; linarith
  obtain ⟨α,β,γ,ζ,D,hα,hβ,hγ,hζ,hD,hinc⟩ := A.grid_free_forced_increment V houter hε hκ hb
    FJ C J B B' hFJ hFJ1 hC hJ hB hB' hC1 hB'1 q
  let P := gridIncrementSize α β H
  let Q := gridIncrementError α β γ ζ T D H
  refine ⟨e,E,P,Q,hE,gridIncrementSize_polynomial α β H hα hβ hH,
    gridIncrementError_polynomial α β γ ζ T D H hα hβ hγ hζ hT hD hH,?_⟩
  intro h a ξ w hw hV n hn x hx hnH r hr F hF hlocal hpairs hImm hnormal hgram
    φ τ s c ρ R d hφ hc hρ hτ hs hτs hs1 hρB hρH hbud hFjets hh hcover Qb hphase
    hcut hform hsup hsmall f hf hsym hnear hsize δ hδ hδτ
  have hK (i : A.centers) (j : (a i) × Fin 3) :
      (modeSupport (A.cellChartCompact i (a i) h j.1.val) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    Set.image_mono (A.cellChartCompact_subset i (a i) h j.1.val)
  have hcard (i : A.centers) : (Fintype.card ((a i) × Fin 3) : ℝ) ≤ H x := by
    have hi : Fintype.card ((a i) × Fin 3) ≤ n :=
      (Fintype.card_le_of_injective (fun j : (a i) × Fin 3 => (⟨i,j⟩ : A.GridPhaseIndex a))
        (by intro j k he; exact eq_of_heq (Sigma.mk.inj he).2)).trans hn
    exact (Nat.cast_le.mpr hi).trans hnH
  obtain ⟨u,hu,husym,_,huball,husize,hures⟩ := htrial x hx g.inner g.contMDiff r hr d hρ
    hτ hs hτs hs1 (fun _ => hH1 x hx) (fun m => hY1 m x hx)
    (fun i _ => ⟨hcard i,hρH⟩) hbud hsmall f hf hsym hnear hsize δ hδ
  have hub (i : A.centers) (m : ℕ) := hread x hx s hs hs1 u hu husize i m
  have hbud' (i : A.centers) (j : (a i) × Fin 3) (m : ℕ) :
      (d i j).budgets.inv m ≤ B' m x ∧ (d i j).budgets.forms m ≤ B' m x ∧
      (d i j).budgets.psi m ≤ B' m x ∧ (d i j).budgets.normal m ≤ B m x :=
    ⟨(hbud i j m).1.trans (hBB' m x hx),
      (hbud i j m).2.2.1.trans (hBB' m x hx),
      (hbud i j m).2.2.2.2.1.trans (hBB' m x hx),(hbud i j m).2.2.2.2.2.1⟩
  have hmean (m : ℕ) : A.TensorWeightedBound τ m (δ^2*T m x*(τ/s)^(q+1))
      (A.finiteAtlasFreeMean d hρ δ q u-δ^2 • f) := by
    have he := A.grid_free_mean_residual hh hcover d hρ Qb (fun i k j => w (i,k.val,j))
      (fun i k j => (zero_lt_one.trans_le (hw (i,k.val,j))).ne') hphase hcut hform hsup hK
      u hu husym huball hδ.ne' hτ.ne' q f hf hτ hτs (hures m)
    convert he using 1
    ring
  obtain ⟨U,hU,hUb,hUe⟩ := hinc h a ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal
    hgram d hφ hc hρ hτ hs hτs hs1 (fun m => (hρB m).trans (hBB' m x hx)) hbud' hFjets
    δ hδ hδτ u hu huball (fun i m => (hub i m).mono_const (hRB' m x hx)) f hf
    (fun m => δ^2*T m x*(τ/s)^(q+1)) hmean
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnon (Z : ℕ → ℝ → ℝ) (hz : ∀ m, RealModes.HasPolynomialBound (Z m)) (m : ℕ) :
      0 ≤ Z m x := by obtain ⟨_,_,_,hp⟩ := hz m; exact (hp x hx).1
  refine ⟨U,hU,?_,?_⟩
  · intro m i
    apply (hUb m i).mono_const
    exact gridIncrementSize_bound (hnon α hα m) (hnon β hβ m) hn0 hnH hδ.le hτ.le
  · intro m i
    apply (hUe m i).mono_const
    exact gridIncrementError_bound (hnon α hα (m+1)) (hnon β hβ (m+1))
      (hnon γ hγ m) (hnon ζ hζ m) (hnon T hT m) (hD m) hn0 hnH hδ.le hτ hδτ
      (hτs.trans hs1) (pow_nonneg (div_nonneg hτ.le hs.le) _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped BigOperators ContDiff Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma gridPhaseIndex_card (s : A.centers → Finset Index) :
    (Fintype.card (A.GridPhaseIndex s) : ℝ) = 3*∑ i : A.centers, ((s i).card : ℝ) := by
  classical
  simp only [GridPhaseIndex,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma gridPhaseIndex_quadratic_bound (s : A.centers → Finset Index) {D x : ℝ}
    (hD : 0 ≤ D) (hx : 1 ≤ x)
    (hcard : (∑ i : A.centers, ((s i).card : ℝ)) ≤ D*x^12) :
    (Fintype.card (A.GridPhaseIndex s) : ℝ)+
      2*(Fintype.card (A.GridPhaseIndex s) : ℝ)^2 ≤ (3*D+18*D^2)*x^24 := by
  have hcount : (Fintype.card (A.GridPhaseIndex s) : ℝ) ≤ 3*D*x^12 := by
    rw [A.gridPhaseIndex_card]
    nlinarith
  have hn : 0 ≤ (Fintype.card (A.GridPhaseIndex s) : ℝ) := Nat.cast_nonneg _
  have hp : x^12 ≤ x^24 := pow_le_pow_right₀ hx (by omega)
  calc
    _ ≤ 3*D*x^12+2*(3*D*x^12)^2 := by gcongr
    _ = 3*D*x^12+18*D^2*x^24 := by ring
    _ ≤ (3*D+18*D^2)*x^24 := by nlinarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PhaseMean
open SmallModes
lemma norm_evaluate_le (A : Tensor) (v w : Base) :
    ‖evaluate A v w‖ ≤ 4*‖A‖*‖v‖*‖w‖ := by
  have hA (i : Fin 3) : ‖A i‖ ≤ ‖A‖ := norm_le_pi_norm A i
  have hv1 := norm_fst_le v
  have hv2 := norm_snd_le v
  have hw1 := norm_fst_le w
  have hw2 := norm_snd_le w
  have hmid : ‖v.1*w.2+v.2*w.1‖ ≤ ‖v‖*‖w‖+‖v‖*‖w‖ := by
    calc
      _ ≤ ‖v.1*w.2‖+‖v.2*w.1‖ := norm_add_le _ _
      _ ≤ _ := by simp only [norm_mul]; gcongr
  have h0 : ‖A 0*v.1*w.1‖ ≤ ‖A‖*‖v‖*‖w‖ := by
    simp only [norm_mul]
    gcongr
    exact hA 0
  have h1 : ‖A 1*(v.1*w.2+v.2*w.1)‖ ≤ ‖A‖*(‖v‖*‖w‖+‖v‖*‖w‖) := by
    rw [norm_mul]
    exact mul_le_mul (hA 1) hmid (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖A 2*v.2*w.2‖ ≤ ‖A‖*‖v‖*‖w‖ := by
    simp only [norm_mul]
    gcongr
    exact hA 2
  calc
    _ ≤ ‖A 0*v.1*w.1‖ + ‖A 1*(v.1*w.2+v.2*w.1)‖ + ‖A 2*v.2*w.2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖A‖*‖v‖*‖w‖ + ‖A‖*(‖v‖*‖w‖+‖v‖*‖w‖) + ‖A‖*‖v‖*‖w‖ :=
      add_le_add (add_le_add h0 h1) h2
    _ = _ := by ring
lemma norm_pullback_le (L : Base →L[ℝ] Base) : ‖pullback L‖ ≤ 4*‖L‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖evaluate A (L (firstDirection i)) (L (secondDirection i))‖ ≤ _
  have hv : ‖L (firstDirection i)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (firstDirection_norm i) (norm_nonneg L))
  have hw : ‖L (secondDirection i)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (secondDirection_norm i) (norm_nonneg L))
  calc
    _ ≤ 4*‖A‖*‖L (firstDirection i)‖*‖L (secondDirection i)‖ := norm_evaluate_le _ _ _
    _ ≤ 4*‖A‖*‖L‖*‖L‖ := by gcongr
    _ = _ := by ring
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes PhaseGeometry WeightedEstimates
public noncomputable def linearMeanBudgetsOfBounds
    {U : Set Base} (hU : IsOpen U) {ξ : Base} (hξ : ξ ≠ 0)
    (s : ℝ) (F : RField 4) (ψ : Base → ℝ) (Q : Tensor →L[ℝ] ℝ)
    (C N P : ℕ → ℝ) (hC : ∀ m, 1 ≤ C m) (hN : ∀ m, 1 ≤ N m) (hP : ∀ m, 1 ≤ P m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun x => complexify (F x))
      (linearPhaseChart ξ hξ U hU).target s m (C m))
    (hn : ∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (N m) (freeNormal F))
    (hψ : ∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (P m) ψ) :
    Budgets U (linearPhaseChart ξ hξ U hU).target s F ψ (fun _ => Q)
      (linearPhaseChart ξ hξ U hU) (linearPhaseChart ξ hξ U hU).symm where
  inv := fun _ => max 1 ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖
  chi := fun _ => max 1 (2*‖ξ‖)
  forms := fun _ => max 1 ‖Q‖
  pull := fun _ => max 1 (16*‖ξ‖^2)
  psi := P
  normal := N
  mode := C
  inv_pos := fun _ => le_max_left _ _
  chi_pos := fun _ => le_max_left _ _
  forms_pos := fun _ => le_max_left _ _
  pull_pos := fun _ => le_max_left _ _
  psi_pos := hP
  normal_pos := hN
  mode_pos := hC
  inv_bound := by
    intro m j hj _ x hx
    exact (positive_order_linear_derivative_le (phaseEquiv ξ hξ).symm.toContinuousLinearMap
      (linearPhaseChart ξ hξ U hU).open_target hj hx).trans (le_max_right _ _)
  chi_bound := by
    intro m j hj _ x hx
    exact (linearPhaseChart_derivative_bound hξ hU hj hx).trans (le_max_right _ _)
  psi_bound := hψ
  normal_bound := hn
  mode_bound := hc
  forms_bound := fun m => (weightedBound_const _ s m Q).mono_const (le_max_right _ _)
  pull_bound := by
    intro m
    have hL := phaseEquiv_norm_le ξ hξ
    have hP : ‖pullback (phaseEquiv ξ hξ).toContinuousLinearMap‖ ≤ 16*‖ξ‖^2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg (phaseEquiv ξ hξ).toContinuousLinearMap) hL 2
      exact (norm_pullback_le _).trans (by nlinarith [hsq])
    have he : pullbackField (linearPhaseChart ξ hξ U hU) =
        fun _ => pullback (phaseEquiv ξ hξ).toContinuousLinearMap :=
      funext (pullbackField_linearPhaseChart hξ hU)
    rw [he]
    exact (weightedBound_const U s m _).mono_const (hP.trans (le_max_right _ _))
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes PhaseGeometry WeightedEstimates
public def linearMeanGeometryBudget (p : ℕ → ℕ) (A B P : ℕ → ℝ) (m : ℕ) : ℝ :=
  1+3*B m+16*(B m)^2+P m+A m*(B m)^(p m)
lemma linearMeanGeometryBudget_growth (p : ℕ → ℕ) (A : ℕ → ℝ)
    (B P : ℕ → ℝ → ℝ) (hA : ∀ m, 0 ≤ A m)
    (hB : ∀ m, HasPolynomialBound (B m)) (hP : ∀ m, HasPolynomialBound (P m)) (m : ℕ) :
    HasPolynomialBound (fun x => linearMeanGeometryBudget p A
      (fun r => B r x) (fun r => P r x) m) :=
  ((((polynomialBound_const zero_le_one).add
      ((polynomialBound_const (show (0 : ℝ) ≤ 3 by norm_num)).mul (hB m))).add
      ((polynomialBound_const (show (0 : ℝ) ≤ 16 by norm_num)).mul ((hB m).pow 2))).add (hP m)).add
    ((polynomialBound_const (hA m)).mul ((hB m).pow (p m)))
theorem polynomial_linear_mean_budgets :
    ∃ (p : ℕ → ℕ) (A : ℕ → ℝ), (∀ m, 1 ≤ A m) ∧
    ∀ {F : RField 4} {U : Set Base}, ContDiff ℝ ∞ F → ∀ hU : IsOpen U,
    ∀ {ξ : Base} (hξ : ξ ≠ 0) {s : ℝ}, 0 < s → s ≤ 1 →
    ∀ (ψ : Base → ℝ) (Q : Tensor →L[ℝ] ℝ) (B P : ℕ → ℝ),
      (∀ m, 1 ≤ B m) → (∀ m, 1 ≤ P m) →
      (∀ m, ‖ξ‖ ≤ B m ∧ ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ B m ∧
        ‖Q‖ ≤ B m ∧
        (∀ j ≤ m+2, WeightedBound U 1 j (B m/s^(j-2)) F) ∧
        (∀ x ∈ U, ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ B m) ∧
        (∀ x ∈ U, ‖secondQuadratic (realSecondTensor F x) (-ξ.2,ξ.1)‖⁻¹ ≤ B m)) →
      (∀ x ∈ U, Function.Injective (fderiv ℝ F x)) →
      (∀ x ∈ U, Good (realSecondTensor F x) ξ) →
      (∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (P m) ψ) →
      ∃ d : Budgets U (linearPhaseChart ξ hξ U hU).target s
        (F ∘ (linearPhaseChart ξ hξ U hU).symm) ψ (fun _ => Q)
        (linearPhaseChart ξ hξ U hU) (linearPhaseChart ξ hξ U hU).symm,
        ∀ m, d.inv m ≤ linearMeanGeometryBudget p A B P m ∧
          d.chi m ≤ linearMeanGeometryBudget p A B P m ∧
          d.forms m ≤ linearMeanGeometryBudget p A B P m ∧
          d.pull m ≤ linearMeanGeometryBudget p A B P m ∧
          d.psi m ≤ linearMeanGeometryBudget p A B P m ∧
          d.normal m ≤ linearMeanGeometryBudget p A B P m ∧
          d.mode m ≤ linearMeanGeometryBudget p A B P m := by
  classical
  choose p A hA hframe using fun m => polynomial_phase_frame_bound m
  refine ⟨p,A,hA,?_⟩
  intro F U hF hU ξ hξ s hs hs1 ψ Q B P hB hP hb hImm hgood hψ
  have hset : (phaseEquiv ξ hξ) '' U = (phaseEquiv ξ hξ).symm ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(phaseEquiv ξ hξ).symm x,hx,(phaseEquiv ξ hξ).apply_symm_apply x⟩
  let C := fun m => A m*(B m)^(p m)
  have hC (m : ℕ) : 1 ≤ C m :=
    one_le_mul_of_one_le_of_one_le (hA m) (one_le_pow₀ (hB m))
  have hf (m : ℕ) := hframe m hF hU hξ hs hs1 (hB m)
    (hb m).1 (hb m).2.1 (hb m).2.2.2.1 hImm hgood (hb m).2.2.2.2.1 (hb m).2.2.2.2.2
  have hc : ∀ m, ReconstructionCoefficientBound
      (fun x => complexify ((F ∘ (linearPhaseChart ξ hξ U hU).symm) x))
      (linearPhaseChart ξ hξ U hU).target s m (C m) := by
    intro m
    simpa only [linearPhaseChart_target, linearPhaseChart_symm_apply, hset, Function.comp_def] using (hf m).1
  have hn : ∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (C m)
      (freeNormal (F ∘ (linearPhaseChart ξ hξ U hU).symm)) := by
    intro m
    simpa only [linearPhaseChart_target, linearPhaseChart_symm_apply, hset, Function.comp_def] using (hf m).2
  let d := linearMeanBudgetsOfBounds hU hξ s (F ∘ (linearPhaseChart ξ hξ U hU).symm)
    ψ Q C C P hC hC hP hc hn hψ
  refine ⟨d,?_⟩
  intro m
  have hB0 : 0 ≤ B m := zero_le_one.trans (hB m)
  have hP0 : 0 ≤ P m := zero_le_one.trans (hP m)
  have hC0 : 0 ≤ C m := zero_le_one.trans (hC m)
  have hξB := (hb m).1
  have hiB := (hb m).2.1
  have hQB := (hb m).2.2.1
  have hsq : ‖ξ‖^2 ≤ (B m)^2 := pow_le_pow_left₀ (norm_nonneg ξ) hξB 2
  change max 1 ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ _ ∧
    max 1 (2*‖ξ‖) ≤ _ ∧ max 1 ‖Q‖ ≤ _ ∧ max 1 (16*‖ξ‖^2) ≤ _ ∧
    P m ≤ _ ∧ C m ≤ _ ∧ C m ≤ _
  unfold linearMeanGeometryBudget
  change _ ≤ 1+3*B m+16*(B m)^2+P m+C m ∧ _
  refine ⟨max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),by nlinarith [sq_nonneg (B m)],by nlinarith [sq_nonneg (B m)],by nlinarith [sq_nonneg (B m)]⟩
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PhaseMean
open RealModes JetPolynomial
public def gridMeanBudget (p : ℕ → ℕ) (A L : ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  linearMeanGeometryBudget p A (fun j => B j x)
    (fun j => 1+phaseCutoffBudget j (L j*x^(6*j)) (B j x) 1) m
lemma gridMeanBudget_polynomial (p : ℕ → ℕ) (A L : ℕ → ℝ)
    (B : ℕ → ℝ → ℝ) (hA : ∀ m, 0 ≤ A m) (hL : ∀ m, 0 ≤ L m)
    (hB : ∀ m, HasPolynomialBound (B m)) (m : ℕ) :
    HasPolynomialBound (gridMeanBudget p A L B m) := by
  apply linearMeanGeometryBudget_growth p A B _ hA hB
  intro j
  exact (polynomialBound_const zero_le_one).add
    (phaseCutoffBudget_polynomial j
      ((polynomialBound_const (hL j)).mul (polynomialBound_id.pow (6*j)))
      (hB j) (polynomialBound_const zero_le_one))
lemma gridMeanBudget_at_inverse (p : ℕ → ℕ) (A L : ℕ → ℝ)
    (B : ℕ → ℝ → ℝ) (m : ℕ) (z : ℝ) :
    gridMeanBudget p A L B m z⁻¹ =
      linearMeanGeometryBudget p A (fun j => B j z⁻¹)
        (fun j => 1+phaseCutoffBudget j (L j/z^(6*j)) (B j z⁻¹) 1) m := by
  simp only [gridMeanBudget,inv_pow,div_eq_mul_inv]
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_outer_domains :
    ∃ (U : A.centers → Set JetPolynomial.Base) (K : A.centers → Compacts JetPolynomial.Base),
      (∀ i, IsOpen (U i)) ∧ (∀ i, U i ⊆ K i) ∧
      (∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U i) ∧
      (∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i) := by
  classical
  have hc (i : A.centers) : IsCompact ((chart (i : M)) '' tsupport (A.outer i)) :=
    (isClosed_tsupport (A.outer i)).isCompact.image_of_continuousOn
      ((chart (i : M)).continuousOn.mono (A.outer_support i))
  choose U hU hKU hUc _ using fun i => CollarVelocity.compact_open_thickening
    (hc i) isOpen_univ (subset_univ _)
  refine ⟨U,fun i => ⟨closure (U i),hUc i⟩,hU,fun _ => subset_closure,?_,hKU⟩
  intro i x hx
  obtain ⟨p,hp,rfl⟩ := hx
  apply hKU i
  refine ⟨p,subset_tsupport (A.outer i) ?_,rfl⟩
  change A.outer i p ≠ 0
  rw [A.outer_one i p hp]
  exact one_ne_zero
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology NNReal BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseGrid WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem grid_exact_cutoff_bounds :
    ∃ P : ℕ → ℝ, (∀ m, 1 ≤ P m) ∧ ∀ (i : A.centers)
      {a : Finset Index} {z : ℝ} (hz : 0 < z), z ≤ 1 →
      ∀ hcover : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆
        coverRegion a (z^6),
      ∀ (k : Index) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ w : ℝ, 1 ≤ w → ∀ m,
      WeightedEstimates.WeightedBound univ s m (P m/z^(6*m))
        (w⁻¹ • A.exactCellCutoff i (pow_pos hz 6) hcover k) := by
  classical
  obtain ⟨C,hC,hcut⟩ := supported_normalized_cutoff_bounds
  let B := fun m => 1+∑ i : A.centers,
    supportedWeightedSeminorm (modeSupport (A.chartWeightCompact i)) 1 m (A.supportedPlaneWeight i)
  have hB (m : ℕ) : 1 ≤ B m := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => apply_nonneg _ _)
  have hb (i : A.centers) (m : ℕ) :
      WeightedEstimates.WeightedBound univ 1 m (B m) (A.supportedPlaneWeight i) := by
    apply (weightedBound_of_supportedSeminorm 1 m (A.supportedPlaneWeight i)).mono_const
    have hh : supportedWeightedSeminorm (modeSupport (A.chartWeightCompact i)) 1 m
        (A.supportedPlaneWeight i) ≤ ∑ j : A.centers,
          supportedWeightedSeminorm (modeSupport (A.chartWeightCompact j)) 1 m
            (A.supportedPlaneWeight j) :=
      Finset.single_le_sum (fun j _ => show 0 ≤
        supportedWeightedSeminorm (modeSupport (A.chartWeightCompact j)) 1 m
          (A.supportedPlaneWeight j) from apply_nonneg _ _) (Finset.mem_univ i)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun m => C m*B m,fun m => one_le_mul_of_one_le_of_one_le (hC m) (hB m),?_⟩
  intro i a z hz hz1 hcover k s hs hs1 w hw m
  have hraw := (hcut (A.supportedPlaneWeight i) (pow_pos hz 6)
    (pow_le_one₀ hz.le hz1) hcover B (fun m => zero_le_one.trans (hB m)) (hb i) k m).shrink_scale
      s.coe_nonneg hs1
  have he : (A.exactCellCutoff i (pow_pos hz 6) hcover k : SmallModes.Base → ℝ) =
      supportedNormalizedCutoff (A.supportedPlaneWeight i) (pow_pos hz 6) hcover k := rfl
  have hraw' : WeightedEstimates.WeightedBound univ s m (C m*B m/z^(6*m))
      (A.exactCellCutoff i (pow_pos hz 6) hcover k) := by
    simpa only [he,pow_mul] using hraw
  have hbound : |w⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
    exact inv_le_one_of_one_le₀ hw
  have hh := hraw'.const_smul uniqueDiffOn_univ
    (A.exactCellCutoff i (pow_pos hz 6) hcover k).contDiff.contDiffOn w⁻¹
  apply hh.mono_const
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound
    (div_nonneg (mul_nonneg (zero_le_one.trans (hC m)) (zero_le_one.trans (hB m)))
      (pow_nonneg hz.le _))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
namespace PolynomialSolveData
variable {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
public def onSourceDomain (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (U : Set Base) (hU : IsOpen U) (hKU : (K : Set Base) ⊆ U) :
    PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s where
  U := U
  O := univ
  openU := hU
  openO := isOpen_univ
  smoothP := fun _ j => Fin.elim0 j
  mapsG := mapsTo_univ _ _
  supportU := hKU
  smoothPhase := c.smoothPhase
  e := c.e
  smoothForward := c.smoothForward
  smoothInverse := c.smoothInverse
  supportChart := c.supportChart
  phase := c.phase
  smoothMap := c.smoothMap
  domain := c.domain
  C := c.C
  D := fun _ => 0
  J := c.J
  nonnegC := c.nonnegC
  nonnegD := fun _ => le_rfl
  oneLEJ := c.oneLEJ
  coordinates := c.coordinates
  coefficients := c.coefficients
  polynomial := by
    intro m Z
    rw [phaseChartPolynomialOperator_zero]
    simp
end PolynomialSolveData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean
theorem unperturbed_mean_data_from_bounds
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
    (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    {U : Set Base} (hU : IsOpen U) (K₀ : Compacts Base)
    (hUK : U ⊆ K₀) (hKU : (K : Set Base) ⊆ U)
    (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
    (ψ : SupportedField (F := ℝ) c.chartCompact)
    (Q : SmallModes.Base → Tensor →L[ℝ] ℝ)
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (loc : LocalBounds c.e.source c.e.target s r ρ R reference
      c.realMap ψ Q c.e c.e.symm)
    (b : Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (Pjet : ℕ → ℝ) (hPjet : ∀ m, 0 ≤ Pjet m)
    (hpref : ∀ m j, j ≤ m+2 → WeightedBound U 1 j
      (Pjet m/(s : ℝ)^(j-2)) G) :
    ∃ d : ChartedMeanData (c.onSourceDomain U hU hKU) r ρ R reference,
      d.cutoff = ψ ∧ d.form = Q ∧
      d.budgets.inv = b.inv ∧ d.budgets.chi = b.chi ∧
      d.budgets.forms = b.forms ∧ d.budgets.pull = b.pull ∧
      d.budgets.psi = b.psi ∧ d.budgets.normal = b.normal ∧ d.budgets.mode = b.mode := by
  classical
  choose D hD hd using fun m => bounded_lowJet_prefix hU K₀ hUK m
  have hφ (v : Fin 2) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (coordinateVector v)) :=
    (c.smoothPhase.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose A hA ha using fun (m : ℕ) (v : Fin 2) => compact_local_weighted_bound
    hU isOpen_univ K₀.isCompact hUK (subset_univ _) (hφ v).contDiffOn m
  let B := fun m => D m+Pjet m
  let F := fun m => ∑ v : Fin 2, A m v
  refine ⟨{
    cutoff := ψ
    form := Q
    localBounds := loc
    budgets := b
    compactJets := lowJet G '' (K₀ : Set Base)
    compact := K₀.isCompact.image (lowJet_smooth hG).continuous
    subsetDomain := subset_univ _
    mapsJets := fun x hx => ⟨x,hUK hx,rfl⟩
    B := B
    F := F
    oneLEB := fun m => (hD m).trans (le_add_of_nonneg_right (hPjet m))
    nonnegF := fun m => Finset.sum_nonneg (fun v _ => zero_le_one.trans (hA m v))
    jetsBound := ?_
    phaseBound := ?_
  },rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro m
    change WeightedBound U s (m+tensorOrder emptyMetricPolynomial) (B m) (lowJet G)
    simpa only [tensorOrder_emptyMetricPolynomial,Nat.add_zero] using
      hd m G hG s (Pjet m) hs hs1 (hPjet m) (hpref m)
  · intro m v
    change WeightedBound U s (m+tensorOrder emptyMetricPolynomial) (F m)
      (fun x => fderiv ℝ φ x (coordinateVector v))
    have hv : A m v ≤ F m := Finset.single_le_sum
      (fun w _ => zero_le_one.trans (hA m w)) (Finset.mem_univ v)
    simpa only [tensorOrder_emptyMetricPolynomial,Nat.add_zero] using
      (ha m v s s.coe_nonneg hs1).mono_const hv
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes PhaseGeometry
theorem polynomial_linear_charted_mean_data :
    ∃ (p : ℕ → ℕ) (A : ℕ → ℝ), (∀ m, 1 ≤ A m) ∧
    ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
      {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
      (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
      {U : Set SmallModes.Base} (hU : IsOpen U) {ξ : SmallModes.Base} (hξ : ξ ≠ 0),
      c.e = linearPhaseChart ξ hξ U hU →
      ∀ {U₀ : Set Base} (hU₀ : IsOpen U₀) (K₀ : Compacts Base),
      U₀ ⊆ K₀ → ∀ hKU₀ : (K : Set Base) ⊆ U₀, 0 < (s : ℝ) → s ≤ 1 →
      ∀ (ψ : SupportedField (F := ℝ) c.chartCompact) (Q : Tensor →L[ℝ] ℝ)
        {r ρ R : ℝ} {reference : SmallModes.Base → Tensor},
      (∀ x ∈ U, ρ+‖Q‖*r ≤ Q (reference x) ∧ Q (reference x) ≤ R-‖Q‖*r) →
      (∀ x ∈ U, Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ U, Good (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x) ξ) →
      ∀ B P Pjet : ℕ → ℝ, (∀ m, 1 ≤ B m) → (∀ m, 1 ≤ P m) →
      (∀ m, 0 ≤ Pjet m) →
      (∀ m, ‖ξ‖ ≤ B m ∧ ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ B m ∧
        ‖Q‖ ≤ B m ∧
        (∀ j ≤ m+2, WeightedBound U 1 j (B m/(s : ℝ)^(j-2))
          (G ∘ planeCoordinateIsometry.symm)) ∧
        (∀ x ∈ U, ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ B m) ∧
        (∀ x ∈ U, ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-ξ.2,ξ.1)‖⁻¹ ≤ B m)) →
      (∀ m, WeightedBound c.e.target s m (P m) ψ) →
      (∀ m j, j ≤ m+2 → WeightedBound U₀ 1 j (Pjet m/(s : ℝ)^(j-2)) G) →
      ∃ d : ChartedMeanData (c.onSourceDomain U₀ hU₀ hKU₀)
          r ρ R reference,
        d.cutoff = ψ ∧ d.form = (fun _ => Q) ∧
        ∀ m, d.budgets.inv m ≤ linearMeanGeometryBudget p A B P m ∧
          d.budgets.chi m ≤ linearMeanGeometryBudget p A B P m ∧
          d.budgets.forms m ≤ linearMeanGeometryBudget p A B P m ∧
          d.budgets.pull m ≤ linearMeanGeometryBudget p A B P m ∧
          d.budgets.psi m ≤ linearMeanGeometryBudget p A B P m ∧
          d.budgets.normal m ≤ linearMeanGeometryBudget p A B P m ∧
          d.budgets.mode m ≤ linearMeanGeometryBudget p A B P m := by
  obtain ⟨p,A,hA,hbudgets⟩ := polynomial_linear_mean_budgets
  refine ⟨p,A,hA,?_⟩
  intro G hG φ K τ s c U hU ξ hξ hce U₀ hU₀ K₀ hU₀K hKU₀ hs hs1
    ψ Q r ρ R reference hmargin hImm hgood B P Pjet hB hP hPjet hb hψ hpref
  have hGc : ContDiff ℝ ∞ (G ∘ planeCoordinateIsometry.symm) :=
    hG.comp planeCoordinateIsometry.symm.contDiff
  have hψ' : ∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (P m) ψ := by
    simpa only [hce] using hψ
  obtain ⟨b,hb⟩ := hbudgets hGc hU hξ hs hs1 ψ Q B P hB hP hb hImm hgood hψ'
  have loc : LocalBounds c.e.source c.e.target s r ρ R reference
      c.realMap ψ (fun _ => Q) c.e c.e.symm := by
    simpa only [hce,linearPhaseChart_source,PolynomialSolveData.realMap] using
      linear_phase_local_bounds hGc hU hξ hImm hgood ψ.contDiff Q hmargin
  let b' : Budgets c.e.source c.e.target s c.realMap ψ (fun _ => Q) c.e c.e.symm := {
    inv := b.inv
    chi := b.chi
    psi := b.psi
    forms := b.forms
    pull := b.pull
    normal := b.normal
    mode := b.mode
    inv_pos := b.inv_pos
    chi_pos := b.chi_pos
    psi_pos := b.psi_pos
    forms_pos := b.forms_pos
    pull_pos := b.pull_pos
    normal_pos := b.normal_pos
    mode_pos := b.mode_pos
    inv_bound := by simpa only [hce] using b.inv_bound
    chi_bound := by simpa only [hce,linearPhaseChart_source] using b.chi_bound
    psi_bound := by simpa only [hce] using b.psi_bound
    normal_bound := by simpa only [hce,PolynomialSolveData.realMap] using b.normal_bound
    mode_bound := by simpa only [hce,PolynomialSolveData.realMap] using b.mode_bound
    forms_bound := by simpa only [hce] using b.forms_bound
    pull_bound := by simpa only [hce,linearPhaseChart_source] using b.pull_bound
  }
  obtain ⟨d,hcut,hform,hi,hχ,hQ,hpull,hpsi,hn,hm⟩ :=
    unperturbed_mean_data_from_bounds c hU₀ K₀ hU₀K hKU₀ hs hs1 ψ (fun _ => Q)
      loc b' Pjet hPjet hpref
  refine ⟨d,hcut,hform,?_⟩
  intro m
  rw [hi,hχ,hQ,hpull,hpsi,hn,hm]
  exact hb m
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes PhaseGeometry
theorem polynomial_linear_unperturbed_solver :
    ∃ (p : ℕ → ℕ) (A : ℕ → ℝ), (∀ m, 1 ≤ A m) ∧
    ∀ {G : Base → Space} (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
      {U : Set SmallModes.Base} (hU : IsOpen U)
      {ξ : SmallModes.Base} (hξ : ξ ≠ 0)
      {φ : Base → ℝ} (_hφ : ContDiff ℝ ∞ φ)
      (_hphase : coordinatePhase φ = phaseLinear ξ),
      (modeSupport K : Set SmallModes.Base) ⊆ U →
      (∀ x ∈ U, Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ U, Good (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x) ξ) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) →
      (∀ m, ‖ξ‖ ≤ B m ∧ ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ B m ∧
        (∀ j ≤ m+3, WeightedBound U 1 j (B m/(s : ℝ)^(j-2))
          (G ∘ planeCoordinateIsometry.symm)) ∧
        (∀ x ∈ U, ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ B m) ∧
        (∀ x ∈ U, ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-ξ.2,ξ.1)‖⁻¹ ≤ B m)) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        c.e = linearPhaseChart ξ hξ U hU ∧
        (∀ m, c.C m = A m*(B m)^(p m)) ∧
        (∀ m, c.D m = 0) ∧ (∀ m, c.J m = 1+2*B m) := by
  classical
  choose p A hA hframe using fun m => polynomial_phase_frame_bound (m+1)
  refine ⟨p,A,hA,?_⟩
  intro G hG K U hU ξ hξ φ hφ hphase hKU hImm hgood τ s hs hs1 B hB hb
  let e := linearPhaseChart ξ hξ U hU
  have hsmooth := linearPhaseChart_smooth ξ hξ U hU
  have hF : ContDiff ℝ ∞ (G ∘ planeCoordinateIsometry.symm) :=
    hG.comp planeCoordinateIsometry.symm.contDiff
  have hdom := linearPhaseChart_modeDomain hF hU hξ hImm hgood
  have hset : (phaseEquiv ξ hξ) '' U = (phaseEquiv ξ hξ).symm ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(phaseEquiv ξ hξ).symm x,hx,(phaseEquiv ξ hξ).apply_symm_apply x⟩
  have hc (m : ℕ) : SmallModes.ReconstructionCoefficientBound
      (fun x => complexify (G (planeCoordinateIsometry.symm (e.symm x))))
      e.target s (m+1) (A m*(B m)^(p m)) := by
    obtain ⟨hξB,hiB,hpref,hgram,hnormal⟩ := hb m
    have hpref' : ∀ j ≤ (m+1)+2, WeightedBound U 1 j (B m/(s : ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm) := by
      intro j hj
      exact hpref j (by omega)
    have hh := (hframe m hF hU hξ hs hs1 (hB m) hξB hiB hpref' hImm hgood hgram hnormal).1
    simpa only [e, linearPhaseChart_target, linearPhaseChart_symm_apply, hset, Function.comp_def] using hh
  have hC (m : ℕ) : 0 ≤ A m*(B m)^(p m) :=
    mul_nonneg (zero_le_one.trans (hA m)) (pow_nonneg (zero_le_one.trans (hB m)) _)
  have hJ (m : ℕ) : 1 ≤ 1+2*B m := by linarith [hB m]
  have hj (m j : ℕ) (hj : 1 ≤ j) (_hjm : j ≤ m) (x : SmallModes.Base)
      (hx : x ∈ e.source) : ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ 1+2*B m := by
    exact (linearPhaseChart_derivative_bound hξ hU hj hx).trans (by linarith [(hb m).1])
  let c := unperturbedSolverOfBounds hG K hφ e hsmooth.1 hsmooth.2 hKU
    (fun x _ => by rw [hphase]; rfl) hdom τ s (fun m => A m*(B m)^(p m))
      (fun m => 1+2*B m) hC hJ hc hj
  exact ⟨c,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes PhaseGeometry
private lemma linear_phase_derivative (ξ x : SmallModes.Base) :
    phaseDerivative (phaseLinear ξ) x = ξ := by
  unfold phaseDerivative
  rw [(phaseLinear ξ).hasFDerivAt.fderiv]
  ext <;> simp [phaseLinear_apply,SmallModes.dx,SmallModes.dy]
theorem polynomial_supported_linear_mean_data :
    ∃ (p p' : ℕ → ℕ) (C C' : ℕ → ℝ), (∀ m, 1 ≤ C m) ∧ (∀ m, 1 ≤ C' m) ∧
    ∀ {G : Base → Space} (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
      {ξ : SmallModes.Base} (hξ : ξ ≠ 0)
      {W : Set SmallModes.Base} (_hW : IsOpen W)
      (_hKW : (modeSupport K : Set SmallModes.Base) ⊆ W)
      {U₀ : Set Base} (_hU₀ : IsOpen U₀) (K₀ : Compacts Base)
      (_hU₀K : U₀ ⊆ K₀) (_hKU₀ : (K : Set Base) ⊆ U₀)
      {D : ℝ} (_hD : 0 < D),
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        Good (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x) ξ) →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ D) →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-ξ.2,ξ.1)‖⁻¹ ≤ D) →
      ∀ (Q : Tensor →L[ℝ] ℝ) {r ρ R : ℝ} {reference : SmallModes.Base → Tensor},
      (∀ x ∈ W, ρ+‖Q‖*r ≤ Q (reference x) ∧ Q (reference x) ≤ R-‖Q‖*r) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ B P : ℕ → ℝ, (∀ m, 1 ≤ B m) → (∀ m, 1 ≤ P m) →
      (∀ m, 2*D ≤ B m ∧ ‖ξ‖ ≤ B m ∧
        ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ B m ∧ ‖Q‖ ≤ B m) →
      (∀ m j, j ≤ m+3 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (B m/(s : ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∀ f : SupportedField (F := ℝ) (modeSupport K),
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (P m) f) →
      ∃ (U : Set SmallModes.Base) (hU : IsOpen U),
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG
          (phaseLinear ξ ∘ planeCoordinateIsometry) K τ s,
      ∃ d : ChartedMeanData c r ρ R reference,
        c.e = linearPhaseChart ξ hξ U hU ∧
        (∀ m, c.C m = C m*(B m)^(p m)) ∧ (∀ m, c.J m = 1+2*B m) ∧
        (∀ m, c.D m = 0) ∧
        (∀ x ∈ c.e.source, d.cutoff (c.e x) = f x) ∧ d.form = (fun _ => Q) ∧
        ∀ m, let b := linearMeanGeometryBudget p' C' B (fun j => 1+phaseCutoffBudget j (P j) (B j) 1) m;
          d.budgets.inv m ≤ b ∧ d.budgets.chi m ≤ b ∧ d.budgets.forms m ≤ b ∧
          d.budgets.pull m ≤ b ∧ d.budgets.psi m ≤ b ∧ d.budgets.normal m ≤ b ∧
          d.budgets.mode m ≤ b := by
  obtain ⟨p,C,hC,hsolver⟩ := polynomial_linear_unperturbed_solver
  obtain ⟨p',C',hC',hmean⟩ := polynomial_linear_charted_mean_data
  refine ⟨p,p',C,C',hC,hC',?_⟩
  intro G hG K ξ hξ W hW hKW U₀ hU₀ K₀ hU₀K hKU₀ D hD hImm hgood hgram hnormal
    Q r ρ R reference hmargin τ s hs hs1 B P hB hP hb hjets f hf
  have hGc := hG.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨V,hV,hKV,hVdata⟩ := phase_denominator_neighborhood hGc
    (phaseLinear ξ).contDiff (modeSupport K) hD hImm
    (by simpa only [linear_phase_derivative] using hgood) hgram
    (by simpa only [linear_phase_derivative] using hnormal)
  let U := V ∩ W
  have hU : IsOpen U := hV.inter hW
  have hKU : (modeSupport K : Set SmallModes.Base) ⊆ U := fun x hx => ⟨hKV hx,hKW hx⟩
  have hdata (x : SmallModes.Base) (hx : x ∈ U) :
      Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x) ∧
      Good (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x) ξ ∧
      ‖(NormalFrame.gramDet
        (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
        (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ 2*D ∧
      ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
        (-ξ.2,ξ.1)‖⁻¹ ≤ 2*D := by
    simpa only [linear_phase_derivative] using hVdata x hx.1
  have hphase : coordinatePhase (phaseLinear ξ ∘ planeCoordinateIsometry) = phaseLinear ξ := by
    funext x
    simp only [coordinatePhase,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  have hsb (m : ℕ) := (hb m).1
  obtain ⟨c,hce,hcC,hcD,hcJ⟩ := hsolver hG K hU hξ
    ((phaseLinear ξ).contDiff.comp planeCoordinateIsometry.contDiff) hphase hKU
    (fun x hx => (hdata x hx).1) (fun x hx => (hdata x hx).2.1) τ s hs hs1 B hB
    (fun m => ⟨(hb m).2.1,(hb m).2.2.1,
      fun j hj => (hjets m j hj).restrict_open hU,
      fun x hx => (hdata x hx).2.2.1.trans (hsb m),
      fun x hx => (hdata x hx).2.2.2.trans (hsb m)⟩)
  let e := linearPhaseChart ξ hξ U hU
  let ψ : SupportedField (F := ℝ) c.chartCompact :=
    chartPush c.e c.smoothInverse (modeSupport K) c.supportChart f
  have hψeq : (ψ : SmallModes.Base → ℝ) =
      chartPush e (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn (modeSupport K) hKU f := by
    funext x
    simp only [ψ,chartPush_apply]
    rw [hce]
    rfl
  let P' := fun m => 1+phaseCutoffBudget m (P m) (B m) 1
  have hP' (m : ℕ) : 1 ≤ P' m := by
    apply le_add_of_nonneg_right
    have hPm := zero_le_one.trans (hP m)
    have hBm := zero_le_one.trans (hB m)
    dsimp [phaseCutoffBudget]
    positivity
  have hψ (m : ℕ) : WeightedBound c.e.target s m (P' m) ψ := by
    have hh := linear_phase_cutoff_bound hU hξ (modeSupport K) hKU hs hs1
      (zero_le_one.trans (hP m)) (hB m) (hb m).2.2.1
      (show |(1 : ℝ)⁻¹| ≤ 1 by norm_num) f (hf m)
    simp only [inv_one,one_smul] at hh
    have hh' : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (phaseCutoffBudget m (P m) (B m) 1) ψ := by
      exact hh.congr (fun x _ => congrFun hψeq x)
    exact (hh'.mono_const (le_add_of_nonneg_left zero_le_one)).restrict_open c.e.open_target
  have hpref (m j : ℕ) (hj : j ≤ m+2) :
      WeightedBound U₀ 1 j (B m/(s : ℝ)^(j-2)) G := by
    have hh := weightedBound_comp_isometry planeCoordinateIsometry hGc (hjets m j (by omega))
    have he : (G ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = G := by
      funext x
      simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]
    rw [he] at hh
    exact hh.restrict_open hU₀
  obtain ⟨d,hdψ,hdQ,hbd⟩ := hmean c hU hξ hce hU₀ K₀ hU₀K hKU₀ hs hs1 ψ Q
    (fun x hx => hmargin x hx.2) (fun x hx => (hdata x hx).1)
    (fun x hx => (hdata x hx).2.1) B P' B hB hP'
    (fun m => zero_le_one.trans (hB m))
    (fun m => ⟨(hb m).2.1,(hb m).2.2.1,(hb m).2.2.2,
      fun j hj => (hjets m j (by omega)).restrict_open hU,
      fun x hx => (hdata x hx).2.2.1.trans (hsb m),
      fun x hx => (hdata x hx).2.2.2.trans (hsb m)⟩) hψ hpref
  refine ⟨U,hU,c.onSourceDomain U₀ hU₀ hKU₀,d,hce,hcC,hcJ,fun _ => rfl,?_,hdQ,hbd⟩
  intro x hx
  rw [hdψ]
  have hx' : x ∈ e.source := by simpa only [PolynomialSolveData.onSourceDomain,hce,e] using hx
  change ψ (c.e x) = f x
  rw [hce,congrFun hψeq (e x)]
  exact chartPush_eval_source e (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn
    (modeSupport K) hKU f hx'
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PhaseMean
open SmallModes (Base)
theorem uniform_coefficient_margins {a C H : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ r ρ R : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < R ∧
      ∀ (Q : Tensor →L[ℝ] ℝ), ‖Q‖ ≤ C →
      ∀ reference : Base → Tensor, Continuous reference →
      (∀ x, Q (reference x) ≤ H) → ∀ K : Set Base,
      (∀ x ∈ K, a ≤ Q (reference x)) →
      ∃ W : Set Base, IsOpen W ∧ K ⊆ W ∧
        ∀ x ∈ W, ρ+‖Q‖*r ≤ Q (reference x) ∧
          Q (reference x) ≤ R-‖Q‖*r := by
  let r : ℝ := (a/8)/(C+1)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hCr : (C+1)*r = a/8 := by
    dsimp [r]
    field_simp
  refine ⟨r,a/8,H+a/8+1,hr,by linarith,by linarith,?_⟩
  intro Q hQ reference href hu K hl
  let W : Set Base := {x | a/2 < Q (reference x)}
  have hW : IsOpen W := isOpen_lt continuous_const (Q.continuous.comp href)
  have hKW : K ⊆ W := fun x hx => lt_of_lt_of_le (by linarith) (hl x hx)
  have hnr : ‖Q‖*r ≤ a/8 :=
    (mul_le_mul_of_nonneg_right hQ hr.le).trans (by nlinarith)
  refine ⟨W,hW,hKW,?_⟩
  intro x hx
  have hlx : a/2 < Q (reference x) := hx
  have hux := hu x
  constructor <;> linarith
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGrid PhaseGeometry RealModes
local instance gridMeanDataFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridMeanDataFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridMeanDataDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridMeanDataDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridMeanDataSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridMeanDataSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_grid_mean_data (g : SmoothMetric M) {a₀ C₀ H : ℝ}
    (ha₀ : 0 < a₀) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) :
    ∃ (p p' : ℕ → ℕ) (C C' L : ℕ → ℝ),
      (∀ m, 1 ≤ C m) ∧ (∀ m, 1 ≤ C' m) ∧ (∀ m, 1 ≤ L m) ∧
    ∃ r ρ R : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < R ∧
    ∀ (z : ℝ) (hz : 0 < z), z ≤ 1 → ∀ a : A.centers → Finset Index,
      (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coverRegion (a i) (z^6)) →
    ∀ (Q : ∀ i, (a i) → PhaseBasis) (w : ∀ i, (a i) → Fin 3 → ℝ),
      (∀ i k j, 1 ≤ w i k j) → (∀ i k j, ‖(Q i k).Q j‖ ≤ C₀) →
      (∀ i k j x, (Q i k).Q j (A.tensorPlaneRead i g.inner x) ≤ H) →
      (∀ i k j x, x ∈ (modeSupport (A.cellChartCompact i (a i) (z^6) k.val) : Set SmallModes.Base) →
        a₀ ≤ (Q i k).Q j (A.tensorPlaneRead i g.inner x)) →
    ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 → ∀ D : ℝ, 0 < D →
    ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) → (∀ m, 2*D ≤ B m ∧ C₀ ≤ B m) →
      (∀ i k j m, ‖w i k j • (Q i k).ξ j‖ ≤ B m ∧
        ∀ hξ : w i k j • (Q i k).ξ j ≠ 0,
          ‖(phaseEquiv (w i k j • (Q i k).ξ j) hξ).symm.toContinuousLinearMap‖ ≤ B m) →
      (∀ i m l, l ≤ m+3 → WeightedEstimates.WeightedBound univ 1 l
        (B m/(s : ℝ)^(l-2)) (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i k j x, x ∈ (modeSupport (A.cellChartCompact i (a i) (z^6) k.val) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ∧
        Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
          (w i k j • (Q i k).ξ j) ∧
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead i F) x))⁻¹‖ ≤ D ∧
        ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
          (-(w i k j • (Q i k).ξ j).2,(w i k j • (Q i k).ξ j).1)‖⁻¹ ≤ D) →
      ∃ c : ∀ i (j : (a i) × Fin 3), PolynomialSolveData emptyMetricPolynomial 0
        (A.jetChartMap i F) (A.jetChartMap_smooth i hF)
        (phaseLinear (w i j.1 j.2 • (Q i j.1).ξ j.2) ∘ planeCoordinateIsometry)
        (A.cellChartCompact i (a i) (z^6) j.1.val) τ s,
      ∃ d : ∀ i j, ChartedMeanData (c i j) (A.tensorReadBallConstant*r) ρ R (A.tensorPlaneRead i g.inner),
        (∀ i j m, (c i j).C m = C m*(B m)^(p m) ∧
          (c i j).J m = 1+2*B m ∧ (c i j).D m = 0) ∧
        (∀ i j x, x ∈ (c i j).e.source → (d i j).cutoff ((c i j).e x) =
          supportedCellCutoff (A.supportedPlaneWeight i) (pow_pos hz 6)
            (hcover i) j.1.val x / w i j.1 j.2) ∧
        (∀ i j, (d i j).form = fun _ => (Q i j.1).Q j.2) ∧
        (∀ i j, tsupport (fun x => A.planeWeight i x * normalizedCutoff (a i) (z^6) j.1.val x) ⊆
          (c i j).e.source) ∧
        ∀ i j m, let b := linearMeanGeometryBudget p' C' B (fun l =>
          1+phaseCutoffBudget l (L l/z^(6*l)) (B l) 1) m;
          (d i j).budgets.inv m ≤ b ∧ (d i j).budgets.chi m ≤ b ∧
          (d i j).budgets.forms m ≤ b ∧ (d i j).budgets.pull m ≤ b ∧
          (d i j).budgets.psi m ≤ b ∧ (d i j).budgets.normal m ≤ b ∧ (d i j).budgets.mode m ≤ b := by
  classical
  obtain ⟨p,p',C,C',hC,hC',hmean⟩ := polynomial_supported_linear_mean_data
  obtain ⟨L,hL,hcut⟩ := A.grid_exact_cutoff_bounds
  obtain ⟨r,ρ,R,hr,hρ,hR,hmargin⟩ := uniform_coefficient_margins ha₀ hC₀ hH
  obtain ⟨U₀,K₀,hU₀,hUK,hKU,_⟩ := A.exists_outer_domains
  have hball := zero_lt_one.trans_le A.one_le_tensorReadBallConstant
  have hballr : A.tensorReadBallConstant*(r/A.tensorReadBallConstant) = r :=
    mul_div_cancel₀ r hball.ne'
  refine ⟨p,p',C,C',L,hC,hC',hL,r/A.tensorReadBallConstant,ρ,R,div_pos hr hball,hρ,hR,?_⟩
  intro z hz hz1 a hcover Q w hw hQ hup hlow F hF τ s hs hs1 D hD B hB hBD hphase hjets hgeom
  rw [hballr]
  let K := fun i (j : (a i) × Fin 3) => A.cellChartCompact i (a i) (z^6) j.1.val
  let φ := fun i (j : (a i) × Fin 3) =>
    phaseLinear (w i j.1 j.2 • (Q i j.1).ξ j.2) ∘ planeCoordinateIsometry
  have local_data (i : A.centers) (j : (a i) × Fin 3) :
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 (A.jetChartMap i F)
          (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s,
      ∃ d : ChartedMeanData c r ρ R (A.tensorPlaneRead i g.inner),
        (∀ m, c.C m = C m*(B m)^(p m)) ∧ (∀ m, c.J m = 1+2*B m) ∧
        (∀ m, c.D m = 0) ∧
        (∀ x ∈ c.e.source, d.cutoff (c.e x) =
          (w i j.1 j.2)⁻¹ * A.exactCellCutoff i (pow_pos hz 6) (hcover i) j.1.val x) ∧
        d.form = (fun _ => (Q i j.1).Q j.2) ∧
        ∀ m, let b := linearMeanGeometryBudget p' C' B (fun l =>
          1+phaseCutoffBudget l (L l/z^(6*l)) (B l) 1) m;
          d.budgets.inv m ≤ b ∧ d.budgets.chi m ≤ b ∧ d.budgets.forms m ≤ b ∧
          d.budgets.pull m ≤ b ∧ d.budgets.psi m ≤ b ∧ d.budgets.normal m ≤ b ∧ d.budgets.mode m ≤ b := by
    let ξ := w i j.1 j.2 • (Q i j.1).ξ j.2
    have hξ : ξ ≠ 0 := smul_ne_zero (ne_of_gt (zero_lt_one.trans_le (hw i j.1 j.2)))
      ((Q i j.1).nonzero j.2)
    obtain ⟨W,hW,hKW,hWmargin⟩ := hmargin ((Q i j.1).Q j.2) (hQ i j.1 j.2)
      (A.tensorPlaneRead i g.inner) (A.tensorPlaneRead_metric_smooth g i).continuous
      (hup i j.1 j.2) (modeSupport (K i j)) (hlow i j.1 j.2)
    let f : SupportedField (F := ℝ) (modeSupport (K i j)) :=
      (w i j.1 j.2)⁻¹ • A.exactCellCutoff i (pow_pos hz 6) (hcover i) j.1.val
    have hP (m : ℕ) : 1 ≤ L m/z^(6*m) :=
      (one_le_div (pow_pos hz _)).mpr ((pow_le_one₀ hz.le hz1).trans (hL m))
    obtain ⟨V,hV,c,d,_,hcC,hcJ,hcD,hψ,hform,hbudget⟩ := hmean
      (A.jetChartMap_smooth i hF) (K i j) hξ hW hKW (hU₀ i) (K₀ i) (hUK i)
      ((A.cellChartCompact_subset i (a i) (z^6) j.1.val).trans (hKU i)) hD
      (by simpa only [A.jetChartMap_plane] using fun x hx => (hgeom i j.1 j.2 x hx).1)
      (by simpa only [A.jetChartMap_plane] using fun x hx => (hgeom i j.1 j.2 x hx).2.1)
      (by simpa only [A.jetChartMap_plane] using fun x hx => (hgeom i j.1 j.2 x hx).2.2.1)
      (by simpa only [A.jetChartMap_plane] using fun x hx => (hgeom i j.1 j.2 x hx).2.2.2)
      ((Q i j.1).Q j.2) hWmargin τ s hs hs1 B (fun m => L m/z^(6*m)) hB hP
      (fun m => ⟨(hBD m).1,(hphase i j.1 j.2 m).1,(hphase i j.1 j.2 m).2 hξ,
        (hQ i j.1 j.2).trans (hBD m).2⟩)
      (by simpa only [A.jetChartMap_plane] using hjets i) f
      (hcut i hz hz1 (hcover i) j.1.val s hs hs1 (w i j.1 j.2) (hw i j.1 j.2))
    exact ⟨c,d,hcC,hcJ,hcD,hψ,hform,hbudget⟩
  choose c d hcC hcJ hcD hψ hform hbudget using local_data
  refine ⟨c,d,fun i j m => ⟨hcC i j m,hcJ i j m,hcD i j m⟩,?_,hform,?_,hbudget⟩
  · intro i j x hx
    rw [hψ i j x hx]
    change (w i j.1 j.2)⁻¹ *
      (A.planeWeight i x * normalizedCutoff (a i) (z^6) j.1.val x) = _
    simp only [supportedCellCutoff_apply,supportedPlaneWeight_apply,div_eq_mul_inv]
    ring
  · intro i j
    exact (A.cellCutoff_tsupport i (pow_pos hz 6) (hcover i) j.1.val).trans (c i j).supportChart
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance gridGeometricIncrementFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridGeometricIncrementFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridGeometricIncrementDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridGeometricIncrementDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridGeometricIncrementSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridGeometricIncrementSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
open PhaseGeometry PhaseGrid
local instance {s : A.centers → Finset Index} : DecidableEq (A.GridPhaseIndex s) := Classical.decEq _
theorem grid_geometric_increment (g : SmoothMetric M) (V : Finset SmallModes.Base)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε κ b a₀ C₀ H₀ K D : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hb : 0 < b)
    (ha₀ : 0 < a₀) (hC₀ : 0 ≤ C₀) (hH₀ : 0 ≤ H₀) (hK : 0 ≤ K) (hD : 0 < D)
:
    ∃ r : ℝ, 0 < r ∧ ∀ (FJ Y : ℕ → ℝ → ℝ),
    (∀ m, RealModes.HasPolynomialBound (FJ m)) →
    (∀ m, RealModes.HasPolynomialBound (Y m)) →
    (∀ m x, 1 ≤ x → 1 ≤ FJ m x) →
    (∀ m x, 1 ≤ x → 1 ≤ Y m x) → ∀ q : ℕ,
    ∃ e : ℕ, ∃ E : ℝ, ∃ P Q : ℕ → ℝ → ℝ, 1 ≤ E ∧
      (∀ m, RealModes.HasPolynomialBound (P m)) ∧
      (∀ m, RealModes.HasPolynomialBound (Q m)) ∧
    ∀ z : ℝ, ∀ _hz : 0 < z, z ≤ 1 → ∀ a : A.centers → Finset Index,
      (∑ i, ((a i).card : ℝ)) ≤ K/z^12 →
      (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆
        coverRegion (a i) (z^6)) →
    ∀ (Qb : ∀ i, (a i) → PhaseBasis)
      (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
      (w : AtlasCellPhase (ι := A.centers) → ℝ),
      (∀ i k j, ξ (i,k.val,j) = (Qb i k).ξ j) → (∀ l, 1 ≤ w l) →
      (∀ l : A.GridPhaseIndex a, w (A.gridPhaseLabel l) • ξ (A.gridPhaseLabel l) ∈ V) →
      (∀ i k j, ‖(Qb i k).Q j‖ ≤ C₀) →
      (∀ i k j y, (Qb i k).Q j (A.tensorPlaneRead i g.inner y) ≤ H₀) →
      (∀ i k j y, y ∈ (modeSupport (A.cellChartCompact i (a i) (z^6) k.val) : Set SmallModes.Base) →
        a₀ ≤ (Qb i k).Q j (A.tensorPlaneRead i g.inner y)) →
    ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F),
      (∀ l p, atlasActive (fun i : A.centers => (i : M)) A.weight a (z^6) l p →
        atlasGram F (l.1 : M) p ≠ 0 ∧ atlasSecondTensor F (l.1 : M) p ≠ 0 ∧
        ε*‖atlasSecondTensor F (l.1 : M) p‖ ≤
          ‖secondQuadratic (atlasSecondTensor F (l.1 : M) p) (-(ξ l).2,(ξ l).1)‖) →
      AtlasPairMargins (fun i : A.centers => (i : M)) A.weight a (z^6) κ ξ w F →
      (∀ i y, y ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) y)) →
      (∀ i y, y ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y‖) →
      (∀ i y, y ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead i F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead i F) y))⁻¹‖ ≤ D) →
      (∀ i k j y, y ∈ (modeSupport (A.cellChartCompact i (a i) (z^6) k.val) : Set SmallModes.Base) →
        Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y)
          (w (i,k.val,j) • (Qb i k).ξ j) ∧
        ‖secondQuadratic (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y)
          (-(w (i,k.val,j) • (Qb i k).ξ j).2,(w (i,k.val,j) • (Qb i k).ξ j).1)‖⁻¹ ≤ D) →
    ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, 2*D ≤ FJ m z⁻¹ ∧ C₀ ≤ FJ m z⁻¹) →
      (∀ i k j m, ‖w (i,k.val,j) • (Qb i k).ξ j‖ ≤ FJ m z⁻¹ ∧
        ∀ hξ : w (i,k.val,j) • (Qb i k).ξ j ≠ 0,
          ‖(phaseEquiv (w (i,k.val,j) • (Qb i k).ξ j) hξ).symm.toContinuousLinearMap‖ ≤ FJ m z⁻¹) →
      (∀ i m l, l ≤ m+3 → WeightedEstimates.WeightedBound univ 1 l
        (FJ m z⁻¹/(s : ℝ)^(l-2)) (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (τ/s) ≤ min 1 ((r-r/2)/(2*(E*(z⁻¹)^e))) →
    ∀ f : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (f y)) →
      (∀ y v v', f y v v' = f y v' v) →
      (∀ y, ‖A.tensorEncode f y-A.tensorEncode g.inner y‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (Y m z⁻¹) f) →
    ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound τ m (P m z⁻¹*(δ*τ)) U) ∧
        (∀ m, A.TensorWeightedBound τ m (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (F+U)-inducedTensor F-δ^2 • f)) := by
  classical
  obtain ⟨p,p',C,C',L,hC,hC',hL,r,ρ,R,hr,hρ,hR,hdata⟩ :=
    A.polynomial_grid_mean_data g ha₀ hC₀ hH₀
  refine ⟨r,hr,?_⟩
  intro FJ Y hFJ hY hFJ1 hY1 q
  let Cs := fun m x => C m*(FJ m x)^(p m)
  let Js := fun m x => 1+2*FJ m x
  let B := fun m x => 1+ρ⁻¹+gridMeanBudget p' C' L FJ m x
  let H := fun x => 1+ρ⁻¹+3*K*x^12
  have hCs (m : ℕ) : RealModes.HasPolynomialBound (Cs m) :=
    (RealModes.polynomialBound_const (zero_le_one.trans (hC m))).mul ((hFJ m).pow (p m))
  have hJs (m : ℕ) : RealModes.HasPolynomialBound (Js m) :=
    (RealModes.polynomialBound_const zero_le_one).add
      ((RealModes.polynomialBound_const (by norm_num : (0:ℝ) ≤ 2)).mul (hFJ m))
  have hB (m : ℕ) : RealModes.HasPolynomialBound (B m) :=
    ((RealModes.polynomialBound_const zero_le_one).add (RealModes.polynomialBound_const (inv_nonneg.mpr hρ.le))).add
      (gridMeanBudget_polynomial p' C' L FJ (fun m => zero_le_one.trans (hC' m))
        (fun m => zero_le_one.trans (hL m)) hFJ m)
  have hH : RealModes.HasPolynomialBound H :=
    ((RealModes.polynomialBound_const zero_le_one).add (RealModes.polynomialBound_const (inv_nonneg.mpr hρ.le))).add
      ((RealModes.polynomialBound_const (by positivity : 0 ≤ 3*K)).mul (RealModes.polynomialBound_id.pow 12))
  have hBn (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 0 ≤ gridMeanBudget p' C' L FJ m x :=
    (gridMeanBudget_polynomial p' C' L FJ (fun m => zero_le_one.trans (hC' m))
      (fun m => zero_le_one.trans (hL m)) hFJ m).nonneg hx
  have hB1 (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ B m x := by
    have hh := hBn m x hx
    have hi := inv_nonneg.mpr hρ.le
    dsimp [B]; linarith
  have hCs1 (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ Cs m x :=
    one_le_mul_of_one_le_of_one_le (hC m) (one_le_pow₀ (hFJ1 m x hx))
  have hH1 (x : ℝ) (hx : 1 ≤ x) : 1 ≤ H x := by
    have hi := inv_nonneg.mpr hρ.le
    have hp : 0 ≤ 3*K*x^12 := by positivity
    dsimp [H]; linarith
  obtain ⟨e,E,P,Q,hE,hP,hQ,hstep⟩ := A.grid_adjusted_increment g V houter hε hκ hb
    FJ Cs Js B Y H hFJ hFJ1 hCs hJs hB hY hH hH1 hY1 hCs1 hB1 q
  refine ⟨e,E,P,Q,hE,hP,hQ,?_⟩
  intro z hz hz1 a hcard hcover Qb ξ w hξ hw hV hQnorm hQup hQlow F hF
    hlocal hpairs hImm hnormal hgram hcell τ s hτ hs hτs hs1 hBD hphases hFjets
    hsmall f hf hsym hnear hsize δ hδ hδτ
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr hz1
  let n := Fintype.card (A.GridPhaseIndex a)
  have hnH : (n : ℝ) ≤ H z⁻¹ := by
    change (Fintype.card (A.GridPhaseIndex a) : ℝ) ≤ _
    rw [A.gridPhaseIndex_card]
    have hc : 3*∑ i, ((a i).card : ℝ) ≤ 3*K*(z⁻¹)^12 := by
      have hh := mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 3)
      simpa only [inv_pow,div_eq_mul_inv,mul_assoc] using hh
    have hi := inv_nonneg.mpr hρ.le
    change 3*∑ i : A.centers, ((a i).card : ℝ) ≤ 1+ρ⁻¹+3*K*(z⁻¹)^12
    linarith
  have hgeom (i : A.centers) (k : a i) (j : Fin 3) (y : SmallModes.Base)
      (hy : y ∈ (modeSupport (A.cellChartCompact i (a i) (z^6) k.val) : Set SmallModes.Base)) :=
    let hy' := (Set.image_mono (A.cellChartCompact_subset i (a i) (z^6) k.val)) hy
    And.intro (hImm i y hy') (And.intro (hcell i k j y hy).1
      (And.intro (hgram i y hy') (hcell i k j y hy).2))
  obtain ⟨c,d,hsolver,hcut,hform,hsupp,hbud⟩ := hdata z hz hz1 a hcover Qb
    (fun i k j => w (i,k.val,j)) (fun i k j => hw (i,k.val,j)) hQnorm hQup hQlow F hF τ s hs hs1
    D hD (fun m => FJ m z⁻¹) (fun m => hFJ1 m z⁻¹ hx) hBD hphases hFjets hgeom
  have hbud' (i : A.centers) (j : (a i) × Fin 3) (m : ℕ) :
      (d i j).budgets.inv m ≤ B m z⁻¹ ∧ (d i j).budgets.chi m ≤ B m z⁻¹ ∧
      (d i j).budgets.forms m ≤ B m z⁻¹ ∧ (d i j).budgets.pull m ≤ B m z⁻¹ ∧
      (d i j).budgets.psi m ≤ B m z⁻¹ ∧ (d i j).budgets.normal m ≤ B m z⁻¹ ∧
      (d i j).budgets.mode m ≤ B m z⁻¹ := by
    have he : linearMeanGeometryBudget p' C' (fun m => FJ m z⁻¹)
        (fun l => 1+phaseCutoffBudget l (L l/z^(6*l)) (FJ l z⁻¹) 1) m ≤ B m z⁻¹ := by
      rw [← gridMeanBudget_at_inverse]
      have hi := inv_nonneg.mpr hρ.le
      dsimp [B]; linarith
    obtain ⟨hi,hc,hf,hp,hψ,hn,hm⟩ := hbud i j m
    exact ⟨hi.trans he,hc.trans he,hf.trans he,hp.trans he,hψ.trans he,hn.trans he,hm.trans he⟩
  refine hstep (z^6) a ξ w hw hV n le_rfl z⁻¹ hx hnH r hr F hF
    hlocal hpairs hImm hnormal hgram d ?_ ?_ hρ hτ hs hτs hs1 ?_ ?_
    hbud' hFjets (pow_pos hz 6) hcover Qb ?_ ?_ ?_ ?_
    hsmall f hf hsym hnear hsize δ hδ hδτ
  · intro i j
    rw [hξ i j.1 j.2]
  · intro i j
    exact ⟨funext (fun m => (hsolver i j m).1),funext (fun m => (hsolver i j m).2.1),
      fun m => (hsolver i j m).2.2⟩
  · intro m
    have hh := hBn m z⁻¹ hx
    dsimp [B]; linarith
  · have hp : 0 ≤ 3*K*(z⁻¹)^12 := by positivity
    dsimp [H]; linarith
  · intro i k j
    funext y
    simp only [coordinatePhase,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  · intro i k j y hy
    exact hcut i (k,j) y hy
  · intro i k j y _
    exact congrFun (hform i (k,j)) _
  · intro i k j
    change tsupport (fun y => A.planeWeight i y * normalizedCutoff (a i) (z^6) k.val y) ⊆ _
    exact hsupp i (k,j)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PhaseGrid
 theorem compact_anchored_polynomial_grid {K : Set Base} (hK : IsCompact K) :
    ∃ z₀ C : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < C ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∃ s : Finset Index,
        (s.card : ℝ) ≤ C/z^12 ∧ K ⊆ coverRegion s (z^6) ∧
        (∀ a ∈ s, ∃ x ∈ K, ‖x-z^6 • center a‖ ≤ 3*z^6) := by
  classical
  obtain ⟨z₀,C,hz₀,hz₀1,hC,hgrid⟩ :=
    compact_subpatch_polynomial_grid hK isOpen_univ (subset_univ _)
  refine ⟨z₀,C,hz₀,hz₀1,hC,?_⟩
  intro z hz hzsmall
  obtain ⟨s,hcard,hcover,_⟩ := hgrid z hz hzsmall
  let t := s.filter (fun a => ∃ x ∈ K, x ∈ cell (z^6) 1 a)
  refine ⟨t,?_,?_,?_⟩
  · exact (show (t.card : ℝ) ≤ (s.card : ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨ha,x,hx,hxa⟩,hxa⟩⟩
  · intro a ha
    obtain ⟨_,x,hx,hxa⟩ := Finset.mem_filter.mp ha
    refine ⟨x,hx,?_⟩
    have hd := norm_sub_center_lt hxa
    have hp := pow_pos hz 6
    nlinarith
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
lemma firstJet_anchor_neighborhood (R c A Q : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hQ : 0 ≤ Q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    ∀ z : ℝ, 0 < z → z ≤ η → ∀ F : RField 4, ContDiff ℝ ∞ F →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ z 3 A F → ∀ x : Base,
      ‖firstJetPair F x‖ ≤ R → c ≤ NormalFrame.gramDet (firstJetPair F x).1 (firstJetPair F x).2 →
      ∀ y : Base, ‖y-x‖ ≤ Q*z^6 →
      ‖firstJetPair F y‖ ≤ R+1 ∧
        c/2 ≤ NormalFrame.gramDet (firstJetPair F y).1 (firstJetPair F y).2 := by
  obtain ⟨ε,hε,hε1,hgram⟩ := uniform_gram_neighborhood R c hc
  let η := min 1 (ε/(A*Q+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨η,hη,min_le_left _ _,?_⟩
  intro z hz hzη F hF hb x hx hxg y hy
  have hz1 : z ≤ 1 := hzη.trans (min_le_left _ _)
  have hze : z ≤ ε/(A*Q+1) := hzη.trans (min_le_right _ _)
  have hz4 : z^4 ≤ z := by
    calc
      z^4 ≤ z^1 := pow_le_pow_of_le_one hz.le hz1 (by omega)
      _ = z := pow_one z
  have hsmall : A*Q*z^4 ≤ ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < A*Q+1)).mp hze
    nlinarith [mul_le_mul_of_nonneg_left hz4 (mul_nonneg hA hQ)]
  have hv := (coordinate_jets_variation isOpen_univ (convex_univ : Convex ℝ (univ : Set Base))
    hF.contDiffOn hz hA hb (mem_univ x) (mem_univ y)).1
  have hclose : ‖firstJetPair F x-firstJetPair F y‖ ≤ ε := by
    calc
      _ ≤ (A/z^2)*‖x-y‖ := hv
      _ = (A/z^2)*‖y-x‖ := by rw [norm_sub_rev x y]
      _ ≤ (A/z^2)*(Q*z^6) := mul_le_mul_of_nonneg_left hy (div_nonneg hA (sq_nonneg z))
      _ = A*Q*z^4 := by field_simp [hz.ne']
      _ ≤ ε := hsmall
  exact hgram _ _ hx hxg hclose
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates
theorem anchored_polynomial_cell_phases {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2)
    (R c A b K : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ stock : Finset PhaseBasis, ∃ ε C δ z₀ : ℝ,
      0 < ε ∧ 1 ≤ C ∧ 0 < δ ∧ 0 < z₀ ∧ z₀ ≤ 1 ∧
      (∀ P ∈ stock, ∀ i, ‖P.ξ i‖ ≤ C ∧ ‖P.Q i‖ ≤ C) ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : RField 4, ContDiff ℝ ∞ F →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ z 3 A F → ∀ (H : Base → PhaseMean.Tensor) (x : Base),
      ‖firstJetPair F x‖ ≤ R → c ≤ NormalFrame.gramDet (firstJetPair F x).1 (firstJetPair F x).2 →
      b ≤ ‖realSecondTensor F x‖ → H x ∈ T →
      (∀ y, ‖H y-H x‖ ≤ K*‖y-x‖) →
      ∃ P ∈ stock, ∀ (y : Base) (G : RField 4) (H' : PhaseMean.Tensor),
        ‖y-x‖ ≤ 6*z^6 →
        ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
        ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 → ‖H'-H y‖ ≤ δ →
        c/4 ≤ NormalFrame.gramDet (firstJetPair G y).1 (firstJetPair G y).2 ∧
        b/2 ≤ ‖realSecondTensor G y‖ ∧ ∀ i, ε/2 ≤ P.Q i H' ∧
          (ε/4)*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          ε*b/8 ≤ ‖secondQuadratic (realSecondTensor G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          Good (realSecondTensor G y) (P.ξ i) := by
  obtain ⟨η,hη,hη1,hanchor⟩ := firstJet_anchor_neighborhood R c A 7 hc hA (by norm_num)
  obtain ⟨stock,ε,C,δ,z₁,hε,hC,hδ,hz₁,hz₁1,hstock,hcell⟩ :=
    actual_polynomial_cell_phases hT hT0 hTd (R+1) (c/2) A b K 6
      (half_pos hc) hA hb hK (by norm_num)
  refine ⟨stock,ε,C,δ,min η z₁,hε,hC,hδ,lt_min hη hz₁,
    (min_le_left _ _).trans hη1,hstock,?_⟩
  intro z hz hz0 F hF hbF H x hx hxg hxB hxH hLip
  let U : Set Base := Metric.ball x (7*z^6)
  have hxU : x ∈ U := Metric.mem_ball_self (by positivity)
  have hmetric (y : Base) (hy : y ∈ U) : ‖firstJetPair F y‖ ≤ R+1 ∧
      c/2 ≤ NormalFrame.gramDet (firstJetPair F y).1 (firstJetPair F y).2 := by
    apply hanchor z hz (hz0.trans (min_le_left _ _)) F hF hbF x hx hxg y
    exact (show ‖y-x‖ < 7*z^6 from by simpa only [U,Metric.mem_ball,dist_eq_norm] using hy).le
  obtain ⟨P,hPs,hp⟩ := hcell z hz (hz0.trans (min_le_right _ _)) F U Metric.isOpen_ball
    (convex_ball _ _) hF.contDiffOn
    (hbF.restrict_open Metric.isOpen_ball) hmetric H x hxU hxH hxB (fun y _ => hLip y)
  refine ⟨P,hPs,?_⟩
  intro y G H' hy h1 h2 hHH
  have hyU : y ∈ U := by
    change dist y x < 7*z^6
    rw [dist_eq_norm]
    exact hy.trans_lt (by nlinarith [pow_pos hz 6])
  have hh := hp y G H' hyU hy h1 h2 hHH
  simpa only [div_div, show (2:ℝ)*2=4 by norm_num] using hh
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates Set
theorem anchored_polynomial_grid_phases {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2)
    (R c A b K : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ stock : Finset PhaseBasis, ∃ ε C δ z₀ W κ : ℝ,
      0 < ε ∧ 1 ≤ C ∧ 0 < δ ∧ 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < W ∧ 0 < κ ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ →
      ∀ F : RField 4, ContDiff ℝ ∞ F → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ z 3 A F →
      ∀ H : Base → PhaseMean.Tensor,
        (∀ x y, ‖H y-H x‖ ≤ K*‖y-x‖) →
      ∀ s : Finset PhaseGrid.Index,
        (∀ a ∈ s, ∃ x : Base, ‖x-z^6 • PhaseGrid.center a‖ ≤ 3*z^6 ∧
          ‖firstJetPair F x‖ ≤ R ∧
          c ≤ NormalFrame.gramDet (firstJetPair F x).1 (firstJetPair F x).2 ∧
          b ≤ ‖realSecondTensor F x‖ ∧ H x ∈ T) →
      ∃ (P : {a // a ∈ s} → PhaseBasis) (w : {a // a ∈ s} × Fin 3 → ℝ),
        (∀ a, P a ∈ stock) ∧
        (∀ a i, ‖(P a).ξ i‖ ≤ C ∧ ‖(P a).Q i‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ a y G H', y ∈ tsupport (PhaseGrid.cutoff (z^6) a.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 → ‖H'-H y‖ ≤ δ →
          c/4 ≤ NormalFrame.gramDet (firstJetPair G y).1 (firstJetPair G y).2 ∧
          b/2 ≤ ‖realSecondTensor G y‖ ∧ ∀ i, ε/2 ≤ (P a).Q i H' ∧
            (ε/4)*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (realSecondTensor G y) ((P a).ξ i)) ∧
        (∀ a d y G, a ≠ d → y ∈ tsupport (PhaseGrid.cutoff (z^6) a.1.val) →
          y ∈ tsupport (PhaseGrid.cutoff (z^6) d.1.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 →
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2) ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)) := by
  classical
  obtain ⟨stock,ε,C,δ,z₀,hε,hC,hδ,hz₀,hz₀1,hstock,hcell⟩ :=
    anchored_polynomial_cell_phases hT hT0 hTd R c A b K hc hA hb hK
  obtain ⟨d,k,hd,hk,hm⟩ := universal_relative_length_margin (n := 4) (C := C) (by positivity : 0 < ε/4)
  let aa : ℝ := 1+1/d
  let WW : ℝ := aa^(Fintype.card PhaseGrid.Label)
  have haa : 1 ≤ aa := by dsimp [aa]; linarith [one_div_pos.mpr hd]
  have haa0 : 0 < aa := zero_lt_one.trans_le haa
  have had : 1 < d*aa := by dsimp [aa]; rw [mul_add,mul_one,mul_one_div_cancel hd.ne']; linarith
  refine ⟨stock,ε,C,δ,z₀,WW,k,hε,hC,hδ,hz₀,hz₀1,pow_pos haa0 _,hk,?_⟩
  intro z hz hzsmall F hF hFbound H hHLip s hanchors
  let I := {a // a ∈ s}
  choose anchor hdist hjet hgram hnormal htarget using
    fun a : I => hanchors a.val a.property
  have hselection (a : I) := hcell z hz hzsmall F hF hFbound H (anchor a)
    (hjet a) (hgram a) (hnormal a) (htarget a) (hHLip (anchor a))
  choose P hPs hP using hselection
  let w (a : I × Fin 3) : ℝ := aa^(PhaseGrid.phaseLabel (a.1.val,a.2)).val
  have hw (a : I × Fin 3) : 1 ≤ w a ∧ w a ≤ WW :=
    ⟨one_le_pow₀ haa,pow_le_pow_right₀ haa (PhaseGrid.phaseLabel (a.1.val,a.2)).isLt.le⟩
  have hpoint (a : I) (y : Base) (G : RField 4) (H' : PhaseMean.Tensor)
      (hy : y ∈ tsupport (PhaseGrid.cutoff (z^6) a.val))
      (h1 : ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4)
      (h2 : ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4) (hh : ‖H'-H y‖ ≤ δ) :=
    hP a y G H' (by
      have hy := cutoff_distance_to_center (pow_pos hz 6) a.val hy
      calc
        ‖y-anchor a‖ ≤ ‖y-z^6 • PhaseGrid.center a.val‖+
            ‖z^6 • PhaseGrid.center a.val-anchor a‖ := by
              simpa only [dist_eq_norm] using dist_triangle y (z^6 • PhaseGrid.center a.val) (anchor a)
        _ = ‖y-z^6 • PhaseGrid.center a.val‖+
            ‖anchor a-z^6 • PhaseGrid.center a.val‖ := by rw [norm_sub_rev (z^6 • PhaseGrid.center a.val)]
        _ ≤ 6*z^6 := by linarith [hdist a]) h1 h2 hh
  refine ⟨P,w,hPs,fun a i => hstock (P a) (hPs a) i,hw,?_,?_⟩
  · intro a y G H' hy h1 h2 hh
    obtain ⟨hg,hB,hi⟩ := hpoint a y G H' hy h1 h2 hh
    exact ⟨hg,hB,fun i => ⟨(hi i).1,(hi i).2.1,(hi i).2.2.2⟩⟩
  · intro a e y G hae hay hey h1 h2
    have haB := hpoint a.1 y G (H y) hay h1 h2 (by simpa using hδ.le)
    have heB := hpoint e.1 y G (H y) hey h1 h2 (by simpa using hδ.le)
    have hBn : realSecondTensor G y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((half_pos hb).trans_le haB.2.1))
    have ordered (a e : I × Fin 3)
        (ha : y ∈ tsupport (PhaseGrid.cutoff (z^6) a.1.val))
        (he : y ∈ tsupport (PhaseGrid.cutoff (z^6) e.1.val))
        (hlt : (PhaseGrid.phaseLabel (a.1.val,a.2)).val < (PhaseGrid.phaseLabel (e.1.val,e.2)).val) :
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).1)‖ ∧
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).1)‖ := by
      have hmargin := ((hpoint e.1 y G (H y) he h1 h2 (by simpa using hδ.le)).2.2 e.2).2.1
      exact power_weight_length_pairs _ _ _ haa had
        (fun t ht => hm _ _ _ hBn (hstock (P e.1) (hPs e.1) e.2).1
          (hstock (P a.1) (hPs a.1) a.2).1 hmargin t ht.le) hlt
    have hne : (a.1.val,a.2) ≠ (e.1.val,e.2) := by
      intro heq
      have hfirst : a.1.val = e.1.val := congrArg (fun p : PhaseGrid.Index × Fin 3 => p.1) heq
      have hsecond : a.2 = e.2 := congrArg (fun p : PhaseGrid.Index × Fin 3 => p.2) heq
      exact hae (Prod.ext (Subtype.ext hfirst) hsecond)
    have hlab := PhaseGrid.distinct_labels_on_intersection (pow_pos hz _) hne hay hey
    have hnv : (PhaseGrid.phaseLabel (a.1.val,a.2)).val ≠ (PhaseGrid.phaseLabel (e.1.val,e.2)).val :=
      fun heq => hlab (Fin.ext heq)
    have hlen :
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).1)‖ ∧
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).1)‖ := by
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · exact ordered a e hay hey hlt
      · obtain ⟨hp,hm⟩ := ordered e a hey hay hgt
        refine ⟨by simpa only [add_comm] using hp,?_⟩
        have heq : w e • (P e.1).ξ e.2-w a • (P a.1).ξ a.2 = -(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2) := by abel
        simpa only [heq,norm_secondQuadratic_rotated_neg] using hm
    have hpos : 0 < k*‖realSecondTensor G y‖ := mul_pos hk (norm_pos_iff.mpr hBn)
    exact ⟨hlen.1,hlen.2,good_of_direction_length_pos _ _ (hpos.trans_le hlen.1),
      good_of_direction_length_pos _ _ (hpos.trans_le hlen.2)⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseGrid PhaseGeometry RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma cellChartCompact_normal_geometry (i : A.centers) (a : Finset Index) (h : ℝ) (k : Index)
    (F : M → Space)
    (houter : ∀ p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (ξ : SmallModes.Base) (D : ℝ)
    (hgood : ∀ p ∈ tsupport (refinedCutoff (i : M) (A.weight i) a h k),
      Good (atlasSecondTensor F (i : M) p) ξ)
    (hn : ∀ p ∈ tsupport (refinedCutoff (i : M) (A.weight i) a h k),
      ‖secondQuadratic (atlasSecondTensor F (i : M) p) (-ξ.2,ξ.1)‖⁻¹ ≤ D) :
    ∀ x ∈ (modeSupport (A.cellChartCompact i a h k) : Set SmallModes.Base),
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ξ ∧
      ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
        (-ξ.2,ξ.1)‖⁻¹ ≤ D := by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hpw := refinedCutoff_tsupport_outer (i : M) (A.weight i) a h k hp
  have he := (realSecondTensor_eventuallyEq
    (A.vectorPlaneRead_eventually_coordinateMap F i houter hpw)).eq_of_nhds
  change realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F)
    (planeCoordinateIsometry (chart (i : M) p)) = atlasSecondTensor F (i : M) p at he
  rw [he]
  exact ⟨hgood p hp,hn p hp⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes WeightedEstimates
local instance metricReadBoundsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricReadBoundsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricReadBoundsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricReadBoundsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricReadBoundsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricReadBoundsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma metricReadSupport_domain (i : A.centers) :
    (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coordinateDomain (i : M) := by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hs : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support i hp
  rw [← coordinateChart_target]
  exact (coordinateChart (i : M)).map_source hs
theorem metric_plane_read_bounds (g : SmoothMetric M) :
    ∃ T : Set PhaseMean.Tensor, ∃ B : ℝ, IsCompact T ∧
      (∀ H ∈ T, 0 < H 0) ∧ (∀ H ∈ T, 0 < H 0*H 2-(H 1)^2) ∧ 1 ≤ B ∧
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        A.tensorPlaneRead i g.inner x ∈ T) ∧
      (∀ i x, ‖A.tensorPlaneRead i g.inner x‖ ≤ B) ∧
      (∀ i x y, ‖A.tensorPlaneRead i g.inner y-A.tensorPlaneRead i g.inner x‖ ≤ B*‖y-x‖) := by
  classical
  let T : Set PhaseMean.Tensor := ⋃ i : A.centers,
    A.tensorPlaneRead i g.inner '' (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)
  have hT : IsCompact T := isCompact_iUnion (fun i =>
    (modeSupport (A.chartWeightCompact i)).isCompact.image (A.tensorPlaneRead_metric_smooth g i).continuous)
  have hpos (H : PhaseMean.Tensor) (hH : H ∈ T) :
      0 < H 0 ∧ 0 < H 0*H 2-(H 1)^2 := by
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hH
    rw [A.tensorPlaneRead_metric g i hx]
    exact coordinateMetric_positive g (i : M) (A.metricReadSupport_domain i hx)
  obtain ⟨C,hC,hbound⟩ := A.exists_bundle_bound A.tensorTriv A.tensorTriv_domain 1 g.contMDiff
  choose D hD hd using fun i : A.centers => A.tensorPlaneRead_bound i 1
  let B : ℝ := 1+∑ i : A.centers, D i*C
  have hB : 1 ≤ B := by
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hD i) hC)
    change 1 ≤ 1+∑ i : A.centers, D i*C
    linarith
  have hb (i : A.centers) : WeightedEstimates.WeightedBound univ 1 1 B (A.tensorPlaneRead i g.inner) := by
    apply (hd i g.inner 1 C zero_lt_one le_rfl hC g.contMDiff hbound).mono_const
    have hh := Finset.single_le_sum (s := Finset.univ)
      (fun i _ => mul_nonneg (hD i) hC) (Finset.mem_univ i)
    change D i*C ≤ 1+∑ i : A.centers, D i*C
    linarith
  refine ⟨T,B,hT,fun H hH => (hpos H hH).1,fun H hH => (hpos H hH).2,hB,
    fun i x hx => mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩,
    fun i x => (hb i).norm_le (mem_univ x),?_⟩
  intro i x y
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _
    (convex_univ : Convex ℝ (univ : Set SmallModes.Base)) (mem_univ x) (mem_univ y)
  · intro a _
    exact (A.tensorPlaneRead_metric_smooth g i).differentiable (by simp) a
  · intro a _
    have hh := (hb i).deriv_le zero_lt_one (le_refl 1) (mem_univ a)
    simpa only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes WeightedEstimates PhaseGeometry PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def ReadJetBall (z : ℝ) (F G : M → Space) : Prop :=
  ContMDiff planeModel spaceModel ∞ G ∧ ∀ i x,
    x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
    ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x-
      firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ≤ z^4 ∧
    ‖secondJetTriple (spaceCoordinates ∘ A.vectorPlaneRead i F) x-
      secondJetTriple (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ≤ z^4
lemma readJetBall_self (z : ℝ) {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F) :
    A.ReadJetBall z F F := by
  refine ⟨hF,fun i x hx => ?_⟩
  simp only [sub_self,norm_zero]
  exact ⟨by positivity,by positivity⟩
omit [CompactSpace M] in
lemma read_gram_eq_atlas (F : M → Space) (i : A.centers)
    (houter : ∀ p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight i)) :
    NormalFrame.gramDet
      (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) (coordinateChart (i : M) p)).1
      (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) (coordinateChart (i : M) p)).2 =
      atlasGram F (i : M) p := by
  have he := (A.vectorPlaneRead_eventually_coordinateMap F i houter hp).fderiv_eq (𝕜 := ℝ)
  change NormalFrame.gramDet
    (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) (planeCoordinateIsometry (chart (i : M) p)) SmallModes.dx)
    (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) (planeCoordinateIsometry (chart (i : M) p)) SmallModes.dy) = _
  exact
    congrArg (fun L : SmallModes.Base →L[ℝ] RVec 4 => NormalFrame.gramDet (L SmallModes.dx) (L SmallModes.dy)) he
omit [CompactSpace M] in
lemma read_second_eq_atlas (F : M → Space) (i : A.centers)
    (houter : ∀ p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight i)) :
    realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (coordinateChart (i : M) p) =
      atlasSecondTensor F (i : M) p :=
  (realSecondTensor_eventuallyEq (A.vectorPlaneRead_eventually_coordinateMap F i houter hp)).eq_of_nhds
theorem anchored_atlas_phases (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ phaseStock : Finset PhaseBasis, ∃ weightStock : Finset ℝ,
    ∃ z₀ K C ε W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < K ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < W ∧ 0 < κ ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
    ∃ (s : A.centers → Finset Index) (P : ∀ i, (s i) → PhaseBasis)
      (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
      (w : AtlasCellPhase (ι := A.centers) → ℝ),
      (∀ i a, P i a ∈ phaseStock) ∧ (∀ a, w a ∈ weightStock) ∧
      (∑ i, ((s i).card : ℝ)) ≤ K/z^12 ∧
      (∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coverRegion (s i) (z^6)) ∧
      (∀ i a j, ξ (i,a.val,j) = (P i a).ξ j ∧
        ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
      (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
      (∀ G, A.ReadJetBall z F G → ∀ i (a : s i) x,
        x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        x ∈ tsupport (cutoff (z^6) a.val) →
        c/4 ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x).2 ∧
        b/2 ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ∧ ∀ j,
          ε/2 ≤ (P i a).Q j (A.tensorPlaneRead i g.inner x) ∧
          (ε/4)*‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ≤
            ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x)
              (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
          Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x) ((P i a).ξ j)) ∧
      (∀ G, A.ReadJetBall z F G →
        AtlasPairMargins (fun i : A.centers => (i : M)) A.weight s (z^6) κ ξ w G) := by
  classical
  obtain ⟨T,L,hT,hT0,hTd,hL,hTrange,_,hLip⟩ := A.metric_plane_read_bounds g
  obtain ⟨stock,ε,C,δ,z₁,W₁,κ₁,hε,hC,hδ,hz₁,hz₁1,_hW₁,_hκ₁,hselect⟩ :=
    anchored_polynomial_grid_phases hT hT0 hTd R c B b L hc hB hb (zero_le_one.trans hL)
  obtain ⟨weightStock,W,κ,hW,hκ,hweight⟩ :=
    atlas_phase_weight_constants_with_catalog (fun i : A.centers => (i : M)) A.weight
      (fun i => by simpa only [chart_source] using A.weight_support i)
      (fun i => (isClosed_tsupport _).isCompact) (C := C)
      (by positivity : 0 < ε/4) (M → Space)
  choose zi Ki hzi hzi1 hKi hgrid using fun i : A.centers =>
    compact_anchored_polynomial_grid (modeSupport (A.chartWeightCompact i)).isCompact
  obtain ⟨z₂,hz₂,hz₂1,hz₂i⟩ := finite_positive_threshold zi hzi
  let K : ℝ := 1+∑ i, Ki i
  have hK : 0 < K := by
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hKi i).le)
    change 0 < 1+∑ i : A.centers, Ki i
    linarith
  refine ⟨stock,weightStock,min z₁ z₂,K,C,ε,W,κ,lt_min hz₁ hz₂,
    (min_le_left _ _).trans hz₁1,hK,hC,hε,hW,hκ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  choose s hcard hcover hanchors using fun i : A.centers =>
    hgrid i z hz ((hzsmall.trans (min_le_right _ _)).trans (hz₂i i))
  have hchoose (i : A.centers) := hselect z hz (hzsmall.trans (min_le_left _ _))
    (spaceCoordinates ∘ A.vectorPlaneRead i F)
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) (hFb i)
    (A.tensorPlaneRead i g.inner) (hLip i) (s i) (by
      intro a ha
      obtain ⟨x,hx,hd⟩ := hanchors i a ha
      exact ⟨x,hd,(hFm i x hx).1,(hFm i x hx).2.1,(hFm i x hx).2.2,hTrange i x hx⟩)
  choose P wlocal hPstock hPB hwlocal hpoint hlocalPair using hchoose
  let ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base := fun a =>
    if ha : a.2.1 ∈ s a.1 then (P a.1 ⟨a.2.1,ha⟩).ξ a.2.2 else SmallModes.dx
  have hξ (a : AtlasCellPhase (ι := A.centers)) : ‖ξ a‖ ≤ C := by
    dsimp [ξ]
    split_ifs with ha
    · exact (hPB a.1 ⟨a.2.1,ha⟩ a.2.2).1
    · simpa [SmallModes.dx,Prod.norm_def] using hC
  have hpt (G : M → Space) (hG : A.ReadJetBall z F G) (i : A.centers) (a : s i)
      (x : SmallModes.Base) (hx : x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
      (ha : x ∈ tsupport (cutoff (z^6) a.val)) :=
    hpoint i a x (spaceCoordinates ∘ A.vectorPlaneRead i G) (A.tensorPlaneRead i g.inner x)
      ha (hG.2 i x hx).1 (hG.2 i x hx).2 (by simpa using hδ.le)
  let family : (M → Space) → M → Space := fun G => if A.ReadJetBall z F G then G else F
  have hfamily (G : M → Space) : A.ReadJetBall z F (family G) := by
    dsimp [family]
    split_ifs with h
    · exact h
    · exact A.readJetBall_self z hF
  have hmarg (G : M → Space) (a : AtlasCellPhase (ι := A.centers)) (p : M)
      (ha : atlasActive (fun i : A.centers => (i : M)) A.weight s (z^6) a p) :
      atlasGram (family G) (a.1 : M) p ≠ 0 ∧ atlasSecondTensor (family G) (a.1 : M) p ≠ 0 ∧
      (ε/4)*‖atlasSecondTensor (family G) (a.1 : M) p‖ ≤
        ‖secondQuadratic (atlasSecondTensor (family G) (a.1 : M) p) (-(ξ a).2,(ξ a).1)‖ := by
    have hp := refinedCutoff_tsupport_outer (a.1 : M) (A.weight a.1) (s a.1) (z^6) a.2.1 ha.2
    have hx : coordinateChart (a.1 : M) p ∈
        (modeSupport (A.chartWeightCompact a.1) : Set SmallModes.Base) :=
      ⟨chart (a.1 : M) p,⟨p,hp,rfl⟩,rfl⟩
    have hcutt := normalizedCutoff_tsupport (s a.1) (z^6) a.2.1
      (refinedCutoff_tsupport_inner (a.1 : M)
        (by simpa only [chart_source] using A.weight_support a.1) (s a.1) (z^6) a.2.1 ha.2)
    have hh := hpt (family G) (hfamily G) a.1 ⟨a.2.1,ha.1⟩ _ hx hcutt
    rw [A.read_gram_eq_atlas (family G) a.1 (houter a.1) hp,
      A.read_second_eq_atlas (family G) a.1 (houter a.1) hp] at hh
    refine ⟨ne_of_gt ((by positivity : 0 < c/4).trans_le hh.1),
      norm_pos_iff.mp ((half_pos hb).trans_le hh.2.1),?_⟩
    simpa only [ξ,dif_pos ha.1] using (hh.2.2 a.2.2).2.1
  obtain ⟨w,hwStock,hw,hpairs⟩ := hweight (z^6) (pow_pos hz _) s ξ hξ family
    (fun G => (hfamily G).1) hmarg
  refine ⟨s,P,ξ,w,hPstock,hwStock,?_,hcover,?_,hw,hpt,?_⟩
  · calc
      (∑ i, ((s i).card : ℝ)) ≤ ∑ i, Ki i/z^12 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = (∑ i, Ki i)/z^12 := (Finset.sum_div _ _ _).symm
      _ ≤ K/z^12 := div_le_div_of_nonneg_right (by
        change (∑ i : A.centers, Ki i) ≤ 1+∑ i : A.centers, Ki i
        linarith) (pow_pos hz _).le
  · intro i a j
    exact ⟨by simp only [ξ,dif_pos a.property],hPB i a j⟩
  · intro G hG a d j p had ha hd hp
    have he : family G = G := if_pos hG
    simpa only [he] using hpairs G a d j p had ha hd hp
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def SelectedGridPointMargins (g : SmoothMetric M) (z : ℝ)
    (s : A.centers → Finset Index) (P : ∀ i, (s i) → PhaseBasis)
    (G : M → Space) (c b ε : ℝ) : Prop :=
  ∀ i (a : s i) x,
    x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
    x ∈ tsupport (cutoff (z^6) a.val) →
    c/4 ≤ NormalFrame.gramDet
      (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x).1
      (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x).2 ∧
    b/2 ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ∧ ∀ j,
      ε/2 ≤ (P i a).Q j (A.tensorPlaneRead i g.inner x) ∧
      (ε/4)*‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ≤
        ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x)
          (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x) ((P i a).ξ j)
lemma cellChartCompact_cutoff {z : ℝ} (s : A.centers → Finset Index)
    (i : A.centers) (a : s i) {x : SmallModes.Base}
    (hx : x ∈ (modeSupport (A.cellChartCompact i (s i) (z^6) a.val) : Set SmallModes.Base)) :
    x ∈ tsupport (cutoff (z^6) a.val) := by
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩ := hx
  exact normalizedCutoff_tsupport (s i) (z^6) a.val
    (refinedCutoff_tsupport_inner (i : M)
      (by simpa only [chart_source] using A.weight_support i) (s i) (z^6) a.val hp)
lemma selected_grid_cover_geometry {g : SmoothMetric M} {z c b ε : ℝ} (hz : 0 < z)
    (hc : 0 < c) {s : A.centers → Finset Index} {P : ∀ i, (s i) → PhaseBasis}
    {G : M → Space}
    (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coverRegion (s i) (z^6))
    (hp : A.SelectedGridPointMargins g z s P G c b ε) :
    ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i G) x) ∧
      b/2 ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x‖ ∧
      ‖(NormalFrame.gramDet
        (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead i G) x)
        (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead i G) x))⁻¹‖ ≤ 4/c := by
  intro i x hx
  obtain ⟨a,ha,hxa⟩ := coverRegion_covers (s i) (z^6) (hcover i hx)
  have hcut : x ∈ tsupport (cutoff (z^6) a) := by
    apply subset_tsupport
    change cutoff (z^6) a x ≠ 0
    rw [cutoff_one_on_cell (pow_pos hz 6) a hxa]
    exact one_ne_zero
  have hh := hp i ⟨a,ha⟩ x hx hcut
  have hDpos : 0 < NormalFrame.gramDet
      (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x).1
      (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i G) x).2 :=
    (by positivity : 0 < c/4).trans_le hh.1
  refine ⟨injective_of_gramDet_ne_zero _ hDpos.ne',hh.2.1,?_⟩
  have hi := one_div_le_one_div_of_le (by positivity : 0 < c/4) hh.1
  change 0 < NormalFrame.gramDet
    (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead i G) x)
    (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead i G) x) at hDpos
  rw [norm_inv,Real.norm_eq_abs,abs_of_pos hDpos]
  calc
    _ ≤ (c/4)⁻¹ := by simpa only [one_div,firstJetPair] using hi
    _ = 4/c := inv_div c 4
lemma selected_grid_cell_geometry {g : SmoothMetric M} {z c b ε C W : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hC : 0 ≤ C)
    {s : A.centers → Finset Index} {P : ∀ i, (s i) → PhaseBasis} {G : M → Space}
    (w : AtlasCellPhase (ι := A.centers) → ℝ)
    (hp : A.SelectedGridPointMargins g z s P G c b ε)
    (hP : ∀ i a j, ‖(P i a).ξ j‖ ≤ C)
    (hw : ∀ a, 1 ≤ w a ∧ w a ≤ W) :
    ∀ i (a : s i) j x,
      x ∈ (modeSupport (A.cellChartCompact i (s i) (z^6) a.val) : Set SmallModes.Base) →
      ε/2 ≤ (P i a).Q j (A.tensorPlaneRead i g.inner x) ∧
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x) (w (i,a.val,j) • (P i a).ξ j) ∧
      ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) x)
        (-(w (i,a.val,j) • (P i a).ξ j).2,(w (i,a.val,j) • (P i a).ξ j).1)‖⁻¹ ≤ 8/(ε*b) ∧
      ∃ hn : w (i,a.val,j) • (P i a).ξ j ≠ 0,
        ‖(phaseEquiv (w (i,a.val,j) • (P i a).ξ j) hn).symm.toContinuousLinearMap‖ ≤ 32*W*C/ε := by
  intro i a j x hx
  have hxA := (Set.image_mono (A.cellChartCompact_subset i (s i) (z^6) a.val)) hx
  have hh := hp i a x hxA (A.cellChartCompact_cutoff s i a hx)
  have hd := weighted_selected_denominators _ ((P i a).ξ j) hε hb hC hh.2.1
    (hP i a j) (hw (i,a.val,j)).1 (hw (i,a.val,j)).2 (hh.2.2 j).2.1
  exact ⟨(hh.2.2 j).1,good_smul (by linarith [(hw (i,a.val,j)).1] : w (i,a.val,j) ≠ 0)
    (hh.2.2 j).2.2,hd⟩
lemma selected_grid_pure_geometry {g : SmoothMetric M} {z c b ε : ℝ}
    (hc : 0 < c) (hb : 0 < b)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {s : A.centers → Finset Index} {P : ∀ i, (s i) → PhaseBasis} {G : M → Space}
    (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
    (hξ : ∀ i a j, ξ (i,a.val,j) = (P i a).ξ j)
    (hp : A.SelectedGridPointMargins g z s P G c b ε) :
    ∀ a p, atlasActive (fun i : A.centers => (i : M)) A.weight s (z^6) a p →
      atlasGram G (a.1 : M) p ≠ 0 ∧ atlasSecondTensor G (a.1 : M) p ≠ 0 ∧
      (ε/4)*‖atlasSecondTensor G (a.1 : M) p‖ ≤
        ‖secondQuadratic (atlasSecondTensor G (a.1 : M) p) (-(ξ a).2,(ξ a).1)‖ := by
  intro a p ha
  have hpw := refinedCutoff_tsupport_outer (a.1 : M) (A.weight a.1) (s a.1) (z^6) a.2.1 ha.2
  have hx : coordinateChart (a.1 : M) p ∈
      (modeSupport (A.chartWeightCompact a.1) : Set SmallModes.Base) :=
    ⟨chart (a.1 : M) p,⟨p,hpw,rfl⟩,rfl⟩
  have hcut := normalizedCutoff_tsupport (s a.1) (z^6) a.2.1
    (refinedCutoff_tsupport_inner (a.1 : M)
      (by simpa only [chart_source] using A.weight_support a.1) (s a.1) (z^6) a.2.1 ha.2)
  have hh := hp a.1 ⟨a.2.1,ha.1⟩ _ hx hcut
  rw [A.read_gram_eq_atlas G a.1 (houter a.1) hpw,
    A.read_second_eq_atlas G a.1 (houter a.1) hpw] at hh
  refine ⟨ne_of_gt ((by positivity : 0 < c/4).trans_le hh.1),
    norm_pos_iff.mp ((half_pos hb).trans_le hh.2.1),?_⟩
  rw [hξ a.1 ⟨a.2.1,ha.1⟩ a.2.2]
  exact (hh.2.2 a.2.2).2.1
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
lemma phaseCatalog_inverse_bound (V : Finset Base) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ξ ∈ V, ∀ hξ : ξ ≠ 0,
      ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ D := by
  classical
  let f := fun ξ : Base => if hξ : ξ ≠ 0 then ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ else 0
  have hf (ξ : Base) : 0 ≤ f ξ := by dsimp [f]; split_ifs <;> positivity
  refine ⟨1+∑ ξ ∈ V, f ξ,le_add_of_nonneg_right (Finset.sum_nonneg (fun ξ _ => hf ξ)),?_⟩
  intro ξ hξ hn
  have hh := Finset.single_le_sum (fun η (_ : η ∈ V) => hf η) hξ
  have he : f ξ = ‖(phaseEquiv ξ hn).symm.toContinuousLinearMap‖ := dif_pos hn
  rw [he] at hh
  linarith
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry PhaseGrid
local instance anchoredIncrementFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance anchoredIncrementFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance anchoredIncrementDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance anchoredIncrementDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance anchoredIncrementSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance anchoredIncrementSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem anchored_atlas_increment (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ z₀ r : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < r ∧
    ∀ FJ Y : ℕ → ℝ → ℝ,
      (∀ m, HasPolynomialBound (FJ m)) → (∀ m, HasPolynomialBound (Y m)) →
      (∀ m x, 1 ≤ x → 1 ≤ FJ m x) → (∀ m x, 1 ≤ x → 1 ≤ Y m x) → ∀ q : ℕ,
    ∃ e : ℕ, ∃ E : ℝ, ∃ P Q : ℕ → ℝ → ℝ, 1 ≤ E ∧
      (∀ m, HasPolynomialBound (P m)) ∧ (∀ m, HasPolynomialBound (Q m)) ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
    ∀ G : M → Space, A.ReadJetBall z F G →
    ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i m l, l ≤ m+3 → WeightedEstimates.WeightedBound univ 1 l
        (FJ m z⁻¹/(s : ℝ)^(l-2)) (spaceCoordinates ∘ A.vectorPlaneRead i G)) →
      (τ/s) ≤ min 1 ((r-r/2)/(2*(E*(z⁻¹)^e))) →
    ∀ f : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (f y)) →
      (∀ y v v', f y v v' = f y v' v) →
      (∀ y, ‖A.tensorEncode f y-A.tensorEncode g.inner y‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (Y m z⁻¹) f) →
    ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound τ m (P m z⁻¹*(δ*τ)) U) ∧
        (∀ m, A.TensorWeightedBound τ m (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+U)-inducedTensor G-δ^2 • f)) := by
  classical
  obtain ⟨stock,weights,z₀,K,C,ε,W,κ,hz₀,hz₀1,hK,hC,hε,hW,hκ,hselect⟩ :=
    A.anchored_atlas_phases g houter R c B b hc hB hb
  obtain ⟨_,H,_,_,_,hH,_,hHnorm,_⟩ := A.metric_plane_read_bounds g
  let V : Finset SmallModes.Base := stock.biUnion (fun P =>
    Finset.univ.biUnion (fun j : Fin 3 => weights.image (fun w => w • P.ξ j)))
  obtain ⟨D₁,hD₁,hDinv⟩ := phaseCatalog_inverse_bound V
  let D := 1+4/c+8/(ε*b)
  have hD : 0 < D := by dsimp [D]; positivity
  have hgramD : 4/c ≤ D := by
    have hh : 0 ≤ 8/(ε*b) := by positivity
    dsimp [D]; linarith
  have hnormalD : 8/(ε*b) ≤ D := by
    have hh : 0 ≤ 4/c := by positivity
    dsimp [D]; linarith
  obtain ⟨r,hr,hstep⟩ := A.grid_geometric_increment g V houter
    (by positivity : 0 < ε/4) hκ (half_pos hb) (half_pos hε)
    (zero_le_one.trans hC) (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hH)) hK.le hD
  refine ⟨z₀,r,hz₀,hz₀1,hr,?_⟩
  intro FJ Y hFJ hY hFJ1 hY1 q
  let M₀ := 1+2*D+C+W*C+D₁
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  let J := fun m x => FJ m x+M₀
  have hJ (m : ℕ) : HasPolynomialBound (J m) := (hFJ m).add (polynomialBound_const hM₀)
  have hJ1 (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ J m x := by
    have hh := hFJ1 m x hx
    dsimp [J]; linarith
  obtain ⟨e,E,P,Q,hE,hP,hQ,hbuild⟩ := hstep J Y hJ hY hJ1 hY1 q
  refine ⟨e,E,P,Q,hE,hP,hQ,?_⟩
  intro z hz hzsmall F hF hFb hFm G hG τ s hτ hs hτs hs1 hjets hsmall f hf hsym hnear hfsize δ hδ hδτ
  obtain ⟨a,Pa,ξ,w,hstock,hweights,hcard,hcover,hPa,hw,hpoint,hpairs⟩ :=
    hselect z hz hzsmall F hF hFb hFm
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  have hpt : A.SelectedGridPointMargins g z a Pa G c b ε := hpoint G hG
  have hV (l : A.GridPhaseIndex a) : w (A.gridPhaseLabel l) • ξ (A.gridPhaseLabel l) ∈ V := by
    rcases l with ⟨i,k,j⟩
    change w (i,k.val,j) • ξ (i,k.val,j) ∈ V
    rw [(hPa i k j).1]
    exact Finset.mem_biUnion.mpr ⟨Pa i k,hstock i k,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨w (i,k.val,j),hweights _,rfl⟩⟩⟩
  have hgeom := A.selected_grid_cover_geometry hz hc hcover hpt
  have hcell := A.selected_grid_cell_geometry hε hb (zero_le_one.trans hC) w hpt
    (fun i k j => (hPa i k j).2.1) hw
  have hJbig (m : ℕ) : 2*D ≤ J m z⁻¹ ∧ C ≤ J m z⁻¹ ∧ W*C ≤ J m z⁻¹ ∧ D₁ ≤ J m z⁻¹ := by
    have hj := hFJ1 m z⁻¹ hx
    have hd0 := hD.le
    have hc0 := zero_le_one.trans hC
    have hwc := mul_nonneg hW.le hc0
    have hdi := zero_le_one.trans hD₁
    dsimp [J,M₀]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  apply hbuild z hz (hzsmall.trans hz₀1) a hcard hcover Pa ξ w
    (fun i k j => (hPa i k j).1) (fun l => (hw l).1) hV
    (fun i k j => (hPa i k j).2.2)
    (fun i k j y => by
      calc
        (Pa i k).Q j (A.tensorPlaneRead i g.inner y) ≤
            ‖(Pa i k).Q j (A.tensorPlaneRead i g.inner y)‖ := Real.le_norm_self _
        _ ≤ ‖(Pa i k).Q j‖*‖A.tensorPlaneRead i g.inner y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C*H := mul_le_mul (hPa i k j).2.2 (hHnorm i y)
          (norm_nonneg _) (zero_le_one.trans hC))
    (fun i k j y hy => (hcell i k j y hy).1) G hG.1
    (A.selected_grid_pure_geometry hc hb houter ξ (fun i k j => (hPa i k j).1) hpt)
    (hpairs G hG) (fun i y hy => (hgeom i y hy).1)
    (fun i y hy => (hgeom i y hy).2.1)
    (fun i y hy => (hgeom i y hy).2.2.trans hgramD)
    (fun i k j y hy => ⟨(hcell i k j y hy).2.1,(hcell i k j y hy).2.2.1.trans hnormalD⟩)
    τ s hτ hs hτs hs1 (fun m => ⟨(hJbig m).1,(hJbig m).2.1⟩)
    (fun i k j m => ⟨?_,?_⟩) (fun i m l hl => ?_) hsmall f hf hsym hnear hfsize δ hδ hδτ
  · have hw0 : 0 ≤ w (i,k.val,j) := zero_le_one.trans (hw _).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw0]
    exact ((mul_le_mul_of_nonneg_left (hPa i k j).2.1 hw0).trans
      (mul_le_mul_of_nonneg_right (hw _).2 (zero_le_one.trans hC))).trans (hJbig m).2.2.1
  · intro hn
    have hv := hV ⟨i,k,j⟩
    change w (i,k.val,j) • ξ (i,k.val,j) ∈ V at hv
    rw [(hPa i k j).1] at hv
    exact (hDinv _ hv hn).trans (hJbig m).2.2.2
  · apply (hjets i m l hl).mono_const
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
    dsimp [J]
    linarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_plane_read_profiles (P : ℕ → ℝ → ℝ)
    (hP : ∀ m, HasPolynomialBound (P m)) :
    ∃ J : ℕ → ℝ → ℝ, (∀ m, HasPolynomialBound (J m)) ∧
      (∀ m x, 1 ≤ x → 1 ≤ J m x) ∧
    ∀ x : ℝ, 1 ≤ x → ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
    ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ m, A.ShiftedBound 2 m s (P m x) G) →
    ∀ i m l, l ≤ m+3 → WeightedEstimates.WeightedBound univ 1 l
      (J m x/s^(l-2)) (spaceCoordinates ∘ A.vectorPlaneRead i G) := by
  classical
  choose D hD hd using fun (i : A.centers) m =>
    A.vectorPlaneRead_prefix_bounds (V := Space) i 2 (m+1)
  let L := ‖spaceCoordinates.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  let J := fun m x => 1+∑ i : A.centers, L*D i m*P (m+1) x
  have hterms (m : ℕ) (x : ℝ) (hx : 1 ≤ x) (i : A.centers) :
      0 ≤ L*D i m*P (m+1) x := mul_nonneg (mul_nonneg hL (hD i m)) ((hP _).nonneg hx)
  refine ⟨J,?_,?_,?_⟩
  · intro m
    exact (polynomialBound_const zero_le_one).add
      (HasPolynomialBound.sum Finset.univ (fun i x => L*D i m*P (m+1) x)
        (fun i _ => (polynomialBound_const (mul_nonneg hL (hD i m))).mul (hP _)))
  · intro m x hx
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hterms m x hx i)
    change 1 ≤ 1+∑ i : A.centers, L*D i m*P (m+1) x
    linarith
  · intro x hx G hG s hs hs1 hb i m l hl
    have hread := hd i m G s (P (m+1) x) hs hs1 ((hP _).nonneg hx) hG (hb (m+1)) l (by omega)
    have hr := hread.linear uniqueDiffOn_univ zero_le_one
      (A.vectorPlaneRead_smooth i hG).contDiffOn spaceCoordinates.toContinuousLinearMap
    change WeightedEstimates.WeightedBound univ 1 l
      (L*(D i m*P (m+1) x/s^(l-2))) (spaceCoordinates ∘ A.vectorPlaneRead i G) at hr
    apply hr.mono_const
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
    have hh := Finset.single_le_sum (s := Finset.univ)
      (fun i _ => hterms m x hx i) (Finset.mem_univ i)
    change L*(D i m*P (m+1) x) ≤ 1+∑ i : A.centers, L*D i m*P (m+1) x
    nlinarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates RealModes
local instance polySmoothingProfileFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polySmoothingProfileFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polySmoothingProfileDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polySmoothingProfileDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polySmoothingProfileSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polySmoothingProfileSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_smoothing_input_profiles (r : ℕ) (B : ℝ → ℝ) (hB : HasPolynomialBound B) :
    ∃ P C : ℕ → ℝ → ℝ,
      (∀ m, HasPolynomialBound (P m)) ∧ (∀ m, HasPolynomialBound (C m)) ∧
      (∀ m x, 1 ≤ x → 1 ≤ C m x) ∧
    ∀ x : ℝ, 1 ≤ x →
      ∀ (G : M → Space) (H : ∀ y : M, CovariantTwoTensor y) (t s : ℝ),
      0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (H y)) →
      A.InputBound t r (B x) G H →
      (∀ m, A.ShiftedBound 2 m s (P m x) (A.smooth r s G)) ∧
      (∀ m, A.TensorWeightedBound s m (C m x) (A.tensorSmooth r s H)) := by
  classical
  choose DG hDG hg using fun m => A.smoothing_shifted_gain (V := Space) r 2 m
  choose DH hDH hh using fun m => A.tensor_smoothing_bounds r m
  let U := fun m => DG m*((1+(1+∫ y, ‖kernel 0 y‖)^r)+weightedGainConstant r m)
  let V := fun m => DH m*weightedGainConstant r m
  have hker : 0 ≤ ∫ y, ‖kernel 0 y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hU (m : ℕ) : 0 ≤ U m := by
    have hd := hDG m
    have hg := weightedGainConstant_nonneg r m
    dsimp [U]; positivity
  have hV (m : ℕ) : 0 ≤ V m := mul_nonneg (hDH m) (weightedGainConstant_nonneg r m)
  let P := fun m x => U m*B x
  let C := fun m x => 1+V m*B x
  refine ⟨P,C,fun m => (polynomialBound_const (hU m)).mul hB,
    fun m => (polynomialBound_const zero_le_one).add ((polynomialBound_const (hV m)).mul hB),?_,?_⟩
  · intro m x hx
    have hh := mul_nonneg (hV m) (hB.nonneg hx)
    dsimp [C]; linarith
  · intro x hx G H t s _ht _ht1 hs hs1 hG hH hinput
    have hb := hB.nonneg hx
    have hprefix : A.ShiftedBound 2 0 1 (B x) G := by
      intro i j hj y
      have hj2 : j ≤ 2 := by omega
      have hjr : j ≤ 2+r := by omega
      simpa only [Nat.sub_eq_zero_of_le hj2,pow_zero,one_mul] using hinput.1 i j hjr y
    refine ⟨fun m => hg m G s (B x) hs hs1 hb hG hprefix,?_⟩
    intro m i
    have hzero : A.TensorWeightedBound t 0 (B x) H :=
      fun k => (hinput.2 k).mono_order (Nat.zero_le r)
    apply (((hh m).2 H s t (B x) hs hs1 hb hH hzero) i).mono_const
    change V m*B x ≤ 1+V m*B x
    linarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
lemma first_second_jet_difference_bound {F G : RField 4}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {C : ℝ} (hC : 0 ≤ C)
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C (F-G)) (p : Base) :
    ‖firstJetPair F p-firstJetPair G p‖ ≤ C ∧
      ‖secondJetTriple F p-secondJetTriple G p‖ ≤ C := by
  have hp := norm_realTwoJet_le (hF.sub hG) hC hb p
  change ‖realTwoJet (F-G) p‖ ≤ C at hp
  rw [realTwoJet_sub hF hG] at hp
  have hc (i : Fin 5) : ‖realTwoJet F p i-realTwoJet G p i‖ ≤ C :=
    (norm_le_pi_norm (realTwoJet F p-realTwoJet G p) i).trans hp
  constructor
  · change max ‖coordDeriv dx F p-coordDeriv dx G p‖
      ‖coordDeriv dy F p-coordDeriv dy G p‖ ≤ C
    exact max_le (hc 0) (hc 1)
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    fin_cases i
    · exact hc 2
    · exact hc 3
    · exact hc 4
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem readJetBall_radius : ∃ D : ℝ, 1 ≤ D ∧
    ∀ z : ℝ, ∀ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 2 (z^4/D) (G-F) → A.ReadJetBall z F G := by
  classical
  choose E hE hread using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i 2
  let L := ‖spaceCoordinates.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  let D : ℝ := 1+∑ i : A.centers, L*E i
  have hD : 1 ≤ D := by
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg hL (hE i))
    change 1 ≤ 1+∑ i : A.centers, L*E i
    linarith
  have hED (i : A.centers) : L*E i ≤ D := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (fun i _ => mul_nonneg hL (hE i)) (Finset.mem_univ i)
    change L*E i ≤ 1+∑ i : A.centers, L*E i
    linarith
  refine ⟨D,hD,?_⟩
  intro z F G hF hG hb
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hρ : 0 ≤ z^4/D := div_nonneg (by positivity : 0 ≤ z^4) hD0.le
  refine ⟨hG,?_⟩
  intro i x _hx
  have hr := (hread i (G-F) 1 (z^4/D) zero_lt_one le_rfl hρ (hG.sub hF) hb).linear
    uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i (hG.sub hF)).contDiffOn
    spaceCoordinates.toContinuousLinearMap
  have heq : spaceCoordinates ∘ A.vectorPlaneRead i (G-F) =
      (spaceCoordinates ∘ A.vectorPlaneRead i G)-(spaceCoordinates ∘ A.vectorPlaneRead i F) := by
    funext y
    change spaceCoordinates (localize (i : M) (A.outer i) (G-F)
      (planeCoordinateIsometry.symm y)) = _
    simp only [Function.comp_apply,Pi.sub_apply,vectorPlaneRead,vectorChartRead,localize]
    by_cases hy : planeCoordinateIsometry.symm y ∈ (chart (i : M)).target
    · simp only [indicator_of_mem hy,smul_sub,map_sub]
    · simp only [indicator_of_notMem hy,map_zero,sub_self]
  change WeightedEstimates.WeightedBound univ 1 2 (L*(E i*(z^4/D)))
    (spaceCoordinates ∘ A.vectorPlaneRead i (G-F)) at hr
  rw [heq] at hr
  have hsmall : L*(E i*(z^4/D)) ≤ z^4 := by
    calc
      _ = (L*E i)*(z^4/D) := by ring
      _ ≤ D*(z^4/D) := mul_le_mul_of_nonneg_right (hED i) hρ
      _ = z^4 := by field_simp
  have hj := first_second_jet_difference_bound
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG))
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF))
    (by positivity : 0 ≤ z^4) (hr.mono_const hsmall) x
  simpa only [norm_sub_rev] using hj
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry
local instance anchoredSmoothFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance anchoredSmoothFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance anchoredSmoothDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance anchoredSmoothDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance anchoredSmoothSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance anchoredSmoothSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem anchored_smoothed_increment (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ z₀ a D : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < a ∧ 1 ≤ D ∧
    ∀ (r q : ℕ) (Budget : ℝ → ℝ), HasPolynomialBound Budget →
    ∃ e : ℕ, ∃ E : ℝ, ∃ P Q : ℕ → ℝ → ℝ, 1 ≤ E ∧
      (∀ m, HasPolynomialBound (P m)) ∧ (∀ m, HasPolynomialBound (Q m)) ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
    ∀ (G : M → Space) (H : ∀ y : M, CovariantTwoTensor y),
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (H y)) →
      (∀ y v w, H y v w = H y w v) →
    ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
      A.InputBound t r (Budget z⁻¹) G H →
      A.WeightedBound 1 2 (z^4/D) (A.smooth r s G-F) →
    ∀ δ δ' τ : ℝ, 0 < δ → 0 ≤ δ' → δ' ≤ δ → 0 < τ → τ ≤ s → δ ≤ τ →
      τ/s ≤ min 1 ((a-a/2)/(2*(E*(z⁻¹)^e))) →
      (∀ y, ‖A.tensorEncode (A.tensorSmooth r s H-(δ'/δ)^2 • g.inner) y-
        A.tensorEncode g.inner y‖ ≤ a/2) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound τ m (P m z⁻¹*(δ*τ)) U) ∧
        (∀ m, A.TensorWeightedBound τ m (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
          (realizedTensorError g.inner (A.tensorSmooth r s H) δ δ' (A.smooth r s G) U)) := by
  classical
  obtain ⟨z₀,a,hz₀,hz₀1,ha,hstep⟩ := A.anchored_atlas_increment g houter R c B b hc hB hb
  obtain ⟨D,hD,hball⟩ := A.readJetBall_radius
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro r q Budget hBudget
  obtain ⟨PG,CH,hPG,hCH,hCH1,hprofiles⟩ := A.polynomial_smoothing_input_profiles r Budget hBudget
  obtain ⟨FJ,hFJ,hFJ1,hreads⟩ := A.polynomial_plane_read_profiles PG hPG
  choose CG hCG hgb using fun m => A.exists_bundle_bound A.tensorTriv A.tensorTriv_domain m g.contMDiff
  let Y := fun m x => CH m x+CG m
  have hY (m : ℕ) : HasPolynomialBound (Y m) := (hCH m).add (polynomialBound_const (hCG m))
  have hY1 (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ Y m x :=
    (hCH1 m x hx).trans (le_add_of_nonneg_right (hCG m))
  obtain ⟨e,E,P,Q,hE,hP,hQ,hbuild⟩ := hstep FJ Y hFJ hY hFJ1 hY1 q
  refine ⟨e,E,P,Q,hE,hP,hQ,?_⟩
  intro z hz hzsmall F hF hFb hFm G H hG hH hsym t s ht ht1 hs hs1
    hinput hnear δ δ' τ hδ hδ' hδ'δ hτ hτs hδτ hsmall hTensorNear
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  obtain ⟨hPG',hCH'⟩ := hprofiles z⁻¹ hx G H t s ht ht1 hs hs1 hG hH hinput
  let α := (δ'/δ)^2
  have hα : 0 ≤ α := sq_nonneg _
  have hα1 : α ≤ 1 := by
    have hdiv : 0 ≤ δ'/δ := div_nonneg hδ' hδ.le
    have hdiv1 : δ'/δ ≤ 1 := (div_le_one hδ).mpr hδ'δ
    dsimp [α]; nlinarith
  have hGs := A.smooth_smooth r hs hG
  have hHs := A.tensorSmooth_smooth r hs hH
  have htarget : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun y => TotalSpace.mk' TensorFiber y ((A.tensorSmooth r s H-α • g.inner) y)) :=
    hHs.sub_section g.contMDiff.const_smul_section
  have htargetBound (m : ℕ) : A.TensorWeightedBound s m (Y m z⁻¹)
      (A.tensorSmooth r s H-α • g.inner) := by
    have hmetric : A.TensorWeightedBound s m (CG m) g.inner :=
      fun i => (hgb m i).shrink_scale hs.le hs1
    have hscaled := A.tensorWeightedBound_const_smul g.contMDiff hmetric α
    have hscaled' : A.TensorWeightedBound s m (CG m) (α • g.inner) := by
      intro i
      apply (hscaled i).mono_const
      rw [abs_of_nonneg hα]
      exact mul_le_of_le_one_left (hCG m) hα1
    exact A.tensorWeightedBound_sub hHs g.contMDiff.const_smul_section hs.le (hCH' m) hscaled'
  have htargetSym : ∀ y v w,
      (A.tensorSmooth r s H-α • g.inner) y v w = (A.tensorSmooth r s H-α • g.inner) y w v := by
    intro y v w
    simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [A.tensorSmooth_symmetric r hs hH hsym y v w,g.symm y v w]
  obtain ⟨U,hU,hsize,herror⟩ := hbuild z hz hzsmall F hF hFb hFm
    (A.smooth r s G) (hball z F (A.smooth r s G) hF hGs hnear)
    τ ⟨s,hs.le⟩ hτ hs hτs hs1 (hreads z⁻¹ hx (A.smooth r s G) hGs s hs hs1 hPG')
    hsmall (A.tensorSmooth r s H-α • g.inner) htarget htargetSym hTensorNear htargetBound δ hδ hδτ
  refine ⟨U,hU,hsize,?_⟩
  have hαδ : δ^2*α = δ'^2 := by dsimp [α]; field_simp [hδ.ne']
  have he : δ^2 • (A.tensorSmooth r s H-α • g.inner) =
      δ^2 • A.tensorSmooth r s H-δ'^2 • g.inner := by
    rw [smul_sub,smul_smul,hαδ]
  intro m
  convert herror m using 1 <;> first | rfl | simp only [realizedTensorError,he]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry MetricGoodPhaseData
local instance anchoredActualFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance anchoredActualFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance anchoredActualDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance anchoredActualDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance anchoredActualSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance anchoredActualSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem anchored_actual_step (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ z₀ a D K : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < a ∧ 1 ≤ D ∧ 0 ≤ K ∧
    ∀ r : ℕ, ∃ T : ℝ, 0 ≤ T ∧
    ∀ (q : ℕ) (Budget : ℝ → ℝ), HasPolynomialBound Budget →
    ∃ e : ℕ, ∃ E : ℝ, ∃ P Q : ℕ → ℝ → ℝ, ∃ Dm Em : ℕ → ℝ, 1 ≤ E ∧
      (∀ m, HasPolynomialBound (P m)) ∧ (∀ m, HasPolynomialBound (Q m)) ∧
      (∀ m, 0 ≤ Dm m) ∧ (∀ m, 0 ≤ Em m) ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
    ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
    ∀ δ δ' t s τ : ℝ, 0 < δ → 0 < δ' → δ' ≤ δ →
      0 < t → t ≤ 1 → 0 < s → s ≤ t → 0 < τ → τ ≤ s → δ ≤ τ →
      τ/s ≤ min 1 ((a-a/2)/(2*(E*(z⁻¹)^e))) →
      A.InputBound t r (Budget z⁻¹) G (normalizedTensorDefect g.inner δ G) →
      A.WeightedBound 1 2 ((z^4/D)/4) (G-F) →
      (∀ x, ‖A.tensorEncode (normalizedTensorDefect g.inner δ G) x-A.tensorEncode g.inner x‖ ≤ a/8) →
      T*(Budget z⁻¹)*(s/t)^r ≤ min ((z^4/D)/4) (a/8) → (δ'/δ)^2*K ≤ a/8 →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound τ m (P m z⁻¹*(δ*τ)) U) ∧
        ∀ m C, 0 ≤ C → A.InputBound t m C G (normalizedTensorDefect g.inner δ G) →
          A.TensorWeightedBound τ m
            (normalizedStepBound r q (Budget z⁻¹) (Dm m) (Em m) (P (m+1) z⁻¹) (Q m z⁻¹) C δ δ' τ s t)
            (normalizedTensorDefect g.inner δ' (G+U)-g.inner) := by
  classical
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hall⟩ := A.anchored_smoothed_increment g houter R c B b hc hB hb
  obtain ⟨K,hK,hKb⟩ := A.exists_bundle_bound A.tensorTriv A.tensorTriv_domain 0 g.contMDiff
  have hKn (x : JetPolynomial.Base) : ‖A.tensorEncode g.inner x‖ ≤ K :=
    (A.tensorEncode_bound g.contMDiff zero_lt_one hK hKb).norm_le (mem_univ x)
  refine ⟨z₀,a,D,K,hz₀,hz₀1,ha,hD,hK,?_⟩
  intro r
  obtain ⟨T,hT,hadmissible⟩ := A.smoothed_input_admissibility r
  refine ⟨T,hT,?_⟩
  intro q Budget hBudget
  obtain ⟨e,E,P,Q,hE,hP,hQ,hbuild⟩ := hall r q Budget hBudget
  choose Dm Em hDm hEm hmetric using fun m => A.smoothed_normalized_metric_step_bound r m
  refine ⟨e,E,P,Q,Dm,Em,hE,hP,hQ,hDm,hEm,?_⟩
  intro z hz hzsmall F hF hFb hFm G hG δ δ' t s τ hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hδτ
    hsmall hinput hnear hHnear htail hratio
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  let H := normalizedTensorDefect g.inner δ G
  have hH := A.normalizedTensorDefect_smooth g.contMDiff δ hG
  have hsym : ∀ y v w, H y v w = H y w v := by
    intro y v w
    change (δ^2)⁻¹*(g.inner y v w-inducedTensor G y v w) =
      (δ^2)⁻¹*(g.inner y w v-inducedTensor G y w v)
    rw [g.symm y v w,inducedTensor_symmetric G y v w]
  have hρ : 0 < z^4/D := div_pos (pow_pos hz 4) (zero_lt_one.trans_le hD)
  have had := hadmissible g F G H (z^4/D) a ((z^4/D)/4) (Budget z⁻¹) t s ((δ'/δ)^2) K
    hρ ha (hBudget.nonneg hx) hs hst ht1 hF hG hH hinput hnear le_rfl hHnear htail
    (sq_nonneg _) hKn hratio
  have hsnear : A.WeightedBound 1 2 (z^4/D) (A.smooth r s G-F) :=
    fun i => (had.1 i).mono_const (by linarith)
  obtain ⟨U,hU,hUB,hUE⟩ := hbuild z hz hzsmall F hF hFb hFm G H hG hH hsym t s ht ht1 hs
    (hst.trans ht1) hinput hsnear δ δ' τ hδ hδ'.le hδ'δ hτ hτs hδτ hsmall had.2
  refine ⟨U,hU,hUB,?_⟩
  intro m C hC hCm
  exact hmetric m g.inner g.contMDiff G U hG hU δ δ' τ s t (Budget z⁻¹) C
    (P (m+1) z⁻¹*(δ*τ)) (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
    hδ.ne' hδ'.ne' hτ hτs hst ht1 (hBudget.nonneg hx) hC
    (mul_nonneg ((hP _).nonneg hx) (mul_nonneg hδ.le hτ.le)) hinput hCm (hUB (m+1)) (hUE m)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
open RealModes
public def geometricScaleThreshold (a E : ℝ) (e : ℕ) (x : ℝ) : ℝ :=
  min 1 ((a-a/2)/(2*(E*x^e)))
lemma geometricScaleThreshold_pos {a E : ℝ} (ha : 0 < a) (hE : 0 < E)
    (e : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 < geometricScaleThreshold a E e x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  unfold geometricScaleThreshold
  exact lt_min zero_lt_one (div_pos (by linarith) (by positivity))
theorem geometricScaleThreshold_inverse_polynomial {a E : ℝ} (ha : 0 < a) (hE : 0 < E) (e : ℕ) :
    HasPolynomialBound (fun x => (geometricScaleThreshold a E e x)⁻¹) := by
  have hp : HasPolynomialBound (fun x : ℝ => 1+(4*E/a)*x^e) :=
    (polynomialBound_const zero_le_one).add
      ((polynomialBound_const (by positivity : 0 ≤ 4*E/a)).mul (polynomialBound_id.pow e))
  apply HasPolynomialBound.of_le hp
  · intro x hx
    exact inv_nonneg.mpr (geometricScaleThreshold_pos ha hE e hx).le
  · intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hv : 0 < (a-a/2)/(2*(E*x^e)) := div_pos (by linarith) (by positivity)
    calc
      (geometricScaleThreshold a E e x)⁻¹ ≤ 1+((a-a/2)/(2*(E*x^e)))⁻¹ := by
        simpa only [inv_one,geometricScaleThreshold] using min_inverse_le_add zero_lt_one hv
      _ = 1+(4*E/a)*x^e := by
        rw [inv_div]
        have hhalf : a-a/2 = a/2 := by ring
        rw [hhalf]
        field_simp
        ring
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry MetricGoodPhaseData
local instance anchoredFixedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance anchoredFixedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance anchoredFixedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance anchoredFixedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance anchoredFixedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance anchoredFixedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem anchored_fixed_order_step (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ z₀ a D : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < a ∧ 1 ≤ D ∧
    ∀ k : ℕ, 10 ≤ k → ∀ Budget : ℝ → ℝ, HasPolynomialBound Budget →
    ∃ ε : ℝ → ℝ, ∃ P L : ℕ → ℝ → ℝ,
      HasPolynomialBound (fun x => (ε x)⁻¹) ∧
      (∀ m, HasPolynomialBound (P m)) ∧ (∀ m, HasPolynomialBound (L m)) ∧
      (∀ x, 1 ≤ x → 0 < ε x ∧ ε x ≤ 1) ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
    ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
    ∀ t : ℝ, 0 < t → t < ε z⁻¹ → ∀ j : ℕ, k ≤ j → j ≤ k+1 →
      A.InputBound t (40*(k+1)) (Budget z⁻¹) G (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
      A.WeightedBound 1 2 ((z^4/D)/4) (G-F) →
      (∀ x, ‖A.tensorEncode (normalizedTensorDefect g.inner (t^(k : ℝ)) G) x-A.tensorEncode g.inner x‖ ≤ a/8) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, A.WeightedBound (t^(6/5 : ℝ)) m (P m z⁻¹*(t^(k : ℝ)*t^(6/5 : ℝ))) U) ∧
        (∀ m ≤ k/2, A.WeightedBound 1 m ((z^4/D)*t) U) ∧
        ∀ m C, 0 ≤ C → A.InputBound t m C G (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
          A.TensorWeightedBound (t^(6/5 : ℝ)) m (L m z⁻¹*(1+Budget z⁻¹+C)*t^(1/5 : ℝ))
            (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)-g.inner) := by
  classical
  obtain ⟨z₀,a,D,K,hz₀,hz₀1,ha,hD,hK,hall⟩ := A.anchored_actual_step g houter R c B b hc hB hb
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro k hk Budget hBudget
  let r := 40*(k+1)
  obtain ⟨T,hT,hr⟩ := hall r
  obtain ⟨e,E,P,Q,Dm,Em,hE,hP,hQ,hDm,hEm,hbuild⟩ := hr r Budget hBudget
  let ρ := fun x : ℝ => 1/(D*x^4)
  let η := ExactCorrection.geometricScaleThreshold a E e
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hρ (x : ℝ) (hx : 1 ≤ x) : 0 < ρ x := by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    dsimp [ρ]; positivity
  have hη (x : ℝ) (hx : 1 ≤ x) : 0 < η x := ExactCorrection.geometricScaleThreshold_pos ha hE0 e hx
  let ε := fun x => ExactCorrection.fixedOrderThreshold k (ρ x) a (η x) T (Budget x) K (fun m => P m x)
  have hε (x : ℝ) (hx : 1 ≤ x) := ExactCorrection.fixedOrderThreshold_spec k hk
    (ρ x) a (η x) T (Budget x) K (hρ x hx) ha (hη x hx) hT (hBudget.nonneg hx) hK (fun m => P m x)
  have hρinv : HasPolynomialBound (fun x => (ρ x)⁻¹) := by
    have hp := (polynomialBound_const hD0.le).mul (polynomialBound_id.pow 4)
    simpa only [ρ,one_div,inv_inv] using hp
  have hηinv : HasPolynomialBound (fun x => (η x)⁻¹) :=
    ExactCorrection.geometricScaleThreshold_inverse_polynomial ha hE0 e
  have hεpoly : HasPolynomialBound (fun x => (ε x)⁻¹) :=
    ExactCorrection.fixedOrderThreshold_inverse_polynomial k ρ (fun _ => a) η
      (fun _ => T) Budget (fun _ => K) P (fun x => (ρ x)⁻¹) (fun _ => a⁻¹) (fun x => (η x)⁻¹)
      (polynomialBound_const hT) hBudget (polynomialBound_const hK) hP hρinv
      (polynomialBound_const (inv_nonneg.mpr ha.le)) hηinv hρ (fun _ _ => ha) hη
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  let L := fun m x => Dm m*tailConstant r+Em m*P (m+1) x*(Dm m*tailConstant r)+2*Q m x
  have hL (m : ℕ) : HasPolynomialBound (L m) := by
    exact ((polynomialBound_const (mul_nonneg (hDm m) (tailConstant_nonneg r))).add
      (((polynomialBound_const (hEm m)).mul (hP (m+1))).mul
        (polynomialBound_const (mul_nonneg (hDm m) (tailConstant_nonneg r))))).add
      ((polynomialBound_const (by norm_num : (0:ℝ) ≤ 2)).mul (hQ m))
  refine ⟨ε,P,L,hεpoly,hP,hL,fun x hx => ⟨(hε x hx).1,(hε x hx).2.1⟩,?_⟩
  intro z hz hzsmall F hF hFb hFm G hG t ht htε j hkj hjk hinput hnear hmetric
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  have hρform : ρ z⁻¹ = z^4/D := by
    dsimp [ρ]
    rw [inv_pow]
    field_simp
  have ht1 : t ≤ 1 := htε.le.trans (hε z⁻¹ hx).2.1
  obtain ⟨hτη,htail,hratio,hlow,hδ'δ,hmin⟩ := (hε z⁻¹ hx).2.2 t ht htε j hkj hjk
  rw [hρform] at htail hlow
  obtain ⟨hminpos,hδ,hτ,hs⟩ := ExactCorrection.exact_scale_positive ht k
  have hδ' : 0 < t^((6/5 : ℝ)*(j : ℝ)) := Real.rpow_pos_of_pos ht _
  obtain ⟨_,hδτ,hτs,hst⟩ := ExactCorrection.exact_scale_order ht ht1 hk
  obtain ⟨U,hU,hUB,herror⟩ := hbuild z hz hzsmall F hF hFb hFm G hG (t^(k : ℝ))
    (t^((6/5 : ℝ)*(j : ℝ))) t (t^(11/10 : ℝ)) (t^(6/5 : ℝ))
    hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hδτ hτη hinput hnear hmetric htail hratio
  refine ⟨U,hU,hUB,?_,?_⟩
  · intro m hm i j hj x hx'
    have hb' := (hUB j i).deriv_le hτ (le_refl j) hx'
    have hh := hb'.trans (hlow j (hj.trans hm))
    simpa only [one_pow,one_mul] using hh
  · intro m C hC hCm i
    apply (herror m C hC hCm i).mono_const
    have he : normalizedStepBound r r (Budget z⁻¹) (Dm m) (Em m) ((P (m+1) z⁻¹)) ((Q m z⁻¹)) C
        (t^(k : ℝ)) (t^((6/5 : ℝ)*(j : ℝ)))
        (t^(6/5 : ℝ)) (t^(11/10 : ℝ)) t =
      ((t^((6/5 : ℝ)*(j : ℝ)))^2)⁻¹ *
        (((t^(k : ℝ))^2 + Em m*(P (m+1) z⁻¹)*t^(k : ℝ)) * (Dm m*tailConstant r) *
          ((Budget z⁻¹)*(t^(11/10 : ℝ)/t)^r+C*(t^(6/5 : ℝ)/t)^r) +
          (Q m z⁻¹)*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(r+1)+
            (t^(k : ℝ))^3/t^(6/5 : ℝ))) := by
      unfold normalizedStepBound
      field_simp [hτ.ne']
    rw [he]
    have hden : ((t^((6/5 : ℝ)*(j : ℝ)))^2)⁻¹ ≤
        ((t^((6/5 : ℝ)*((k : ℝ)+1)))^2)⁻¹ := by
      apply (inv_le_inv₀ (sq_pos_of_pos hδ') (sq_pos_of_pos hminpos)).mpr
      nlinarith
    have hdm := hDm m
    have hem := hEm m
    have hbm := ((hP (m+1)).nonneg hx)
    have htm := ((hQ m).nonneg hx)
    have htc := tailConstant_nonneg r
    have hB₀ := hBudget.nonneg hx
    have hnum : 0 ≤
        (((t^(k : ℝ))^2 + Em m*(P (m+1) z⁻¹)*t^(k : ℝ)) * (Dm m*tailConstant r) *
          ((Budget z⁻¹)*(t^(11/10 : ℝ)/t)^r+C*(t^(6/5 : ℝ)/t)^r) +
          (Q m z⁻¹)*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(r+1)+
            (t^(k : ℝ))^3/t^(6/5 : ℝ))) := by positivity
    exact (mul_le_mul_of_nonneg_right hden hnum).trans
      (ExactCorrection.normalized_step_envelope_nat_succ ht ht1 hk (hBudget.nonneg hx) hC
        (mul_nonneg (hDm m) (tailConstant_nonneg r)) (hEm m) (((hP (m+1)).nonneg hx)) (((hQ m).nonneg hx)))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry
local instance anchoredInputFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance anchoredInputFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance anchoredInputDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance anchoredInputDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance anchoredInputSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance anchoredInputSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem anchored_input_step (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ z₀ a D : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < a ∧ 1 ≤ D ∧
    ∀ Base : ℝ → ℝ, HasPolynomialBound Base →
    ∃ A₀ : ℝ → ℝ, HasPolynomialBound A₀ ∧
    ∀ Budget : ℝ → ℝ, HasPolynomialBound Budget → ∀ k : ℕ, 10 ≤ k →
    ∃ ε L : ℝ → ℝ, ∃ N : ℕ → ℝ → ℝ,
      HasPolynomialBound (fun x => (ε x)⁻¹) ∧ HasPolynomialBound L ∧
      (∀ m, HasPolynomialBound (N m)) ∧
      (∀ x, 1 ≤ x → 0 < ε x ∧ ε x ≤ 1) ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
      A.ShiftedBound 2 0 1 (Base z⁻¹) F →
    ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
    ∀ t : ℝ, 0 < t → t < ε z⁻¹ → ∀ j : ℕ, k ≤ j → j ≤ k+1 →
      A.InputBound t (40*(k+1)) (Budget z⁻¹) G (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
      A.WeightedBound 1 2 ((z^4/D)/4) (G-F) →
      (∀ x, ‖A.tensorEncode (normalizedTensorDefect g.inner (t^(k : ℝ)) G) x-A.tensorEncode g.inner x‖ ≤ a/8) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m ≤ k/2, A.WeightedBound 1 m ((z^4/D)*t) U) ∧
        A.TensorWeightedBound (t^(6/5 : ℝ)) 0 (L z⁻¹*(1+2*Budget z⁻¹)*t^(1/5 : ℝ))
          (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)-g.inner) ∧
        ∀ m C, 0 ≤ C → A.InputBound t m C G (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
          A.InputBound (t^(6/5 : ℝ)) m (A₀ z⁻¹+N m z⁻¹*t^(1/5 : ℝ)*(1+C))
            (G+U) (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)) := by
  classical
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hall⟩ := A.anchored_fixed_order_step g houter R c B b hc hB hb
  choose Pg hPg hgb using fun m => A.exists_bundle_bound A.tensorTriv A.tensorTriv_domain m g.contMDiff
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro Base hBase
  let A₀ := fun x => Base x+1+Pg 0
  have hA₀ : HasPolynomialBound A₀ := ((hBase.add (polynomialBound_const zero_le_one)).add
    (polynomialBound_const (hPg 0)))
  refine ⟨A₀,hA₀,?_⟩
  intro Budget hBudget k hk
  obtain ⟨ε,P,L,hε,hP,hL,hεp,hstep⟩ := hall k hk Budget hBudget
  let N := fun m x => Pg m+P (m+2) x+L m x*(1+Budget x)+1+L m x
  have hN (m : ℕ) : HasPolynomialBound (N m) :=
    ((((polynomialBound_const (hPg m)).add (hP (m+2))).add
      ((hL m).mul ((polynomialBound_const zero_le_one).add hBudget))).add
      (polynomialBound_const zero_le_one)).add (hL m)
  refine ⟨ε,L 0,N,hε,hL 0,hN,hεp,?_⟩
  intro z hz hzsmall F hF hFb hFm hbase G hG t ht htε j hkj hjk hinput hnear hmetric
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  have hBaseN := hBase.nonneg hx
  have ht1 : t ≤ 1 := htε.le.trans (hεp z⁻¹ hx).2
  obtain ⟨U,hU,hUB,hsmall,herror⟩ := hstep z hz hzsmall F hF hFb hFm G hG t ht htε j hkj hjk hinput hnear hmetric
  have hbase' : A.WeightedBound 1 2 (Base z⁻¹) F := by
    intro i l hl x _
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hbase i l (by omega) x
  have hsum := A.weightedBound_add hF (hG.sub hF) zero_le_one hbase' hnear
  change A.WeightedBound 1 2 (Base z⁻¹+(z^4/D)/4) (F+(G-F)) at hsum
  have heG : F+(G-F) = G := by abel
  rw [heG] at hsum
  have hρ1 : (z^4/D)/4 ≤ 1 := by
    have hz1 := hzsmall.trans hz₀1
    have hz4 : z^4 ≤ 1 := pow_le_one₀ hz.le hz1
    have hd0 : 0 < D := zero_lt_one.trans_le hD
    have hh : z^4/D ≤ 1 := (div_le_one hd0).mpr (hz4.trans hD)
    linarith
  have hGbase : A.WeightedBound 1 2 (Base z⁻¹+1) G :=
    fun i => (hsum i).mono_const (by linarith)
  have hbaseline : A.ShiftedBound 2 0 t (Base z⁻¹+1) G := by
    intro i l hl x
    have hl2 : l ≤ 2 := by omega
    have hh := hGbase i l hl2 x (mem_univ x)
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,Nat.sub_eq_zero_of_le hl2,pow_zero] using hh
  refine ⟨U,hU,hsmall,?_,?_⟩
  · have hi0 := A.inputBound_mono_order hinput (show 0 ≤ 40*(k+1) from Nat.zero_le _)
    simpa only [show 1+Budget z⁻¹+Budget z⁻¹ = 1+2*Budget z⁻¹ by ring] using
      herror 0 (Budget z⁻¹) (hBudget.nonneg hx) hi0
  · intro m C hC hCm
    have hUB' : A.WeightedBound (t^(6/5 : ℝ)) (2+m)
        (P (m+2) z⁻¹*(t^(k : ℝ)*t^(6/5 : ℝ))) U := by
      simpa only [Nat.add_comm] using hUB (m+2)
    exact A.exact_scale_input_recurrence hG hU ht ht1 hk
      (by positivity) (hPg 0) (hPg m) ((hP (m+2)).nonneg hx) hC ((hL m).nonneg hx)
      (hBudget.nonneg hx) hbaseline hCm.1 hUB' (hgb 0) (hgb m) (herror m C hC hCm)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes PhaseGeometry
local instance anchoredPreparedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance anchoredPreparedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance anchoredPreparedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance anchoredPreparedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance anchoredPreparedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance anchoredPreparedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem anchored_prepared_correction (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c B b : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ z₀ a D : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < a ∧ 1 ≤ D ∧
    ∀ Base Wish : ℝ → ℝ, HasPolynomialBound Base → HasPolynomialBound Wish →
    ∃ Budget EpsInv : ℝ → ℝ, HasPolynomialBound Budget ∧ HasPolynomialBound EpsInv ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedEstimates.WeightedBound univ z 3 B (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      (∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖) →
      A.ShiftedBound 2 0 1 (Base z⁻¹) F →
      ∃ p : PreparedCorrection (⟨A,houter⟩ : CorrectionGeometry g F),
        p.a = a ∧ p.ρ = z^4/D ∧ p.budget = Budget z⁻¹ ∧
        Wish z⁻¹ < p.budget/4 ∧ (p.ε 0)⁻¹ ≤ EpsInv z⁻¹ := by
  classical
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hall⟩ := A.anchored_input_step g houter R c B b hc hB hb
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro Base Wish hBase hWish
  obtain ⟨A₀,hA₀,hsteps⟩ := hall Base hBase
  let Budget := fun x => 4*(A₀ x+Wish x+1)
  have hBudget : HasPolynomialBound Budget := (polynomialBound_const (by norm_num : (0:ℝ) ≤ 4)).mul
    ((hA₀.add hWish).add (polynomialBound_const zero_le_one))
  have hgap (x : ℝ) (hx : 1 ≤ x) : 1 ≤ Budget x-A₀ x := by
    have hA := hA₀.nonneg hx
    have hW := hWish.nonneg hx
    dsimp [Budget]; linarith
  have hBp (x : ℝ) (hx : 1 ≤ x) : 0 < Budget x := by
    have hA := hA₀.nonneg hx
    have hW := hWish.nonneg hx
    dsimp [Budget]; linarith
  have horders (k : ℕ) := hsteps Budget hBudget (correctionOrder k) (by unfold correctionOrder; omega)
  choose ε L N hε hL hN hεp hstep using horders
  let η := fun k x => ExactCorrection.correctionBudgetThreshold (A₀ x) (Budget x) a
    (N k (correctionInputOrder k) x) (L k x)
  have hpres (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :=
    ExactCorrection.correctionBudgetThreshold_spec (A := A₀ x) (B := Budget x)
      (N := N k (correctionInputOrder k) x) (L := L k x) (by linarith [hgap x hx]) ha
  have hη (k : ℕ) : HasPolynomialBound (fun x => (η k x)⁻¹) :=
    ExactCorrection.correctionBudgetThreshold_inverse_polynomial A₀ Budget
      (N k (correctionInputOrder k)) (L k) a ha hBudget (hN k _) (hL k) hgap
  let EpsInv := fun x => (min (ε 0 x) (η 0 x))⁻¹
  have hEpsInv : HasPolynomialBound EpsInv := ExactCorrection.polynomial_inverse_min
    (hε 0) (hη 0) (fun x hx => (hεp 0 x hx).1) (fun x hx => (hpres 0 x hx).1)
  refine ⟨Budget,EpsInv,hBudget,hEpsInv,?_⟩
  intro z hz hzsmall F hF hFb hFm hbase
  have hx : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  let p : PreparedCorrection (⟨A,houter⟩ : CorrectionGeometry g F) := {
    a := a
    ρ := z^4/D
    baseline := A₀ z⁻¹
    budget := Budget z⁻¹
    a_pos := ha
    ρ_pos := div_pos (pow_pos hz 4) (zero_lt_one.trans_le hD)
    baseline_nonneg := hA₀.nonneg hx
    budget_pos := hBp z⁻¹ hx
    baseline_lt := by
      have hw := hWish.nonneg hx
      dsimp [Budget]; linarith
    ε := fun k => min (ε k z⁻¹) (η k z⁻¹)
    L := fun k => L k z⁻¹
    N := fun k m => N k m z⁻¹
    ε_pos := fun k => lt_min (hεp k z⁻¹ hx).1 (hpres k z⁻¹ hx).1
    ε_le_one := fun k => (min_le_left _ _).trans (hεp k z⁻¹ hx).2
    L_nonneg := fun k => (hL k).nonneg hx
    N_nonneg := fun k m => (hN k m).nonneg hx
    preserve := by
      intro k t ht htε
      exact (hpres k z⁻¹ hx).2.2 t ht (htε.trans_le (min_le_right _ _))
    step := by
      intro k G hG t ht htε j hj hj' hin hnear hmetric
      exact hstep k z hz hzsmall F hF hFb hFm hbase G hG t ht
        (htε.trans_le (min_le_left _ _)) j hj hj' hin hnear hmetric
  }
  refine ⟨p,rfl,rfl,rfl,?_,le_rfl⟩
  change Wish z⁻¹ < Budget z⁻¹/4
  have hA := hA₀.nonneg hx
  dsimp [Budget]; linarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open ExactCorrection
local instance metricLimitFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricLimitFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricLimitDualAdd :
    ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricLimitDualSmul :
    ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricLimitSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricLimitSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensor_tendsto_zero_of_encode
    {H : ℕ → ∀ p : M, CovariantTwoTensor p}
    (hH : ∀ i x, Tendsto (fun n => A.tensorEncode (H n) x i) atTop (𝓝 0))
    (p : M) : Tendsto (fun n => H n p) atTop (𝓝 0) := by
  have hi (i : A.centers) : Tendsto
      (fun n => A.bundleRestore A.tensorTriv i
        (A.bundleLocalize A.tensorTriv i (H n)) p) atTop (𝓝 0) := by
    have h := ((A.tensorTriv i).symmL ℝ p).continuous.tendsto 0 |>.comp
      (hH i (chart (i : M) p))
    simpa only [Function.comp_apply, bundleRestore, tensorEncode, map_zero, smul_zero] using
      h.const_smul (A.outer i p)
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  simpa only [A.bundle_sum_restore_localize A.tensorTriv A.tensorTriv_domain,
    Finset.sum_const_zero] using hs
omit [CompactSpace M] in
theorem metric_tendsto_of_normalized_coordinates_bound
    {G : ℕ → M → Space} {δ : ℕ → ℝ} {B : ℝ}
    (target : ∀ p : M, CovariantTwoTensor p)
    (hδ : ∀ n, δ n ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n i x,
      ‖A.tensorEncode (normalizedTensorDefect target (δ n) (G n)) x i-
        A.tensorEncode target x i‖ ≤ B)
    (p : M) (v w : TangentSpace planeModel p) :
    Tendsto (fun n => inner ℝ (mfderiv planeModel spaceModel (G n) p v)
      (mfderiv planeModel spaceModel (G n) p w)) atTop (𝓝 (target p v w)) := by
  have hlocal (i : A.centers) (x : JetPolynomial.Base) : Tendsto
      (fun n => A.tensorEncode (target-inducedTensor (G n)) x i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => show ‖A.tensorEncode (target-inducedTensor (G n)) x i‖ ≤
        (δ n)^2*(B+‖A.tensorEncode target x i‖) from ?_)
      (by simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using
        (hδ0.pow 2).mul_const (B+‖A.tensorEncode target x i‖))
    have hb := hbound n i x
    have hn : ‖A.tensorEncode (normalizedTensorDefect target (δ n) (G n)) x i‖ ≤
        B+‖A.tensorEncode target x i‖ := by
      calc
        _ = ‖(A.tensorEncode (normalizedTensorDefect target (δ n) (G n)) x i-
          A.tensorEncode target x i)+A.tensorEncode target x i‖ := by rw [sub_add_cancel]
        _ ≤ ‖A.tensorEncode (normalizedTensorDefect target (δ n) (G n)) x i-
          A.tensorEncode target x i‖+‖A.tensorEncode target x i‖ := norm_add_le _ _
        _ ≤ B+‖A.tensorEncode target x i‖ := add_le_add hb le_rfl
    have heq := congrArg (fun T => A.tensorEncode T x i)
      (square_smul_normalizedTensorDefect target (hδ n) (G n))
    rw [A.tensorEncode_smul] at heq
    change (δ n)^2 • A.tensorEncode (normalizedTensorDefect target (δ n) (G n)) x i =
      A.tensorEncode (target-inducedTensor (G n)) x i at heq
    rw [← heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (δ n))]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg (δ n))
  have ht := A.tensor_tendsto_zero_of_encode hlocal p
  have ht' : Tendsto (fun n => (target-inducedTensor (G n)) p : ℕ → TensorFiber)
      atTop (𝓝 0) := ht
  have hv := ((ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (show Plane from v)).continuous.tendsto 0).comp ht'
  have hvw := ((ContinuousLinearMap.apply ℝ ℝ (show Plane from w)).continuous.tendsto 0).comp hv
  have hmetric : Tendsto (fun n => target p v w-
      (target-inducedTensor (G n)) p v w) atTop (𝓝 (target p v w-0)) :=
    tendsto_const_nhds.sub hvw
  convert hmetric using 1
  · ext n
    change inner ℝ (mfderiv planeModel spaceModel (G n) p v)
      (mfderiv planeModel spaceModel (G n) p w) =
      target p v w-(target p v w-inducedTensor (G n) p v w)
    rw [sub_sub_cancel]
    rfl
  · simp
omit [CompactSpace M] in
theorem metric_tendsto_of_normalized_bound
    {G : ℕ → M → Space} {δ s : ℕ → ℝ} {B : ℝ}
    (target : ∀ p : M, CovariantTwoTensor p)
    (hδ : ∀ n, δ n ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n, A.TensorWeightedBound (s n) 0 B
      (normalizedTensorDefect target (δ n) (G n)-target))
    (p : M) (v w : TangentSpace planeModel p) :
    Tendsto (fun n => inner ℝ (mfderiv planeModel spaceModel (G n) p v)
      (mfderiv planeModel spaceModel (G n) p w)) atTop (𝓝 (target p v w)) := by
  apply A.metric_tendsto_of_normalized_coordinates_bound (B := B) target hδ hδ0 ?_ p v w
  intro n i x
  have hb := (hbound n i).norm_le (mem_univ x)
  change ‖A.tensorEncode (normalizedTensorDefect target (δ n) (G n)-target) x i‖ ≤ B at hb
  simpa only [A.tensorEncode_sub,Pi.sub_apply] using hb
omit [CompactSpace M] in
theorem metric_tendsto_of_encoded_normalized_bound
    {G : ℕ → M → Space} {δ : ℕ → ℝ} {B : ℝ}
    (target : ∀ p : M, CovariantTwoTensor p)
    (hδ : ∀ n, δ n ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n x,
      ‖A.tensorEncode (normalizedTensorDefect target (δ n) (G n)) x-
        A.tensorEncode target x‖ ≤ B)
    (p : M) (v w : TangentSpace planeModel p) :
    Tendsto (fun n => inner ℝ (mfderiv planeModel spaceModel (G n) p v)
      (mfderiv planeModel spaceModel (G n) p w)) atTop (𝓝 (target p v w)) := by
  apply A.metric_tendsto_of_normalized_coordinates_bound (B := B) target hδ hδ0 ?_ p v w
  intro n i x
  exact (norm_le_pi_norm _ i).trans (hbound n x)
theorem correction_limit_isometric
    {F : M → Space} {U : ℕ → M → Space} {ρ δ s : ℕ → ℝ} {B : ℝ}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hU : ∀ n, ContMDiff planeModel spaceModel ∞ (U n))
    (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop, A.WeightedBound 1 m (ρ n) (U n))
    (houter : ∀ i x, x ∈ tsupport (A.weight i) →
      A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (g : SmoothMetric M) (hδ : ∀ n, δ n ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hdefect : ∀ n, A.TensorWeightedBound (s n) 0 B
      (normalizedTensorDefect g.inner (δ n) (manifoldPartialMap F U n)-g.inner)) :
    IsSmoothIsometricImmersion M g (manifoldLimitMap F U) := by
  obtain ⟨hs,hd⟩ := A.correction_limit hF hU hρ hbound houter
  refine ⟨hs,?_⟩
  intro p v w
  have hv := ((ContinuousLinearMap.apply ℝ Space (show Plane from v)).continuous.tendsto _).comp (hd p)
  have hw := ((ContinuousLinearMap.apply ℝ Space (show Plane from w)).continuous.tendsto _).comp (hd p)
  exact tendsto_nhds_unique (hv.inner hw)
    (A.metric_tendsto_of_normalized_bound g.inner hδ hδ0 hdefect p v w)
theorem correction_limit_isometric_of_encoded_bound
    {F : M → Space} {U : ℕ → M → Space} {ρ δ : ℕ → ℝ} {B : ℝ}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hU : ∀ n, ContMDiff planeModel spaceModel ∞ (U n))
    (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop, A.WeightedBound 1 m (ρ n) (U n))
    (houter : ∀ i x, x ∈ tsupport (A.weight i) →
      A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (g : SmoothMetric M) (hδ : ∀ n, δ n ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hdefect : ∀ n x,
      ‖A.tensorEncode (normalizedTensorDefect g.inner (δ n) (manifoldPartialMap F U n)) x-
        A.tensorEncode g.inner x‖ ≤ B) :
    IsSmoothIsometricImmersion M g (manifoldLimitMap F U) := by
  obtain ⟨hs,hd⟩ := A.correction_limit hF hU hρ hbound houter
  refine ⟨hs,?_⟩
  intro p v w
  have hv := ((ContinuousLinearMap.apply ℝ Space (show Plane from v)).continuous.tendsto _).comp (hd p)
  have hw := ((ContinuousLinearMap.apply ℝ Space (show Plane from w)).continuous.tendsto _).comp (hd p)
  exact tendsto_nhds_unique (hv.inner hw)
    (A.metric_tendsto_of_encoded_normalized_bound g.inner hδ hδ0 hdefect p v w)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
namespace ClosedSurfaceR4.ExactCorrection
open Filter
open scoped Topology
public noncomputable def correctionScale (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 => (correctionScale t n) ^ (6 / 5 : ℝ)
lemma correctionScale_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ correctionScale t n := by
  induction n with
  | zero => exact ht
  | succ n hn => exact Real.rpow_nonneg hn _
lemma scale_step_le_half {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1 / 32) :
    t ^ (6 / 5 : ℝ) ≤ t / 2 := by
  have hfifth : t ^ (1 / 5 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ ((1 / 2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
        apply Real.rpow_le_rpow ht _ (by norm_num)
        norm_num at hsmall ⊢
        exact hsmall
      _ = 1 / 2 := by
        rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        norm_num
  by_cases hzero : t = 0
  · subst t
    norm_num
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.rpow_add hpos,
      Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hfifth ht]
theorem correctionScale_le_geometric {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1 / 32)
    (n : ℕ) : correctionScale t n ≤ t * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [correctionScale]
  | succ n hn =>
    have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnt : correctionScale t n ≤ t := hn.trans (by nlinarith)
    have hstep := scale_step_le_half (correctionScale_nonneg ht n) (hnt.trans hsmall)
    change (correctionScale t n) ^ (6 / 5 : ℝ) ≤ _
    calc
      _ ≤ correctionScale t n / 2 := hstep
      _ ≤ (t * (1 / 2 : ℝ) ^ n) / 2 := by linarith
      _ = t * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
theorem correctionScale_summable {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1 / 32) :
    Summable (correctionScale t) ∧ (∑' n, correctionScale t n) < 1 / 4 := by
  have hgeom : Summable (fun n : ℕ => t * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left t
  have hs : Summable (correctionScale t) :=
    Summable.of_nonneg_of_le (correctionScale_nonneg ht)
      (correctionScale_le_geometric ht hsmall) hgeom
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum (correctionScale_le_geometric ht hsmall) hgeom
  have hsum : (∑' n : ℕ, t * (1 / 2 : ℝ) ^ n) = 2 * t := by
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
    ring
  rw [hsum] at hle
  linarith
end ClosedSurfaceR4.ExactCorrection
end

section
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ClosedSurfaceR4.ExactCorrection
lemma correctionScale_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < correctionScale t n := by
  induction n with
  | zero => exact ht
  | succ n hn => exact Real.rpow_pos_of_pos hn _
lemma correctionScale_le_initial {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1/32) (n : ℕ) :
    correctionScale t n ≤ t := by
  apply (correctionScale_le_geometric ht hsmall n).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) : (1/2 : ℝ)^n ≤ 1) ht
lemma correctionScale_tendsto_zero {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1/32) :
    Tendsto (correctionScale t) atTop (𝓝 0) :=
  (correctionScale_summable ht hsmall).1.tendsto_atTop_zero
lemma correctionScale_tsum_le {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1/32) :
    (∑' n, correctionScale t n) ≤ 2*t := by
  have hgeom : Summable (fun n : ℕ => t*(1/2 : ℝ)^n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/2 : ℝ)| < 1)).mul_left t
  have hh := (correctionScale_summable ht hsmall).1.tsum_le_tsum
    (correctionScale_le_geometric ht hsmall) hgeom
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num : |(1/2 : ℝ)| < 1)] at hh
  linarith
lemma correctionScale_partial_sum_le {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1/32) (N : ℕ) :
    ∑ n ∈ Finset.range N, correctionScale t n ≤ 2*t := by
  apply le_trans _ (correctionScale_tsum_le ht hsmall)
  exact (correctionScale_summable ht hsmall).1.sum_le_tsum (Finset.range N)
    (fun n _ => correctionScale_nonneg ht n)
lemma correction_displacement_budget {t ρ : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1/32)
    (hρ : 0 ≤ ρ) (N : ℕ) :
    ρ/8 + ρ*(∑ n ∈ Finset.range N, correctionScale t n) ≤ ρ/4 := by
  have hh := mul_le_mul_of_nonneg_left (correctionScale_partial_sum_le ht hsmall N) hρ
  have hs := mul_le_mul_of_nonneg_left hsmall hρ
  nlinarith
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open ExactCorrection WeightedEstimates
local instance (p : Prop) : Decidable p := Classical.propDecidable p
local instance adaptiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance adaptiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance adaptiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance adaptiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance adaptiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance adaptiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
variable {g : SmoothMetric M} {F : M → Space} {d : CorrectionGeometry g F}
namespace PreparedCorrection
variable (c : PreparedCorrection d)
public def stageRadius (t : ℝ) (n : ℕ) : ℝ :=
  c.ρ/8+c.ρ*(∑ i ∈ Finset.range n, correctionScale t i)
public structure Stage (t : ℝ) (n : ℕ) where
  order : ℕ
  map : M → Space
  smooth : ContMDiff planeModel spaceModel ∞ map
  scale_small : correctionScale t n < c.ε order
  input : d.A.InputBound (correctionScale t n) (correctionInputOrder order) c.budget map
    (normalizedTensorDefect g.inner ((correctionScale t n)^(correctionOrder order : ℝ)) map)
  near : d.A.WeightedBound 1 2 (c.stageRadius t n) (map-F)
  metric : ∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner
    ((correctionScale t n)^(correctionOrder order : ℝ)) map) x-
    d.A.tensorEncode g.inner x‖ ≤ c.a/8
namespace Stage
variable {c} {t : ℝ} {n : ℕ}
public def defect (s : c.Stage t n) : ∀ p : M, CovariantTwoTensor p :=
  normalizedTensorDefect g.inner ((correctionScale t n)^(correctionOrder s.order : ℝ)) s.map
lemma finiteInput (s : c.Stage t n) (ht : 0 < t) (htsmall : t ≤ 1/32) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ d.A.InputBound (correctionScale t n) m C s.map s.defect := by
  exact d.A.exists_input_bound (correctionScale_pos ht n).le
    ((correctionScale_le_initial ht.le htsmall n).trans (by linarith)) m s.smooth
    (d.A.normalizedTensorDefect_smooth g.contMDiff _ s.smooth)
public def size (s : c.Stage t n) (m : ℕ) : ℝ :=
  d.A.inputSize (correctionScale t n) m s.map s.defect
public def CanAdvance (s : c.Stage t n) : Prop :=
  correctionScale t n < c.ε (s.order+1) ∧
  c.baseline+c.N s.order (correctionInputOrder (s.order+1))*
    (correctionScale t n)^(1/5 : ℝ)*(1+s.size (correctionInputOrder (s.order+1))) ≤ c.budget
end Stage
public structure Transition {t : ℝ} {n : ℕ} (s : c.Stage t n) where
  next : c.Stage t (n+1)
  increment : M → Space
  smooth : ContMDiff planeModel spaceModel ∞ increment
  map_eq : next.map = s.map+increment
  order_eq : next.order = if s.CanAdvance then s.order+1 else s.order
  small : ∀ m ≤ correctionOrder s.order/2,
    d.A.WeightedBound 1 m (c.ρ*correctionScale t n) increment
  recurrence : ∀ m C, 0 ≤ C →
    d.A.InputBound (correctionScale t n) m C s.map s.defect →
    d.A.InputBound (correctionScale t (n+1)) m
      (c.baseline+c.N s.order m*(correctionScale t n)^(1/5 : ℝ)*(1+C)) next.map next.defect
theorem transition_nonempty (hF : ContMDiff planeModel spaceModel ∞ F)
    {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32) {n : ℕ} (s : c.Stage t n) :
    Nonempty (c.Transition s) := by
  classical
  let k := if s.CanAdvance then s.order+1 else s.order
  have hk : s.order ≤ k ∧ k ≤ s.order+1 := by dsimp [k]; split_ifs <;> omega
  have htime := correctionScale_pos ht n
  have htime1 : correctionScale t n ≤ 1 :=
    (correctionScale_le_initial ht.le htsmall n).trans (by linarith)
  have hnext : correctionScale t (n+1) ≤ correctionScale t n := by
    exact (scale_step_le_half htime.le
      ((correctionScale_le_initial ht.le htsmall n).trans htsmall)).trans (by linarith)
  have hnear : d.A.WeightedBound 1 2 (c.ρ/4) (s.map-F) := by
    intro i
    exact (s.near i).mono_const (correction_displacement_budget ht.le htsmall c.ρ_pos.le n)
  obtain ⟨U,hU,hsmall,herror,hinput⟩ := c.step s.order s.map s.smooth
    (correctionScale t n) htime s.scale_small (correctionOrder k)
    (by unfold correctionOrder; omega) (by unfold correctionOrder; omega)
    s.input hnear s.metric
  have he : (correctionScale t n)^((6/5 : ℝ)*(correctionOrder k : ℝ)) =
      (correctionScale t (n+1))^(correctionOrder k : ℝ) := by
    rw [correctionScale,← Real.rpow_mul htime.le]
  have hε : correctionScale t (n+1) < c.ε k := by
    dsimp [k]
    split_ifs with h
    · exact hnext.trans_lt h.1
    · exact hnext.trans_lt s.scale_small
  have hin : d.A.InputBound (correctionScale t (n+1)) (correctionInputOrder k)
      c.budget (s.map+U)
      (normalizedTensorDefect g.inner
        ((correctionScale t (n+1))^(correctionOrder k : ℝ)) (s.map+U)) := by
    by_cases hadv : s.CanAdvance
    · have hk' : k = s.order+1 := if_pos hadv
      obtain ⟨C,hC,hCb⟩ := s.finiteInput ht htsmall (correctionInputOrder (s.order+1))
      have hsize := d.A.inputSize_bound ⟨C,hC,hCb⟩
      have hnsize := d.A.inputSize_nonneg ⟨C,hC,hCb⟩
      have hh := hinput (correctionInputOrder (s.order+1)) _ hnsize hsize
      rw [he] at hh
      rw [hk'] at hh ⊢
      exact d.A.inputBound_mono_const hh hadv.2
    · have hk' : k = s.order := if_neg hadv
      have hh := hinput (correctionInputOrder s.order) c.budget c.budget_pos.le s.input
      rw [he] at hh
      rw [hk'] at hh ⊢
      exact d.A.inputBound_mono_const hh (c.preserve s.order _ htime s.scale_small).1
  have hmet : ∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner
      ((correctionScale t (n+1))^(correctionOrder k : ℝ)) (s.map+U)) x-
      d.A.tensorEncode g.inner x‖ ≤ c.a/8 := by
    have hL := c.L_nonneg s.order
    have hB := c.budget_pos
    have hb := d.A.tensorEncode_bound
      ((d.A.normalizedTensorDefect_smooth g.contMDiff _ (s.smooth.add hU)).sub_section g.contMDiff)
      (Real.rpow_pos_of_pos htime _) (by positivity) herror
    intro x
    have hh := hb.norm_le (mem_univ x)
    rw [he] at hh
    simpa only [d.A.tensorEncode_sub,Pi.sub_apply] using
      hh.trans (c.preserve s.order _ htime s.scale_small).2
  have hmap : d.A.WeightedBound 1 2 (c.stageRadius t (n+1)) (s.map+U-F) := by
    have hu := hsmall 2 (by unfold correctionOrder; omega)
    have hb := d.A.weightedBound_add (s.smooth.sub hF) hU zero_le_one s.near hu
    have heq : s.map+U-F = (s.map-F)+U := by abel
    rw [heq]
    have hb' : d.A.WeightedBound 1 2 (c.stageRadius t n + c.ρ * correctionScale t n) (s.map - F + U) :=
      fun i => (hb i).congr (fun _ _ => rfl)
    convert hb' using 1
    simp only [stageRadius,Finset.sum_range_succ]
    ring
  refine ⟨⟨⟨k,s.map+U,s.smooth.add hU,hε,hin,hmap,hmet⟩,U,hU,rfl,rfl,hsmall,?_⟩⟩
  intro m C hC hb
  have hh := hinput m C hC hb
  rw [he] at hh
  exact hh
end PreparedCorrection
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Filter
open scoped Topology
namespace ClosedSurfaceR4.ExactCorrection
lemma eventually_lt_of_eventual_vanishing_recurrence
    {x c : ℕ → ℝ} {A L : ℝ} (hx : ∀ n, 0 ≤ x n) (hA : 0 ≤ A)
    (hc : Tendsto c atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, x (n+1) ≤ A+c n*(1+x n)) (hAL : A < L) :
    ∀ᶠ n in atTop, x n < L := by
  let a : ℝ := (L-A)/(2*(L+1))
  have hL : 0 < L := lt_of_le_of_lt hA hAL
  have hden : 0 < 2*(L+1) := by positivity
  have ha : 0 < a := div_pos (sub_pos.mpr hAL) hden
  have ha1 : a < 1 := by
    dsimp [a]
    apply (div_lt_one hden).mpr
    linarith
  have hafix : (A+a)/(1-a) < L := by
    apply (div_lt_iff₀ (sub_pos.mpr ha1)).mpr
    have heq : a*(L+1) = (L-A)/2 := by dsimp [a]; field_simp
    nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hstep.and (hc.eventually (gt_mem_nhds ha)))
  apply eventually_lt_of_affine_tail ha.le ha1 hafix N
  intro n hn
  have h1 := (hN n hn).1
  have h2 := mul_le_mul_of_nonneg_right (hN n hn).2.le (by linarith [hx n] : 0 ≤ 1+x n)
  nlinarith
lemma order_tendsto_of_no_constant_tail {k : ℕ → ℕ} (hmono : Monotone k)
    (hno : ∀ j N, ¬ ∀ n ≥ N, k n = j) : Tendsto k atTop atTop := by
  apply hmono.tendsto_atTop_atTop_iff.mpr
  intro m
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    by_contra h
    push Not at h
    apply hno m N
    intro n hn
    have hupper := h n
    have hlower := hN.trans (hmono hn)
    omega
theorem adaptive_order_tendsto
    {k : ℕ → ℕ} {x : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    {A B : ℝ} {N : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {r : ℕ → ℕ}
    (hA : 0 ≤ A) (hAB : A < B) (_hB : 0 < B)
    (hN : ∀ j m, 0 ≤ N j m) (hε : ∀ j, 0 < ε j)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hx : ∀ m n, 0 ≤ x m n)
    (hstep : ∀ m n, x m (n+1) ≤ A+N (k n) m*(t n)^(1/5 : ℝ)*(1+x m n))
    (hmono : Monotone k)
    (hadvance : ∀ n, t n < ε (k n+1) →
      A+N (k n) (r (k n+1))*(t n)^(1/5 : ℝ)*(1+x (r (k n+1)) n) ≤ B →
      k (n+1) = k n+1) : Tendsto k atTop atTop := by
  apply order_tendsto_of_no_constant_tail hmono
  intro j K hconstant
  have hpow : Tendsto (fun n => (t n)^(1/5 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/5 : ℝ) ≠ 0)] using
      ht0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1/5))
  have hc : Tendsto (fun n => N j (r (j+1))*(t n)^(1/5 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (N j (r (j+1)))
  have hrec : ∀ᶠ n in atTop,
      x (r (j+1)) (n+1) ≤ A+N j (r (j+1))*(t n)^(1/5 : ℝ)*(1+x (r (j+1)) n) := by
    filter_upwards [eventually_ge_atTop K] with n hn
    simpa only [hconstant n hn] using hstep (r (j+1)) n
  have hxB := eventually_lt_of_eventual_vanishing_recurrence (hx (r (j+1))) hA hc hrec hAB
  obtain ⟨η,hη,_,hηbound⟩ := correction_budget_threshold
    (N := N j (r (j+1))) (L := (0 : ℝ)) hAB (by norm_num : (0 : ℝ) < 1)
  have hsmall := ht0.eventually (gt_mem_nhds (lt_min (hε (j+1)) hη))
  obtain ⟨n,hnK,hnB,hnt⟩ := (eventually_ge_atTop K |>.and (hxB.and hsmall)).exists
  have hkn := hconstant n hnK
  have hknext := hconstant (n+1) (by omega)
  have hb := (hηbound (t n) (ht n) (hnt.trans_le (min_le_right _ _))).1
  have hxle : x (r (j+1)) n ≤ B := hnB.le
  have hmul : N j (r (j+1))*(t n)^(1/5 : ℝ)*(1+x (r (j+1)) n) ≤
      N j (r (j+1))*(t n)^(1/5 : ℝ)*(1+B) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hxle)
      (mul_nonneg (hN j (r (j+1))) (Real.rpow_nonneg (ht n).le _))
  have hadv := hadvance n (by rw [hkn]; exact hnt.trans_le (min_le_left _ _))
    (by rw [hkn]; linarith)
  omega
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open ExactCorrection WeightedEstimates
local instance sequenceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance sequenceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance sequenceDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance sequenceDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance sequenceSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance sequenceSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
variable {g : SmoothMetric M} {F : M → Space} {d : CorrectionGeometry g F}
namespace PreparedCorrection
variable (c : PreparedCorrection d) (hF : ContMDiff planeModel spaceModel ∞ F)
  {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32)
public def chosenTransition {n : ℕ} (s : c.Stage t n) : c.Transition s :=
  Classical.choice (c.transition_nonempty hF ht htsmall s)
public def sequence (seed : c.Stage t 0) : (n : ℕ) → c.Stage t n
  | 0 => seed
  | n+1 => (c.chosenTransition hF ht htsmall (sequence seed n)).next
public def increment (seed : c.Stage t 0) (n : ℕ) : M → Space :=
  (c.chosenTransition hF ht htsmall (c.sequence hF ht htsmall seed n)).increment
lemma sequence_succ_map (seed : c.Stage t 0) (n : ℕ) :
    (c.sequence hF ht htsmall seed (n+1)).map =
    (c.sequence hF ht htsmall seed n).map+c.increment hF ht htsmall seed n :=
  (c.chosenTransition hF ht htsmall (c.sequence hF ht htsmall seed n)).map_eq
lemma sequence_succ_order (seed : c.Stage t 0) (n : ℕ) :
    (c.sequence hF ht htsmall seed (n+1)).order =
      if (c.sequence hF ht htsmall seed n).CanAdvance then
        (c.sequence hF ht htsmall seed n).order+1 else
        (c.sequence hF ht htsmall seed n).order :=
  (c.chosenTransition hF ht htsmall (c.sequence hF ht htsmall seed n)).order_eq
lemma sequence_order_monotone (seed : c.Stage t 0) :
    Monotone (fun n => (c.sequence hF ht htsmall seed n).order) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [c.sequence_succ_order hF ht htsmall seed n]
  split_ifs <;> omega
lemma increment_smooth (seed : c.Stage t 0) (n : ℕ) :
    ContMDiff planeModel spaceModel ∞ (c.increment hF ht htsmall seed n) :=
  (c.chosenTransition hF ht htsmall (c.sequence hF ht htsmall seed n)).smooth
lemma sequence_partialMap (seed : c.Stage t 0) (n : ℕ) :
    (c.sequence hF ht htsmall seed n).map =
    manifoldPartialMap seed.map (c.increment hF ht htsmall seed) n := by
  induction n with
  | zero => funext x; simp [sequence,manifoldPartialMap]
  | succ n ih =>
    rw [c.sequence_succ_map hF ht htsmall seed n,ih]
    funext x
    simp only [Pi.add_apply,manifoldPartialMap,Finset.sum_range_succ]
    abel
lemma sequence_size_recurrence (seed : c.Stage t 0) (m n : ℕ) :
    (c.sequence hF ht htsmall seed (n+1)).size m ≤ c.baseline+
      c.N (c.sequence hF ht htsmall seed n).order m*(correctionScale t n)^(1/5 : ℝ)*
        (1+(c.sequence hF ht htsmall seed n).size m) := by
  let s := c.sequence hF ht htsmall seed n
  have hex := s.finiteInput ht htsmall m
  have hx : 0 ≤ s.size m := d.A.inputSize_nonneg hex
  have hbound := (c.chosenTransition hF ht htsmall s).recurrence m (s.size m)
    hx (d.A.inputSize_bound hex)
  exact d.A.inputSize_le (add_nonneg c.baseline_nonneg
    (mul_nonneg (mul_nonneg (c.N_nonneg s.order m)
      (Real.rpow_nonneg (correctionScale_pos ht n).le _)) (by linarith))) hbound
theorem sequence_order_tendsto (seed : c.Stage t 0) :
    Tendsto (fun n => (c.sequence hF ht htsmall seed n).order) atTop atTop := by
  apply adaptive_order_tendsto (x := fun m n => (c.sequence hF ht htsmall seed n).size m)
    (t := correctionScale t) (N := c.N) (ε := c.ε) (r := correctionInputOrder)
    c.baseline_nonneg (lt_trans c.baseline_lt (by linarith [c.budget_pos])) c.budget_pos
    c.N_nonneg c.ε_pos (correctionScale_pos ht)
    (correctionScale_tendsto_zero ht.le htsmall)
  · intro m n
    exact d.A.inputSize_nonneg ((c.sequence hF ht htsmall seed n).finiteInput ht htsmall m)
  · exact c.sequence_size_recurrence hF ht htsmall seed
  · exact c.sequence_order_monotone hF ht htsmall seed
  · intro n hε hb
    have ha : (c.sequence hF ht htsmall seed n).CanAdvance := ⟨hε,hb⟩
    rw [c.sequence_succ_order hF ht htsmall seed n,if_pos ha]
lemma increment_eventual_bound (seed : c.Stage t 0) (m : ℕ) :
    ∀ᶠ n in atTop, d.A.WeightedBound 1 m (c.ρ*correctionScale t n)
      (c.increment hF ht htsmall seed n) := by
  filter_upwards [(c.sequence_order_tendsto hF ht htsmall seed).eventually
    (eventually_ge_atTop (2*m))] with n hn
  exact (c.chosenTransition hF ht htsmall (c.sequence hF ht htsmall seed n)).small m
    (by unfold correctionOrder; omega)
lemma sequence_amplitude_tendsto (seed : c.Stage t 0) :
    Tendsto (fun n => (correctionScale t n)^
      (correctionOrder (c.sequence hF ht htsmall seed n).order : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => Real.rpow_nonneg (correctionScale_pos ht n).le _)
    (fun n => ?_) (correctionScale_tendsto_zero ht.le htsmall)
  have hsn := correctionScale_pos ht n
  have hs1 : correctionScale t n ≤ 1 :=
    (correctionScale_le_initial ht.le htsmall n).trans (by linarith)
  have hexp : (1 : ℝ) ≤ (correctionOrder (c.sequence hF ht htsmall seed n).order : ℝ) := by
    unfold correctionOrder
    exact_mod_cast (show 1 ≤ (c.sequence hF ht htsmall seed n).order+10 by omega)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hsn hs1 hexp
end PreparedCorrection
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open ExactCorrection
local instance exactFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
variable {g : SmoothMetric M} {F : M → Space} {d : CorrectionGeometry g F}
namespace PreparedCorrection
theorem sequence_limit_isometric (c : PreparedCorrection d)
    (hF : ContMDiff planeModel spaceModel ∞ F) {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32)
    (seed : c.Stage t 0) : IsSmoothIsometricImmersion M g
      (manifoldLimitMap seed.map (c.increment hF ht htsmall seed)) := by
  let U := c.increment hF ht htsmall seed
  let δ := fun n => (correctionScale t n)^
    (correctionOrder (c.sequence hF ht htsmall seed n).order : ℝ)
  change IsSmoothIsometricImmersion M g (manifoldLimitMap seed.map U)
  apply d.A.correction_limit_isometric_of_encoded_bound seed.smooth
    (c.increment_smooth hF ht htsmall seed)
    ((correctionScale_summable ht.le htsmall).1.mul_left c.ρ)
    (c.increment_eventual_bound hF ht htsmall seed) d.outer_locally_one g
    (δ := δ) (B := c.a/8)
  · intro n
    exact ne_of_gt (Real.rpow_pos_of_pos (correctionScale_pos ht n) _)
  · exact c.sequence_amplitude_tendsto hF ht htsmall seed
  · intro n x
    have hh := (c.sequence hF ht htsmall seed n).metric x
    rw [c.sequence_partialMap hF ht htsmall seed n] at hh
    exact hh
theorem exists_isometric_of_stage (c : PreparedCorrection d)
    (hF : ContMDiff planeModel spaceModel ∞ F) {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32)
    (seed : c.Stage t 0) : ∃ G : M → Space, IsSmoothIsometricImmersion M g G :=
  ⟨_,c.sequence_limit_isometric hF ht htsmall seed⟩
end PreparedCorrection
end ClosedSurfaceR4.FiniteOrderSmoothing
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {g : SmoothMetric M} {F : M → Space}
namespace MetricGoodPhaseData
theorem finite_input_exact_correction (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ a ρ B ε : ℝ, 0 < a ∧ 0 < ρ ∧ 0 < B ∧ 0 < ε ∧ ε ≤ 1/32 ∧
    ∀ (t : ℝ), 0 < t → t < ε → ∀ G : M → Space,
    ContMDiff planeModel spaceModel ∞ G →
    d.A.InputBound t 440 B G (normalizedTensorDefect g.inner (t^(10 : ℝ)) G) →
    d.A.WeightedBound 1 2 (ρ/8) (G-F) →
    (∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner (t^(10 : ℝ)) G) x-
      d.A.tensorEncode g.inner x‖ ≤ a/8) →
    ∃ G' : M → Space, IsSmoothIsometricImmersion M g G' := by
  classical
  let c := Classical.choice (d.preparedCorrection_nonempty hF)
  refine ⟨c.a,c.ρ,c.budget,min (c.ε 0) (1/32),c.a_pos,c.ρ_pos,c.budget_pos,
    lt_min (c.ε_pos 0) (by norm_num),min_le_right _ _,?_⟩
  intro t ht htε G hG hin hnear hmetric
  apply c.exists_isometric_of_stage hF ht (htε.le.trans (min_le_right _ _))
  refine ⟨0,G,hG,?_,?_,?_,?_⟩
  · exact htε.trans_le (min_le_left _ _)
  · simpa only [ExactCorrection.correctionScale,correctionInputOrder,correctionOrder,
      Nat.zero_add,Nat.cast_ofNat,show 40*(10+1) = 440 from rfl] using hin
  · simpa only [PreparedCorrection.stageRadius,Finset.range_zero,Finset.sum_empty,
      mul_zero,add_zero] using hnear
  · simpa only [ExactCorrection.correctionScale,correctionOrder,Nat.zero_add,Nat.cast_ofNat] using hmetric
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open ExactCorrection WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma localize_tsum (p : M) (χ : M → ℝ) (U : ℕ → M → Space) :
    localize p χ (fun x => ∑' n, U n x) = fun x => ∑' n, localize p χ (U n) x := by
  funext x
  by_cases hx : x ∈ (chart p).target
  · simp only [localize,indicator_of_mem hx]
    exact (tsum_const_smul'' _).symm
  · simp only [localize,indicator_of_notMem hx,tsum_zero]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem weightedBound_tsum {U : ℕ → M → Space} {ρ : ℕ → ℝ} {m : ℕ}
    (hU : ∀ n, ContMDiff planeModel spaceModel ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ n, A.WeightedBound 1 m (ρ n) (U n)) :
    A.WeightedBound 1 m (∑' n, ρ n) (fun x => ∑' n, U n x) := by
  intro i
  rw [localize_tsum]
  have hs (n : ℕ) : ContDiff ℝ ∞ (localize (i : M) (A.weight i) (U n)) :=
    localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) (hU n)
  have hb (j : ℕ) (hj : j ≤ m) (n : ℕ) (x : JetPolynomial.Base) :
      ‖iteratedFDeriv ℝ j (localize (i : M) (A.weight i) (U n)) x‖ ≤ ρ n := by
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using
      hbound n i j hj x (mem_univ x)
  intro j hj x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  rw [iteratedFDeriv_tsum_apply (N := (m : ℕ∞))
    (v := fun _ => ρ) (fun n => (hs n).of_le (by exact WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
    (fun _ _ => hρ) (fun k n y hk => hb k (by exact_mod_cast hk) n y)
    (by exact_mod_cast hj) x]
  exact tsum_of_norm_bounded hρ.hasSum (fun n => hb j hj n x)
end SmoothingAtlas
namespace PreparedCorrection
variable {g : SmoothMetric M} {F : M → Space} {d : CorrectionGeometry g F}
variable (c : PreparedCorrection d) (hF : ContMDiff planeModel spaceModel ∞ F)
  {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32)
lemma increment_c2_bound (seed : c.Stage t 0) (n : ℕ) :
    d.A.WeightedBound 1 2 (c.ρ*correctionScale t n)
      (c.increment hF ht htsmall seed n) :=
  (c.chosenTransition hF ht htsmall (c.sequence hF ht htsmall seed n)).small 2
    (by unfold correctionOrder; omega)
theorem limit_seed_displacement_bound (seed : c.Stage t 0) :
    d.A.WeightedBound 1 2 (2*c.ρ*t)
      (manifoldLimitMap seed.map (c.increment hF ht htsmall seed)-seed.map) := by
  have hsum := (correctionScale_summable ht.le htsmall).1.mul_left c.ρ
  have hb := d.A.weightedBound_tsum (c.increment_smooth hF ht htsmall seed)
    hsum (c.increment_c2_bound hF ht htsmall seed)
  have he : manifoldLimitMap seed.map (c.increment hF ht htsmall seed)-seed.map =
      (fun x => ∑' n, c.increment hF ht htsmall seed n x) := by
    funext x
    simp only [Pi.sub_apply,manifoldLimitMap,add_sub_cancel_left]
  rw [he]
  intro i
  apply (hb i).mono_const
  rw [tsum_mul_left]
  calc
    c.ρ*(∑' n, correctionScale t n) ≤ c.ρ*(2*t) :=
      mul_le_mul_of_nonneg_left (correctionScale_tsum_le ht.le htsmall) c.ρ_pos.le
    _ = 2*c.ρ*t := by ring
theorem limit_reference_displacement_bound (seed : c.Stage t 0) :
    d.A.WeightedBound 1 2 (c.ρ/4)
      (manifoldLimitMap seed.map (c.increment hF ht htsmall seed)-F) := by
  have hsum := (correctionScale_summable ht.le htsmall).1.mul_left c.ρ
  have hs := (d.A.correction_limit seed.smooth (c.increment_smooth hF ht htsmall seed)
    hsum (c.increment_eventual_bound hF ht htsmall seed) d.outer_locally_one).1
  have hseed : d.A.WeightedBound 1 2 (c.ρ/8) (seed.map-F) := by
    simpa only [stageRadius,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using seed.near
  have hb := d.A.weightedBound_add (seed.smooth.sub hF) (hs.sub seed.smooth)
    zero_le_one hseed (c.limit_seed_displacement_bound hF ht htsmall seed)
  have he : manifoldLimitMap seed.map (c.increment hF ht htsmall seed)-F =
      (seed.map-F)+(manifoldLimitMap seed.map (c.increment hF ht htsmall seed)-seed.map) := by
    abel
  rw [he]
  intro i
  apply (hb i).mono_const
  have hρ := c.ρ_pos.le
  nlinarith [mul_le_mul_of_nonneg_left htsmall c.ρ_pos.le]
end PreparedCorrection
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open ExactCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {g : SmoothMetric M} {F : M → Space} {d : CorrectionGeometry g F}
namespace PreparedCorrection
theorem exact_correction_with_control (c : PreparedCorrection d)
    (hF : ContMDiff planeModel spaceModel ∞ F) {t : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32)
    (seed : c.Stage t 0) :
    ∃ G : M → Space, IsSmoothIsometricImmersion M g G ∧
      d.A.WeightedBound 1 2 (2*c.ρ*t) (G-seed.map) ∧
      d.A.WeightedBound 1 2 (c.ρ/4) (G-F) := by
  exact ⟨_,c.sequence_limit_isometric hF ht htsmall seed,
    c.limit_seed_displacement_bound hF ht htsmall seed,
    c.limit_reference_displacement_bound hF ht htsmall seed⟩
end PreparedCorrection
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance initialStageFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance initialStageFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance initialStageDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance initialStageDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance initialStageSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance initialStageSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
variable {g : SmoothMetric M} {F : M → Space} {d : CorrectionGeometry g F}
namespace PreparedCorrection
theorem initial_stage_of_scaled_bounds (c : PreparedCorrection d)
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {t σ P Q C D e : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32) (htε : t < c.ε 0)
    (hσ : 0 < σ) (htσ : t ≤ σ)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hmap0 : d.A.ShiftedBound 2 0 1 P F) (hmap : d.A.ShiftedBound 2 440 σ C F)
    (hmetric0 : d.A.TensorWeightedBound 1 0 Q g.inner)
    (hmetric : d.A.TensorWeightedBound 1 440 D g.inner)
    (herror : d.A.TensorWeightedBound t 440 ((t^(10 : ℝ))^2*e) (inducedTensor F-g.inner))
    (hMB : P+(t/σ)*C ≤ c.budget) (hHB : Q+t*D+e ≤ c.budget)
    (hnear : (t^(10 : ℝ))^2*P ≤ c.ρ/8) (hemetric : e ≤ c.a/8) :
    ∃ seed : c.Stage t 0, seed.map = Real.sqrt (1-(t^(10 : ℝ))^2) • F := by
  let δ := t^(10 : ℝ)
  let G := Real.sqrt (1-δ^2) • F
  have ht1 : t ≤ 1 := by linarith
  have hδ : 0 < δ := Real.rpow_pos_of_pos ht _
  have hδle : δ ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hδsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδle
  have hG : ContMDiff planeModel spaceModel ∞ G := space_smul_contMDiff hF _
  have hmap0σ : d.A.ShiftedBound 2 0 σ P F := by
    intro i j hj x
    have hj2 : j - 2 = 0 := by omega
    simpa only [hj2,pow_zero,one_mul] using hmap0 i j hj x
  have hin := d.A.contracted_initial_input_scaled hF (ne_of_gt hδ) hδsq ht.le ht1
    hσ htσ hP hC hD he hmap0σ hmap hmetric0 hmetric herror hMB hHB
  have hdisp : d.A.WeightedBound 1 2 (c.ρ/8) (G-F) := by
    have hbase := d.A.shifted_zero_to_weighted hmap0
    have hh := d.A.weightedBound_const_smul hF hbase (Real.sqrt (1-δ^2)-1)
    have hid : G-F = (Real.sqrt (1-δ^2)-1) • F := by
      dsimp [G]
      rw [sub_smul,one_smul]
    rw [hid]
    intro i
    apply (hh i).mono_const
    exact (mul_le_mul_of_nonneg_right (initial_contraction_displacement hδsq) hP).trans hnear
  have hdef := d.A.normalized_initial_error_bound hF g.contMDiff
    (ne_of_gt hδ) hδsq he herror
  have hencoded := d.A.tensorEncode_bound
    ((d.A.normalizedTensorDefect_smooth g.contMDiff δ hG).sub_section g.contMDiff)
    ht he (fun i => (hdef i).mono_order (show 0 ≤ 440 from Nat.zero_le _))
  have hm : ∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner δ G) x-
      d.A.tensorEncode g.inner x‖ ≤ c.a/8 := by
    intro x
    have hh := (hencoded.norm_le (mem_univ x)).trans hemetric
    simpa only [d.A.tensorEncode_sub,Pi.sub_apply] using hh
  refine ⟨⟨0,G,hG,?_,?_,?_,?_⟩,rfl⟩
  · exact htε
  · simpa only [ExactCorrection.correctionScale,correctionInputOrder,correctionOrder,
      Nat.zero_add,Nat.cast_ofNat,show 40*(10+1) = 440 from rfl] using hin
  · simpa only [stageRadius,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using hdisp
  · simpa only [ExactCorrection.correctionScale,correctionOrder,Nat.zero_add,Nat.cast_ofNat] using hm
theorem initial_stage_of_bounds (c : PreparedCorrection d)
    (hF : ContMDiff planeModel spaceModel ∞ F)
    {t P Q C D e : ℝ} (ht : 0 < t) (htsmall : t ≤ 1/32) (htε : t < c.ε 0)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hmap0 : d.A.ShiftedBound 2 0 1 P F) (hmap : d.A.ShiftedBound 2 440 1 C F)
    (hmetric0 : d.A.TensorWeightedBound 1 0 Q g.inner)
    (hmetric : d.A.TensorWeightedBound 1 440 D g.inner)
    (herror : d.A.TensorWeightedBound t 440 ((t^(10 : ℝ))^2*e) (inducedTensor F-g.inner))
    (hMB : P+t*C ≤ c.budget) (hHB : Q+t*D+e ≤ c.budget)
    (hnear : (t^(10 : ℝ))^2*P ≤ c.ρ/8) (hemetric : e ≤ c.a/8) :
    ∃ seed : c.Stage t 0, seed.map = Real.sqrt (1-(t^(10 : ℝ))^2) • F := by
  exact c.initial_stage_of_scaled_bounds hF ht htsmall htε zero_lt_one
    (by linarith) hP hC hD he hmap0 hmap hmetric0 hmetric herror
    (by simpa only [div_one] using hMB) hHB hnear hemetric
theorem exact_correction_initial_displacement (c : PreparedCorrection d)
    (hF : ContMDiff planeModel spaceModel ∞ F) {t P : ℝ}
    (ht : 0 < t) (htsmall : t ≤ 1/32) (hP : 0 ≤ P)
    (hmap : d.A.ShiftedBound 2 0 1 P F)
    (seed : c.Stage t 0)
    (hseed : seed.map = Real.sqrt (1-(t^(10 : ℝ))^2) • F) :
    ∃ G : M → Space, IsSmoothIsometricImmersion M g G ∧
      d.A.WeightedBound 1 2 ((t^(10 : ℝ))^2*P+2*c.ρ*t) (G-F) := by
  have ht1 : t ≤ 1 := by linarith
  have hδle : t^(10 : ℝ) ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hδsq : (t^(10 : ℝ))^2 ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg ht.le _) hδle
  have hbase := d.A.shifted_zero_to_weighted hmap
  have hh := d.A.weightedBound_const_smul hF hbase (Real.sqrt (1-(t^(10 : ℝ))^2)-1)
  have hsf : d.A.WeightedBound 1 2 ((t^(10 : ℝ))^2*P) (seed.map-F) := by
    have hid : seed.map-F = (Real.sqrt (1-(t^(10 : ℝ))^2)-1) • F := by
      rw [hseed,sub_smul,one_smul]
    rw [hid]
    intro i
    exact (hh i).mono_const
      (mul_le_mul_of_nonneg_right (initial_contraction_displacement hδsq) hP)
  obtain ⟨G,hG,hGs,_⟩ := c.exact_correction_with_control hF ht htsmall seed
  refine ⟨G,hG,?_⟩
  have hb := d.A.weightedBound_add (seed.smooth.sub hF) (hG.1.sub seed.smooth)
    zero_le_one hsf hGs
  have hid : G-F = (seed.map-F)+(G-seed.map) := by abel
  rw [hid]
  exact hb
end PreparedCorrection
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
theorem initialization_power_threshold {μ N C a : ℝ} (hμ : 1 < μ)
    (hN : 20*μ < N) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ z : ℝ, 0 < z → z < η →
      C*z^(20*μ-2) ≤ z^4/8 ∧ C*z^(N-20*μ) < a := by
  obtain ⟨η₁,hη₁,hη₁1,h₁⟩ := positive_power_threshold C (20*μ-6) (1/8)
    (by linarith) (by norm_num)
  obtain ⟨η₂,hη₂,_,h₂⟩ := positive_power_threshold C (N-20*μ) a
    (by linarith) ha
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,(min_le_left _ _).trans hη₁1,?_⟩
  intro z hz hzη
  refine ⟨?_,h₂ z hz (hzη.trans_le (min_le_right _ _))⟩
  have hh := mul_le_mul_of_nonneg_right (h₁ z hz (hzη.trans_le (min_le_left _ _))).le
    (pow_nonneg hz.le 4)
  have he : C*z^(20*μ-2) = (C*z^(20*μ-6))*z^4 := by
    rw [show 20*μ-2 = (20*μ-6)+4 by ring,Real.rpow_add hz,Real.rpow_ofNat]
    ring
  rw [he]
  linarith
theorem initialization_budget_threshold {μ N C D e : ℝ} (hμ : 1 < μ)
    (hN : 20*μ < N) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/32 ∧ ∀ z : ℝ, 0 < z → z < η →
      z^μ ≤ z ∧ z^μ ≤ 1/32 ∧
      C/z^2+(z^μ/z)*(C/z^2) ≤ 1/z^4 ∧
      D+z^μ*D+e ≤ 1/z^4 ∧
      z^(20*μ)*(C/z^2) ≤ z^4/8 ∧
      C*z^N ≤ z^(20*μ)*e := by
  obtain ⟨η₀,hη₀,_,hp⟩ := initialization_power_threshold (C := C) hμ hN he
  obtain ⟨η₁,hη₁,_,h₁⟩ := positive_power_threshold (2*C) 2 1 (by norm_num) zero_lt_one
  obtain ⟨η₂,hη₂,_,h₂⟩ := positive_power_threshold (2*D+e) 4 1 (by norm_num) zero_lt_one
  let η := min (1/32) (min η₀ (min η₁ η₂))
  refine ⟨η,lt_min (by norm_num) (lt_min hη₀ (lt_min hη₁ hη₂)),min_le_left _ _,?_⟩
  intro z hz hzη
  have hz32 : z ≤ 1/32 := hzη.le.trans (min_le_left _ _)
  have hz1 : z ≤ 1 := by linarith
  have hη := hzη.trans_le (min_le_right _ _)
  have hz₀ : z < η₀ := hη.trans_le (min_le_left _ _)
  have hη' := hη.trans_le (min_le_right _ _)
  have hz₁ : z < η₁ := hη'.trans_le (min_le_left _ _)
  have hz₂ : z < η₂ := hη'.trans_le (min_le_right _ _)
  have ht : z^μ ≤ z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hμ.le
  have hratio : z^μ/z ≤ 1 := (div_le_one hz).mpr ht
  have hsmall₁ : (2*C)*z^2 ≤ 1 := by
    simpa only [Real.rpow_ofNat] using (h₁ z hz hz₁).le
  have hsmall₂ : (2*D+e)*z^4 ≤ 1 := by
    simpa only [Real.rpow_ofNat] using (h₂ z hz hz₂).le
  have hbudget : 2*C/z^2 ≤ 1/z^4 := by
    apply (div_le_div_iff₀ (pow_pos hz 2) (pow_pos hz 4)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall₁) (sq_nonneg z)]
  have hmetric : 2*D+e ≤ 1/z^4 := (le_div_iff₀ (pow_pos hz 4)).mpr hsmall₂
  obtain ⟨hdisp,herr⟩ := hp z hz hz₀
  have hpower : z^(20*μ)*(C/z^2) = C*z^(20*μ-2) := by
    rw [Real.rpow_sub hz,Real.rpow_ofNat]
    ring
  have herror : C*z^N = (C*z^(N-20*μ))*z^(20*μ) := by
    rw [mul_assoc,← Real.rpow_add hz]
    congr 2
    ring
  refine ⟨ht,ht.trans hz32,?_,?_,?_,?_⟩
  · calc
      C/z^2+(z^μ/z)*(C/z^2) ≤ C/z^2+1*(C/z^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio (div_nonneg hC (sq_nonneg z)))
      _ = 2*C/z^2 := by ring
      _ ≤ 1/z^4 := hbudget
  · exact (by nlinarith [mul_le_mul_of_nonneg_right (ht.trans hz1) hD] :
      D+z^μ*D+e ≤ 2*D+e).trans hmetric
  · rwa [hpower]
  · rw [herror]
    exact (mul_le_mul_of_nonneg_right herr.le (Real.rpow_nonneg hz.le _)).trans_eq (mul_comm _ _)
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
open RealModes
theorem polynomial_prepared_initialization (E : ℝ → ℝ) (hE : HasPolynomialBound E) :
    ∃ ν : ℝ, 1 < ν ∧ ∃ N : ℕ, ∀ B D e r K : ℝ,
      0 ≤ B → 0 ≤ D → 0 < e → 1 ≤ r → 0 < K →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ z : ℝ, 0 < z → z < η →
        z^ν ≤ z ∧ z^ν ≤ 1/32 ∧
        (∀ ε : ℝ, 0 < ε → ε⁻¹ ≤ E ((z^2)⁻¹) → z^ν < ε) ∧
        B/z^2+(z^ν/z)*(B/z^2) ≤ 1/z^4 ∧
        D+z^ν*D+e ≤ 1/z^4 ∧
        ((z^ν)^(10 : ℝ))^2*(B/z^2) ≤ (z^8/r)/8 ∧
        B*z^(N+1) ≤ ((z^ν)^(10 : ℝ))^2*e ∧
        ((z^ν)^(10 : ℝ))^2*(B/z^2)+2*(z^8/r)*z^ν ≤ z^8/K := by
  obtain ⟨d,hd⟩ := hE.at_inverse_scale 2
  obtain ⟨C,hC,hbound⟩ := hd 1 le_rfl
  let ν : ℝ := (d : ℝ)+2
  have hν : 1 < ν := by dsimp [ν]; linarith [show (0:ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
  obtain ⟨N,hN⟩ := exists_nat_gt (20*ν)
  have hN' : 20*ν < (N : ℝ)+1 := by linarith
  refine ⟨ν,hν,N,?_⟩
  intro B D e r K hB hD he hr hK
  have hrp : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨ηb,hηb,hηb32,hbudget⟩ := initialization_budget_threshold hν hN' hB hD he
  obtain ⟨ηe,hηe,_,heps⟩ := positive_power_threshold C (ν-d) 1 (by dsimp [ν]; linarith) zero_lt_one
  let a := min (1/(8*r)) (1/(2*K))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨ηp,hηp,_,hnear⟩ := positive_power_threshold B (20*ν-10) a (by linarith) ha
  obtain ⟨ηt,hηt,_,htail⟩ := positive_power_threshold (2/r) ν (1/(2*K)) (by linarith) (by positivity)
  let η := min ηb (min ηe (min ηp ηt))
  refine ⟨η,lt_min hηb (lt_min hηe (lt_min hηp hηt)),
    (min_le_left _ _).trans (hηb32.trans (by norm_num)),?_⟩
  intro z hz hzη
  have hzb : z < ηb := hzη.trans_le (min_le_left _ _)
  have hze : z < ηe := hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzp : z < ηp := hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzt : z < ηt := hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hz1 : z ≤ 1 := hzη.le.trans ((min_le_left _ _).trans (hηb32.trans (by norm_num)))
  obtain ⟨htz,ht32,hMB,hHB,_,herr⟩ := hbudget z hz hzb
  have hδ : ((z^ν)^(10 : ℝ))^2 = z^(20*ν) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Real.rpow_nonneg hz.le _),← Real.rpow_mul hz.le]
    congr 1
    norm_num
    ring
  have hdisp : z^(20*ν)*(B/z^2) = (B*z^(20*ν-10))*z^8 := by
    rw [Real.rpow_sub hz,Real.rpow_ofNat]
    have hp : z^10 = z^2*z^8 := by ring
    rw [hp]
    field_simp
  have hsmall := mul_le_mul_of_nonneg_right (hnear z hz hzp).le (pow_nonneg hz.le 8)
  have hsmallr : z^(20*ν)*(B/z^2) ≤ (z^8/r)/8 := by
    rw [hdisp]
    calc
      _ ≤ a*z^8 := hsmall
      _ ≤ (1/(8*r))*z^8 := mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hz.le _)
      _ = (z^8/r)/8 := by ring
  have hsmallK : z^(20*ν)*(B/z^2) ≤ z^8/(2*K) := by
    rw [hdisp]
    exact hsmall.trans (by
      calc
        a*z^8 ≤ (1/(2*K))*z^8 := mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hz.le _)
        _ = z^8/(2*K) := by ring)
  have htailK : 2*(z^8/r)*z^ν ≤ z^8/(2*K) := by
    have hh := mul_le_mul_of_nonneg_right (htail z hz hzt).le (pow_nonneg hz.le 8)
    calc 2 * (z ^ 8 / r) * z ^ ν = 2 / r * z ^ ν * z ^ 8 := by ring
      _ ≤ 1 / (2 * K) * z ^ 8 := hh
      _ = z ^ 8 / (2 * K) := by ring
  refine ⟨htz,ht32,?_,hMB,hHB,?_,?_,?_⟩
  · intro ε hε hεb
    have hEbound : E ((z^2)⁻¹) ≤ C/z^d := by
      simpa only [one_div] using (hbound z hz hz1).2
    have heq : z^ν*(C/z^d) = C*z^(ν-d) := by
      rw [Real.rpow_sub hz,Real.rpow_natCast]
      ring
    have hh : z^ν*ε⁻¹ < 1 := (mul_le_mul_of_nonneg_left (hεb.trans hEbound)
      (Real.rpow_nonneg hz.le _)).trans_lt (by rw [heq]; exact heps z hz hze)
    exact (div_lt_one hε).mp (by simpa only [div_eq_mul_inv] using hh)
  · rwa [hδ]
  · rw [hδ]
    have hexp : (N : ℝ)+1 = ((N+1 : ℕ) : ℝ) := by norm_num
    simpa only [hexp,Real.rpow_natCast] using herr
  · rw [hδ]
    calc
      _ ≤ z^8/(2*K)+z^8/(2*K) := add_le_add hsmallK htailK
      _ = z^8/K := by ring
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma WeightedBound.square_scale {f : E → V} {z B C : ℝ} {m : ℕ}
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ z m C f) (hzero : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 0 B f)
    (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hsmall : C*z ≤ 1) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound univ (z^2) m (B+1) f := by
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hzero.norm_le (mem_univ 0))
  intro j hj x hx
  by_cases hj0 : j = 0
  · subst j
    simpa only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero] using
      (hzero.norm_le hx).trans (le_add_of_nonneg_right zero_le_one)
  · have hj1 : 1 ≤ j := by omega
    have hp : z^j ≤ z := by
      simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 hj1
    calc
      (z^2)^j*‖iteratedFDerivWithin ℝ j f univ x‖ =
          z^j*(z^j*‖iteratedFDerivWithin ℝ j f univ x‖) := by rw [pow_two,mul_pow]; ring
      _ ≤ z^j*C := mul_le_mul_of_nonneg_left (hb j hj x hx) (pow_nonneg hz.le _)
      _ ≤ z*C := mul_le_mul_of_nonneg_right hp hC
      _ ≤ 1 := by simpa only [mul_comm] using hsmall
      _ ≤ B+1 := by linarith
end ClosedSurfaceR4.WeightedEstimates
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_rescaled_read_bound (V₀ : ℝ) (hV₀ : 0 ≤ V₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C : ℝ, 0 ≤ C → ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    ∀ z : ℝ, 0 < z → z < η → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F → A.WeightedBound 1 0 V₀ F →
      A.WeightedBound z 3 C F → ∀ i,
      WeightedEstimates.WeightedBound univ (z^2) 3 B
        (spaceCoordinates ∘ A.vectorPlaneRead i F) := by
  classical
  choose D₀ hD₀ hd₀ using fun i => A.vectorPlaneRead_bound (V := Space) i 0
  choose D₃ hD₃ hd₃ using fun i => A.vectorPlaneRead_bound (V := Space) i 3
  let L := ‖spaceCoordinates.toContinuousLinearMap‖
  let B := 1+∑ i : A.centers, L*D₀ i*V₀
  let K := 1+∑ i : A.centers, L*D₃ i
  have hL : 0 ≤ L := norm_nonneg _
  have hsum₀ : 0 ≤ ∑ i : A.centers, L*D₀ i*V₀ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hL (hD₀ i)) hV₀)
  have hsum₃ : 0 ≤ ∑ i : A.centers, L*D₃ i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg hL (hD₃ i))
  refine ⟨B,by change 1 ≤ 1+∑ i : A.centers, L*D₀ i*V₀; linarith,?_⟩
  intro C hC
  obtain ⟨η,hη,hη1,hh⟩ := ExactCorrection.positive_power_threshold (K*C) 1 1
    zero_lt_one zero_lt_one
  refine ⟨η,hη,hη1,?_⟩
  intro z hz hzη F hF hzero hb i
  have hz1 := hzη.le.trans hη1
  have hread0 := (hd₀ i F 1 V₀ zero_lt_one le_rfl hV₀ hF hzero).linear
    uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i hF).contDiffOn
    spaceCoordinates.toContinuousLinearMap
  have hread3 := (hd₃ i F z C hz hz1 hC hF hb).linear
    uniqueDiffOn_univ hz.le (A.vectorPlaneRead_smooth i hF).contDiffOn
    spaceCoordinates.toContinuousLinearMap
  have hiK : L*D₃ i ≤ K := by
    have hi := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => mul_nonneg hL (hD₃ j)) (Finset.mem_univ i)
    change L*D₃ i ≤ 1+∑ j : A.centers, L*D₃ j
    linarith
  have hsmall : (L*(D₃ i*C))*z ≤ 1 := by
    have hh' : (K*C)*z ≤ 1 := by simpa only [Real.rpow_one] using (hh z hz hzη).le
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right hiK hC] : L*(D₃ i*C) ≤ K*C) hz.le).trans hh'
  apply (hread3.square_scale hread0 hz hz1 (mul_nonneg hL (mul_nonneg (hD₃ i) hC)) hsmall).mono_const
  have hi := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => mul_nonneg (mul_nonneg hL (hD₀ j)) hV₀) (Finset.mem_univ i)
  change L*(D₀ i*V₀)+1 ≤ 1+∑ j : A.centers, L*D₀ j*V₀
  nlinarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes JetPolynomial JetPolynomial.Perturbation
local instance exactFastFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactFastFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactFastDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactFastDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactFastSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactFastSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def GeometricFastFamily (g : SmoothMetric M) (R c b V₀ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ η C Cv : ℝ, 0 < η ∧ 0 ≤ C ∧ 0 ≤ Cv ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ F : M → Space,
        ContMDiff planeModel spaceModel ∞ F ∧
        A.WeightedBound 1 0 V₀ F ∧ A.WeightedBound z 442 Cv F ∧
        A.ShiftedBound 2 440 z (Cv/z^2) F ∧
        A.TensorWeightedBound 1 440 (C*z^(N+1)) (inducedTensor F-g.inner) ∧
        ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
          ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
          c ≤ NormalFrame.gramDet
            (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
            (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
          b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖
public def GeometricFastFamilyWithProperty (g : SmoothMetric M) (R c b V₀ : ℝ) (property : ℝ → (M → Space) → Prop) : Prop :=
  ∀ N : ℕ, ∃ η C Cv : ℝ, 0 < η ∧ 0 ≤ C ∧ 0 ≤ Cv ∧
      ∀ z : ℝ, 0 < z → z < η → ∃ F : M → Space,
        ContMDiff planeModel spaceModel ∞ F ∧ property z F ∧
        A.WeightedBound 1 0 V₀ F ∧ A.WeightedBound z 442 Cv F ∧
        A.ShiftedBound 2 440 z (Cv/z^2) F ∧
        A.TensorWeightedBound 1 440 (C*z^(N+1)) (inducedTensor F-g.inner) ∧
        ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
          ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
          c ≤ NormalFrame.gramDet
            (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
            (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
          b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖
theorem exact_metric_with_property (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c b V₀ : ℝ) (hc : 0 < c) (hb : 0 < b) (hV₀ : 0 ≤ V₀)
    (property : ℝ → (M → Space) → Prop)
    (hfamily : A.GeometricFastFamilyWithProperty g R c b V₀ property) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ζ : ℝ, 0 < ζ → ∀ K : ℝ, 0 < K →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F ∧ property z F ∧ IsSmoothIsometricImmersion M g G ∧
      A.WeightedBound 1 2 (z^8/K) (G-F) ∧
      (∀ i, WeightedEstimates.WeightedBound univ (z^2) 3 B
        (spaceCoordinates ∘ A.vectorPlaneRead i F)) ∧
      ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ := by
  obtain ⟨B,hB,hreads⟩ := A.uniform_rescaled_read_bound V₀ hV₀
  refine ⟨B,hB,?_⟩
  intro ζ hζ
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hprep⟩ :=
    A.anchored_prepared_correction g houter R c B b hc (zero_le_one.trans hB) hb
  let P : ℝ → ℝ := fun x => x^2
  have hP : HasPolynomialBound P := polynomialBound_id.pow 2
  obtain ⟨Budget,EpsInv,hBudget,hEpsInv,hdata⟩ := hprep P P hP hP
  obtain ⟨ν,hν,N,hinit⟩ := ExactCorrection.polynomial_prepared_initialization EpsInv hEpsInv
  obtain ⟨ηf,C,Cv,hηf,hC,hCv,hf⟩ := hfamily N
  obtain ⟨Dg,hDg,hg⟩ := A.exists_bundle_bound A.tensorTriv A.tensorTriv_domain 440 g.contMDiff
  let H := max C Cv
  have hH : 0 ≤ H := hC.trans (le_max_left _ _)
  have hCH : C ≤ H := le_max_left _ _
  have hCvH : Cv ≤ H := le_max_right _ _
  obtain ⟨ηr,hηr,hηr1,hr⟩ := hreads Cv hCv
  obtain ⟨ηb,hηb,_,hbase⟩ := ExactCorrection.positive_power_threshold Cv 2 1 (by norm_num) zero_lt_one
  intro K hK
  obtain ⟨ηi,hηi,hηi1,hi⟩ := hinit H Dg (a/16) D K hH hDg (by positivity) hD hK
  let η := min z₀ (min ηf (min ηr (min ηb (min ηi ζ))))
  have hη : 0 < η := lt_min hz₀ (lt_min hηf (lt_min hηr (lt_min hηb (lt_min hηi hζ))))
  let z := η/2
  have hz : 0 < z := half_pos hη
  have hzη : z < η := half_lt_self hη
  have hzz₀ : z < z₀ := hzη.trans_le (min_le_left _ _)
  have hzf : z < ηf := hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzr : z < ηr := hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzb : z < ηb := hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hziζ : z < min ηi ζ := hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hzi := hziζ.trans_le (min_le_left _ _)
  have hzζ := hziζ.trans_le (min_le_right _ _)
  have hz1 : z ≤ 1 := hzz₀.le.trans hz₀1
  have hzsq : z^2 ≤ z := by simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by norm_num : 1 ≤ 2)
  obtain ⟨F,hF,hproperty,hFzero,hFwb,hFshift,herr,hgeom⟩ := hf z hz hzf
  have hFread := hr z hz hzr F hF hFzero (fun i => (hFwb i).mono_order (by omega))
  have hsmall : Cv*z^2 ≤ 1 := by
    simpa only [Real.rpow_ofNat] using (hbase z hz hzb).le
  have hFbase : A.ShiftedBound 2 0 1 (P ((z^2)⁻¹)) F := by
    intro i j hj x
    have hj0 : j-2 = 0 := by omega
    have hh := hFshift i j (by omega) x
    simp only [hj0,pow_zero,one_mul] at hh ⊢
    apply hh.trans
    change Cv/z^2 ≤ ((z^2)⁻¹)^2
    apply (div_le_iff₀ (pow_pos hz 2)).mpr
    have heq : ((z^2)⁻¹)^2*z^2 = 1/z^2 := by field_simp
    rw [heq]
    exact (le_div_iff₀ (pow_pos hz 2)).mpr hsmall
  obtain ⟨p,hpa,hprho,hpbudget,hpWish,hpε⟩ := hdata (z^2) (pow_pos hz 2)
    (hzsq.trans hzz₀.le)
    F hF hFread hgeom hFbase
  have hρ : p.ρ = z^8/D := by rw [hprho]; congr 1; ring
  have hbudget : 1/z^4 ≤ p.budget := by
    have hPval : P ((z^2)⁻¹) = 1/z^4 := by dsimp [P]; field_simp
    rw [hPval] at hpWish
    linarith [p.budget_pos]
  obtain ⟨htz,ht32,htε,hMB,hHB,hnear,herror,hcontrol⟩ := hi z hz hzi
  have ht : 0 < z^ν := Real.rpow_pos_of_pos hz _
  have ht1 : z^ν ≤ 1 := by linarith
  have hmap : A.ShiftedBound 2 440 z (H/z^2) F := by
    intro i j hj x
    exact (hFshift i j hj x).trans (div_le_div_of_nonneg_right hCvH (sq_nonneg z))
  have hmap0 : A.ShiftedBound 2 0 1 (H/z^2) F := by
    intro i j hj x
    have hj0 : j-2 = 0 := by omega
    simpa only [hj0,pow_zero,one_mul] using hmap i j (by omega) x
  have hmetric0 : A.TensorWeightedBound 1 0 Dg g.inner := fun i => (hg i).mono_order (by omega)
  have herror' : A.TensorWeightedBound (z^ν) 440 (((z^ν)^(10 : ℝ))^2*(a/16))
      (inducedTensor F-g.inner) := by
    intro i
    apply ((herr i).shrink_scale ht.le ht1).mono_const
    exact (mul_le_mul_of_nonneg_right hCH (pow_nonneg hz.le _)).trans herror
  obtain ⟨seed,hseed⟩ := p.initial_stage_of_scaled_bounds hF ht ht32
    (htε _ (p.ε_pos 0) hpε) hz htz (by positivity) (by positivity) hDg (by positivity)
    hmap0 hmap hmetric0 hg herror' (hMB.trans hbudget) (hHB.trans hbudget)
    (by rwa [hρ]) (by rw [hpa]; linarith)
  obtain ⟨G,hG,hclose⟩ := p.exact_correction_initial_displacement hF ht ht32
    (by positivity) hmap0 seed hseed
  rw [hρ] at hclose
  exact ⟨z,hz,hzζ,hz1,F,G,hF,hproperty,hG,(fun i => (hclose i).mono_const hcontrol),hFread,hgeom⟩
theorem exact_metric_from_fast_family (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c b V₀ : ℝ) (hc : 0 < c) (hb : 0 < b) (hV₀ : 0 ≤ V₀)
    (hfamily : A.GeometricFastFamily g R c b V₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ζ : ℝ, 0 < ζ → ∀ K : ℝ, 0 < K →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F ∧ IsSmoothIsometricImmersion M g G ∧
      A.WeightedBound 1 2 (z^8/K) (G-F) ∧
      (∀ i, WeightedEstimates.WeightedBound univ (z^2) 3 B
        (spaceCoordinates ∘ A.vectorPlaneRead i F)) ∧
      ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
        ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i F) x).2 ∧
        b ≤ ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x‖ := by
  have hdecorated : A.GeometricFastFamilyWithProperty g R c b V₀ (fun _ _ => True) := by
    intro N
    obtain ⟨η,C,Cv,hη,hC,hCv,hf⟩ := hfamily N
    refine ⟨η,C,Cv,hη,hC,hCv,?_⟩
    intro z hz hzη
    obtain ⟨F,hF,hFzero,hFwb,hFshift,herr,hgeom⟩ := hf z hz hzη
    exact ⟨F,hF,trivial,hFzero,hFwb,hFshift,herr,hgeom⟩
  obtain ⟨B,hB,hall⟩ := A.exact_metric_with_property g houter R c b V₀ hc hb hV₀
    (fun _ _ => True) hdecorated
  refine ⟨B,hB,?_⟩
  intro ζ hζ K hK
  obtain ⟨z,hz,hzζ,hz1,F,G,hF,_,hG,hclose,hread,hgeom⟩ := hall ζ hζ K hK
  exact ⟨z,hz,hzζ,hz1,F,G,hF,hG,hclose,hread,hgeom⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates PhaseGeometry
theorem uniform_fast_normal_margin (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ η →
    ∀ F G : RField 4, ContDiff ℝ ∞ F → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s 3 A F → ∀ x : Base,
      ‖firstJetPair F x‖ ≤ R →
      c ≤ NormalFrame.gramDet (firstJetPair F x).1 (firstJetPair F x).2 →
      b ≤ ‖realSecondTensor F x‖ →
      ‖firstJetPair F x-firstJetPair G x‖ ≤ s^4 →
      ‖secondJetTriple F x-secondJetTriple G x‖ ≤ s^4 →
      Function.Injective (fderiv ℝ G x) ∧ b/2 ≤ ‖realSecondTensor G x‖ := by
  obtain ⟨ηn,C,hηn,hC,hn⟩ := secondTensor_z4_stability R c A hc hA
  obtain ⟨ηg,hηg,_,hg⟩ := uniform_gram_neighborhood R c hc
  let η := min 1 (min ηn (min ηg (b/(2*(C+1)))))
  have hη : 0 < η := lt_min zero_lt_one (lt_min hηn (lt_min hηg (by positivity)))
  refine ⟨η,hη,min_le_left _ _,?_⟩
  intro s hs hsη F G hF hFb x hR hcF hbF hdiff hsecond
  have hs1 : s ≤ 1 := hsη.trans (min_le_left _ _)
  have hs4 : s^4 ≤ s := by simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs1 (by norm_num : 1 ≤ 4)
  have hs2 : s^2 ≤ s := by simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs1 (by norm_num : 1 ≤ 2)
  have hsn : s^4 ≤ ηn := hs4.trans (hsη.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsg : s^4 ≤ ηg := hs4.trans (hsη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hsb : s ≤ b/(2*(C+1)) := hsη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : C*s^2 ≤ b/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp hsb
    nlinarith [mul_le_mul_of_nonneg_left hs2 hC]
  have hnormjet := (coordinate_jets_variation isOpen_univ (convex_univ : Convex ℝ (univ : Set Base))
    hF.contDiffOn hs hA hFb (mem_univ x) (mem_univ x)).2.1
  have hbound := hn s hs hs1 hsn F G x hR hcF hdiff hnormjet hsecond
  have hgram := (hg _ _ hR hcF (hdiff.trans hsg)).2
  refine ⟨injective_of_gramDet_ne_zero _ ((half_pos hc).trans_le hgram).ne',?_⟩
  have hh := norm_sub_norm_le (realSecondTensor F x) (realSecondTensor G x)
  linarith [hbound.trans hsmall]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes JetPolynomial JetPolynomial.Perturbation
local instance exactGeometricFastFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactGeometricFastFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance exactGeometricFastDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance exactGeometricFastDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance exactGeometricFastSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance exactGeometricFastSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exact_geometric_metric_with_property [T2Space M] (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c b V₀ : ℝ) (hc : 0 < c) (hb : 0 < b) (hV₀ : 0 ≤ V₀)
    (property : ℝ → (M → Space) → Prop)
    (hfamily : A.GeometricFastFamilyWithProperty g R c b V₀ property)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ F G : M → Space,
      ContMDiff planeModel spaceModel ∞ F ∧ property z F ∧
      IsSmoothIsometricImmersion M g G ∧ Nonempty (MetricGoodPhaseData g G) ∧
      A.WeightedBound 1 2 (z^8) (G-F) := by
  obtain ⟨B,hB,hall⟩ := A.exact_metric_with_property g houter R c b V₀ hc hb hV₀ property hfamily
  obtain ⟨η,hη,hη1,hnormal⟩ := uniform_fast_normal_margin R c B b hc (zero_le_one.trans hB) hb
  obtain ⟨D,hD,hball⟩ := A.readJetBall_radius
  obtain ⟨z,hz,hzcap,hz1,F,G,hF,hproperty,hG,hclose,hread,hgeom⟩ :=
    hall (min η ζ) (lt_min hη hζ) D (zero_lt_one.trans_le hD)
  have hzη := hzcap.trans_le (min_le_left _ _)
  have hzζ := hzcap.trans_le (min_le_right _ _)
  have hclose' : A.WeightedBound 1 2 ((z^2)^4/D) (G-F) := by
    convert hclose using 1; ring
  have hjet := hball (z^2) F G hF hG.1 hclose'
  have hsη : z^2 ≤ η := (show z^2 ≤ z from by
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by norm_num : 1 ≤ 2)).trans hzη.le
  have hlocal := fun i x hx => hnormal (z^2) (pow_pos hz 2) hsη
    (spaceCoordinates ∘ A.vectorPlaneRead i F) (spaceCoordinates ∘ A.vectorPlaneRead i G)
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)) (hread i) x
    (hgeom i x hx).1 (hgeom i x hx).2.1 (hgeom i x hx).2.2
    (hjet.2 i x hx).1 (hjet.2 i x hx).2
  have hgeometry := A.geometry_of_chartwise_good hG.1 houter (by
    intro p
    obtain ⟨i,hi⟩ : ∃ i : A.centers, A.weight i p ≠ 0 := by
      by_contra! hz
      have hh := A.partition p
      simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hh
      norm_num at hh
    have hp : p ∈ tsupport (A.weight i) := subset_tsupport _ hi
    have hx : planeCoordinateIsometry (chart (i : M) p) ∈
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
      ⟨chart (i : M) p,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨hI,hN⟩ := hlocal i _ hx
    have hNZ : realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i G)
        (planeCoordinateIsometry (chart (i : M) p)) ≠ 0 :=
      norm_pos_iff.mp ((half_pos hb).trans_le hN)
    obtain ⟨ξ,Q,_,_,hgood,_⟩ := PhaseGeometry.positive_good_phase_data hNZ
      (H₀ := ![(1:ℝ),0,1]) (by simp) (by simp)
    exact ⟨i,hp,hI,ξ 0,hgood 0⟩)
  refine ⟨z,hz,hzζ,hz1,F,G,hF,hproperty,hG,
    MetricGoodPhaseData.nonempty g hG.1 hgeometry.1 hgeometry.2,?_⟩
  intro i
  apply (hclose i).mono_const
  apply (div_le_iff₀ (zero_lt_one.trans_le hD)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hD (pow_nonneg hz.le 8)]
theorem exact_geometric_metric_from_fast_family [T2Space M] (g : SmoothMetric M)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (R c b V₀ : ℝ) (hc : 0 < c) (hb : 0 < b) (hV₀ : 0 ≤ V₀)
    (hfamily : A.GeometricFastFamily g R c b V₀) :
    ∃ G : M → Space, IsSmoothIsometricImmersion M g G ∧ Nonempty (MetricGoodPhaseData g G) := by
  have hdecorated : A.GeometricFastFamilyWithProperty g R c b V₀ (fun _ _ => True) := by
    intro N
    obtain ⟨η,C,Cv,hη,hC,hCv,hf⟩ := hfamily N
    refine ⟨η,C,Cv,hη,hC,hCv,?_⟩
    intro z hz hzη
    obtain ⟨F,hF,hFzero,hFwb,hFshift,herr,hgeom⟩ := hf z hz hzη
    exact ⟨F,hF,trivial,hFzero,hFwb,hFshift,herr,hgeom⟩
  obtain ⟨z,hz,hz1,_,F,G,hF,_,hG,hgeometry,_⟩ := A.exact_geometric_metric_with_property
    g houter R c b V₀ hc hb hV₀ (fun _ _ => True) hdecorated 1 zero_lt_one
  exact ⟨G,hG,hgeometry⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def boundaryPreferredPairing : Set (BoundaryProfile × Base) :=
  {a | a.1 ∈ regularBoundaryProfiles ∧ 0 < boundaryJetSecond a.1 a.2 a.2 ⬝ᵥ profilePreferred a.1}
lemma isOpen_boundaryPreferredPairing : IsOpen boundaryPreferredPairing := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hr : ContinuousAt (fun b : BoundaryProfile × Base => b.1) a := continuous_fst.continuousAt
  have hp := (continuousAt_boundaryJetSecond a.2 a.2 ha.1.1).comp
    (f := fun b : BoundaryProfile × Base => (b.1,b.2,b.2)) (x := a)
    (by fun_prop : ContinuousAt (fun b : BoundaryProfile × Base => (b.1,b.2,b.2)) a)
  have hn := (contDiffAt_profilePreferred ha.1).continuousAt.comp hr
  have hdot : Continuous (fun p : Vec × Vec => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    fun_prop
  have hh := hdot.continuousAt.comp (f := fun b : BoundaryProfile × Base =>
    (boundaryJetSecond b.1 b.2 b.2,profilePreferred b.1)) (x := a) (hp.prodMk hn)
  exact (hr.eventually (isOpen_regularBoundaryProfiles.mem_nhds ha.1)).and
    (hh.eventually (isOpen_Ioi.mem_nhds ha.2))
lemma profilePreferred_real (F : RField 4) (z : ℝ) (p : Base) :
    profilePreferred (realBoundaryProfile F z p) = normalize (realSecondForm F dy dy p) := rfl
lemma compact_actual_preferred_pairing {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : X → Base} {v : X → Base}
    (hp : Continuous p) (hv : Continuous v)
    (hD : ∀ x, NormalFrame.gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)) ≠ 0)
    (hB : ∀ x, realSecondForm F dy dy (p x) ≠ 0)
    (hpos : ∀ x, 0 < realSecondForm F (v x) (v x) (p x) ⬝ᵥ normalize (realSecondForm F dy dy (p x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ G : RField 4, ContDiff ℝ ∞ G →
      ‖realBoundaryProfile G 1 (p x)-realBoundaryProfile F 1 (p x)‖ < δ →
      ∀ z : ℝ, 0 < realSecondForm G (v x) (v x) (p x) ⬝ᵥ profilePreferred (realBoundaryProfile G z (p x)) := by
  let f := fun x => (realBoundaryProfile F 1 (p x),v x)
  have hf : Continuous f := ((realBoundaryProfile_smooth hF 1).continuous.comp hp).prodMk hv
  have hmem (x : X) : f x ∈ boundaryPreferredPairing := by
    refine ⟨realBoundaryProfile_regular 1 (hD x) (hB x),?_⟩
    simpa only [f,boundaryJetSecond_actual hF,profilePreferred_real] using hpos x
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range hf).exists_cthickening_subset_open
    isOpen_boundaryPreferredPairing (by rintro _ ⟨x,rfl⟩; exact hmem x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hclose z
  have hm : (realBoundaryProfile G 1 (p x),v x) ∈ boundaryPreferredPairing := by
    apply hsub
    apply Metric.thickening_subset_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f x,mem_range_self x,?_⟩
    change dist (realBoundaryProfile G 1 (p x),v x) (realBoundaryProfile F 1 (p x),v x) < δ
    rwa [dist_prod_same_right,dist_eq_norm]
  simpa only [boundaryJetSecond_actual hG,profilePreferred_real] using hm.2
theorem compact_actual_boundary_matching {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {p : X → Base} {v : X → Base} {n : X → Vec}
    (hp : Continuous p) (hv : Continuous v) (hn : Continuous n)
    (hD : ∀ x, NormalFrame.gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)) ≠ 0)
    (hB : ∀ x, realSecondForm F dy dy (p x) ≠ 0)
    (havoid : ∀ x, n x ≠ -normalize (realSecondForm F dy dy (p x)))
    (hpos : ∀ x, 0 < realSecondForm F (v x) (v x) (p x) ⬝ᵥ n x)
    (κ : X → ℝ)
    (hGauss : ∀ x, coordinateGauss (realMetric F dx dx) (realMetric F dx dy)
      (realMetric F dy dy) (p x) = κ x * NormalFrame.gramDet (coordDeriv dx F (p x)) (coordDeriv dy F (p x)))
    (hQ : ∀ x, 0 < orderedCrossing F dy (v x) (p x) (κ x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ m : Vec,
      ‖realBoundaryProfile G 1 (p x)-realBoundaryProfile F 1 (p x)‖ < δ →
      ‖m-n x‖ < δ → ∀ z : ℝ,
      realSecondForm G dy dy (p x) ≠ 0 ∧
      m ≠ -profilePreferred (realBoundaryProfile G z (p x)) ∧
      0 < realSecondForm G (v x) (v x) (p x) ⬝ᵥ m ∧
      0 < realSecondForm G (v x) (v x) (p x) ⬝ᵥ profilePreferred (realBoundaryProfile G z (p x)) := by
  obtain ⟨δa,hδa,ha⟩ := compact_actual_exterior_avoidance hF hp hn continuous_const hD hB havoid
  obtain ⟨δp,hδp,hpair⟩ := compact_actual_exterior_pairing hF hp hn hv hD hpos
  obtain ⟨δn,hδn,hpref⟩ := compact_actual_preferred_pairing hF hp hv hD hB
    (fun x => orderedCrossing_pos_pure_pairing hF (p x) dy (v x) (κ x) (hD x) (hB x) (hGauss x) (hQ x))
  let δ := min δa (min δp δn)
  have hδa' : δ ≤ δa := min_le_left _ _
  have hδp' : δ ≤ δp := (min_le_right _ _).trans (min_le_left _ _)
  have hδn' : δ ≤ δn := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min hδa (lt_min hδp hδn),?_⟩
  intro x G hG m hGclose hm z
  obtain ⟨hB',hanti⟩ := ha x G hG m (hGclose.trans_le hδa') (hm.trans_le hδa')
  exact ⟨hB',by simpa only [profilePreferred_real] using hanti,
    hpair x G hG m (hGclose.trans_le hδp') (hm.trans_le hδp'),
    hpref x G hG (hGclose.trans_le hδn') z⟩
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes GeometryPreservation VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_surface_boundary_matching
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (i : A.centers) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {C : Set M} (hC : IsCompact C)
    (hCs : C ⊆ ((chart (i : M)).trans e).source)
    (hw : ∀ p ∈ C, A.weight i p ≠ 0)
    (v : SmallModes.Base → SmallModes.Base) (hv : Continuous v)
    (hB : ∀ p ∈ C, realSecondForm (A.phaseRealChartMap i e.symm F) dy dy
      (baseEquiv (e (chart (i : M) p))) ≠ 0)
    (havoid : ∀ p ∈ C, spaceCoordinates (n.vector p) ≠
      -normalize (realSecondForm (A.phaseRealChartMap i e.symm F) dy dy
        (baseEquiv (e (chart (i : M) p)))))
    (hpositive : ∀ p ∈ C,
      let q := baseEquiv (e (chart (i : M) p))
      0 < realSecondForm (A.phaseRealChartMap i e.symm F) (v q) (v q) q ⬝ᵥ
        spaceCoordinates (n.vector p))
    (hcross : ∀ p ∈ C,
      let q := baseEquiv (e (chart (i : M) p))
      let H := A.phaseRealChartMap i e.symm F
      0 < orderedCrossing H dy (v q) q
        (coordinateGaussianCurvature (realMetric H dx dx) (realMetric H dx dy) (realMetric H dy dy) q)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ContMDiff planeModel spaceModel ∞ W → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b+c < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 c (W-V) →
      ∀ O : Set M, (∀ y ∈ O, V =ᶠ[𝓝 y] G) → ∀ p ∈ C ∩ closure O, ∀ z : ℝ,
      let q := baseEquiv (e (chart (i : M) p))
      let H := A.phaseRealChartMap i e.symm W
      0 < realSecondForm H (v q) (v q) q ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField W n.vector p) ∧
      0 < realSecondForm H (v q) (v q) q ⬝ᵥ profilePreferred (realBoundaryProfile H z q) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let Q : C → JetPolynomial.Base := fun p => e (chart (i : M) p)
  have hQ : Continuous Q := ((chart (i : M)).trans e).continuousOn.comp_continuous
    continuous_subtype_val (fun p => hCs p.property)
  have hK : IsCompact (Set.range Q) := isCompact_range hQ
  obtain ⟨S,hS,hKS,hSc,_⟩ := CollarVelocity.compact_open_thickening hK isOpen_univ (subset_univ _)
  have hD (p : C) := A.phase_gram_at_source i e he hi hF (hCs p.property) (hw p p.property)
  let H := A.phaseRealChartMap i e.symm F
  let κ : C → ℝ := fun p => coordinateGaussianCurvature (realMetric H dx dx)
    (realMetric H dx dy) (realMetric H dy dy) (baseEquiv (Q p))
  obtain ⟨δ,hδ,hstab⟩ := compact_actual_boundary_matching (A.phaseRealChartMap_smooth i hi hF.1)
    (baseEquiv.continuous.comp hQ) (hv.comp (baseEquiv.continuous.comp hQ))
    (spaceCoordinates.continuous.comp (n.smooth.continuous.comp continuous_subtype_val))
    hD (fun p : C => hB p p.property) (fun p : C => havoid p p.property)
    (fun p : C => hpositive p p.property) κ
    (fun p => coordinateGauss_eq_curvature_mul H _ (hD p))
    (fun p : C => hcross p p.property)
  obtain ⟨ρ,hρ,hcontrol⟩ := A.cross_phase_exterior_control A hF.1
    (IsSmoothIsometricImmersion.mfderiv_injective hF) n houter i hi hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hp z
  let P := phaseExteriorDomain (i : M) e O
  have hP := phaseExteriorDomain_properties (i : M) e O
  obtain ⟨_,hn,hj⟩ := hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P
    (fun y hy => (hP y hy).1) (fun y hy => (hP y hy).2) hext p hp.2
    (Q ⟨p,hp.1⟩) ⟨phaseExteriorDomain_closure (i : M) e O (hCs hp.1) hp.2,
      hKS (mem_range_self (⟨p,hp.1⟩ : C))⟩
  have hh := hstab (⟨p,hp.1⟩ : C) _ (A.phaseRealChartMap_smooth i hi hW) _ hj hn z
  exact ⟨hh.2.2.1,hh.2.2.2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates NormalFrame VelocityFrame
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem crossing_safe_phase_normal_gluing (i : A.centers) {F n : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (surfaceDifferential F p))
    (hn : ContMDiff planeModel spaceModel ∞ n)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hD : IsOpen D)
    (E : Set M) (hE : E.Finite) (hEf : Disjoint E (frontier D))
    {U₀ : Set SmallModes.Base} (hU₀ : IsOpen U₀) {ν : SmallModes.Base → Vec}
    (hν : ContDiffOn ℝ ∞ ν U₀) (hunit : ∀ x ∈ U₀, ν x ⬝ᵥ ν x = 1)
    (hnormal : ∀ x ∈ U₀, ∀ v : SmallModes.Base,
      SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm F) x ⬝ᵥ ν x = 0)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDU : MapsTo (fun p => baseEquiv (e (chart (i : M) p))) (closure D) U₀)
    (hDw : ∀ p ∈ closure D, A.weight i p ≠ 0)
    (hproj : ∀ p ∉ D, A.projectedNormalField F n p ≠ 0)
    (hanti : ∀ p ∈ frontier D, spaceCoordinates (A.unitProjectedNormalField F n p) ≠
      -ν (baseEquiv (e (chart (i : M) p))))
    (C : κ → Set M) (hC : ∀ k, IsClosed (C k)) (B : κ → M → Vec)
    (hB : ∀ k, Continuous (B k))
    (hin : ∀ k p, p ∈ C k → p ∈ D →
      ν (baseEquiv (e (chart (i : M) p))) ≠ -normalize (B k p))
    (hout : ∀ k p, p ∈ C k → p ∉ closure D →
      spaceCoordinates (A.unitProjectedNormalField F n p) ≠ -normalize (B k p))
    (hpair : ∀ k p, p ∈ C k → p ∈ frontier D →
      0 < B k p ⬝ᵥ ν (baseEquiv (e (chart (i : M) p))) ∧
      0 < B k p ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField F n p)) :
    ∃ N : PreferredNormal F,
      (∀ k p, p ∈ C k → spaceCoordinates (N.vector p) ≠ -normalize (B k p)) ∧
      ∀ p ∈ E, (p ∈ D → N.vector p = A.phaseNormalLift i e ν p) ∧
        (p ∉ D → N.vector p = A.unitProjectedNormalField F n p) := by
  have hf : frontier D ⊆ Eᶜ := fun p hp he => Set.disjoint_left.mp hEf he hp
  obtain ⟨W,hW,_,hWE,N,hNa,hNb,havoid⟩ := A.phase_disk_normal_gluing_within i hF hI
    hn houter e he hi Eᶜ hE.isClosed.isOpen_compl hD hf hU₀ hν hunit hnormal
    hDs hDe hDU hDw hproj hanti C hC B hB hin hout hpair
  refine ⟨N,havoid,?_⟩
  intro p hp
  have hpW : p ∉ W := fun hw => hWE hw hp
  refine ⟨fun hpD => hNa p ⟨hpD,hpW⟩,?_⟩
  intro hpD
  have hpc : p ∉ closure D := by
    intro hpc
    have hpf : p ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hpc,hpD⟩
    exact Set.disjoint_left.mp hEf hp hpf
  exact hNb p ⟨hpc,hpW⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes NormalFrame VelocityFrame
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem finite_curve_disk_normal
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (curves : κ → PhaseBoundaryCurve B)
    (hold : ∀ k p, p ∈ (curves k).carrier → (curves k).second F p ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize ((curves k).second F p))
    (i : A.centers) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hD : IsOpen D) (hDr : interior (closure D) = D)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDw : ∀ p ∈ closure D, A.weight i p ≠ 0)
    (E : Set M) (hE : E.Finite) (hEf : Disjoint E (frontier D)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ∀ h : SmoothMetric M, IsSmoothIsometricImmersion M h W →
      ∀ b d : ℝ, 0 ≤ b → 0 ≤ d → b+d < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 d (W-V) →
      (∀ p ∉ closure D, V =ᶠ[𝓝 p] G) →
      ∀ U₀ : Set SmallModes.Base, IsOpen U₀ → ∀ ν : SmallModes.Base → Vec,
      ContDiffOn ℝ ∞ ν U₀ →
      (∀ x ∈ U₀, ν x ⬝ᵥ ν x = 1) →
      (∀ x ∈ U₀, ∀ v : SmallModes.Base,
        SmallModes.coordDeriv v (A.phaseRealChartMap i e.symm W) x ⬝ᵥ ν x = 0) →
      MapsTo (fun p => baseEquiv (e (chart (i : M) p))) (closure D) U₀ →
      (∀ p ∈ frontier D, spaceCoordinates (A.unitProjectedNormalField W n.vector p) ≠
        -ν (baseEquiv (e (chart (i : M) p)))) →
      (∀ k p, p ∈ (curves k).carrier → p ∈ D →
        (curves k).second W p ≠ 0 ∧
        ν (baseEquiv (e (chart (i : M) p))) ≠ -normalize ((curves k).second W p)) →
      (∀ k p, p ∈ (curves k).carrier → p ∈ frontier D →
        0 < (curves k).second W p ⬝ᵥ ν (baseEquiv (e (chart (i : M) p))) ∧
        0 < (curves k).second W p ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField W n.vector p)) →
      ∃ N : PreferredNormal W,
        (∀ k p, p ∈ (curves k).carrier → (curves k).second W p ≠ 0 ∧
          spaceCoordinates (N.vector p) ≠ -normalize ((curves k).second W p)) ∧
        ∀ p ∈ E, (p ∈ D → N.vector p = A.phaseNormalLift i e ν p) ∧
          (p ∉ D → N.vector p = A.unitProjectedNormalField W n.vector p) := by
  classical
  choose r hr hpres using fun k => (curves k).exterior_preservation A hF n houter
    (fun p hp => (hold k p hp).1) (fun p hp => (hold k p hp).2)
  obtain ⟨s,hs,_,hsr⟩ := finite_positive_threshold r hr
  obtain ⟨t,ht,hproj⟩ := A.exterior_projected_normal_close_closure hF.1 n.smooth n.unit n.normal
    (fun j p hp => A.planeRead_gram_of_immersion hF.1
      (IsSmoothIsometricImmersion.mfderiv_injective hF) houter j hp) zero_lt_one
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro G V W hG hV h hW b d hb hd hbd hGF hWV hext U₀ hU₀ ν hν hunit hnormal hDU hanti hin hpair
  have hclosure (p : M) (hp : p ∉ D) : p ∈ closure (closure D)ᶜ := by
    rwa [closure_compl,hDr]
  have hcurve (k : κ) (p : M) (hp : p ∈ (curves k).carrier) (hpD : p ∉ D) :=
    hpres k G V W hG hV hW.1 b d hb hd
      ((hbd.trans_le (min_le_left _ _)).trans_le (hsr k)) hGF hWV (closure D)ᶜ
      hext p ⟨hp,hclosure p hpD⟩
  have hpn (p : M) (hpD : p ∉ D) : A.projectedNormalField W n.vector p ≠ 0 :=
    (hproj G V W hG hV hW.1 b d hb hd (hbd.trans_le (min_le_right _ _)) hGF hWV
      (closure D)ᶜ hext p (hclosure p hpD)).1
  obtain ⟨N,havoid,hmatch⟩ := A.crossing_safe_phase_normal_gluing i hW.1
    (IsSmoothIsometricImmersion.mfderiv_injective hW) n.smooth houter e he hi hD E hE hEf
    hU₀ hν hunit hnormal hDs hDe hDU hDw hpn hanti
    (fun k => (curves k).carrier) (fun k => (curves k).compact.isClosed)
    (fun k => (curves k).second W) (fun k => ((curves k).second_smooth hW).continuous)
    (fun k p hp hpD => (hin k p hp hpD).2)
    (fun k p hp hpD => (hcurve k p hp (fun hpd => hpD (subset_closure hpd))).2.2) hpair
  refine ⟨N,?_,hmatch⟩
  intro k p hp
  refine ⟨?_,havoid k p hp⟩
  by_cases hpD : p ∈ D
  · exact (hin k p hp hpD).1
  · exact (hcurve k p hp hpD).2.1
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes NormalFrame VelocityFrame GeometryPreservation
variable {M κ : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem geometric_normal_extension
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (curves : κ → PhaseBoundaryCurve B)
    (hold : ∀ k p, p ∈ (curves k).carrier → (curves k).second F p ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize ((curves k).second F p))
    (i : A.centers) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {D : Set M} (hD : IsOpen D) (hDr : interior (closure D) = D)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDw : ∀ p ∈ closure D, A.weight i p ≠ 0)
    (E : Set M) (hE : E.Finite) (hEf : Disjoint E (frontier D))
    (v : κ → SmallModes.Base → SmallModes.Base) (hv : ∀ k, Continuous (v k))
    (hvector : ∀ k p, p ∈ (curves k).carrier → p ∈ closure D →
      v k (baseEquiv (e (chart (i : M) p))) =
        fderiv ℝ (surfacePhaseTransition ((curves k).index : M) (curves k).phase (i : M) e)
          ((curves k).coordinate p) dy)
    (hboundary : ∀ p ∈ frontier D,
      realSecondForm (A.phaseRealChartMap i e.symm F) dy dy
        (baseEquiv (e (chart (i : M) p))) ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize (realSecondForm (A.phaseRealChartMap i e.symm F)
        dy dy (baseEquiv (e (chart (i : M) p)))))
    (hpositive : ∀ k p, p ∈ (curves k).carrier → p ∈ frontier D →
      0 < (curves k).second F p ⬝ᵥ spaceCoordinates (n.vector p))
    (hcross : ∀ k p, p ∈ (curves k).carrier → p ∈ frontier D →
      let q := baseEquiv (e (chart (i : M) p))
      let H := A.phaseRealChartMap i e.symm F
      0 < orderedCrossing H dy (v k q) q
        (coordinateGaussianCurvature (realMetric H dx dx) (realMetric H dx dy) (realMetric H dy dy) q)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ∀ h : SmoothMetric M, IsSmoothIsometricImmersion M h W →
      ∀ b d : ℝ, 0 ≤ b → 0 ≤ d → b+d < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 d (W-V) →
      (∀ p ∉ closure D, V =ᶠ[𝓝 p] G) →
      ∀ z : ℝ, ∀ U₀ : Set SmallModes.Base, IsOpen U₀ → ∀ ν : SmallModes.Base → Vec,
      ContDiffOn ℝ ∞ ν U₀ →
      (∀ x ∈ U₀, ν x ⬝ᵥ ν x = 1) →
      (∀ x ∈ U₀, ∀ w : SmallModes.Base,
        SmallModes.coordDeriv w (A.phaseRealChartMap i e.symm W) x ⬝ᵥ ν x = 0) →
      MapsTo (fun p => baseEquiv (e (chart (i : M) p))) (closure D) U₀ →
      (∀ p ∈ frontier D, ν (baseEquiv (e (chart (i : M) p))) =
        profilePreferred (realBoundaryProfile (A.phaseRealChartMap i e.symm W) z
          (baseEquiv (e (chart (i : M) p))))) →
      (∀ k p, p ∈ (curves k).carrier → p ∈ D →
        let q := baseEquiv (e (chart (i : M) p))
        realSecondForm (A.phaseRealChartMap i e.symm W) (v k q) (v k q) q ≠ 0 ∧
        ν q ≠ -normalize (realSecondForm (A.phaseRealChartMap i e.symm W) (v k q) (v k q) q)) →
      ∃ N : PreferredNormal W,
        (∀ k p, p ∈ (curves k).carrier → (curves k).second W p ≠ 0 ∧
          spaceCoordinates (N.vector p) ≠ -normalize ((curves k).second W p)) ∧
        ∀ p ∈ E, (p ∈ D → N.vector p = A.phaseNormalLift i e ν p) ∧
          (p ∉ D → N.vector p = A.unitProjectedNormalField W n.vector p) := by
  classical
  have hsource : closure D ⊆ ((chart (i : M)).trans e).source :=
    fun p hp => ⟨hDs hp,hDe hp⟩
  have hread {h : SmoothMetric M} {W : M → Space} (hW : IsSmoothIsometricImmersion M h W)
      (k : κ) (p : M) (hp : p ∈ (curves k).carrier) (hpD : p ∈ closure D) :
      (curves k).second W p =
        realSecondForm (A.phaseRealChartMap i e.symm W)
          (v k (baseEquiv (e (chart (i : M) p))))
          (v k (baseEquiv (e (chart (i : M) p))))
          (baseEquiv (e (chart (i : M) p))) := by
    rw [(curves k).second_transition A i e he hi hW hp (hsource hpD) (hDw p hpD),
      hvector k p hp hpD]
  obtain ⟨r,hr,hglue⟩ := A.finite_curve_disk_normal B hF n houter curves hold i e he hi
    hD hDr hDs hDe hDw E hE hEf
  obtain ⟨a,ha,hanti⟩ := A.compact_surface_phase_exterior_preservation A hF n houter i e he hi
    (isClosed_frontier.isCompact) (fun p hp => hsource (frontier_subset_closure hp))
    (fun p hp => hDw p (frontier_subset_closure hp))
    (fun p hp => (hboundary p hp).1) (fun p hp => (hboundary p hp).2)
  have hpair (k : κ) := A.compact_surface_boundary_matching hF n houter i e he hi
    ((curves k).compact.inter_right isClosed_frontier)
    (fun p hp => hsource (frontier_subset_closure hp.2))
    (fun p hp => hDw p (frontier_subset_closure hp.2)) (v k) (hv k)
    (fun p hp => (hboundary p hp.2).1) (fun p hp => (hboundary p hp.2).2)
    (fun p hp => by dsimp only; rw [← hread hF k p hp.1 (frontier_subset_closure hp.2)]; exact hpositive k p hp.1 hp.2)
    (fun p hp => hcross k p hp.1 hp.2)
  choose t ht hpair' using hpair
  obtain ⟨s,hs,_,hst⟩ := finite_positive_threshold t ht
  refine ⟨min r (min a s),lt_min hr (lt_min ha hs),?_⟩
  intro G V W hG hV h hW b d hb hd hbd hGF hWV hext z U₀ hU₀ ν hν hunit hnormal hDU hcanonical hlocal
  have hbd_r := hbd.trans_le (min_le_left r (min a s))
  have hbd_a := hbd.trans_le ((min_le_right r (min a s)).trans (min_le_left a s))
  have hbd_s := hbd.trans_le ((min_le_right r (min a s)).trans (min_le_right a s))
  have hclosure (p : M) (hp : p ∈ frontier D) : p ∈ closure (closure D)ᶜ := by
    rw [closure_compl,hDr]
    exact hD.frontier_eq ▸ hp |>.2
  apply hglue G V W hG hV h hW b d hb hd hbd_r hGF hWV hext U₀ hU₀ ν hν hunit hnormal hDU
  · intro p hp
    rw [hcanonical p hp,profilePreferred_real]
    exact (hanti G V W hG hV hW.1 b d hb hd hbd_a hGF hWV (closure D)ᶜ hext p
      ⟨hp,hclosure p hp⟩).2.2
  · intro k p hp hpD
    rw [hread hW k p hp (subset_closure hpD)]
    exact hlocal k p hp hpD
  · intro k p hp hpD
    rw [hread hW k p hp (frontier_subset_closure hpD),hcanonical p hpD]
    have hh := hpair' k G V W hG hV hW.1 b d hb hd (hbd_s.trans_le (hst k))
      hGF hWV (closure D)ᶜ hext p ⟨⟨hp,hpD⟩,hclosure p hpD⟩ z
    exact ⟨hh.2,hh.1⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes
lemma closed_interval_turns {U K : Set Base} (hU : IsOpen U) (hKU : K ⊆ U)
    {α : Base × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (U ×ˢ univ))
    (hper : ∀ x ∈ U, Function.Periodic (fun t => α (x,t)) 1)
    {τ : Base → ℝ} {Λ : ℝ}
    (hturn : ∀ x ∈ K, ∀ t ∈ Ico (0 : ℝ) 1,
      deriv (fun s => α (x,s)) t = 0 ↔ t = 0 ∨ t = τ x)
    (hlarge : ∀ x ∈ K,
      Λ < fderiv ℝ (fun y => α (y,0)) x dy ∧
      Λ < fderiv ℝ (fun y => α (y,τ x)) x dy) :
    ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ α (x,t) (0,1) = 0 → Λ < fderiv ℝ α (x,t) (dy,0) := by
  intro x hx t ht hz
  have hxU := hKU hx
  have hs (t : ℝ) : fderiv ℝ (fun y => α (y,t)) x dy = fderiv ℝ α (x,t) (dy,0) :=
    fderiv_slice_first
      ((hα.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hxU,mem_univ t⟩)).differentiableAt (by simp)) dy
  rw [← hs]
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · have hd : deriv (fun s => α (x,s)) t = 0 := by
      rw [(LocalPeriodicCalculus.angle_hasDerivAt hU hα hxU t).deriv]
      exact hz
    rcases (hturn x hx t ⟨ht.1,ht1⟩).mp hd with rfl | rfl
    · exact (hlarge x hx).1
    · exact (hlarge x hx).2
  · have he : (fun y => α (y,1)) =ᶠ[𝓝 x] (fun y => α (y,0)) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      simpa only [zero_add] using hper y hy 0
    rw [he.fderiv_eq]
    exact (hlarge x hx).1
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry SurfaceJetCoordinates GeometryPreservation
theorem actual_supported_surface_loop_profiles {F n : Base → Vec} {a : Base → ℝ}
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
    ∃ sLo sHi D : ℝ, 0 < sLo ∧ 0 < sHi ∧ 0 ≤ D ∧
    ∀ H : ℝ, 0 ≤ H →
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
          ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
            let J := surfaceCircularProfile F a e₁ e₂ α (x,t)
            J ∈ regularBoundaryProfiles ∧
            sLo ≤ profileCoefficients J 0 ∧ profileCoefficients J 0 ≤ sHi ∧
            |profileCoefficients J 1| ≤ D ∧
            (profileCoefficients J 3 = 0 → H+2 < |profileCoefficients J 2|) := by
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hloop⟩ :=
    actual_supported_surface_loop_fixed_frame hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT haK hP hPK hlocal
  have hKΩ : CollarVelocity.jetSection F '' K ⊆ Ω := (image_mono hKT).trans hTΩ
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hthreshold⟩ :=
    compact_surface_circular_threshold hF ha hΩ hK hKΩ h₁ h₂ hframe
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hprofile⟩ := hthreshold H hH
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,τ,hturn,hlarge⟩ := hloop Λ
  refine ⟨Z,hTZ,e₁,e₂,h₁.mono hZΩ,h₂.mono hZΩ,
    (fun j hj => hframe j (hZΩ hj)),l,hamp,hzero,α,hα,hper,hvel,?_⟩
  have hKZ : CollarVelocity.jetSection F '' K ⊆ Z := (image_mono hKT).trans hTZ
  let W : Set Base := CollarVelocity.jetSection F ⁻¹' Z
  have hσ := CollarVelocity.jetSection_smooth hF
  have hW : IsOpen W := Z.isOpen.preimage hσ.continuous
  have hKW : K ⊆ W := fun x hx => hKZ (mem_image_of_mem _ hx)
  have hα' : ContDiffOn ℝ ∞ (fun z : Base × ℝ => α (CollarVelocity.jetSection F z.1,z.2))
      (W ×ˢ univ) :=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  have hturn' := closed_interval_turns hW hKW hα'
    (fun x hx => hper (CollarVelocity.jetSection F x) hx) hturn hlarge
  intro x hx t ht
  obtain ⟨hreg,hlo,hhi,hd,hN⟩ := hprofile Z hKZ hZΩ α hα x hx t
  refine ⟨hreg,hlo,hhi,hd,?_⟩
  intro hz
  apply hN
  apply hturn' x hx t ht
  exact (surfaceCircularProfile_turn_iff hΩ hframe α
    (hKΩ (mem_image_of_mem _ hx)) t).mp hz
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
public def lowJetPosition : LowJet →L[ℝ] Base :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (.inl i))
@[simp] lemma lowJetPosition_apply (J : LowJet) (i : Fin 2) :
    lowJetPosition J i = J (.inl i) := rfl
@[simp] lemma lowJetPosition_lowJet (G : Base → Space) (p : Base) :
    lowJetPosition (lowJet G p) = p := by
  ext i
  rfl
@[simp] lemma lowJetPosition_variationLowJet (H : Base → Space) (p : Base) :
    lowJetPosition (variationLowJet H p) = 0 := by
  ext i
  rfl
public def spatialAmplitude (a : Base → ℝ) : LowJet → ℝ := fun J => a (lowJetPosition J)
lemma spatialAmplitude_smooth {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (spatialAmplitude a) := ha.comp lowJetPosition.contDiff
@[simp] lemma spatialAmplitude_lowJet (a : Base → ℝ) (G : Base → Space) (p : Base) :
    spatialAmplitude a (lowJet G p) = a p := by
  simp only [spatialAmplitude,lowJetPosition_lowJet]
lemma spatialAmplitude_variation_zero {a : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (J : LowJet) (H : Base → Space) (p : Base) :
    fderiv ℝ (spatialAmplitude a) J (variationLowJet H p) = 0 := by
  change fderiv ℝ (a ∘ lowJetPosition) J (variationLowJet H p) = 0
  rw [fderiv_comp J (ha.differentiable (by simp) (lowJetPosition J))
    lowJetPosition.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,lowJetPosition_variationLowJet,map_zero]
end ClosedSurfaceR4.JetPolynomial
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
public def HasSpatialAmplitude (a : Base → ℝ) : Prop :=
  ∀ J ∈ O, l.amplitude J = a (lowJetPosition J)
lemma amplitude_at_lowJet {a : Base → ℝ} (ha : l.HasSpatialAmplitude a)
    (G : JetPolynomial.Base → JetPolynomial.Space) {p : JetPolynomial.Base}
    (hp : lowJet G p ∈ O) :
    l.amplitude (lowJet G p) = a p := by
  simpa only [lowJetPosition_lowJet] using ha (lowJet G p) hp
lemma amplitude_independent_of_map {a : Base → ℝ} (ha : l.HasSpatialAmplitude a)
    (G H : JetPolynomial.Base → JetPolynomial.Space) {p : JetPolynomial.Base}
    (hG : lowJet G p ∈ O) (hH : lowJet H p ∈ O) :
    l.amplitude (lowJet G p) = l.amplitude (lowJet H p) :=
  (l.amplitude_at_lowJet ha G hG).trans (l.amplitude_at_lowJet ha H hH).symm
public def withSpatialAmplitude (a : Base → ℝ) (ha : ContDiff ℝ ∞ a)
    (he : l.HasSpatialAmplitude a) : SurfaceVelocityFamily.Loop O where
  amplitude := spatialAmplitude a
  smoothAmplitude := (spatialAmplitude_smooth ha).contDiffOn
  velocity := l.velocity
  smoothVelocity := l.smoothVelocity
  periodic := l.periodic
  gram_ne := l.gram_ne
  nonzero J hJ := by
    rw [show spatialAmplitude a J = l.amplitude J from (he J hJ).symm]
    exact l.nonzero J hJ
  perpY := l.perpY
  perpC := l.perpC
  length J hJ t := by
    rw [show spatialAmplitude a J = l.amplitude J from (he J hJ).symm]
    exact l.length J hJ t
  mean := l.mean
@[simp] lemma withSpatialAmplitude_amplitude (a : Base → ℝ) (ha : ContDiff ℝ ∞ a)
    (he : l.HasSpatialAmplitude a) (J : LowJet) :
    (l.withSpatialAmplitude a ha he).amplitude J = a (lowJetPosition J) := rfl
lemma withSpatialAmplitude_fixed (a : Base → ℝ) (ha : ContDiff ℝ ∞ a)
    (he : l.HasSpatialAmplitude a) : (l.withSpatialAmplitude a ha he).HasSpatialAmplitude a :=
  fun _ _ => rfl
theorem meanMetric_eq_spatial_polynomial {a : Base → ℝ} (ha : l.HasSpatialAmplitude a)
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) (n : ℕ) (b c : Bool)
    (U : ℕ → Family S Euclidean)
    (hU : ∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i))
    (z : ℝ) {p : JetPolynomial.Base} (hp : p ∈ S) :
    MetricPolynomial.meanMetric (l.geometry G hG hGO) (coordinateVector 0) U n b c z p =
      inner ℝ
        (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
          (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
        (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
          (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) +
      (if b && c then a p^2 else 0) +
        Perturbation.eval (l.meanPolynomial n b c) z G (p,0) := by
  rw [l.meanMetric_eq_polynomial hG hGO n b c U hU z hp,
    l.amplitude_at_lowJet ha G (hGO hp)]
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial
variable {O : TopologicalSpace.Opens LowJet}
public def restrict (l : SurfaceVelocityFamily.Loop O) (V : TopologicalSpace.Opens LowJet)
    (hVO : (V : Set LowJet) ⊆ O) : SurfaceVelocityFamily.Loop V where
  amplitude := l.amplitude
  smoothAmplitude := l.smoothAmplitude.mono hVO
  velocity := l.velocity
  smoothVelocity := l.smoothVelocity.mono (Set.prod_mono hVO Subset.rfl)
  periodic J hJ := l.periodic J (hVO hJ)
  gram_ne J hJ := l.gram_ne J (hVO hJ)
  nonzero J hJ := l.nonzero J (hVO hJ)
  perpY J hJ := l.perpY J (hVO hJ)
  perpC J hJ := l.perpC J (hVO hJ)
  length J hJ := l.length J (hVO hJ)
  mean J hJ := l.mean J (hVO hJ)
lemma restrict_hasSpatialAmplitude (l : SurfaceVelocityFamily.Loop O)
    (V : TopologicalSpace.Opens LowJet) (hVO : (V : Set LowJet) ⊆ O)
    {a : Base → ℝ} (ha : l.HasSpatialAmplitude a) :
    (l.restrict V hVO).HasSpatialAmplitude a := fun J hJ => ha J (hVO hJ)
theorem restrict_zero_collar (l : SurfaceVelocityFamily.Loop O)
    {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    {Q W : Set LowJet} (hQ : Q ⊆ O) (hW : IsOpen W)
    (hQW : ∀ J ∈ Q, a (lowJetPosition J) = 0 → J ∈ W)
    (hzero : ∀ J ∈ W, a (lowJetPosition J) = 0 → ∀ t, l.velocity (J,t) = normal J) :
    ∃ V : TopologicalSpace.Opens LowJet, Q ⊆ V ∧ (V : Set LowJet) ⊆ O ∧
      ∃ l' : SurfaceVelocityFamily.Loop V, l'.HasSpatialAmplitude a ∧
        (l'.velocity = l.velocity) ∧
        ∀ J ∈ V, a (lowJetPosition J) = 0 → ∀ t, l'.velocity (J,t) = normal J := by
  let C : Set LowJet := {J | a (lowJetPosition J) ≠ 0} ∪ W
  have hC : IsOpen C := (isClosed_eq ((ha.comp lowJetPosition.contDiff).continuous)
    continuous_const).isOpen_compl.union hW
  let V : TopologicalSpace.Opens LowJet := ⟨(O : Set LowJet) ∩ C,O.isOpen.inter hC⟩
  have hVO : (V : Set LowJet) ⊆ O := inter_subset_left
  refine ⟨V,?_,hVO,l.restrict V hVO,l.restrict_hasSpatialAmplitude V hVO hamp,rfl,?_⟩
  · intro J hJ
    refine ⟨hQ hJ,?_⟩
    by_cases hz : a (lowJetPosition J) = 0
    · exact Or.inr (hQW J hJ hz)
    · exact Or.inl hz
  · intro J hJ hz t
    have hJW : J ∈ W := hJ.2.resolve_left (not_not_intro hz)
    exact hzero J hJW hz t
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry SurfaceJetCoordinates GeometryPreservation
theorem actual_analytic_surface_loop_profiles {F n : Base → Vec} {a : Base → ℝ}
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
    ∃ sLo sHi D : ℝ, 0 < sLo ∧ 0 < sHi ∧ 0 ≤ D ∧
    ∀ H : ℝ, 0 ≤ H →
    ∃ Z : TopologicalSpace.Opens GeometricJet, CollarVelocity.jetSection F '' T ⊆ Z ∧
      ∃ e₁ e₂ : GeometricJet → Vec,
        ContDiffOn ℝ ∞ e₁ Z ∧ ContDiffOn ℝ ∞ e₂ Z ∧
        (∀ j ∈ Z, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
          j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) ∧
      ∃ O : TopologicalSpace.Opens JetPolynomial.LowJet, (O : Set JetPolynomial.LowJet) ⊆ jetDomain Z ∧
      ∃ l : Loop O,
        IsCompact (JetPolynomial.lowJet (F ∘ baseEquiv) '' (baseEquiv ⁻¹' T)) ∧
        JetPolynomial.lowJet (F ∘ baseEquiv) '' (baseEquiv ⁻¹' T) ⊆ O ∧
        l.HasSpatialAmplitude (a ∘ baseEquiv) ∧
        (∀ J ∈ O, a (baseEquiv (JetPolynomial.lowJetPosition J)) = 0 →
          ∀ t, l.velocity (J,t) = normal J) ∧
        ∃ α : GeometricJet × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
          (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
          (∀ J t, l.velocity (J,t) = velocityRadius (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))) ∧
          ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
            let J := surfaceCircularProfile F a e₁ e₂ α (x,t)
            J ∈ regularBoundaryProfiles ∧
            sLo ≤ profileCoefficients J 0 ∧ profileCoefficients J 0 ≤ sHi ∧
            |profileCoefficients J 1| ≤ D ∧
            (profileCoefficients J 3 = 0 → H+2 < |profileCoefficients J 2|) := by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hloop⟩ :=
    actual_supported_surface_loop_profiles hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT haK hP hPK hlocal
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Z,hTZ,e₁,e₂,h₁,h₂,hframe,l,hl,⟨W,hW,hCW,hzero⟩,α,hα,hper,hvel,hprofiles⟩ := hloop H hH
  let Q := JetPolynomial.lowJet (F ∘ baseEquiv) '' (baseEquiv ⁻¹' T)
  have hQ : Q ⊆ jetDomain Z := by
    rintro _ ⟨p,hp,rfl⟩
    exact actual_jet_mem hF (hTZ (mem_image_of_mem _ hp))
  have hepos (J : JetPolynomial.LowJet) :
      (decode J).1 = baseEquiv (JetPolynomial.lowJetPosition J) := rfl
  have hamp : l.HasSpatialAmplitude (a ∘ baseEquiv) := by
    intro J _
    exact hl J
  have hQW : ∀ J ∈ Q, (a ∘ baseEquiv) (JetPolynomial.lowJetPosition J) = 0 →
      J ∈ decode ⁻¹' W := by
    rintro _ ⟨p,hp,rfl⟩ hz
    rw [JetPolynomial.lowJetPosition_lowJet] at hz
    change decode (JetPolynomial.lowJet (F ∘ baseEquiv) p) ∈ W
    rw [decode_lowJet hF]
    exact hCW (mem_image_of_mem _ ⟨hp,hz⟩)
  have hz : ∀ J ∈ decode ⁻¹' W,
      (a ∘ baseEquiv) (JetPolynomial.lowJetPosition J) = 0 →
      ∀ t, l.velocity (J,t) = normal J := by
    intro J hJ haJ t
    apply hzero J hJ _ t
    rw [hepos]
    exact haJ
  obtain ⟨O,hQO,hOZ,l',ha',hvel',hz'⟩ := l.restrict_zero_collar (ha.comp baseEquiv.contDiff) hamp
    hQ (hW.preimage decode_smooth.continuous) hQW hz
  refine ⟨Z,hTZ,e₁,e₂,h₁,h₂,hframe,O,hOZ,l',?_,hQO,ha',hz',α,hα,hper,?_,hprofiles⟩
  · have hc : IsCompact (baseEquiv ⁻¹' T) := baseEquiv.toHomeomorph.isCompact_preimage.mpr hT
    exact hc.image (JetPolynomial.lowJet_smooth (hF.comp baseEquiv.contDiff)).continuous
  · intro J t
    rw [hvel']
    exact hvel J t
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation SurfaceJetCoordinates
open JetVelocityCoordinates
lemma actual_circular_geometric_profile {F : SmallModes.Base → Vec} (hF : ContDiff ℝ ∞ F)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {Z : TopologicalSpace.Opens GeometricJet} {O : TopologicalSpace.Opens JetPolynomial.LowJet}
    (hOZ : (O : Set JetPolynomial.LowJet) ⊆ jetDomain Z) (l : Loop O)
    (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {e₁ e₂ : GeometricJet → Vec} (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    (hGO : MapsTo (JetPolynomial.lowJet (F ∘ baseEquiv)) S O)
    {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    boundaryProfileMap (l.geometricLeadingProfile (F ∘ baseEquiv) (hF.comp baseEquiv.contDiff)
      hGO p (t : CovarianceCorrector.Period)) =
      surfaceCircularProfile F a e₁ e₂ α (baseEquiv p,t) := by
  let σ := JetPolynomial.lowJet (F ∘ baseEquiv)
  let R₀ : JetPolynomial.LowJet → ℝ := fun J => velocityRadius (normal J) (a (decode J).1)
  have hA : ContDiff ℝ ∞ (fun J : JetPolynomial.LowJet => a (decode J).1) :=
    ha.comp (contDiff_fst.comp decode_smooth)
  have hR₀ : ContDiffOn ℝ ∞ R₀ O := velocityRadius_smoothOn l.smoothNormal hA.contDiffOn (by
    intro J hJ
    have hh := l.nonzero J hJ
    rw [hamp J hJ] at hh
    exact hh)
  have he₁ := h₁.comp decode_smooth.contDiffOn hOZ
  have he₂ := h₂.comp decode_smooth.contDiffOn hOZ
  have hα₀ : ContDiffOn ℝ ∞ (fun z : JetPolynomial.LowJet × ℝ => α (decode z.1,z.2))
      (O ×ˢ univ) := hα.comp ((decode_smooth.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun _ hz => ⟨hOZ hz.1,hz.2⟩)
  rw [l.circular_geometricLeadingProfile hR₀ he₁ he₂ hα₀ hvel
    (hF.comp baseEquiv.contDiff) hGO hp t]
  let X := coordDeriv dx F
  let Y := coordDeriv dy F
  let C := coordDeriv dy (coordDeriv dy F)
  let v : SmallModes.Base → Vec := fun x => jetNormal (CollarVelocity.jetSection F x)
  let Q := X-v
  let R : SmallModes.Base → ℝ := fun x => velocityRadius (v x) (a x)
  let E₁ := e₁ ∘ CollarVelocity.jetSection F
  let E₂ := e₂ ∘ CollarVelocity.jetSection F
  let β : SmallModes.Base × ℝ → ℝ := fun z => α (CollarVelocity.jetSection F z.1,z.2)
  have hq : tangent ∘ σ = Q ∘ baseEquiv := by
    funext x
    change (decode (σ x)).2 0 - jetNormal (decode (σ x)) = _
    rw [show decode (σ x) = CollarVelocity.jetSection F (baseEquiv x) from decode_lowJet hF x]
    rfl
  have hx : (slot 1) ∘ σ = X ∘ baseEquiv := by
    funext x
    change (decode (σ x)).2 0 = _
    rw [show decode (σ x) = CollarVelocity.jetSection F (baseEquiv x) from decode_lowJet hF x]
    rfl
  have hy : (slot 2) ∘ σ = Y ∘ baseEquiv := by
    funext x
    change (decode (σ x)).2 1 = _
    rw [show decode (σ x) = CollarVelocity.jetSection F (baseEquiv x) from decode_lowJet hF x]
    rfl
  have hc : (slot 6) ∘ σ = C ∘ baseEquiv := by
    funext x
    change (decode (σ x)).2 4 = _
    rw [show decode (σ x) = CollarVelocity.jetSection F (baseEquiv x) from decode_lowJet hF x]
    rfl
  have hr : R₀ ∘ σ = R ∘ baseEquiv := by
    funext x
    change velocityRadius (jetNormal (decode (σ x))) (a (decode (σ x)).1) = _
    rw [show decode (σ x) = CollarVelocity.jetSection F (baseEquiv x) from decode_lowJet hF x]
    rfl
  have he1 : (e₁ ∘ decode) ∘ σ = E₁ ∘ baseEquiv := by
    funext x
    exact congrArg e₁ (decode_lowJet hF x)
  have he2 : (e₂ ∘ decode) ∘ σ = E₂ ∘ baseEquiv := by
    funext x
    exact congrArg e₂ (decode_lowJet hF x)
  have hb : (fun z : JetPolynomial.Base × ℝ => α (decode (σ z.1),z.2)) =
      fun z => β (baseEquiv z.1,z.2) := by
    funext z
    rw [show decode (σ z.1) = CollarVelocity.jetSection F (baseEquiv z.1) from decode_lowJet hF z.1]
  change circularFamilyProfile (tangent ∘ σ) ((slot 1) ∘ σ) ((slot 2) ∘ σ) ((slot 6) ∘ σ)
    (R₀ ∘ σ) ((e₁ ∘ decode) ∘ σ) ((e₂ ∘ decode) ∘ σ)
    (fun z => α (decode (σ z.1),z.2)) (JetPolynomial.coordinateVector 1) (p,t) = _
  rw [hq,hx,hy,hc,hr,he1,he2,hb]
  have hJ := hGO hp
  have hZp : CollarVelocity.jetSection F (baseEquiv p) ∈ Z := by
    rw [← decode_lowJet hF p]
    exact hOZ hJ
  have hD : gramDet (Y (baseEquiv p)) (C (baseEquiv p)) ≠ 0 := by
    have hh := l.gram_ne _ hJ
    change gramDet ((decode (σ p)).2 1) ((decode (σ p)).2 4) ≠ 0 at hh
    rw [show decode (σ p) = CollarVelocity.jetSection F (baseEquiv p) from decode_lowJet hF p] at hh
    exact hh
  have hv : ContDiffAt ℝ ∞ v (baseEquiv p) :=
    contDiffAt_realNormalPart (contDiff_real_coordDeriv hF dy).contDiffAt
      (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy).contDiffAt
      (contDiff_real_coordDeriv hF dx).contDiffAt hD
  have hn : v (baseEquiv p) ≠ 0 ∨ a (baseEquiv p) ≠ 0 := by
    have hh := l.nonzero _ hJ
    rw [hamp _ hJ] at hh
    change jetNormal (decode (σ p)) ≠ 0 ∨ a (baseEquiv p) ≠ 0 at hh
    rw [show decode (σ p) = CollarVelocity.jetSection F (baseEquiv p) from decode_lowJet hF p] at hh
    exact hh
  have hdot : ContDiffAt ℝ ∞ (fun x => v x ⬝ᵥ v x) (baseEquiv p) :=
    ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hR : ContDiffAt ℝ ∞ R (baseEquiv p) :=
    (hdot.add (ha.contDiffAt.pow 2)).sqrt (Real.sqrt_pos.mp (velocityRadius_pos hn)).ne'
  have hσ := CollarVelocity.jetSection_smooth hF
  have hE1 := (h₁.contDiffAt (Z.isOpen.mem_nhds hZp)).comp _ hσ.contDiffAt
  have hE2 := (h₂.contDiffAt (Z.isOpen.mem_nhds hZp)).comp _ hσ.contDiffAt
  have hβ : ContDiffAt ℝ ∞ β (baseEquiv p,t) :=
    (hα.contDiffAt ((Z.isOpen.prod isOpen_univ).mem_nhds ⟨hZp,mem_univ t⟩)).comp _
      ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  rw [circularFamilyProfile_comp (Q := Q) (X := X) (Y := Y) (C := C) (R := R)
    (e₁ := E₁) (e₂ := E₂) (α := β) baseEquiv.differentiableAt
    (((contDiff_real_coordDeriv hF dx).contDiffAt.sub hv).differentiableAt (by simp))
    (hR.differentiableAt (by simp)) (hE1.differentiableAt (by simp))
    (hE2.differentiableAt (by simp)) (hβ.differentiableAt (by simp)),baseEquiv.fderiv]
  have hd : baseEquiv.toContinuousLinearMap (JetPolynomial.coordinateVector 1) = dy := baseEquiv_one
  rw [hd]
  rfl
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation SurfaceJetCoordinates
open JetVelocityCoordinates
lemma actual_circular_period_profile {F : SmallModes.Base → Vec} (hF : ContDiff ℝ ∞ F)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {Z : TopologicalSpace.Opens GeometricJet} {O : TopologicalSpace.Opens JetPolynomial.LowJet}
    (hOZ : (O : Set JetPolynomial.LowJet) ⊆ jetDomain Z) (l : Loop O)
    (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {e₁ e₂ : GeometricJet → Vec} (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S : TopologicalSpace.Opens JetPolynomial.Base}
    (hGO : MapsTo (JetPolynomial.lowJet (F ∘ baseEquiv)) S O)
    {p : JetPolynomial.Base} (hp : p ∈ S) (t : CovarianceCorrector.Period) :
    ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧
      boundaryProfileMap (l.geometricLeadingProfile (F ∘ baseEquiv) (hF.comp baseEquiv.contDiff)
        hGO p t) = surfaceCircularProfile F a e₁ e₂ α (baseEquiv p,s) := by
  have ht : t ∈ ((↑) : ℝ → CovarianceCorrector.Period) '' Icc (0 : ℝ) (0+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨s,hs,hst⟩ := ht
  refine ⟨s,by simpa only [zero_add] using hs,?_⟩
  rw [← hst]
  exact l.actual_circular_geometric_profile hF ha hOZ hamp h₁ h₂ hα hvel hGO hp s
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation
lemma surfaceCircularProfile_frozen_coefficients {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {U : Set Base} {Ω Z : TopologicalSpace.Opens GeometricJet}
    (hΩ : (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a)
    (hZΩ : (Z : Set GeometricJet) ⊆ Ω)
    {e₁ e₂ : GeometricJet → Vec} (h₁ : ContDiffOn ℝ ∞ e₁ Ω) (h₂ : ContDiffOn ℝ ∞ e₂ Ω)
    (hframe : ∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
      j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    {x : Base} (hxZ : CollarVelocity.jetSection F x ∈ Z) (t : ℝ) :
    profileCoefficients (surfaceCircularProfile F a e₁ e₂ α (x,t)) 0 =
      surfaceFrozenSize F a e₁ e₂ (x,α (CollarVelocity.jetSection F x,t)) ∧
    profileCoefficients (surfaceCircularProfile F a e₁ e₂ α (x,t)) 1 =
      surfaceFrozenFirst F a e₁ e₂ (x,α (CollarVelocity.jetSection F x,t)) := by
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
  have hnb := hV.mem_nhds hxZ
  exact circularFamilyProfile_frozen_coefficients
    (X := coordDeriv dx F) (Y := coordDeriv dy F) (C := coordDeriv dy (coordDeriv dy F))
    (((hx.sub hv).contDiffAt hnb).differentiableAt (by simp))
    ((hR.contDiffAt hnb).differentiableAt (by simp))
    (((h₁.comp hσ.contDiffOn hmaps).contDiffAt hnb).differentiableAt (by simp))
    (((h₂.comp hσ.contDiffOn hmaps).contDiffAt hnb).differentiableAt (by simp))
    ((hα'.contDiffAt ((hV.prod isOpen_univ).mem_nhds (show (x,t) ∈ V ×ˢ univ from ⟨hxZ,mem_univ t⟩))).differentiableAt (by simp))
    (hframe _ (hZΩ hxZ)) dy
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
theorem compact_actual_profile_curves (sLo K d : ℝ)
    (hsLo : 0 < sLo) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    ∃ H : ℝ, 0 < H ∧ ∀ J : X → BoundaryProfile, Continuous J →
      (∀ x, J x ∈ regularBoundaryProfiles) →
      (∀ x, sLo ≤ profileCoefficients (J x) 0) →
      (∀ x, |profileCoefficients (J x) 1| ≤ d) →
      (∀ x, profileCoefficients (J x) 3 = 0 → H+2 < |profileCoefficients (J x) 2|) →
      ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x : X,
      ∀ F : RField 4, ContDiff ℝ ∞ F → ∀ p : Base,
      ‖realBoundaryProfile F z p-J x‖ < η →
      -K ≤ coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p →
      ∀ b c : ℝ, (b ≠ 0 ∨ c ≠ 0) →
        realSecondForm F (b,c) (b,c) p ≠ 0 ∧
        normalize (realSecondForm F (b,c) (b,c) p) ≠
          -profilePreferred (realBoundaryProfile F z p) := by
  obtain ⟨H,hH,hcurve⟩ := compact_curve_avoidance (X := X)
    (sLo/2) K (d+1) (half_pos hsLo) hK (by linarith)
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hD hturn
  have hc : Continuous (fun x => profileCoefficients (J x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (contDiffAt_profileCoefficients (hreg x)).continuousAt.comp hJ.continuousAt
  let A : X → ℝ := fun x => profileCoefficients (J x) 3
  let N₀ : X → ℝ := fun x => profileCoefficients (J x) 2
  have hA : Continuous A := (continuous_apply 3).comp hc
  have hN₀ : Continuous N₀ := (continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩ := hcurve univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx => hturn x hx)
  let ε := min 1 (min (sLo/2) η₀)
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩ := compact_boundary_profile_stability
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror hcurv b c hbc
  obtain ⟨hactual,hnear⟩ := hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (realBoundaryProfile F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩ := exists_profile_secondFormFrame hF z p hactual
  have hdiff (j : Fin 4) :
      |(![f.S,f.D,f.N,z*f.L] j)-profileCoefficients (J x) j| < ε := by
    rw [← hcoef]
    exact (profileCoefficient_sub_le _ _ j).trans_lt hnear
  have hS : |f.S-profileCoefficients (J x) 0| < ε := by simpa using hdiff 0
  have hD' : |f.D-profileCoefficients (J x) 1| < ε := by simpa using hdiff 1
  have hN : |f.N-N₀ x| < η₀ := by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL : |z*f.L-A x| < η₀ := by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone : ε ≤ 1 := min_le_left _ _
  have hεS : ε ≤ sLo/2 := (min_le_right 1 _).trans (min_le_left _ _)
  have hsmin : sLo/2 ≤ f.S := by
    have hh := (abs_lt.mp hS).1
    linarith [hlo x]
  have hdbound : |f.D| ≤ d+1 := by
    have hh := abs_sub_le f.D (profileCoefficients (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hh := hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    f.S f.D f.N f.L _ b c hsmin hcurv hdbound hbc hN hL
  simpa only [hn] using f.actual_curve_avoidance hF b c hh
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
private def collarInvariant (J : BoundaryProfile) (v : ℝ × ℝ × ℝ) : ℝ :=
  (profileCoefficients J 1 * v.1 + profileCoefficients J 0 * v.2.1)^2 + v.2.2 * v.1^2
private lemma continuousAt_collarInvariant {J : BoundaryProfile}
    (hJ : J ∈ regularBoundaryProfiles) (v : ℝ × ℝ × ℝ) :
    ContinuousAt (fun w : BoundaryProfile × (ℝ × ℝ × ℝ) => collarInvariant w.1 w.2) (J,v) := by
  have hc : ContinuousAt (fun w : BoundaryProfile × (ℝ × ℝ × ℝ) =>
      profileCoefficients w.1) (J,v) :=
    ContinuousAt.comp (f := fun w : BoundaryProfile × (ℝ × ℝ × ℝ) => w.1)
      (x := (J,v)) (contDiffAt_profileCoefficients hJ).continuousAt continuous_fst.continuousAt
  have hS := (continuous_apply 0).continuousAt.comp hc
  have hD := (continuous_apply 1).continuousAt.comp hc
  have hb : ContinuousAt (fun w : BoundaryProfile × (ℝ × ℝ × ℝ) => w.2.1) (J,v) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hcc : ContinuousAt (fun w : BoundaryProfile × (ℝ × ℝ × ℝ) => w.2.2.1) (J,v) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hk : ContinuousAt (fun w : BoundaryProfile × (ℝ × ℝ × ℝ) => w.2.2.2) (J,v) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  exact (((hD.mul hb).add (hS.mul hcc)).pow 2).add (hk.mul (hb.pow 2))
theorem compact_profile_collar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J : X → BoundaryProfile} (hJ : Continuous J)
    (hreg : ∀ x, J x ∈ regularBoundaryProfiles)
    {b c k : X → ℝ} (hb : Continuous b) (hc : Continuous c) (hk : Continuous k)
    (hpos : ∀ x, 0 < (profileCoefficients (J x) 1 * b x +
      profileCoefficients (J x) 0 * c x)^2 + k x * b x^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : X, ∀ H : BoundaryProfile, ‖H-J x‖ < η →
      H ∈ regularBoundaryProfiles ∧
      0 < (profileCoefficients H 1 * b x + profileCoefficients H 0 * c x)^2 + k x * b x^2 := by
  let V : Set (BoundaryProfile × (ℝ × ℝ × ℝ)) := regularBoundaryProfiles ×ˢ univ
  let O : Set (BoundaryProfile × (ℝ × ℝ × ℝ)) :=
    V ∩ (fun w => collarInvariant w.1 w.2) ⁻¹' Ioi 0
  have hcont : ContinuousOn (fun w => collarInvariant w.1 w.2) V := by
    intro w hw
    exact (continuousAt_collarInvariant hw.1 w.2).continuousWithinAt
  have hO : IsOpen O := hcont.isOpen_inter_preimage
    (isOpen_regularBoundaryProfiles.prod isOpen_univ) isOpen_Ioi
  let f : X → BoundaryProfile × (ℝ × ℝ × ℝ) := fun x => (J x,b x,c x,k x)
  have hf : Continuous f := hJ.prodMk (hb.prodMk (hc.prodMk hk))
  have hfO : range f ⊆ O := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨hreg x,mem_univ _⟩,hpos x⟩
  obtain ⟨η,hη,hsub⟩ := (isCompact_range hf).exists_cthickening_subset_open hO hfO
  refine ⟨η,hη,?_⟩
  intro x H hclose
  have hH : (H,b x,c x,k x) ∈ Metric.cthickening η (range f) := by
    apply Metric.thickening_subset_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f x,mem_range_self x,?_⟩
    change dist (H,(b x,c x,k x)) (J x,(b x,c x,k x)) < η
    rw [dist_prod_same_right,dist_eq_norm]
    exact hclose
  exact ⟨(hsub hH).1.1,(hsub hH).2⟩
theorem compact_actual_profile_collar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J : X → BoundaryProfile} (hJ : Continuous J)
    (hreg : ∀ x, J x ∈ regularBoundaryProfiles)
    {b c k : X → ℝ} (hb : Continuous b) (hc : Continuous c) (hk : Continuous k)
    (hpos : ∀ x, 0 < (profileCoefficients (J x) 1 * b x +
      profileCoefficients (J x) 0 * c x)^2 + k x * b x^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : X, ∀ F : RField 4, ContDiff ℝ ∞ F →
      ∀ z : ℝ, ∀ p : Base, ‖realBoundaryProfile F z p-J x‖ < η →
      k x ≤ coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p →
      realSecondForm F (b x,c x) (b x,c x) p ≠ 0 ∧
      normalize (realSecondForm F (b x,c x) (b x,c x) p) ≠
        -profilePreferred (realBoundaryProfile F z p) := by
  obtain ⟨η,hη,hclose⟩ := compact_profile_collar hJ hreg hb hc hk hpos
  refine ⟨η,hη,?_⟩
  intro x F hF z p herr hcurv
  obtain ⟨hactual,hpositive⟩ := hclose x (realBoundaryProfile F z p) herr
  obtain ⟨f,hn,_,hcoef⟩ := exists_profile_secondFormFrame hF z p hactual
  have hpositive' : 0 < (f.D*b x+f.S*c x)^2+k x*b x^2 := by
    simpa only [hcoef,Matrix.cons_val_zero,Matrix.cons_val_one] using hpositive
  have hactualpos : 0 < (f.D*b x+f.S*c x)^2+
      coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p*b x^2 :=
    hpositive'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hcurv (sq_nonneg _)) _)
  have hcomp := pure_first_positive_of_collar (N := f.N) (L := f.L) f.size_pos hactualpos
  simpa only [hn] using f.actual_curve_avoidance hF (b x) (c x) (Or.inl hcomp)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
theorem compact_actual_profile_curve_cover {C D : Set X}
    (hC : IsClosed C) (hD : IsClosed D) (hcover : ∀ x, x ∈ C ∨ x ∈ D)
    (sLo K d : ℝ) (hsLo : 0 < sLo) (hK : 0 ≤ K) (hd : 0 ≤ d) :
    ∃ H : ℝ, 0 < H ∧ ∀ J : X → BoundaryProfile, Continuous J →
      (∀ x, J x ∈ regularBoundaryProfiles) →
      (∀ x, sLo ≤ profileCoefficients (J x) 0) →
      (∀ x, |profileCoefficients (J x) 1| ≤ d) →
      (∀ x ∈ D, profileCoefficients (J x) 3 = 0 → H+2 < |profileCoefficients (J x) 2|) →
      ∀ b c k : X → ℝ, Continuous b → Continuous c → Continuous k →
      (∀ x, b x ≠ 0 ∨ c x ≠ 0) → (∀ x, -K ≤ k x) →
      (∀ x ∈ C, 0 < (profileCoefficients (J x) 1 * b x +
        profileCoefficients (J x) 0 * c x)^2 + k x*b x^2) →
      ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x : X,
      ∀ F : RField 4, ContDiff ℝ ∞ F → ∀ p : Base,
      ‖realBoundaryProfile F z p-J x‖ < η →
      k x ≤ coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p →
      realSecondForm F (b x,c x) (b x,c x) p ≠ 0 ∧
      normalize (realSecondForm F (b x,c x) (b x,c x) p) ≠
        -profilePreferred (realBoundaryProfile F z p) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  obtain ⟨H,hH,hcurve⟩ := compact_actual_profile_curves (X := D) sLo K d hsLo hK hd
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hS hDb hturn b c k hb hc hk hbc hkb hcollar
  obtain ⟨ηd,hηd,hinterior⟩ := hcurve (fun x => J x.val) (hJ.comp continuous_subtype_val)
    (fun x => hreg x.val) (fun x => hS x.val) (fun x => hDb x.val)
    (fun x => hturn x.val x.property)
  obtain ⟨ηc,hηc,hcollar'⟩ := compact_actual_profile_collar (X := C)
    (hJ.comp continuous_subtype_val) (fun x => hreg x.val)
    (hb.comp continuous_subtype_val) (hc.comp continuous_subtype_val) (hk.comp continuous_subtype_val)
    (fun x => hcollar x.val x.property)
  refine ⟨min ηc ηd,lt_min hηc hηd,?_⟩
  intro z hz hzη x F hF p herr hcurv
  rcases hcover x with hx | hx
  · exact hcollar' ⟨x,hx⟩ F hF z p (herr.trans_le (min_le_left _ _)) hcurv
  · exact hinterior z hz (hzη.trans_le (min_le_right _ _)) ⟨x,hx⟩ F hF p
      (herr.trans_le (min_le_right _ _)) ((hkb x).trans hcurv) (b x) (c x) (hbc x)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
lemma abs_baseAngle_le (a t : ℝ) : |baseAngle a t| ≤ 2 * Real.arctan |a| := by
  have hab : |a * Real.cos t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one t)
  have hl := Real.arctan_strictMono.monotone (neg_le_of_abs_le hab)
  have hu := Real.arctan_strictMono.monotone (le_of_abs_le hab)
  rw [Real.arctan_neg] at hl
  rw [baseAngle,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) (by norm_num)
lemma abs_unitAngle_collar_le (a A h t : ℝ) :
    |unitAngle a A 0 h t| ≤ |h| + 2 * Real.arctan |a| := by
  calc
    |unitAngle a A 0 h t| = |h + baseAngle a (2 * Real.pi * t)| := by
      simp [unitAngle,blendedAngle]
    _ ≤ |h| + |baseAngle a (2 * Real.pi * t)| := abs_add_le _ _
    _ ≤ |h| + 2 * Real.arctan |a| := add_le_add_right (abs_baseAngle_le _ _) _
variable {E : Type} [NormedAddCommGroup E]
lemma small_collar_angle_window {C W : Set E} (hW : IsOpen W) (hCW : C ⊆ W)
    {b : E → ℝ} (hb : Continuous b) (hbC : ∀ x ∈ C, b x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set E, IsOpen V ∧ C ⊆ V ∧ V ⊆ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (A s h : E → ℝ) (ρ : E × ℝ → ℝ),
        (∀ x ∈ W, s x = 0) → (∀ x, |h x| < δ) →
        ∀ x ∈ V, ∀ t : ℝ,
        |PositiveDensity.reparametrize ρ
          (fun z => unitAngle (b z.1) (A z.1) (s z.1) (h z.1) z.2) (x,t)| < ε := by
  let V := W ∩ {x | 2 * Real.arctan |b x| < ε/2}
  have hV : IsOpen V := hW.inter (isOpen_lt
    (continuous_const.mul (Real.continuous_arctan.comp hb.abs)) continuous_const)
  have hCV : C ⊆ V := by
    intro x hx
    refine ⟨hCW hx,?_⟩
    simp only [mem_ofPred_eq,hbC x hx,abs_zero,Real.arctan_zero,mul_zero]
    positivity
  refine ⟨V,hV,hCV,inter_subset_left,ε/2,half_pos hε,?_⟩
  intro A s h ρ hs hh x hx t
  change |unitAngle (b x) (A x) (s x) (h x) (PositiveDensity.inverseClock ρ x t)| < ε
  rw [hs x hx.1]
  have hxsmall : 2 * Real.arctan |b x| < ε/2 := hx.2
  exact (abs_unitAngle_collar_le _ _ _ _).trans_lt (by linarith [hh x])
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.CollarVelocity
open RealModes TransverseSmallFunction
theorem calibrated_jet_collar_family {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {C L U Ω : Set JetBase} (hC : IsCompact C) (hL : IsCompact L) (hCL : C ⊆ L)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    {R u v a : JetBase → ℝ} (hR : ContDiffOn ℝ ∞ R Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (ha : ContDiffOn ℝ ∞ a Ω) (hRp : ∀ j ∈ Ω, 0 < R j)
    (hquad : ∀ j ∈ Ω, R j ^ 2 = u j ^ 2 + v j ^ 2 + a j ^ 2)
    (hup : ∀ j ∈ U, 0 < u j) (hvz : ∀ j ∈ U, v j = 0)
    (hap : ∀ j ∈ L \ C, 0 < a j) (haC : ∀ j ∈ C, a j = 0) :
    ∃ W : Set JetBase, IsOpen W ∧ C ⊆ W ∧ W ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ V : Set JetBase, IsOpen V ∧ C ⊆ V ∧ V ⊆ W ∧
      ∀ (K O P : Set Base), IsCompact K → MapsTo (jetSection F) K L →
        IsOpen O → K ⊆ O → (∀ j ∈ C, j.1 ∉ closure O) →
        P.Finite → P ⊆ K →
        (∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
          ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
            fderiv ℝ f p (0,1) ≠ 0) →
      ∀ T : ℝ, ∃ Z : Set JetBase, IsOpen Z ∧ L ⊆ Z ∧ Z ⊆ Ω ∧
        ∃ α : JetBase × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
          (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
          (∀ j ∈ Z, (∫ t in 0..1, ![Real.cos (α (j,t)),Real.sin (α (j,t))]) =
            ![u j/R j,v j/R j]) ∧
          (∀ j ∈ V, ∀ t, |α (j,t)| < ε) ∧
          (∃ W' : Set JetBase, IsOpen W' ∧ C ⊆ W' ∧ W' ⊆ W ∧
            ∀ j ∈ W', a j = 0 → ∀ t, α (j,t) = 0) ∧
          ∃ τ : Base → ℝ,
            (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
              deriv (fun t => α (jetSection F x,t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
            ∀ x ∈ K,
              T < fderiv ℝ (fun y => α (jetSection F y,0)) x (0,1) ∧
              T < fderiv ℝ (fun y => α (jetSection F y,τ x)) x (0,1) := by
  obtain ⟨c,hc,V₀,hV₀,hLV₀,hV₀Ω,hcL,W,hW,hCW,hWU,b,s,hb,hs,hsr,hbp,hw,hshape⟩ :=
    calibrated_collar_data hC hL hCL hU hΩ hCU hUΩ hLΩ hR hu hv ha hRp hquad hup hvz hap
  have hbC : ∀ j ∈ C, b j = 0 := by
    intro j hj
    rw [(hw j (hCW hj)).1,haC j hj]
    simp [amplitude]
  have hbpos : ∀ j ∈ L \ C, 0 < b j := by
    intro j hj
    by_cases hjW : j ∈ W
    · rw [(hw j hjW).1]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hap j hj))
        (add_pos (hRp j (hLΩ hj.1)) (hup j (hWU hjW)))
    · exact hbp j ⟨hj.1,hjW⟩
  refine ⟨W,hW,hCW,hWU,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hVW,δ,hδ,hangle⟩ := small_collar_angle_window hW hCW hb.continuous hbC hε
  refine ⟨V,hV,hCV,hVW,?_⟩
  intro K O P hK hKL hO hKO hCO hP hPK hlocal T
  let W' : Set JetBase := W ∩ (Prod.fst ⁻¹' closure O)ᶜ
  have hW' : IsOpen W' := hW.inter (isClosed_closure.preimage continuous_fst).isOpen_compl
  have hCW' : C ⊆ W' := fun j hj => ⟨hCW hj,hCO j hj⟩
  have hW'W : W' ⊆ W := inter_subset_left
  have hOW' : ∀ j ∈ W', j.1 ∉ O := fun j hj ho => hj.2 (subset_closure ho)
  have hbK : ∀ x ∈ K, 0 < b (jetSection F x) := by
    intro x hx
    apply hbpos _ ⟨hKL hx,?_⟩
    intro hxc
    exact hCO _ hxc (subset_closure (hKO hx))
  have hshape' : ∀ j ∈ L \ W',
      (0 < b j ∧ 2 * Real.arctan (b j) ≤ Real.pi+1 ∧ s j ∈ Icc (0 : ℝ) 1 ∧
        c j = ![(1-b j^2/2)/(1+b j^2/2),0]) ∨
      (s j = 1 ∧ Real.pi < Real.pi+1 ∧ c j 0^2+c j 1^2 < 1) := by
    intro j hj
    by_cases hjW : j ∈ W
    · left
      refine ⟨hbpos j ⟨hj.1,fun hc => hj.2 (hCW' hc)⟩,?_,hsr j,(hw j hjW).2.2⟩
      linarith [Real.arctan_lt_pi_div_two (b j)]
    · exact hshape j ⟨hj.1,hjW⟩
  obtain ⟨h,_,_,hhs,hhδ,V₁,hV₁,hLV₁,ρ,_,_,_,_,_,hα,hper,hmean,hturn,hlarge⟩ :=
    controlled_jet_loop hF hK hL hKL hO hKO hOW' hW' hC.isClosed hCW'
      hP hPK hlocal hb (A := fun _ => Real.pi+1) contDiff_const hs hc hbK
      (fun j hj => ⟨(hw j (hW'W hj)).2.1,(hw j (hW'W hj)).2.2⟩) hshape' T hδ
  let α := jetAngle ρ b (fun _ => Real.pi+1) s (fun j => h j.1)
  have hz (j : JetBase) (hj : j ∈ W') : h j.1 = 0 := by
    by_contra hn
    exact hOW' j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  refine ⟨V₁ ∩ V₀,hV₁.inter hV₀,subset_inter hLV₁ hLV₀,
    inter_subset_right.trans hV₀Ω,α,hα.mono (prod_mono inter_subset_left Subset.rfl),
    (fun j hj => hper j hj.1),(fun j hj => (hmean j hj.1).trans (hcL j hj.2)),?_,
    ⟨W',hW',hCW',hW'W,?_⟩,_,hturn,hlarge⟩
  · intro j hj t
    exact hangle (fun _ => Real.pi+1) s (fun j => h j.1) ρ
      (fun j hj => (hw j hj).2.1) (fun j => hhδ j.1) j hj t
  · intro j hj haz t
    have hbz : b j = 0 := by rw [(hw j (hW'W hj)).1]; simp [amplitude,haz]
    simp [α,jetAngle,PositiveDensity.reparametrize,unitAngle,blendedAngle,baseAngle,
      hbz,(hw j (hW'W hj)).2.1,hz j hj]
end ClosedSurfaceR4.CollarVelocity
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates SurfaceJetCoordinates
open VelocityFrame NormalFrame TransverseSmallFunction
theorem constructed_surface_collar_family {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {C₀ L U Ω : Set CollarVelocity.JetBase}
    (hC₀ : IsCompact C₀) (hL : IsCompact L) (hCL : C₀ ⊆ L)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hCU : C₀ ⊆ U) (hUΩ : U ⊆ Ω) (hLΩ : L ⊆ Ω)
    {e₁ e₂ : CollarVelocity.JetBase → Vec} {a : CollarVelocity.JetBase → ℝ}
    (he₁ : ContDiffOn ℝ ∞ e₁ Ω) (he₂ : ContDiffOn ℝ ∞ e₂ Ω)
    (ha : ContDiffOn ℝ ∞ a Ω) (hD : ∀ j ∈ Ω, gramDet (j.2 1) (j.2 4) ≠ 0)
    (hframe : ∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
      j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0)
    (hcollar : ∀ j ∈ U, jetNormal j ≠ 0 ∧ e₁ j = normalize (jetNormal j))
    (hn : ∀ j ∈ Ω, jetNormal j ≠ 0 ∨ a j ≠ 0)
    (hap : ∀ j ∈ L \ C₀, 0 < a j) (haC : ∀ j ∈ C₀, a j = 0) :
    ∃ W : Set CollarVelocity.JetBase, IsOpen W ∧ C₀ ⊆ W ∧ W ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ V : Set CollarVelocity.JetBase, IsOpen V ∧ C₀ ⊆ V ∧ V ⊆ W ∧
      ∀ (K O P : Set SmallModes.Base), IsCompact K → MapsTo (CollarVelocity.jetSection F) K L →
        IsOpen O → K ⊆ O → (∀ j ∈ C₀, j.1 ∉ closure O) → P.Finite → P ⊆ K →
        (∀ p ∈ K \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
          ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
            fderiv ℝ f p (0,1) ≠ 0) →
      ∀ T : ℝ, ∃ Z : TopologicalSpace.Opens CollarVelocity.JetBase,
        L ⊆ Z ∧ (Z : Set CollarVelocity.JetBase) ⊆ Ω ∧
        ∃ l : Loop (jetDomain Z), (∀ J, l.amplitude J = a (decode J)) ∧
          (∃ W' : Set CollarVelocity.JetBase, IsOpen W' ∧ C₀ ⊆ W' ∧ W' ⊆ W ∧
            ∀ J, decode J ∈ W' → a (decode J) = 0 → ∀ t, l.velocity (J,t) = normal J) ∧
          ∃ α : CollarVelocity.JetBase × ℝ → ℝ, ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
            (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
            (∀ J t, l.velocity (J,t) = velocityRadius (normal J) (a (decode J)) •
              direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))) ∧
            (∀ j ∈ V, ∀ t, |α (j,t)| < ε) ∧
            ∃ τ : SmallModes.Base → ℝ,
              (∀ x ∈ K, ∀ θ ∈ Ico (0 : ℝ) 1,
                deriv (fun t => α (CollarVelocity.jetSection F x,t)) θ = 0 ↔ θ = 0 ∨ θ = τ x) ∧
              ∀ x ∈ K, T < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y,0)) x (0,1) ∧
                T < fderiv ℝ (fun y => α (CollarVelocity.jetSection F y,τ x)) x (0,1) := by
  let R := fun j => velocityRadius (jetNormal j) (a j)
  let u := fun j => jetNormal j ⬝ᵥ e₁ j
  let w := fun j => jetNormal j ⬝ᵥ e₂ j
  have hv := jetNormal_smooth hD
  have hR := velocityRadius_smoothOn hv ha hn
  have hRp : ∀ j ∈ Ω, 0 < R j := fun j hj => velocityRadius_pos (hn j hj)
  have hvperp (j : CollarVelocity.JetBase) (hj : j ∈ Ω) :
      j.2 1 ⬝ᵥ jetNormal j = 0 ∧ j.2 4 ⬝ᵥ jetNormal j = 0 :=
    realNormalPart_perp _ _ _ (hD j hj)
  have hreconstruct (j : CollarVelocity.JetBase) (hj : j ∈ Ω) :
      planeLift (e₁ j) (e₂ j) (VelocityFrame.planeCoordinates (e₁ j) (e₂ j) (jetNormal j)) = jetNormal j := by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩ := hframe j hj
    exact plane_coordinates_reconstruct (hD j hj) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp j hj).1 (hvperp j hj).2
  have hquad (j : CollarVelocity.JetBase) (hj : j ∈ Ω) :
      R j^2 = u j^2+w j^2+a j^2 := by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩ := hframe j hj
    have hlen := plane_coordinates_length (hD j hj) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp j hj).1 (hvperp j hj).2
    change velocityRadius (jetNormal j) (a j)^2 = _
    rw [velocityRadius_sq,← hlen]
  have huc (j : CollarVelocity.JetBase) (hj : j ∈ U) : 0 < u j ∧ w j = 0 :=
    collar_coordinates (hcollar j hj).1 (hcollar j hj).2 (hframe j (hUΩ hj)).2.2.1
  obtain ⟨W,hW,hCW,hWU,hfamily⟩ := CollarVelocity.calibrated_jet_collar_family hF hC₀ hL hCL
    hU hΩ hCU hUΩ hLΩ hR (dot_smoothOn hv he₁) (dot_smoothOn hv he₂) ha hRp hquad
    (fun j hj => (huc j hj).1) (fun j hj => (huc j hj).2) hap haC
  refine ⟨W,hW,hCW,hWU,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hVW,hfamily'⟩ := hfamily ε hε
  refine ⟨V,hV,hCV,hVW,?_⟩
  intro K O P hK hKL hO hKO hCO hP hPK hlocal T
  obtain ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,hmean,hsmall,hzero,τ,hturn,hlarge⟩ :=
    hfamily' K O P hK hKL hO hKO hCO hP hPK hlocal T
  let V₀ : CollarVelocity.JetBase × ℝ → Vec := fun z =>
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs : ContDiffOn ℝ ∞ V₀ (Z ×ˢ univ) :=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz => hz.1))))
  have hVy : ∀ j ∈ Z, ∀ t, j.2 1 ⬝ᵥ V₀ (j,t) = 0 := by
    intro j hj t
    simp [V₀,direction,dotProduct_smul,dotProduct_add,(hframe j (hZΩ hj)).2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.1]
  have hVc : ∀ j ∈ Z, ∀ t, j.2 4 ⬝ᵥ V₀ (j,t) = 0 := by
    intro j hj t
    simp [V₀,direction,dotProduct_smul,dotProduct_add,(hframe j (hZΩ hj)).2.2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.2]
  have hlen : ∀ j ∈ Z, ∀ t, V₀ (j,t) ⬝ᵥ V₀ (j,t) = jetNormal j ⬝ᵥ jetNormal j + a j^2 := by
    intro j hj t
    obtain ⟨h1,h2,h12,_,_,_,_⟩ := hframe j (hZΩ hj)
    exact (planeLift_scaled_length (p := ![Real.cos (α (j,t)),Real.sin (α (j,t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (j,t))) (R j)).trans (velocityRadius_sq _ _)
  have hmean' : ∀ j ∈ Z, (∫ t in 0..1, V₀ (j,t)) = jetNormal j := by
    intro j hj
    have hp : Continuous (fun t => ![Real.cos (α (j,t)),Real.sin (α (j,t))]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp (LocalPeriodicCalculus.smooth_slice hZ hα hj).continuous
      · exact Real.continuous_sin.comp (LocalPeriodicCalculus.smooth_slice hZ hα hj).continuous
    exact (planeLift_mean (e₁ j) (e₂ j) (R j) hp (hmean j hj)).trans
      (scaled_coordinates_reconstruct (hRp j (hZΩ hj)).ne' (hreconstruct j (hZΩ hj)))
  let Z' : TopologicalSpace.Opens CollarVelocity.JetBase := ⟨Z,hZ⟩
  have hVp : ∀ j ∈ Z, Function.Periodic (fun t => V₀ (j,t)) 1 := by
    intro j hj
    have he : (fun t => V₀ (j,t)) =
        (fun θ => R j • direction (e₁ j) (e₂ j) θ) ∘ (fun t => α (j,t)) := rfl
    rw [he]
    exact (hper j hj).comp _
  let l : Loop (jetDomain Z') := Loop.ofGeometric (ha.mono hZΩ) hVs
    hVp (fun j hj => hD j (hZΩ hj))
    (fun j hj => hn j (hZΩ hj)) hVy hVc hlen hmean'
  refine ⟨Z',hLZ,hZΩ,l,(fun _ => rfl),?_,α,hα,hper,(fun _ _ => rfl),hsmall,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',hW'W,hzero'⟩ := hzero
  refine ⟨W',hW',hCW',hW'W,?_⟩
  intro J hJ haz t
  change R (decode J) • direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)) = _
  rw [hzero' (decode J) hJ haz t]
  simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
  change velocityRadius (jetNormal (decode J)) (a (decode J)) • e₁ (decode J) = _
  rw [haz,(hcollar (decode J) (hWU (hW'W hJ))).2]
  change velocityRadius (jetNormal (decode J)) 0 • normalize (jetNormal (decode J)) =
    jetNormal (decode J)
  simpa only [velocityRadius,zero_pow (by decide : 2 ≠ 0),add_zero] using
    norm_smul_normalize (hcollar (decode J) (hWU (hW'W hJ))).1
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry SurfaceJetCoordinates
theorem actual_surface_collar_family {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {T U : Set Base} (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 → realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p)
    :
    ∃ Ω : TopologicalSpace.Opens GeometricJet, CollarVelocity.jetSection F '' T ⊆ Ω ∧
      (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a ∧
      ∃ e₁ e₂ : GeometricJet → Vec,
        ContDiffOn ℝ ∞ e₁ Ω ∧ ContDiffOn ℝ ∞ e₂ Ω ∧
        (∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
          j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) ∧
      (∃ B : Set GeometricJet, IsOpen B ∧
        CollarVelocity.jetSection F '' {p ∈ T | a p = 0} ⊆ B ∧
        ∀ j ∈ B, jetNormal j ≠ 0 ∧ e₁ j = normalize (jetNormal j)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ V : Set Base, IsOpen V ∧ {p ∈ T | a p = 0} ⊆ V ∧
      ∀ (K P : Set Base), IsCompact K → K ⊆ T → (∀ p ∈ K, 0 < a p) →
        P.Finite → P ⊆ K →
        (∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
          ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
            fderiv ℝ f p (0,1) ≠ 0) →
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
          (∀ x ∈ V, ∀ t, |α (CollarVelocity.jetSection F x,t)| < ε) ∧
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
  let V₀ : Set GeometricJet := W ∩ Ω
  have hV₀ : IsOpen V₀ := hW.inter hΩ
  have hCV₀ : Cj ⊆ V₀ := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hCW (mem_image_of_mem _ hp),hLΩ (mem_image_of_mem _ hp.1)⟩
  have hAmp : ∀ j ∈ L \ Cj, 0 < a j.1 := by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL : Cj ⊆ L := image_mono (fun _ hp => hp.1)
  have hV₀Ω : V₀ ⊆ Ω := inter_subset_right
  have he1 : ContDiffOn ℝ ∞ e₁ Ω := he₁.mono (fun _ hj => hj.1)
  have he2 : ContDiffOn ℝ ∞ e₂ Ω := he₂.mono (fun _ hj => hj.1)
  have hfr := fun j (hj : j ∈ Ω) => hframe j hj.1
  obtain ⟨W₀,hW₀,hCW₀,_,hfamily⟩ := constructed_surface_collar_family hF hCj hL hCL
    hV₀ hΩ hCV₀ hV₀Ω hLΩ he1 he2 (ha.comp contDiff_fst).contDiffOn
    (fun j hj => preferredJetDomain_velocity_gram hj.1) hfr
    (fun j hj => hcollar j hj.1) (fun j hj => hj.2) hAmp
    (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
  refine ⟨⟨Ω,hΩ⟩,hLΩ,Subset.rfl,e₁,e₂,he1,he2,hfr,⟨W,hW,hCW,hcollar⟩,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,_,hfamily'⟩ := hfamily ε hε
  refine ⟨CollarVelocity.jetSection F ⁻¹' V,hV.preimage (CollarVelocity.jetSection_smooth hF).continuous,
    (fun p hp => hCV (mem_image_of_mem _ hp)),?_⟩
  intro K P hK hKT haK hP hPK hlocal turn
  obtain ⟨O,hO,hKO,_,hOpos⟩ := CollarVelocity.compact_open_thickening hK
    (isOpen_lt continuous_const ha.continuous) haK
  have hCO : ∀ j ∈ Cj, j.1 ∉ closure O := by
    rintro _ ⟨p,hp,rfl⟩ hx
    have hh := hOpos hx
    change 0 < a p at hh
    rw [hp.2] at hh
    exact lt_irrefl _ hh
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,hsmall,τ,hturn,hlarge⟩ :=
    hfamily' K O P hK (fun _ hx => mem_image_of_mem _ (hKT hx)) hO hKO hCO hP hPK hlocal turn
  refine ⟨Z,hLZ,hZΩ,l,hl,?_,α,hα,hper,hvel,?_,τ,hturn,hlarge⟩
  · obtain ⟨W',hW',hCW',_,hzero'⟩ := hzero
    exact ⟨W',hW',hCW',hzero'⟩
  · exact fun x hx t => hsmall _ hx t
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame PhaseGeometry SurfaceJetCoordinates GeometryPreservation
theorem actual_surface_collar_profile_family {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {T U : Set Base} (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧
      n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 → realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p)
    :
    ∃ Ω : TopologicalSpace.Opens GeometricJet, CollarVelocity.jetSection F '' T ⊆ Ω ∧
      (Ω : Set GeometricJet) ⊆ supportedJetDomain U n a ∧
      ∃ e₁ e₂ : GeometricJet → Vec,
        ContDiffOn ℝ ∞ e₁ Ω ∧ ContDiffOn ℝ ∞ e₂ Ω ∧
        (∀ j ∈ Ω, e₁ j ⬝ᵥ e₁ j = 1 ∧ e₂ j ⬝ᵥ e₂ j = 1 ∧ e₁ j ⬝ᵥ e₂ j = 0 ∧
          j.2 1 ⬝ᵥ e₁ j = 0 ∧ j.2 4 ⬝ᵥ e₁ j = 0 ∧ j.2 1 ⬝ᵥ e₂ j = 0 ∧ j.2 4 ⬝ᵥ e₂ j = 0) ∧
      (∃ B : Set GeometricJet, IsOpen B ∧
        CollarVelocity.jetSection F '' {p ∈ T | a p = 0} ⊆ B ∧
        ∀ j ∈ B, jetNormal j ≠ 0 ∧ e₁ j = normalize (jetNormal j)) ∧
      ∃ sLo sHi D : ℝ, 0 < sLo ∧ 0 < sHi ∧ 0 ≤ D ∧
      ∀ ε : ℝ, 0 < ε → ∃ V : Set Base, IsOpen V ∧ {p ∈ T | a p = 0} ⊆ V ∧
      ∀ (K P : Set Base), IsCompact K → K ⊆ T → (∀ p ∈ K, 0 < a p) →
        P.Finite → P ⊆ K →
        (∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
          ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ K ∩ N, f x = 0) ∧
            fderiv ℝ f p (0,1) ≠ 0) →
      ∀ H : ℝ, 0 ≤ H → ∃ Z : TopologicalSpace.Opens GeometricJet,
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
          (∀ x ∈ V, ∀ t, |α (CollarVelocity.jetSection F x,t)| < ε) ∧
          (∀ x ∈ T, ∀ t : ℝ,
            let J := surfaceCircularProfile F a e₁ e₂ α (x,t)
            J ∈ regularBoundaryProfiles ∧ sLo ≤ profileCoefficients J 0 ∧
              profileCoefficients J 0 ≤ sHi ∧ |profileCoefficients J 1| ≤ D) ∧
          ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
            profileCoefficients (surfaceCircularProfile F a e₁ e₂ α (x,t)) 3 = 0 →
              H+2 < |profileCoefficients (surfaceCircularProfile F a e₁ e₂ α (x,t)) 2| := by
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hcollar,hfamily⟩ :=
    actual_surface_collar_family hF ha hT hU hTU hn hI hN hHess haT hboundary
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hthreshold⟩ :=
    compact_surface_circular_threshold hF ha hΩ hT hTΩ h₁ h₂ hframe
  refine ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hcollar,sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hfamily'⟩ := hfamily ε hε
  refine ⟨V,hV,hCV,?_⟩
  intro K P hK hKT haK hP hPK hlocal H hH
  obtain ⟨Λ,_,hprofile⟩ := hthreshold H hH
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,τ,hturn,hlarge⟩ :=
    hfamily' K P hK hKT haK hP hPK hlocal Λ
  refine ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,?_,?_⟩
  · intro x hx t
    obtain ⟨hreg,hlo,hhi,hd,_⟩ := hprofile Z hTZ hZΩ α hα x hx t
    exact ⟨hreg,hlo,hhi,hd⟩
  · let W : Set Base := CollarVelocity.jetSection F ⁻¹' Z
    have hσ := CollarVelocity.jetSection_smooth hF
    have hW : IsOpen W := Z.isOpen.preimage hσ.continuous
    have hKW : K ⊆ W := fun x hx => hTZ (mem_image_of_mem _ (hKT hx))
    have hα' : ContDiffOn ℝ ∞ (fun z : Base × ℝ => α (CollarVelocity.jetSection F z.1,z.2))
        (W ×ˢ univ) :=
      hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
    have hturn' := closed_interval_turns hW hKW hα'
      (fun x hx => hper (CollarVelocity.jetSection F x) hx) hturn hlarge
    intro x hx t ht hz
    apply (hprofile Z hTZ hZΩ α hα x (hKT hx) t).2.2.2.2
    apply hturn' x hx t ht
    exact (surfaceCircularProfile_turn_iff hΩ hframe α
      (hTΩ (mem_image_of_mem _ (hKT hx))) t).mp hz
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m13 : Prop := ∀ {k : ℕ → ℕ} {x : ℕ → ℕ → ℝ} {t : ℕ → ℝ} {A B : ℝ} {N : ℕ → ℕ → ℝ} {ε : ℕ → ℝ} {r : ℕ → ℕ}, 0 ≤ A → A < B → 0 < B → (∀ (j m : ℕ), 0 ≤ N j m) → (∀ (j : ℕ), 0 < ε j) → (∀ (n : ℕ), 0 < t n) → Filter.Tendsto t Filter.atTop (nhds 0) → (∀ (m n : ℕ), 0 ≤ x m n) → (∀ (m n : ℕ), x m (n + 1) ≤ A + N (k n) m * t n ^ ((1 : ℝ) / 5) * (1 + x m n)) → Monotone k → (∀ (n : ℕ), t n < ε (k n + 1) → A + N (k n) (r (k n + 1)) * t n ^ ((1 : ℝ) / 5) * (1 + x (r (k n + 1)) n) ≤ B → k (n + 1) = k n + 1) → Filter.Tendsto k Filter.atTop Filter.atTop
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m13
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
