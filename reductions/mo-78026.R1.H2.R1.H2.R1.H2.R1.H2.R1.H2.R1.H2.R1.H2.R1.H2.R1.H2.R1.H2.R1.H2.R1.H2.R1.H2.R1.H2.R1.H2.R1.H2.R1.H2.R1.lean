import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance termBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance termBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance termBoundDualNormed : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance termBoundDualSpace : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
private abbrev PrimitiveLocalData := ℝ × (ℝ × (Plane →L[ℝ] ℝ))
private def primitiveLocalPolynomial (z : PrimitiveLocalData) : TensorFiber :=
  (z.1^2*z.2.1^2) • z.2.2.smulRight z.2.2
private lemma primitiveLocalPolynomial_smooth : ContDiff ℝ ∞ primitiveLocalPolynomial := by
  unfold primitiveLocalPolynomial
  exact ((contDiff_fst.pow 2).mul (contDiff_snd.fst.pow 2)).smul
    (contDiff_snd.snd.smulRight contDiff_snd.snd)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance termBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance termBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance termBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance termBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
omit [CompactSpace M] in
lemma primitive_term_localized (amp phi : M → ℝ)
    (hphi : ContMDiff planeModel 𝓘(ℝ) ∞ phi) (i : B.centers)
    {y : JetPolynomial.Base} (hy : y ∈ (chart (i : M)).target) :
    B.bundleLocalize B.tensorTriv i
      (fun p => (amp p)^2 • phaseDifferentialSquare phi p) y =
      primitiveLocalPolynomial (B.chartWeight i y,
        (amp ((chart (i : M)).symm y),B.phaseCovectorRead i phi y)) := by
  let p := (chart (i : M)).symm y
  have hp : p ∈ (chart (i : M)).source := (chart (i : M)).map_target hy
  have hpy : chart (i : M) p = y := (chart (i : M)).right_inv hy
  change (chart (i : M)).target.indicator (fun x => (B.weight i ((chart (i : M)).symm x))^2 •
    (B.tensorTriv i).continuousLinearMapAt ℝ ((chart (i : M)).symm x)
      ((amp ((chart (i : M)).symm x))^2 • phaseDifferentialSquare phi ((chart (i : M)).symm x))) y = _
  rw [indicator_of_mem hy,map_smul,smul_smul]
  change (B.weight i p^2*amp p^2) •
    (B.tensorTriv i).continuousLinearMapAt ℝ p (phaseDifferentialSquare phi p) = _
  unfold phaseDifferentialSquare
  erw [B.tensor_frame_square i hp,B.covectorFrame_mfderiv phi hphi i hp,hpy]
  simp only [primitiveLocalPolynomial,chartWeight,indicator_of_mem hy]
  rfl
theorem primitive_term_tensor_C1_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ amp phi : M → ℝ,
      ContMDiff planeModel 𝓘(ℝ) ∞ amp → ContMDiff planeModel 𝓘(ℝ) ∞ phi →
      (∀ i p, p ∈ tsupport (B.weight i) →
        |amp p| ≤ D ∧ ‖fderiv ℝ (amp ∘ (chart (i : M)).symm) (chart (i : M) p)‖ ≤ D) →
      (∀ i y, y ∈ (B.chartWeightCompact i : Set JetPolynomial.Base) →
        ‖B.phaseCovectorRead i phi y‖ ≤ D ∧
          ‖fderiv ℝ (B.phaseCovectorRead i phi) y‖ ≤ D) →
      B.TensorWeightedBound 1 1 E (fun p => (amp p)^2 • phaseDifferentialSquare phi p) := by
  classical
  have hwcompact (i : B.centers) : HasCompactSupport (B.chartWeight i) :=
    (B.chartWeightCompact i).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (B.supportedChartWeight i).tsupport_subset
  choose W hW hw using fun i => compact_smooth_bound (B.chartWeight_smooth i) (hwcompact i) 1
  let R : ℝ := 1+D+∑ i : B.centers, W i
  have hsum : 0 ≤ ∑ i : B.centers, W i := Finset.sum_nonneg (fun i _ => hW i)
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hDR : D ≤ R := by dsimp only [R]; linarith
  have hWR (i : B.centers) : W i ≤ R := by
    have hh := Finset.single_le_sum (fun j _ => hW j) (Finset.mem_univ i)
    dsimp only [R]
    linarith
  obtain ⟨K,hK,hpoly⟩ := compact_coefficient_bound uniqueDiffOn_univ
    (isCompact_closedBall (0 : PrimitiveLocalData) R) (subset_univ _)
    primitiveLocalPolynomial_smooth.contDiffOn 1
  refine ⟨K*R,mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hR),?_⟩
  intro amp phi hamp hphi hampBound hphiBound
  let T : ∀ p : M, CovariantTwoTensor p := fun p => (amp p)^2 • phaseDifferentialSquare phi p
  have hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (T p)) :=
    (hamp.pow 2).smul_section (B.phaseDifferentialSquare_smooth phi hphi)
  have hpoint (i : B.centers) (y : JetPolynomial.Base)
      (hy : y ∈ (B.chartWeightCompact i : Set JetPolynomial.Base)) :
      ‖B.bundleLocalize B.tensorTriv i T y‖ ≤ K*R ∧
      ‖fderiv ℝ (B.bundleLocalize B.tensorTriv i T) y‖ ≤ K*R := by
    rcases hy with ⟨p,hp,rfl⟩
    have hpS := B.weight_support i hp
    have hyT := (chart (i : M)).map_source hpS
    let a : JetPolynomial.Base → ℝ := amp ∘ (chart (i : M)).symm
    let v : JetPolynomial.Base → Plane →L[ℝ] ℝ := B.phaseCovectorRead i phi
    let X : JetPolynomial.Base → PrimitiveLocalData := fun x => (B.chartWeight i x,(a x,v x))
    have ha : ContDiffAt ℝ ∞ a (chart (i : M) p) :=
      ((hamp.comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn).contDiffAt
        ((chart (i : M)).open_target.mem_nhds hyT)
    have hv : ContDiffAt ℝ ∞ v (chart (i : M) p) :=
      (B.phaseCovectorRead_smoothOn i phi hphi).contDiffAt
        ((chart (i : M)).open_target.mem_nhds hyT)
    have hw' := (B.chartWeight_smooth i).contDiffAt (x := chart (i : M) p)
    have hX : ContDiffAt ℝ ∞ X (chart (i : M) p) := hw'.prodMk (ha.prodMk hv)
    have haw := hampBound i p hp
    have hvw := hphiBound i (chart (i : M) p) ⟨p,hp,rfl⟩
    have hweight : ‖B.chartWeight i (chart (i : M) p)‖ ≤ R :=
      ((hw i).norm_le (mem_univ _)).trans (hWR i)
    have hweightD : ‖fderiv ℝ (B.chartWeight i) (chart (i : M) p)‖ ≤ R := by
      have hh := (hw i).deriv_le zero_lt_one le_rfl (mem_univ (chart (i : M) p))
      simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hh
      exact hh.trans (hWR i)
    have ha0 : ‖a (chart (i : M) p)‖ ≤ R := by
      simpa only [a,Function.comp_apply,(chart (i : M)).left_inv hpS,Real.norm_eq_abs] using haw.1.trans hDR
    have hXnorm : ‖X (chart (i : M) p)‖ ≤ R := by
      simpa only [X,Prod.norm_def,max_le_iff] using
        And.intro hweight (And.intro ha0 (hvw.1.trans hDR))
    have hDX : ‖fderiv ℝ X (chart (i : M) p)‖ ≤ R := by
      rw [((hw'.differentiableAt (by simp)).hasFDerivAt.prodMk
        ((ha.differentiableAt (by simp)).hasFDerivAt.prodMk
          (hv.differentiableAt (by simp)).hasFDerivAt)).fderiv]
      simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def,max_le_iff]
      exact ⟨hweightD,haw.2.trans hDR,hvw.2.trans hDR⟩
    have hball : X (chart (i : M) p) ∈ Metric.closedBall (0 : PrimitiveLocalData) R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hXnorm
    have hvalue : ‖primitiveLocalPolynomial (X (chart (i : M) p))‖ ≤ K := by
      simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_zero] using hpoly 0 (by omega) _ hball
    have hderiv : ‖fderiv ℝ primitiveLocalPolynomial (X (chart (i : M) p))‖ ≤ K := by
      simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using hpoly 1 le_rfl _ hball
    have he : B.bundleLocalize B.tensorTriv i T =ᶠ[𝓝 (chart (i : M) p)]
        primitiveLocalPolynomial ∘ X := by
      filter_upwards [(chart (i : M)).open_target.mem_nhds hyT] with x hx
      exact B.primitive_term_localized amp phi hphi i hx
    refine ⟨?_,?_⟩
    · rw [he.self_of_nhds]
      exact hvalue.trans (le_mul_of_one_le_right (zero_le_one.trans hK) hR)
    · rw [he.fderiv_eq,fderiv_comp (chart (i : M) p)
        (primitiveLocalPolynomial_smooth.differentiable (by simp) _)
        (hX.differentiableAt (by simp))]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hderiv hDX (norm_nonneg _) (zero_le_one.trans hK))
  intro i j hj y _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  by_cases hy : y ∈ (B.chartWeightCompact i : Set JetPolynomial.Base)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero] using (hpoint i y hy).1
    · simpa only [norm_iteratedFDeriv_one] using (hpoint i y hy).2
  · have hz : iteratedFDeriv ℝ j (B.bundleLocalize B.tensorTriv i T) y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      exact hy ((localize_tsupport (i : M) (B.weight_support i) _)
        (tsupport_iteratedFDeriv_subset j hh))
    rw [hz,norm_zero]
    exact mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hR)
theorem primitive_term_background_C1_bound (A : SmoothingAtlas M) {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ amp phi : M → ℝ,
      ContMDiff planeModel 𝓘(ℝ) ∞ amp → ContMDiff planeModel 𝓘(ℝ) ∞ phi →
      (∀ i p, p ∈ tsupport (B.weight i) →
        |amp p| ≤ D ∧ ‖fderiv ℝ (amp ∘ (chart (i : M)).symm) (chart (i : M) p)‖ ≤ D) →
      (∀ i y, y ∈ (B.chartWeightCompact i : Set JetPolynomial.Base) →
        ‖B.phaseCovectorRead i phi y‖ ≤ D ∧
          ‖fderiv ℝ (B.phaseCovectorRead i phi) y‖ ≤ D) →
      A.TensorWeightedBound 1 1 E (fun p => (amp p)^2 • phaseDifferentialSquare phi p) := by
  obtain ⟨E,hE,hbound⟩ := B.primitive_term_tensor_C1_bound hD
  obtain ⟨C,hC,hchange⟩ := B.tensorWeightedBound_change_atlas A 1
  refine ⟨C*E,mul_nonneg hC hE,?_⟩
  intro amp phi hamp hphi ha hp
  exact hchange _ 1 E zero_lt_one le_rfl hE
    ((hamp.pow 2).smul_section (B.phaseDifferentialSquare_smooth phi hphi))
    (hbound amp phi hamp hphi ha hp)
end SmoothingAtlas
namespace SmoothPrimitiveFamily
variable {ι : Type*} [Fintype ι] {u : ∀ p : M, CovariantTwoTensor p}
theorem term_background_C1_bound (B A : SmoothingAtlas M) {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ d : SmoothPrimitiveFamily ι u,
      (∀ a i p, p ∈ tsupport (B.weight i) →
        |d.amplitude a p| ≤ D ∧
          ‖fderiv ℝ (d.amplitude a ∘ (chart (i : M)).symm) (chart (i : M) p)‖ ≤ D) →
      (∀ a i y, y ∈ (B.chartWeightCompact i : Set JetPolynomial.Base) →
        ‖B.phaseCovectorRead i (d.phase a) y‖ ≤ D ∧
          ‖fderiv ℝ (B.phaseCovectorRead i (d.phase a)) y‖ ≤ D) →
      ∀ a, A.TensorWeightedBound 1 1 E (d.term a) := by
  obtain ⟨E,hE,hbound⟩ := B.primitive_term_background_C1_bound A hD
  exact ⟨E,hE,fun d ha hp a => hbound (d.amplitude a) (d.phase a)
    (d.smoothAmplitude a) (d.smoothPhase a) (ha a) (hp a)⟩
end SmoothPrimitiveFamily
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance uniformTermFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformTermFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem uniform_corrected_term_C1 {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F)) {D : ℝ} (hD : 0 ≤ D) :
    ∃ pt wt mt : ℝ, 0 < pt ∧ 0 < wt ∧ 0 < mt ∧
      ∀ Dw : ℝ, 0 ≤ Dw → ∃ E : ℝ, 0 ≤ E ∧
      ∀ (ell : d.B.centers → Fin 3 → SmallModes.Base) (psi : (d.B.centers × Fin 3) → M → ℝ),
      (∀ i j, ‖ell i j-(d.P i).ξ j‖ < pt) →
      (∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a)) →
      (∀ a, tsupport (psi a) ⊆ tsupport (d.B.weight a.1)) →
      (∀ a p, |psi a p-d.B.weight a.1 p| < wt) →
      (∀ a, d.B.WeightedBound 1 1 Dw (psi a)) →
      ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 1 mt (G-F) → A.WeightedBound 1 2 D G →
      ∀ f : SmoothPrimitiveFamily (d.B.centers × Fin 3) (g.inner-inducedTensor (r • G)),
      f.phase = d.perturbedPhases ell →
      f.amplitude = d.B.correctedPrimitiveAmplitude d.basis psi (d.perturbedPhases ell)
        (g.inner-inducedTensor (r • G)) →
      ∀ a, A.TensorWeightedBound 1 1 E (f.term a) := by
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hamp⟩ := d.uniform_actual_amplitude_C1 hF r href
  obtain ⟨Du,hDu,hu⟩ := A.uniform_remainder_C1_bound d.B g r hD
  obtain ⟨V,hV,hv⟩ := d.perturbed_phase_C1_bound
  refine ⟨min pt 1,wt,mt,lt_min hpt zero_lt_one,hwt,hmt,?_⟩
  intro Dw hDw
  obtain ⟨R,hR,hampBound⟩ := hamp Dw Du hDw hDu
  let T := max R V
  have hT : 0 ≤ T := (zero_le_one.trans hR).trans (le_max_left _ _)
  obtain ⟨E,hE,hterm⟩ := d.B.primitive_term_background_C1_bound A hT
  refine ⟨E,hE,?_⟩
  intro ell psi hell hpsi hs hclose hbpsi G hG hnear hGbound f hfphase hfamp a
  have hampa := hampBound ell psi (fun i j => (hell i j).trans_le (min_le_left _ _))
    hpsi hs hclose hbpsi G hG hnear (hu G hG hGbound)
  apply hterm (f.amplitude a) (f.phase a) (f.smoothAmplitude a) (f.smoothPhase a)
  · intro i p hp
    rw [hfamp]
    have h := hampa i a p hp
    exact ⟨h.1.trans (le_max_left _ _),h.2.trans (le_max_left _ _)⟩
  · intro i y hy
    obtain ⟨p,hp,rfl⟩ := hy
    rw [hfphase]
    have h := hv ell (fun i j => (hell i j).le.trans (min_le_right _ _)) i a p hp
    exact ⟨h.1.trans (le_max_right _ _),h.2.trans (le_max_right _ _)⟩
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_scaled_path_bound (g : SmoothMetric M) (r : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → A.WeightedBound 1 2 D G →
      (∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p)) →
      (∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      A.TensorWeightedBound 1 1 C
        (inducedTensor (r • G)+s • (g.inner-inducedTensor (r • G))) := by
  obtain ⟨C,hC,hbound⟩ := A.uniform_short_path_tensor_bound g (mul_nonneg (abs_nonneg r) hD) 1
  refine ⟨C,hC,?_⟩
  intro G hG hb hI hshort s hs hs1
  have hscaled := space_smul_contMDiff hG r
  have hgb := A.weightedBound_const_smul hG hb r
  have hh := hbound (r • G) hscaled hI hshort hgb s hs hs1
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
local instance mainFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance mainFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance mainDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance mainDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance mainSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance mainSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
omit [SecondCountableTopology M] in
theorem isometric_immersion_of_spherical_immersion (g : SmoothMetric M)
    {I : M → Space} (hI : ContMDiff planeModel spaceModel ∞ I)
    (hunit : ∀ p, ‖I p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel I p)) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M g W := by
  classical
  obtain ⟨A⟩ := exists_smoothingAtlas (M := M)
  obtain ⟨r,D,c,hr,hr1,hD,hc,_hIb,_hIm,hIs,hstart⟩ :=
    A.reference_circular_starting_family g hI hunit hImm zero_lt_one
  let gref := A.shortRemainderMetric g (space_smul_contMDiff hI r) hIs
  have href : gref.inner = g.inner-inducedTensor (r • I) := rfl
  obtain ⟨C,hC,hpath⟩ := A.uniform_scaled_path_bound g r hD
  obtain ⟨d⟩ := A.exists_reference_circular_atlas gref g hc (show 0 ≤ C+1 by linarith)
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hterm⟩ := d.uniform_corrected_term_C1 hI r href hD
  let m := Fintype.card (d.B.centers × Fin 3)
  let e : Fin m ≃ (d.B.centers × Fin 3) := (Fintype.equivFin _).symm
  obtain ⟨mapTol,delta,W,hmapTol,hmapLe,_hdelta,_hdeltaR,hW,hcycles⟩ :=
    d.corrected_cycles hI r href hpt hwt hmt e
  obtain ⟨E,hE,hterms⟩ := hterm (W 1) (hW 1)
  obtain ⟨N,hN,hrealize⟩ := A.independent_circular_realization g c C d.B
    d.radius d.L (fun i => ‖(d.P i).ξ‖+1) d.L_pos d.region
    d.weight_nonneg d.weight_positive d.convex m E hE
  obtain ⟨q,hindex,houter,_hchart,hpart,hell,hphase,hweights,hweightClose,hcorrect⟩ :=
    hcycles N hN
  obtain ⟨G,g₀,normal,hG,_hu,hG₀,hg₀,⟨good⟩,_hn,hnear,hGb,hlower,_hgm,hshort,hgeom⟩ :=
    hstart (N*m) d.B q mapTol hmapTol
  obtain ⟨f,dCirc,hamp,hphi,hcurves,_hrad,_houter',_hchart',hlinear,hconvex,hcycle,hcyclePhase,_htotal⟩ :=
    hcorrect G hG hnear
  have hnear' : A.WeightedBound 1 1 mt (G-I) :=
    fun i => (hnear i).mono_const hmapLe
  have hcopy (k : Fin N) (b : d.B.centers × Fin 3) :
      (finProdFinEquiv (k,e.symm b)).divNat = k ∧
        e (finProdFinEquiv (k,e.symm b)).modNat = b := by
    have hh := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,e.symm b))
    exact ⟨hh.1,by rw [hh.2,e.apply_symm_apply]⟩
  have hell' (k : Fin N) (i : d.B.centers) (j : Fin 3) :
      ‖d.cycleLinearParts e q k i j-(d.P i).ξ j‖ < pt := by
    have h := hphase (finProdFinEquiv (k,e.symm (i,j)))
    simpa only [ReferenceCircularAtlas.cycleLinearParts,
      (hcopy k (i,j)).2] using h
  have htermBound (k : Fin N) (a : Fin m) :
      A.TensorWeightedBound 1 1 E ((f k).term a) := by
    let f' := (f k).reindex e.symm
    have hp' : f'.phase = d.perturbedPhases (d.cycleLinearParts e q k) := by
      funext b
      exact (hphi k (e.symm b)).trans (congrArg _ (e.apply_symm_apply b))
    have ha' : f'.amplitude = d.B.correctedPrimitiveAmplitude d.basis
        (d.cycleWeights e q k) (d.perturbedPhases (d.cycleLinearParts e q k))
        (g.inner-inducedTensor (r • G)) := by
      funext b
      exact (hamp k (e.symm b)).trans (congrArg _ (e.apply_symm_apply b))
    have hnon (b : d.B.centers × Fin 3) :
        ContMDiff planeModel 𝓘(ℝ) ∞ (d.cycleWeights e q k b) := by
      let a : Fin (N*m) := finProdFinEquiv (k,e.symm b)
      have hh : e a.modNat = b := (hcopy k b).2
      have hrsmall : (q.radius a)^2 < (d.radius b.1)^2 := by
        have hrpos := q.radius_pos a
        have hro := q.radius_outer a
        rw [houter a,hh] at hro
        nlinarith [d.radius_pos b.1]
      exact (shrinkingCircularWeight_smooth (b.1 : M) (d.B.weight b.1)
        (d.B.weight_smooth b.1) (d.region b.1) hrsmall).1
    have hsupp (b : d.B.centers × Fin 3) :
        tsupport (d.cycleWeights e q k b) ⊆ tsupport (d.B.weight b.1) := by
      apply closure_mono
      intro p hp
      change d.cycleWeights e q k b p ≠ 0 at hp
      change d.B.weight b.1 p ≠ 0
      intro hz
      exact hp (by simp only [ReferenceCircularAtlas.cycleWeights,shrinkingCircularWeight,hz,zero_mul])
    have hb := hterms (d.cycleLinearParts e q k) (d.cycleWeights e q k) (hell' k)
      hnon hsupp (hweightClose k) (fun b => hweights k b 1) G hG hnear' hGb f' hp' ha' (e a)
    change A.TensorWeightedBound 1 1 E ((f k).term (e.symm (e a))) at hb
    simpa only [e.symm_apply_apply] using hb
  have hshort' : ∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v := by
    intro p v
    change inducedTensor (r • G) p v v ≤ _
    rw [← hg₀]
    exact hshort p v
  have hpBound (k : Fin N) : A.TensorWeightedBound 1 1 C
      (g₀.inner+((k.val : ℝ)/(N : ℝ)) • (g.inner-inducedTensor (r • G))) := by
    rw [hg₀]
    exact hpath G hG hGb (hG₀.mfderiv_injective) hshort' _
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast k.isLt.le))
  have hcv (a : Fin (N*m)) : dCirc.convexPart a = d.L (dCirc.curves a).index := by
    rw [hconvex,hpart,hcurves,hindex]
  have hlin (a : Fin (N*m)) : ‖dCirc.linearPart a‖ ≤ ‖(d.P (dCirc.curves a).index).ξ‖+1 := by
    rw [hlinear,hcurves,hindex]
    exact hell a
  have htarget : g.inner = g₀.inner+(g.inner-inducedTensor (r • G)) := by
    rw [hg₀]
    abel
  have hgeom' : FiniteBoundaryGeometry dCirc.curves
      (boundaryCrossingSet dCirc.curves univ) (r • G) normal := by
    rw [hcurves]
    exact hgeom
  obtain ⟨F,hF,_hgood⟩ := hrealize g₀ hlower _ f htermBound hpBound dCirc
    hcycle hcyclePhase hcv hlin g htarget (r • G) normal hG₀ good hgeom'
  exact ⟨F,hF⟩
theorem smooth_isometric_immersion_conditional (g : SmoothMetric M)
    (hW : PublishedInputs.WhitneySurfaceInput M) :
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F := by
  obtain ⟨I,hI,hunit,hImm,_⟩ := metricPhaseData_of_whitney g hW
  exact isometric_immersion_of_spherical_immersion g hI hunit hImm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V : Type*} [NormedAddCommGroup V]
public def chartPushforward (p : M) (δ : Base → V) : M → V :=
  (chart p).source.indicator (δ ∘ chart p)
lemma chartPushforward_source (p : M) (δ : Base → V) {q : M}
    (hq : q ∈ (chart p).source) : chartPushforward p δ q = δ (chart p q) :=
  indicator_of_mem hq _
lemma chartPushforward_zero_off (p : M) (δ : Base → V) {q : M}
    (hq : q ∉ (chart p).symm '' tsupport δ) : chartPushforward p δ q = 0 := by
  by_cases hs : q ∈ (chart p).source
  · rw [chartPushforward_source p δ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hq ⟨chart p q,hz,(chart p).left_inv hs⟩
  · exact indicator_of_notMem hs _
variable [T2Space M]
lemma chartPushforward_tsupport (p : M) {δ : Base → V}
    (hc : HasCompactSupport δ) (hs : tsupport δ ⊆ (chart p).target) :
    tsupport (chartPushforward p δ) ⊆ (chart p).symm '' tsupport δ := by
  have hK : IsCompact ((chart p).symm '' tsupport δ) :=
    hc.image_of_continuousOn ((chart p).symm.continuousOn.mono hs)
  apply closure_minimal _ hK.isClosed
  intro q hq
  by_contra hn
  exact hq (chartPushforward_zero_off p δ hn)
variable [IsManifold planeModel ∞ M] [NormedSpace ℝ V]
lemma chartPushforward_smooth (p : M) {δ : Base → V}
    (hd : ContDiff ℝ ∞ δ) (hc : HasCompactSupport δ)
    (hs : tsupport δ ⊆ (chart p).target) :
    ContMDiff planeModel 𝓘(ℝ,V) ∞ (chartPushforward p δ) := by
  intro q
  by_cases hq : q ∈ tsupport (chartPushforward p δ)
  · obtain ⟨z,hz,rfl⟩ := chartPushforward_tsupport p hc hs hq
    have hsource := (chart p).map_target (hs hz)
    have hlocal := hd.contMDiff.contMDiffAt.comp _
      ((chart_smooth p).contMDiffAt ((chart p).open_source.mem_nhds hsource))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(chart p).open_source.mem_nhds hsource] with y hy
    exact chartPushforward_source p δ hy
  · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hq)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PublishedInputs
theorem smooth_lower_dimensional_image_null {n : ℕ} (hn : 4 ≤ n)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : volume (f '' U) = 0 := by
  let : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin 3)) := inferInstance
  let : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (n - 3))) := inferInstance
  let : ContinuousSMul ℝ
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (n - 3))) :=
    Prod.continuousSMul
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (n - 3)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp; omega)
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ _ _).comp L.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := f ∘ P
  have hfd (x : EuclideanSpace ℝ (Fin n)) (hx : P x ∈ U) :
      DifferentiableAt ℝ f (P x) :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hg (x : EuclideanSpace ℝ (Fin n)) (hx : P x ∈ U) :
      DifferentiableAt ℝ g x := (hfd x hx).comp x P.differentiableAt
  let k : Fin (n - 3) := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin (n - 3)) := PiLp.single 2 k 1
  have hv : v ≠ 0 := by
    intro he
    have he' := congrArg (fun z : EuclideanSpace ℝ (Fin (n - 3)) => z k) he
    exact one_ne_zero (by simpa only [v, PiLp.single_apply, ite_true, PiLp.zero_apply] using he')
  have hP : P (L.symm (0,v)) = 0 := by
    change (L (L.symm (0,v))).1 = 0
    rw [L.apply_symm_apply]
  have hdet (x : EuclideanSpace ℝ (Fin n)) (hx : P x ∈ U) :
      LinearMap.det (fderiv ℝ g x).toLinearMap = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    intro hi
    have hd : fderiv ℝ g x = (fderiv ℝ f (P x)).comp P := by
      change fderiv ℝ (f ∘ P) x = _
      rw [fderiv_comp x (hfd x hx) P.differentiableAt,
        P.fderiv]
    have he : fderiv ℝ g x (L.symm (0,v)) = fderiv ℝ g x 0 := by
      rw [hd]
      simp only [ContinuousLinearMap.comp_apply, hP, map_zero]
    have hz : L.symm (0,v) = 0 := hi he
    have he' := congrArg (fun z => (L z).2) hz
    exact hv (by simpa using he')
  have hnull : volume (g '' (P ⁻¹' U)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ g x)
    · intro x hx
      exact (hg x hx).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact hdet x hx
  have he : g '' (P ⁻¹' U) = f '' U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨P x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨L.symm (x,0),?_,?_⟩
      · simpa [P] using hx
      · change f (P (L.symm (x,0))) = f x
        congr 1
        simp [P]
  rwa [he] at hnull
theorem smooth_lower_dimensional_range_null {n : ℕ} (hn : 4 ≤ n)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ ∞ f) : volume (Set.range f) = 0 := by
  simpa only [Set.image_univ] using
    smooth_lower_dimensional_image_null hn f Set.univ isOpen_univ hf.contDiffOn
theorem smooth_coordinate_parameter_image_null {n : ℕ} (hn : 4 ≤ n)
    (f : ((Fin 2 → ℝ) × ℝ) → EuclideanSpace ℝ (Fin n))
    (U : Set ((Fin 2 → ℝ) × ℝ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : volume (f '' U) = 0 := by
  let : ContinuousSMul ℝ ((Fin 2 → ℝ) × ℝ) := Prod.continuousSMul
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ((Fin 2 → ℝ) × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hc : ContDiffOn ℝ ∞ (f ∘ L) (L ⁻¹' U) :=
    hf.comp L.contDiff.contDiffOn (fun _ hx => hx)
  have hnull := smooth_lower_dimensional_image_null hn (f ∘ L) (L ⁻¹' U)
    (hU.preimage L.continuous) hc
  have he : (f ∘ L) '' (L ⁻¹' U) = f '' U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L.symm x,by simpa using hx,by simp⟩
  rwa [he] at hnull
theorem smooth_coordinate_parameter_range_null {n : ℕ} (hn : 4 ≤ n)
    (f : ((Fin 2 → ℝ) × ℝ) → EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ ∞ f) : volume (Set.range f) = 0 := by
  simpa only [Set.image_univ] using
    smooth_coordinate_parameter_image_null hn f Set.univ isOpen_univ hf.contDiffOn
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def tangentRay (b : Bool) (t : ℝ) : Base :=
  if b then ![t,1] else ![1,t]
lemma tangentRay_ne_zero (b : Bool) (t : ℝ) : tangentRay b t ≠ 0 := by
  cases b <;> intro h
  · have hh := congrFun h 0
    norm_num [tangentRay] at hh
  · have hh := congrFun h 1
    norm_num [tangentRay] at hh
lemma tangentRay_smooth (b : Bool) : ContDiff ℝ ∞ (tangentRay b) := by
  cases b <;> apply contDiff_pi.mpr <;> intro i <;> fin_cases i <;>
    first | exact contDiff_id | exact contDiff_const
lemma exists_tangentRay {v : Base} (hv : v ≠ 0) :
    ∃ (b : Bool) (t c : ℝ), c ≠ 0 ∧ v = c • tangentRay b t := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [h0,h1]
    refine ⟨true,v 0 / v 1,v 1,h1,?_⟩
    ext i
    fin_cases i
    · change v 0 = v 1 * (v 0 / v 1)
      field_simp
    · change v 1 = v 1 * 1
      rw [mul_one]
  · refine ⟨false,v 1 / v 0,v 0,h0,?_⟩
    ext i
    fin_cases i
    · change v 0 = v 0 * 1
      rw [mul_one]
    · change v 1 = v 0 * (v 1 / v 0)
      field_simp
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def graphProjection (a : V) : V × ℝ →L[ℝ] V :=
  ContinuousLinearMap.fst ℝ V ℝ -
    (ContinuousLinearMap.snd ℝ V ℝ).smulRight a
@[simp] lemma graphProjection_apply (a : V) (x : V × ℝ) :
    graphProjection a x = x.1 - x.2 • a := rfl
lemma graphProjection_comp_injective (a : V) (H : Base →L[ℝ] V × ℝ)
    (hH : Function.Injective H)
    (ha : ∀ b t, (H (tangentRay b t)).2 ≠ 0 →
      a ≠ ((H (tangentRay b t)).2)⁻¹ • (H (tangentRay b t)).1) :
    Function.Injective ((graphProjection a).comp H) := by
  have hker (v : Base) (hv : graphProjection a (H v) = 0) : v = 0 := by
    by_contra hn
    obtain ⟨b,t,c,hc,he⟩ := exists_tangentRay hn
    have hz : graphProjection a (H (tangentRay b t)) = 0 := by
      rw [he,map_smul,map_smul] at hv
      exact (smul_eq_zero.mp hv).resolve_left hc
    have hfst : (H (tangentRay b t)).1 = (H (tangentRay b t)).2 • a :=
      sub_eq_zero.mp hz
    have hlast : (H (tangentRay b t)).2 ≠ 0 := by
      intro hlast
      have hh : H (tangentRay b t) = H 0 := by
        rw [map_zero]
        apply Prod.ext
        · change (H (tangentRay b t)).1 = 0
          simpa only [hlast,zero_smul] using hfst
        · exact hlast
      exact tangentRay_ne_zero b t (hH hh)
    apply ha b t hlast
    rw [hfst,smul_smul,inv_mul_cancel₀ hlast,one_smul]
  intro v w h
  apply sub_eq_zero.mp
  apply hker
  change graphProjection a (H v) = graphProjection a (H w) at h
  rw [map_sub,map_sub,h,sub_self]
lemma weightedJet_smooth {w : Base → ℝ} {l : Base → V}
    (hw : ContDiff ℝ ∞ w) (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ (weightedJet w l) := by
  exact (hw.smul (hl.fderiv_right (m := ∞) (by simp))).sub
    ((hw.fderiv_right (m := ∞) (by simp)).smulRight hl)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {n : ℕ}
public abbrev ProjectionTarget (n : ℕ) := EuclideanSpace ℝ (Fin n)
public def tangentSlope (H : Base → Base →L[ℝ] ProjectionTarget n × ℝ)
    (b : Bool) (z : Base × ℝ) : ProjectionTarget n :=
  ((H z.1 (tangentRay b z.2)).2)⁻¹ • (H z.1 (tangentRay b z.2)).1
public def tangentSlopeDomain (H : Base → Base →L[ℝ] ProjectionTarget n × ℝ)
    (b : Bool) : Set (Base × ℝ) :=
  {z | (H z.1 (tangentRay b z.2)).2 ≠ 0}
lemma tangentSlopeDomain_open {H : Base → Base →L[ℝ] ProjectionTarget n × ℝ}
    (hH : ContDiff ℝ ∞ H) (b : Bool) : IsOpen (tangentSlopeDomain H b) := by
  exact isOpen_compl_singleton.preimage ((hH.comp contDiff_fst).clm_apply
    ((tangentRay_smooth b).comp contDiff_snd)).continuous.snd
lemma tangentSlope_smoothOn {H : Base → Base →L[ℝ] ProjectionTarget n × ℝ}
    (hH : ContDiff ℝ ∞ H) (b : Bool) :
    ContDiffOn ℝ ∞ (tangentSlope H b) (tangentSlopeDomain H b) := by
  have h := (hH.comp contDiff_fst).clm_apply
    ((tangentRay_smooth b).comp contDiff_snd)
  exact (h.snd.contDiffOn.inv (fun _ hx => hx)).smul h.fst.contDiffOn
theorem tangentSlope_image_null (hn : 4 ≤ n)
    {H : Base → Base →L[ℝ] ProjectionTarget n × ℝ}
    (hH : ContDiff ℝ ∞ H) (b : Bool) :
    volume (tangentSlope H b '' tangentSlopeDomain H b) = 0 :=
  PublishedInputs.smooth_coordinate_parameter_image_null hn _ _
    (tangentSlopeDomain_open hH b) (tangentSlope_smoothOn hH b)
theorem exists_common_projection_parameter (hn : 4 ≤ n)
    {ι : Type*} [Countable ι]
    (H : ι → Base → Base →L[ℝ] ProjectionTarget n × ℝ)
    (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (U : Set (ProjectionTarget n)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, ∀ i x, Function.Injective (H i x) →
      Function.Injective ((graphProjection a).comp (H i x)) := by
  let bad : Set (ProjectionTarget n) :=
    ⋃ i, ⋃ b : Bool, tangentSlope (H i) b '' tangentSlopeDomain (H i) b
  have hbad : volume bad = 0 :=
    measure_iUnion_null (fun i => measure_iUnion_null (fun b =>
      tangentSlope_image_null hn (hH i) b))
  have hae : ∀ᵐ a ∂volume, a ∉ bad := by
    simp only [ae_iff, not_not]
    change volume bad = 0
    exact hbad
  obtain ⟨a,hUa,ha⟩ := (Measure.dense_of_ae hae).inter_open_nonempty U hU hne
  refine ⟨a,hUa,fun i x hi => graphProjection_comp_injective a (H i x) hi ?_⟩
  intro b t ht he
  apply ha
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,⟨(x,t),ht,he.symm⟩⟩⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
theorem chart_map_replacement (p : M) {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {f₀ F : Base → ProjectionTarget 3} (hF : ContDiff ℝ ∞ F) (hf₀ : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport (F-f₀))
    (hs : tsupport (F-f₀) ⊆ (chart p).target)
    {O : Set Base} (hO : IsOpen O)
    (hmatch : EqOn (f ∘ (chart p).symm) f₀ O) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      (∀ q ∈ (chart p).source, chart p q ∈ O →
        g =ᶠ[𝓝 q] F ∘ chart p) ∧
      ∀ q ∉ (chart p).symm '' tsupport (F-f₀), g =ᶠ[𝓝 q] f := by
  let δ := F-f₀
  let g := f+chartPushforward p δ
  refine ⟨g,hf.add (chartPushforward_smooth p (hF.sub hf₀) hc hs),?_,?_⟩
  · intro q hq hOq
    filter_upwards [(chart p).open_source.mem_nhds hq,
      ((chart p).continuousAt hq).preimage_mem_nhds (hO.mem_nhds hOq)] with y hy hOy
    have hm := hmatch hOy
    change f ((chart p).symm (chart p y)) = f₀ (chart p y) at hm
    rw [(chart p).left_inv hy] at hm
    change f y+chartPushforward p δ y = F (chart p y)
    rw [chartPushforward_source p δ hy,hm]
    exact add_sub_cancel _ _
  · intro q hq
    have hn : q ∉ tsupport (chartPushforward p δ) :=
      fun h => hq (chartPushforward_tsupport p hc hs h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change f y+chartPushforward p δ y = f y
    rw [hy]
    exact add_zero _
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma chart_germ_immersion_iff (p : M) {q : M} (hq : q ∈ (chart p).source)
    {g : M → ProjectionTarget 3} {G : Base → ProjectionTarget 3}
    (hG : ContDiff ℝ ∞ G) (he : g =ᶠ[𝓝 q] G ∘ chart p) :
    Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g q) ↔
      Function.Injective (fderiv ℝ G (chart p q)) := by
  have hGc : ContMDiff 𝓘(ℝ,Base) 𝓘(ℝ,ProjectionTarget 3) ∞ G := hG.contMDiff
  rw [he.mfderiv_eq,mfderiv_comp q (hGc.mdifferentiable (by simp)).mdifferentiableAt
    ((chart_mdifferentiable p).mdifferentiableAt hq),mfderiv_eq_fderiv]
  change Function.Injective (fderiv ℝ G (chart p q) ∘
    mfderiv planeModel 𝓘(ℝ,Base) (chart p) q) ↔ _
  constructor
  · intro hi
    exact hi.of_comp_right ((chart_mdifferentiable p).mfderiv_surjective hq)
  · intro hi
    exact hi.comp ((chart_mdifferentiable p).mfderiv_injective hq)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def tangentRayVelocity (b : Bool) : Base :=
  if b then ![1,0] else ![0,1]
lemma tangentRay_hasDerivAt (b : Bool) (t : ℝ) :
    HasDerivAt (tangentRay b) (tangentRayVelocity b) t := by
  apply hasDerivAt_pi.mpr
  intro i
  cases b <;> fin_cases i <;>
    first | exact hasDerivAt_id t | exact hasDerivAt_const t _
lemma tangentRayVelocity_ne_zero (b : Bool) : tangentRayVelocity b ≠ 0 := by
  cases b <;> intro h
  · have hh := congrFun h 1
    norm_num [tangentRayVelocity] at hh
  · have hh := congrFun h 0
    norm_num [tangentRayVelocity] at hh
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma hasFDerivAt_graph_slope {f : E → V × ℝ} {D : E →L[ℝ] V × ℝ} {x : E}
    (hf : HasFDerivAt f D x) (a : V) (hn : (f x).2 ≠ 0)
    (he : (f x).1 = (f x).2 • a) :
    HasFDerivAt (fun y => (f y).2⁻¹ • (f y).1)
      ((f x).2⁻¹ • (graphProjection a).comp D) x := by
  have h := ((hasFDerivAt_inv hn).comp x hf.snd).smul hf.fst
  convert h using 1
  · rfl
  ext v
  change (f x).2⁻¹ • ((D v).1-(D v).2 • a) =
    (f x).2⁻¹ • (D v).1 + ((D v).2 * (-((f x).2 ^ 2)⁻¹)) • (f x).1
  have hc : (D v).2 * (-((f x).2 ^ 2)⁻¹) * (f x).2 =
      -((f x).2⁻¹ * (D v).2) := by
    field_simp
  rw [he,smul_smul,hc,neg_smul,smul_sub,smul_smul,sub_eq_add_neg]
lemma fderiv_graph_slope {f : E → V × ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (a : V) (hn : (f x).2 ≠ 0)
    (he : (f x).1 = (f x).2 • a) :
    fderiv ℝ (fun y => (f y).2⁻¹ • (f y).1) x =
      (f x).2⁻¹ • (graphProjection a).comp (fderiv ℝ f x) :=
  (hasFDerivAt_graph_slope hf.hasFDerivAt a hn he).fderiv
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {n : ℕ}
public def directionJetLinearization
    (H : Base → Base →L[ℝ] ProjectionTarget n × ℝ) (b : Bool) (z : Base × ℝ) :
    Base × ℝ →L[ℝ] ProjectionTarget n × ℝ :=
  (H z.1).comp ((ContinuousLinearMap.snd ℝ Base ℝ).smulRight (tangentRayVelocity b)) +
    ((fderiv ℝ H z.1).comp (ContinuousLinearMap.fst ℝ Base ℝ)).flip (tangentRay b z.2)
@[simp] lemma directionJetLinearization_apply
    (H : Base → Base →L[ℝ] ProjectionTarget n × ℝ) (b : Bool) (z w : Base × ℝ) :
    directionJetLinearization H b z w =
      w.2 • H z.1 (tangentRayVelocity b) +
        fderiv ℝ H z.1 w.1 (tangentRay b z.2) := by
  change H z.1 (w.2 • tangentRayVelocity b) +
    fderiv ℝ H z.1 w.1 (tangentRay b z.2) = _
  rw [map_smul]
lemma hasFDerivAt_tangent_direction
    {H : Base → Base →L[ℝ] ProjectionTarget n × ℝ}
    (hH : ContDiff ℝ ∞ H) (b : Bool) (z : Base × ℝ) :
    HasFDerivAt (fun w : Base × ℝ => H w.1 (tangentRay b w.2))
      (directionJetLinearization H b z) z := by
  have h := ((hH.differentiable (by simp) z.1).hasFDerivAt.comp z
    hasFDerivAt_fst).clm_apply
      ((tangentRay_hasDerivAt b z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  exact h
theorem tangentSlope_fderiv
    {H : Base → Base →L[ℝ] ProjectionTarget n × ℝ}
    (hH : ContDiff ℝ ∞ H) (a : ProjectionTarget n) (b : Bool) (z : Base × ℝ)
    (hz : z ∈ tangentSlopeDomain H b) (ha : tangentSlope H b z = a) :
    fderiv ℝ (tangentSlope H b) z =
      (H z.1 (tangentRay b z.2)).2⁻¹ •
        (graphProjection a).comp (directionJetLinearization H b z) := by
  have he : (H z.1 (tangentRay b z.2)).1 =
      (H z.1 (tangentRay b z.2)).2 • a := by
    rw [← ha]
    change (H z.1 (tangentRay b z.2)).1 =
      (H z.1 (tangentRay b z.2)).2 •
        ((H z.1 (tangentRay b z.2)).2⁻¹ • (H z.1 (tangentRay b z.2)).1)
    rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
  exact (hasFDerivAt_graph_slope (hasFDerivAt_tangent_direction hH b z) a hz he).fderiv
theorem regular_tangentSlope_linearization_bijective
    {H : Base → Base →L[ℝ] ProjectionTarget 3 × ℝ}
    (hH : ContDiff ℝ ∞ H) (a : ProjectionTarget 3) (b : Bool) (z : Base × ℝ)
    (hz : z ∈ tangentSlopeDomain H b) (ha : tangentSlope H b z = a)
    (hreg : Function.Surjective (fderiv ℝ (tangentSlope H b) z)) :
    Function.Bijective ((graphProjection a).comp (directionJetLinearization H b z)) := by
  have hs : Function.Surjective ((graphProjection a).comp (directionJetLinearization H b z)) := by
    intro y
    obtain ⟨w,hw⟩ := hreg ((H z.1 (tangentRay b z.2)).2⁻¹ • y)
    rw [tangentSlope_fderiv hH a b z hz ha] at hw
    refine ⟨w,?_⟩
    exact (smul_right_injective _ (inv_ne_zero hz)) hw
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hs,hs⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {n : ℕ}
lemma weightedJet_product_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : Base → ℝ} {F l : Base → V} {x : Base}
    (hw : ContDiff ℝ ∞ w) (hF : ContDiff ℝ ∞ F)
    (he : l =ᶠ[𝓝 x] fun y => w y • F y) :
    weightedJet w l =ᶠ[𝓝 x] fun y => (w y)^2 • fderiv ℝ F y := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  exact weightedJet_eq_smul (hw.differentiable (by simp) y)
    (hF.differentiable (by simp) y) hy
lemma directionJetLinearization_congr_germ
    {H K : Base → Base →L[ℝ] ProjectionTarget n × ℝ}
    {x : Base} (he : H =ᶠ[𝓝 x] K) (b : Bool) (t : ℝ) :
    directionJetLinearization H b (x,t) = directionJetLinearization K b (x,t) := by
  unfold directionJetLinearization
  rw [he.self_of_nhds,he.fderiv_eq]
lemma projected_directionJet_scaled
    {H : Base → Base →L[ℝ] ProjectionTarget n × ℝ} {w : Base → ℝ}
    (hH : ContDiff ℝ ∞ H) (hw : ContDiff ℝ ∞ w)
    (a : ProjectionTarget n) (b : Bool) (x : Base) (t : ℝ)
    (hker : graphProjection a (H x (tangentRay b t)) = 0) :
    (graphProjection a).comp (directionJetLinearization (fun y => w y • H y) b (x,t)) =
      w x • (graphProjection a).comp (directionJetLinearization H b (x,t)) := by
  apply ContinuousLinearMap.ext
  intro z
  have hd : fderiv ℝ (fun y => w y • H y) x =
      w x • fderiv ℝ H x + (fderiv ℝ w x).smulRight (H x) :=
    ((hw.differentiable (by simp) x).hasFDerivAt.smul
      (hH.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_apply,directionJetLinearization_apply,hd,
    smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,smul_add,smul_smul,hker,smul_zero,add_zero]
  rw [mul_comm z.2 (w x)]
theorem regular_weighted_directionJet
    {H : Base → Base →L[ℝ] ProjectionTarget 3 × ℝ} {w : Base → ℝ}
    {K : Base → Base →L[ℝ] ProjectionTarget 3 × ℝ}
    (hH : ContDiff ℝ ∞ H) (hw : ContDiff ℝ ∞ w)
    (a : ProjectionTarget 3) (b : Bool) (x : Base) (t : ℝ)
    (hw0 : w x ≠ 0) (he : K =ᶠ[𝓝 x] fun y => w y • H y)
    (hker : graphProjection a (H x (tangentRay b t)) = 0)
    (hbij : Function.Bijective ((graphProjection a).comp (directionJetLinearization K b (x,t)))) :
    Function.Bijective ((graphProjection a).comp (directionJetLinearization H b (x,t))) := by
  rw [directionJetLinearization_congr_germ he b t,
    projected_directionJet_scaled hH hw a b x t hker] at hbij
  constructor
  · intro v u h
    apply hbij.1
    exact congrArg (w x • ·) h
  · intro y
    obtain ⟨v,hv⟩ := hbij.2 (w x • y)
    exact ⟨v,(smul_right_injective _ hw0) hv⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma exists_bounded_tangentRay {v : Base} (hv : v ≠ 0) :
    ∃ (b : Bool) (t c : ℝ), t ∈ Icc (-1 : ℝ) 1 ∧ c ≠ 0 ∧
      v = c • tangentRay b t := by
  by_cases h : |v 1| ≤ |v 0|
  · have h0 : v 0 ≠ 0 := by
      intro h0
      have h1 : v 1 = 0 := abs_nonpos_iff.mp (by simpa only [h0,abs_zero] using h)
      apply hv
      ext i
      fin_cases i <;> simp [h0,h1]
    have ht : |v 1 / v 0| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr h
    refine ⟨false,v 1 / v 0,v 0,abs_le.mp ht,h0,?_⟩
    ext i
    fin_cases i
    · change v 0 = v 0 * 1
      rw [mul_one]
    · change v 1 = v 0 * (v 1 / v 0)
      field_simp
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply h
      simpa only [h1,abs_zero] using abs_nonneg (v 0)
    have ht : |v 0 / v 1| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h1)).mpr (le_of_lt (lt_of_not_ge h))
    refine ⟨true,v 0 / v 1,v 1,abs_le.mp ht,h1,?_⟩
    ext i
    fin_cases i
    · change v 0 = v 1 * (v 0 / v 1)
      field_simp
    · change v 1 = v 1 * 1
      rw [mul_one]
lemma exists_bounded_tangentRay_in_kernel {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Base →L[ℝ] V) (hL : ¬ Function.Injective L) :
    ∃ (b : Bool) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 ∧ L (tangentRay b t) = 0 := by
  change ¬ (∀ u v : Base, L u = L v → u = v) at hL
  push Not at hL
  obtain ⟨u,v,he,hne⟩ := hL
  have hv : u-v ≠ 0 := sub_ne_zero.mpr hne
  have hz : L (u-v) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨b,t,c,ht,hc,hec⟩ := exists_bounded_tangentRay hv
  refine ⟨b,t,ht,?_⟩
  rw [hec,map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PublishedInputs
public abbrev SurfaceDirectionParameters := (Fin 2 → ℝ) × ℝ
theorem smooth_coordinate_critical_values_null
    (f : SurfaceDirectionParameters → ThreeSpace)
    (U : Set SurfaceDirectionParameters) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  have : ContinuousSMul ℝ SurfaceDirectionParameters := Prod.continuousSMul
  let L : ThreeSpace ≃L[ℝ] SurfaceDirectionParameters :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let C : Set SurfaceDirectionParameters :=
    {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}
  let g : ThreeSpace → ThreeSpace := f ∘ L
  have hg (x : ThreeSpace) (hx : L x ∈ U) :
      HasFDerivAt g ((fderiv ℝ f (L x)).comp L.toContinuousLinearMap) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      L.hasFDerivAt
  have hnull : volume (g '' (L ⁻¹' C)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => (fderiv ℝ f (L x)).comp L.toContinuousLinearMap)
    · intro x hx
      exact (hg x hx.1).hasFDerivWithinAt
    · intro x hx
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
      intro hinj
      have hsurj := LinearMap.injective_iff_surjective.mp hinj
      apply hx.2
      intro y
      obtain ⟨z,hz⟩ := hsurj y
      exact ⟨L z,hz⟩
  have he : g '' (L ⁻¹' C) = f '' C := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L.symm x,by simpa using hx,by simp [g]⟩
  rwa [he] at hnull
lemma regular_coordinate_point_locally_injective
    {f : SurfaceDirectionParameters → ThreeSpace}
    {U : Set SurfaceDirectionParameters} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : SurfaceDirectionParameters} (hx : x ∈ U)
    (hreg : Function.Surjective (fderiv ℝ f x)) :
    ∃ V : Set SurfaceDirectionParameters, IsOpen V ∧ x ∈ V ∧ V.InjOn f := by
  have : ContinuousSMul ℝ SurfaceDirectionParameters := Prod.continuousSMul
  have hdim : Module.finrank ℝ SurfaceDirectionParameters = Module.finrank ℝ ThreeSpace := by simp
  have hinj : Function.Injective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hreg
  let L : SurfaceDirectionParameters ≃L[ℝ] ThreeSpace :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hreg)
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hd : HasFDerivAt f L.toContinuousLinearMap x :=
    (hfx.differentiableAt (by simp)).hasFDerivAt
  let e := hfx.toOpenPartialHomeomorph f hd (by simp)
  exact ⟨e.source,e.open_source,hfx.mem_toOpenPartialHomeomorph_source hd (by simp),e.injOn⟩
theorem finite_compact_coordinate_regular_fiber
    {f : SurfaceDirectionParameters → ThreeSpace}
    {U : Set SurfaceDirectionParameters} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {K : Set SurfaceDirectionParameters} (hK : IsCompact K) (hKU : K ⊆ U) (y : ThreeSpace)
    (hreg : ∀ x ∈ K, f x = y → Function.Surjective (fderiv ℝ f x)) :
    (K ∩ {x | f x = y}).Finite := by
  have hcompact : IsCompact (K ∩ {x | f x = y}) :=
    hK.of_isClosed_subset
      ((hf.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  apply hcompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨V,hV,hxV,hVinj⟩ := regular_coordinate_point_locally_injective hU hf
    (hKU hx.1) (hreg x hx.1 hx.2)
  refine ⟨V,hV,?_⟩
  ext z
  constructor
  · rintro ⟨hzV,hzK,hzy⟩
    exact mem_singleton_iff.mpr (hVinj hzV hxV (hzy.trans hx.2.symm))
  · rintro rfl
    exact ⟨hxV,hx⟩
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem exists_regular_projection_parameter {ι : Type*} [Countable ι]
    (H : ι → Base → Base →L[ℝ] ProjectionTarget 3 × ℝ)
    (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (U : Set (ProjectionTarget 3)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, ∀ i b z, z ∈ tangentSlopeDomain (H i) b →
      tangentSlope (H i) b z = a →
      Function.Surjective (fderiv ℝ (tangentSlope (H i) b) z) := by
  let bad : Set (ProjectionTarget 3) := ⋃ i, ⋃ b : Bool,
    tangentSlope (H i) b '' {z | z ∈ tangentSlopeDomain (H i) b ∧
      ¬ Function.Surjective (fderiv ℝ (tangentSlope (H i) b) z)}
  have hbad : volume bad = 0 := measure_iUnion_null (fun i =>
    measure_iUnion_null (fun b => PublishedInputs.smooth_coordinate_critical_values_null
      _ _ (tangentSlopeDomain_open (hH i) b) (tangentSlope_smoothOn (hH i) b)))
  have hae : ∀ᵐ a ∂volume, a ∉ bad := by
    simp only [ae_iff,not_not]
    change volume bad = 0
    exact hbad
  obtain ⟨a,haU,ha⟩ := (Measure.dense_of_ae hae).inter_open_nonempty U hU hne
  refine ⟨a,haU,?_⟩
  intro i b z hz he
  by_contra hn
  apply ha
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,⟨z,⟨hz,hn⟩,he⟩⟩⟩
public def compactProjectionDirections (a : ProjectionTarget 3)
    (H : Base → Base →L[ℝ] ProjectionTarget 3 × ℝ) (K : Set Base) (b : Bool) :
    Set (Base × ℝ) :=
  (K ×ˢ Icc (-1 : ℝ) 1) ∩ {z | graphProjection a (H z.1 (tangentRay b z.2)) = 0}
theorem finite_compact_projection_directions
    {H : Base → Base →L[ℝ] ProjectionTarget 3 × ℝ}
    (hH : ContDiff ℝ ∞ H) {K : Set Base} (hK : IsCompact K)
    (hI : ∀ x ∈ K, Function.Injective (H x)) (a : ProjectionTarget 3) (b : Bool)
    (hreg : ∀ z, z ∈ tangentSlopeDomain H b → tangentSlope H b z = a →
      Function.Surjective (fderiv ℝ (tangentSlope H b) z)) :
    (compactProjectionDirections a H K b).Finite := by
  let C := compactProjectionDirections a H K b
  have hcomp : IsCompact C := (hK.prod isCompact_Icc).inter_right
    (isClosed_eq ((graphProjection a).continuous.comp
      ((hH.comp contDiff_fst).clm_apply
        ((tangentRay_smooth b).comp contDiff_snd)).continuous) continuous_const)
  have hU : C ⊆ tangentSlopeDomain H b := by
    intro z hz
    have he : (H z.1 (tangentRay b z.2)).1 =
        (H z.1 (tangentRay b z.2)).2 • a := sub_eq_zero.mp hz.2
    intro hs
    have he0 : H z.1 (tangentRay b z.2) = H z.1 0 := by
      rw [map_zero]
      apply Prod.ext
      · change (H z.1 (tangentRay b z.2)).1 = 0
        simpa only [hs,zero_smul] using he
      · exact hs
    exact tangentRay_ne_zero b z.2 (hI z.1 hz.1.1 he0)
  have heq (z) (hz : z ∈ C) : tangentSlope H b z = a := by
    have he : (H z.1 (tangentRay b z.2)).1 =
        (H z.1 (tangentRay b z.2)).2 • a := sub_eq_zero.mp hz.2
    change (H z.1 (tangentRay b z.2)).2⁻¹ • (H z.1 (tangentRay b z.2)).1 = a
    rw [he,smul_smul,inv_mul_cancel₀ (hU hz),one_smul]
  have hfin := PublishedInputs.finite_compact_coordinate_regular_fiber
    (tangentSlopeDomain_open hH b) (tangentSlope_smoothOn hH b) hcomp hU a
    (fun z _ he => hreg z (hU ‹z ∈ C›) he)
  exact hfin.subset (fun z hz => ⟨hz,heq z hz⟩)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma weightedJet_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (w : Base → ℝ) {l : Base → V} {x : Base}
    (hl : DifferentiableAt ℝ l x) :
    weightedJet w (L ∘ l) x = L.comp (weightedJet w l x) := by
  unfold weightedJet
  rw [fderiv_comp x L.differentiableAt hl,L.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply,sub_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,map_sub,map_smul]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
theorem SmoothingAtlas.exists_projected_immersion (A : SmoothingAtlas M)
    {n : ℕ} (hn : 4 ≤ n)
    {F : M → ProjectionTarget n × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget n × ℝ) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget n × ℝ) F p)) :
    ∃ a : ProjectionTarget n,
      ContMDiff planeModel 𝓘(ℝ,ProjectionTarget n) ∞ (graphProjection a ∘ F) ∧
      ∀ p, Function.Injective
        (mfderiv planeModel 𝓘(ℝ,ProjectionTarget n) (graphProjection a ∘ F) p) := by
  classical
  let H (i : A.centers) : Base → Base →L[ℝ] ProjectionTarget n × ℝ :=
    weightedJet (localizedWeight (i : M) (A.weight i))
      (localize (i : M) (A.weight i) F)
  have hH (i : A.centers) : ContDiff ℝ ∞ (H i) :=
    weightedJet_smooth
      (localizedWeight_smooth (i : M) (A.weight_smooth i) (A.weight_support i))
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF)
  obtain ⟨a,_ha,ha⟩ := exists_common_projection_parameter hn H hH univ isOpen_univ
    (Set.univ_nonempty : (univ : Set (ProjectionTarget n)).Nonempty)
  have hg : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget n) ∞ (graphProjection a ∘ F) :=
    (graphProjection a).contDiff.contMDiff.comp hF
  refine ⟨a,hg,?_⟩
  intro p
  obtain ⟨i,hi⟩ := A.mem_some_weightCore p
  let x := chart (i : M) p
  have hx : x ∈ A.coordinateCore i := mem_image_of_mem _ hi
  have hxT := A.coordinateCore_target i hx
  have hw := A.coordinateCore_weight_nonzero i hx
  have hf' : ContMDiff planeModel 𝓘(ℝ, ProjectionTarget n × ℝ) 1 F := hF.of_le (WithTop.coe_le_coe.mpr le_top)
  have hHinj : Function.Injective (H i x) :=
    (localized_weightedJet_injective_iff hf' (i : M) (A.weight_smooth i)
      (A.weight_support i) hxT hw).mpr (hI _)
  have hproj := ha i x hHinj
  have hnew : Function.Injective (weightedJet (localizedWeight (i : M) (A.weight i))
      (localize (i : M) (A.weight i) (graphProjection a ∘ F)) x) := by
    rw [localize_clm,weightedJet_comp _ _
      ((localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).differentiable
        (by simp) x)]
    exact hproj
  have hgI := (localized_weightedJet_injective_iff (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M)
    (A.weight_smooth i) (A.weight_support i) hxT hw).mp hnew
  change Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget n)
    (graphProjection a ∘ F) ((chart (i : M)).symm (chart (i : M) p))) at hgI
  rwa [(chart (i : M)).left_inv (A.weightCore_source i hi)] at hgI
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
public def euclideanPad (n m : ℕ) : ProjectionTarget n →L[ℝ] ProjectionTarget m :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin m =>
      if hi : i.val < n then
        (ContinuousLinearMap.proj (⟨i.val,hi⟩ : Fin n)).comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
      else 0)
lemma euclideanPad_injective {n m : ℕ} (hn : n ≤ m) :
    Function.Injective (euclideanPad n m) := by
  intro v w he
  ext i
  have h := congrArg (fun z : ProjectionTarget m => z ⟨i.val,lt_of_lt_of_le i.isLt hn⟩) he
  simpa [euclideanPad,i.isLt] using h
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma smooth_immersion_postcompose (L : V →L[ℝ] W) (hL : Function.Injective L)
    {F : M → V} (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F)
    (hI : ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,V) F p)) :
    ContMDiff planeModel 𝓘(ℝ,W) ∞ (L ∘ F) ∧
      ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,W) (L ∘ F) p) := by
  have hLc : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ L := L.contDiff.contMDiff
  refine ⟨hLc.comp hF,?_⟩
  intro p
  rw [mfderiv_comp p (hLc.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv,L.fderiv]
  exact hL.comp (hI p)
variable [IsManifold planeModel ∞ M] [CompactSpace M]
theorem SmoothingAtlas.reduce_immersion_dimension (A : SmoothingAtlas M) (n : ℕ) :
    (∃ F : M → ProjectionTarget n, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget n) ∞ F ∧
      ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget n) F p)) →
    ∃ G : M → ProjectionTarget 4, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 4) ∞ G ∧
      ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 4) G p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨F,hF,hI⟩
    by_cases hn : n ≤ 4
    · exact ⟨euclideanPad n 4 ∘ F,
        smooth_immersion_postcompose (euclideanPad n 4) (euclideanPad_injective hn) hF hI⟩
    · have hn0 : n ≠ 0 := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      let e : ProjectionTarget (k+1) ≃L[ℝ] ProjectionTarget k × ℝ :=
        ContinuousLinearEquiv.ofFinrankEq (by simp)
      obtain ⟨he,heI⟩ := smooth_immersion_postcompose e.toContinuousLinearMap e.injective hF hI
      obtain ⟨a,hg,hgI⟩ := A.exists_projected_immersion (show 4 ≤ k by omega) he heI
      exact ih k (Nat.lt_succ_self k) ⟨graphProjection a ∘ (e ∘ F),hg,hgI⟩
variable [T2Space M]
theorem exists_smooth_euclidean_four_immersion :
    ∃ F : M → ProjectionTarget 4, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 4) ∞ F ∧
      ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 4) F p) := by
  obtain ⟨A⟩ := exists_smoothingAtlas (M := M)
  obtain ⟨n,F,hF,_hclosed,hI⟩ := exists_embedding_euclidean_of_compact (I := planeModel) (M := M)
  exact A.reduce_immersion_dimension n ⟨F,hF,hI⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def projectionJet (F : M → ProjectionTarget 3 × ℝ) (i : A.centers) :
    Base → Base →L[ℝ] ProjectionTarget 3 × ℝ :=
  weightedJet (localizedWeight (i : M) (A.weight i)) (localize (i : M) (A.weight i) F)
lemma projectionJet_smooth {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F) (i : A.centers) :
    ContDiff ℝ ∞ (A.projectionJet F i) :=
  weightedJet_smooth
    (localizedWeight_smooth (i : M) (A.weight_smooth i) (A.weight_support i))
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF)
theorem finite_singular_projection {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) F p))
    (a : ProjectionTarget 3)
    (hreg : ∀ i b z, z ∈ tangentSlopeDomain (A.projectionJet F i) b →
      tangentSlope (A.projectionJet F i) b z = a →
      Function.Surjective (fderiv ℝ (tangentSlope (A.projectionJet F i) b) z)) :
    {p | ¬ Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (graphProjection a ∘ F) p)}.Finite := by
  classical
  have hg : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ (graphProjection a ∘ F) :=
    (graphProjection a).contDiff.contMDiff.comp hF
  have hji (i : A.centers) (x : Base) (hx : x ∈ A.coordinateCore i) :
      Function.Injective (A.projectionJet F i x) :=
    (localized_weightedJet_injective_iff (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M)
      (A.weight_smooth i) (A.weight_support i) (A.coordinateCore_target i hx)
      (A.coordinateCore_weight_nonzero i hx)).mpr (hI _)
  let D (i : A.centers) (b : Bool) :=
    compactProjectionDirections a (A.projectionJet F i) (A.coordinateCore i) b
  have hD (i : A.centers) (b : Bool) : (D i b).Finite :=
    finite_compact_projection_directions (A.projectionJet_smooth hF i)
      (A.coordinateCore_compact i) (hji i) a b (hreg i b)
  have hfinite : (⋃ i : A.centers, ⋃ b : Bool,
      (fun z : Base × ℝ => (chart (i : M)).symm z.1) '' D i b).Finite :=
    Set.finite_iUnion (fun i => Set.finite_iUnion (fun b => (hD i b).image _))
  apply hfinite.subset
  intro p hp
  obtain ⟨i,hi⟩ := A.mem_some_weightCore p
  let x := chart (i : M) p
  have hx : x ∈ A.coordinateCore i := mem_image_of_mem _ hi
  have hbad : ¬ Function.Injective ((graphProjection a).comp (A.projectionJet F i x)) := by
    intro hinj
    have hnew : Function.Injective (weightedJet (localizedWeight (i : M) (A.weight i))
        (localize (i : M) (A.weight i) (graphProjection a ∘ F)) x) := by
      rw [localize_clm,weightedJet_comp _ _
        ((localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).differentiable
          (by simp) x)]
      exact hinj
    have hImm := (localized_weightedJet_injective_iff (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M)
      (A.weight_smooth i) (A.weight_support i) (A.coordinateCore_target i hx)
      (A.coordinateCore_weight_nonzero i hx)).mp hnew
    apply hp
    change Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3)
      (graphProjection a ∘ F) ((chart (i : M)).symm (chart (i : M) p))) at hImm
    rwa [(chart (i : M)).left_inv (A.weightCore_source i hi)] at hImm
  obtain ⟨b,t,ht,hker⟩ := exists_bounded_tangentRay_in_kernel _ hbad
  apply mem_iUnion.mpr
  refine ⟨i,mem_iUnion.mpr ⟨b,?_⟩⟩
  refine ⟨(x,t),⟨⟨hx,ht⟩,hker⟩,?_⟩
  exact (chart (i : M)).left_inv (A.weightCore_source i hi)
theorem exists_finite_singular_projection {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) F p)) :
    ∃ a : ProjectionTarget 3,
      (∀ i b z, z ∈ tangentSlopeDomain (A.projectionJet F i) b →
        tangentSlope (A.projectionJet F i) b z = a →
        Function.Surjective (fderiv ℝ (tangentSlope (A.projectionJet F i) b) z)) ∧
      ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ (graphProjection a ∘ F) ∧
      {p | ¬ Function.Injective
        (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (graphProjection a ∘ F) p)}.Finite := by
  obtain ⟨a,_ha,hreg⟩ := exists_regular_projection_parameter
    (A.projectionJet F) (A.projectionJet_smooth hF) univ isOpen_univ Set.univ_nonempty
  exact ⟨a,hreg,(graphProjection a).contDiff.contMDiff.comp hF,
    A.finite_singular_projection hF hI a hreg⟩
end SmoothingAtlas
variable [T2Space M]
theorem exists_smooth_three_map_finite_singular :
    ∃ f : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f ∧
      {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite := by
  obtain ⟨A⟩ := exists_smoothingAtlas (M := M)
  obtain ⟨F,hF,hI⟩ := exists_smooth_euclidean_four_immersion (M := M)
  let e : ProjectionTarget 4 ≃L[ℝ] ProjectionTarget 3 × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨he,heI⟩ := smooth_immersion_postcompose e.toContinuousLinearMap e.injective hF hI
  obtain ⟨a,_hreg,hg,hfin⟩ := A.exists_finite_singular_projection he heI
  exact ⟨graphProjection a ∘ (e ∘ F),hg,hfin⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_projection_representatives {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F) :
    ∃ Φ : A.centers → Base → ProjectionTarget 3 × ℝ,
      (∀ i, ContDiff ℝ ∞ (Φ i)) ∧
      ∀ i x, x ∈ A.coordinateCore i →
        Φ i =ᶠ[𝓝 x] F ∘ (chart (i : M)).symm := by
  have hc (i : A.centers) : ContDiffOn ℝ ∞
      (F ∘ (chart (i : M)).symm) (chart (i : M)).target :=
    (hF.comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  choose U hU hKU _ Φ hΦ hEq using fun i =>
    CollarVelocity.compact_smooth_extension (A.coordinateCore_compact i)
      (chart (i : M)).open_target (A.coordinateCore_target i) (hc i)
  refine ⟨Φ,hΦ,?_⟩
  intro i x hx
  filter_upwards [(hU i).mem_nhds (hKU i hx)] with y hy
  exact hEq i hy
omit [CompactSpace M] in
lemma localizedWeight_ne_zero_on_core (i : A.centers) {x : Base}
    (hx : x ∈ A.coordinateCore i) : localizedWeight (i : M) (A.weight i) x ≠ 0 := by
  have hxT := A.coordinateCore_target i hx
  have hw := A.coordinateCore_weight_nonzero i hx
  simpa only [localizedWeight,localize,indicator_of_mem hxT,smul_eq_mul,mul_one]
    using pow_ne_zero 2 hw
theorem projectionJet_representative_germ {F : M → ProjectionTarget 3 × ℝ}
    (i : A.centers) {Φ : Base → ProjectionTarget 3 × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {x : Base} (hx : x ∈ A.coordinateCore i)
    (he : Φ =ᶠ[𝓝 x] F ∘ (chart (i : M)).symm) :
    A.projectionJet F i =ᶠ[𝓝 x] fun y =>
      (localizedWeight (i : M) (A.weight i) y)^2 • fderiv ℝ Φ y := by
  have hp : localize (i : M) (A.weight i) F =ᶠ[𝓝 x]
      fun y => localizedWeight (i : M) (A.weight i) y • Φ y := by
    filter_upwards [he,(chart (i : M)).open_target.mem_nhds (A.coordinateCore_target i hx)]
      with y hy hyT
    simp only [localizedWeight,localize,indicator_of_mem hyT,smul_eq_mul,mul_one,hy]
    rfl
  exact weightedJet_product_germ
    (localizedWeight_smooth (i : M) (A.weight_smooth i) (A.weight_support i)) hΦ hp
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def projectedCrosscapJet (Φ : Base → ProjectionTarget 3 × ℝ)
    (a : ProjectionTarget 3) (b : Bool) (x : Base) (t : ℝ) :
    Base × ℝ →L[ℝ] ProjectionTarget 3 :=
  (graphProjection a).comp (directionJetLinearization (fderiv ℝ Φ) b (x,t))
lemma projectedCrosscapJet_apply (Φ : Base → ProjectionTarget 3 × ℝ)
    (a : ProjectionTarget 3) (b : Bool) (x : Base) (t : ℝ) (v : Base) (s : ℝ) :
    projectedCrosscapJet Φ a b x t (v,s) =
      graphProjection a (s • fderiv ℝ Φ x (tangentRayVelocity b) +
        fderiv ℝ (fderiv ℝ Φ) x v (tangentRay b t)) := by
  rw [projectedCrosscapJet,ContinuousLinearMap.comp_apply,directionJetLinearization_apply]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem regular_projection_crosscap_jet {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F)
    (i : A.centers) {Φ : Base → ProjectionTarget 3 × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {x : Base} (hx : x ∈ A.coordinateCore i)
    (he : Φ =ᶠ[𝓝 x] F ∘ (chart (i : M)).symm)
    (a : ProjectionTarget 3) (b : Bool) (t : ℝ)
    (hz : (x,t) ∈ tangentSlopeDomain (A.projectionJet F i) b)
    (ha : tangentSlope (A.projectionJet F i) b (x,t) = a)
    (hreg : Function.Surjective (fderiv ℝ (tangentSlope (A.projectionJet F i) b) (x,t))) :
    graphProjection a (fderiv ℝ Φ x (tangentRay b t)) = 0 ∧
      Function.Bijective (projectedCrosscapJet Φ a b x t) := by
  let w := localizedWeight (i : M) (A.weight i)
  have hw : ContDiff ℝ ∞ w :=
    localizedWeight_smooth (i : M) (A.weight_smooth i) (A.weight_support i)
  have hw0 : (w x)^2 ≠ 0 := pow_ne_zero 2 (A.localizedWeight_ne_zero_on_core i hx)
  have hK := A.projectionJet_representative_germ i hΦ hx he
  have hzeroK : graphProjection a (A.projectionJet F i x (tangentRay b t)) = 0 := by
    rw [← ha]
    change (A.projectionJet F i x (tangentRay b t)).1 -
      (A.projectionJet F i x (tangentRay b t)).2 •
        ((A.projectionJet F i x (tangentRay b t)).2⁻¹ •
          (A.projectionJet F i x (tangentRay b t)).1) = 0
    rw [smul_smul,mul_inv_cancel₀ hz,one_smul,sub_self]
  have hzero : graphProjection a (fderiv ℝ Φ x (tangentRay b t)) = 0 := by
    rw [hK.self_of_nhds] at hzeroK
    change graphProjection a ((w x)^2 • fderiv ℝ Φ x (tangentRay b t)) = 0 at hzeroK
    rw [map_smul] at hzeroK
    exact (smul_eq_zero.mp hzeroK).resolve_left hw0
  refine ⟨hzero,?_⟩
  exact regular_weighted_directionJet (hΦ.fderiv_right (m := ∞) (by simp))
    (hw.pow 2) a b x t hw0 hK hzero
    (regular_tangentSlope_linearization_bijective (A.projectionJet_smooth hF i)
      a b (x,t) hz ha hreg)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def surfaceDirection (f : Base → ProjectionTarget 3) (b : Bool)
    (z : Base × ℝ) : ProjectionTarget 3 := fderiv ℝ f z.1 (tangentRay b z.2)
public def surfaceDirectionLinearization (f : Base → ProjectionTarget 3) (b : Bool)
    (z : Base × ℝ) : Base × ℝ →L[ℝ] ProjectionTarget 3 :=
  (fderiv ℝ f z.1).comp ((ContinuousLinearMap.snd ℝ Base ℝ).smulRight (tangentRayVelocity b)) +
    ((fderiv ℝ (fderiv ℝ f) z.1).comp (ContinuousLinearMap.fst ℝ Base ℝ)).flip
      (tangentRay b z.2)
lemma surfaceDirection_smooth {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) : ContDiff ℝ ∞ (surfaceDirection f b) := by
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
    ((tangentRay_smooth b).comp contDiff_snd)
lemma surfaceDirection_hasFDerivAt {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) (z : Base × ℝ) :
    HasFDerivAt (surfaceDirection f b) (surfaceDirectionLinearization f b z) z := by
  exact ((((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z.1).hasFDerivAt.comp z
    hasFDerivAt_fst).clm_apply
      ((tangentRay_hasDerivAt b z.2).hasFDerivAt.comp z hasFDerivAt_snd))
lemma surfaceDirection_projected {Φ : Base → ProjectionTarget 3 × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (a : ProjectionTarget 3) (b : Bool) (z : Base × ℝ) :
    surfaceDirection (graphProjection a ∘ Φ) b z =
      graphProjection a (fderiv ℝ Φ z.1 (tangentRay b z.2)) := by
  rw [surfaceDirection,fderiv_comp z.1 (graphProjection a).differentiableAt
    (hΦ.differentiable (by simp) z.1),(graphProjection a).fderiv]
  rfl
lemma surfaceDirection_projected_fderiv {Φ : Base → ProjectionTarget 3 × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (a : ProjectionTarget 3) (b : Bool) (z : Base × ℝ) :
    fderiv ℝ (surfaceDirection (graphProjection a ∘ Φ) b) z =
      projectedCrosscapJet Φ a b z.1 z.2 := by
  have hd := (graphProjection a).hasFDerivAt.comp z
    (hasFDerivAt_tangent_direction (hΦ.fderiv_right (m := ∞) (by simp)) b z)
  have he : surfaceDirection (graphProjection a ∘ Φ) b =
      graphProjection a ∘ (fun w : Base × ℝ => fderiv ℝ Φ w.1 (tangentRay b w.2)) := by
    funext w
    exact surfaceDirection_projected hΦ a b w
  rw [he,hd.fderiv]
  rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma flat_first_derivative_bound {R : Base → ProjectionTarget 3}
    (hR : ContDiff ℝ ∞ R) (hD0 : fderiv ℝ R 0 = 0)
    {r M : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x ∈ Metric.closedBall (0 : Base) r, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M)
    {x : Base} (hx : x ∈ Metric.closedBall (0 : Base) r) :
    ‖fderiv ℝ R x‖ ≤ M*‖x‖ := by
  have hd : ∀ y ∈ Metric.closedBall (0 : Base) r, DifferentiableAt ℝ (fderiv ℝ R) y :=
    fun y _ => (hR.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have h := (convex_closedBall (0 : Base) r).norm_image_sub_le_of_norm_fderiv_le
    hd hb (Metric.mem_closedBall_self hr) hx
  simpa only [hD0,sub_zero] using h
lemma flat_value_bound {R : Base → ProjectionTarget 3}
    (hR : ContDiff ℝ ∞ R) (h0 : R 0 = 0) (hD0 : fderiv ℝ R 0 = 0)
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Metric.closedBall (0 : Base) r, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M)
    {x : Base} (hx : x ∈ Metric.closedBall (0 : Base) r) :
    ‖R x‖ ≤ M*r*‖x‖ := by
  have hD : ∀ y ∈ Metric.closedBall (0 : Base) r, ‖fderiv ℝ R y‖ ≤ M*r := by
    intro y hy
    apply (flat_first_derivative_bound hR hD0 hr hb hy).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy) hM
  have h := (convex_closedBall (0 : Base) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hR.differentiable (by simp) y) hD (Metric.mem_closedBall_self hr) hx
  simpa only [h0,sub_zero] using h
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem flat_remainder_weighted_bound {R : Base → ProjectionTarget 3}
    (hR : ContDiff ℝ ∞ R) (h0 : R 0 = 0) (hD0 : fderiv ℝ R 0 = 0)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Metric.closedBall (0 : Base) r, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M) :
    WeightedEstimates.WeightedBound (Metric.ball (0 : Base) r) r 2 (M*r^2) R := by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
  have hx' : x ∈ Metric.closedBall (0 : Base) r := Metric.ball_subset_closedBall hx
  have hxr : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx'
  interval_cases j
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    apply (flat_value_bound hR h0 hD0 hr.le hM hb hx').trans
    calc
      M*r*‖x‖ ≤ M*r*r := mul_le_mul_of_nonneg_left hxr (mul_nonneg hM hr.le)
      _ = M*r^2 := by ring
  · rw [pow_one,norm_iteratedFDeriv_one]
    have hd := flat_first_derivative_bound hR hD0 hr.le hb hx'
    calc
      r*‖fderiv ℝ R x‖ ≤ r*(M*‖x‖) := mul_le_mul_of_nonneg_left hd hr.le
      _ = M*r*‖x‖ := by ring
      _ ≤ M*r*r := mul_le_mul_of_nonneg_left hxr (mul_nonneg hM hr.le)
      _ = M*r^2 := by ring
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
    exact (mul_le_mul_of_nonneg_left (hb x hx') (sq_nonneg r)).trans_eq (mul_comm _ _)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def flatJetCutoff : ContDiffBump (0 : Base) := ⟨1/4,1/2,by norm_num,by norm_num⟩
public def shrinkingJetCutoff (r : ℝ) (x : Base) : ℝ := flatJetCutoff (r⁻¹ • x)
lemma shrinkingJetCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (shrinkingJetCutoff r) :=
  flatJetCutoff.contDiff.comp (contDiff_id.const_smul r⁻¹)
lemma shrinkingJetCutoff_germ (r : ℝ) : shrinkingJetCutoff r =ᶠ[𝓝 (0 : Base)] 1 := by
  have hc0 : Continuous (fun x : Base => r⁻¹ • x) := by fun_prop
  have hc : Tendsto (fun x : Base => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using hc0.continuousAt.tendsto (x := (0 : Base))
  exact flatJetCutoff.eventuallyEq_one.comp_tendsto hc
lemma shrinkingJetCutoff_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (shrinkingJetCutoff r) ⊆ closedBall (0 : Base) (r/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hn' : r/2 < ‖x‖ := by
    simpa only [mem_closedBall,dist_zero_right,not_le] using hn
  have hd : flatJetCutoff.rOut ≤ dist (r⁻¹ • x) 0 := by
    change (1/2 : ℝ) ≤ dist (r⁻¹ • x) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    change (1/2 : ℝ) ≤ r⁻¹*‖x‖
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hr).mpr
    linarith
  exact hx (flatJetCutoff.zero_of_le_dist hd)
theorem shrinkingJetCutoff_weighted_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      WeightedEstimates.WeightedBound (ball (0 : Base) r) r 2 C (shrinkingJetCutoff r) := by
  have hb_ex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Base,
      ‖iteratedFDeriv ℝ j flatJetCutoff x‖ ≤ C := fun j => by
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ j flatJetCutoff x‖) :=
      (flatJetCutoff.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M, hM⟩ := flatJetCutoff.hasCompactSupport.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport flatJetCutoff
    · have hm := hM x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j flatJetCutoff x = 0 := by
        have he := (notMem_tsupport_iff_eventuallyEq.mp hx).iteratedFDeriv ℝ j
        exact he.eq_of_nhds.trans (by simp [iteratedFDeriv_zero])
      rw [hzero, norm_zero]; exact le_max_right _ _
  choose Cj hCj hbj using hb_ex
  have ⟨C, hC, hb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ 2, ∀ x : Base,
      ‖iteratedFDeriv ℝ j flatJetCutoff x‖ ≤ C :=
    ⟨∑ j ∈ Finset.range 3, Cj j, Finset.sum_nonneg (fun j _ => hCj j), fun j hj x =>
      (hbj j x).trans (Finset.single_le_sum (fun k _ => hCj k) (Finset.mem_range.mpr (by omega)))⟩
  refine ⟨C,hC,?_⟩
  intro r hr j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
  change r^j*‖iteratedFDeriv ℝ j (fun y : Base => flatJetCutoff (r⁻¹ • y)) x‖ ≤ C
  have hjc : ContDiff ℝ j (flatJetCutoff : Base → ℝ) := flatJetCutoff.contDiff
  rw [congrFun (iteratedFDeriv_comp_const_smul r⁻¹ hjc) x,norm_smul]
  simp only [Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hr,inv_pow]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero j (ne_of_gt hr)),one_mul]
  exact hb j hj _
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem cutoff_flat_jet_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : Base → ProjectionTarget 3), ContDiff ℝ ∞ R → R 0 = 0 →
      fderiv ℝ R 0 = 0 → ∀ r M : ℝ, 0 < r → r ≤ 1 → 0 ≤ M →
      (∀ x ∈ closedBall (0 : Base) r, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M) →
      ∀ j ≤ 2, ∀ x : Base,
        ‖iteratedFDeriv ℝ j (fun y => shrinkingJetCutoff r y • R y) x‖ ≤ C*M := by
  obtain ⟨C,hC,hcut⟩ := shrinkingJetCutoff_weighted_bound
  refine ⟨4*C,by positivity,?_⟩
  intro R hR h0 hD0 r M hr hr1 hM hb j hj x
  let Q : Base → ProjectionTarget 3 := fun y => shrinkingJetCutoff r y • R y
  have hQ : ContDiff ℝ ∞ Q := (shrinkingJetCutoff_smooth r).smul hR
  have hsupp : tsupport Q ⊆ closedBall (0 : Base) (r/2) :=
    (tsupport_smul_subset_left _ _).trans (shrinkingJetCutoff_tsupport hr)
  by_cases hx : x ∈ ball (0 : Base) r
  · have hRbound := flat_remainder_weighted_bound hR h0 hD0 hr hM hb
    have hprod := (hcut r hr).smul_real isOpen_ball.uniqueDiffOn hr.le hC
      (mul_nonneg hM (sq_nonneg r)) (shrinkingJetCutoff_smooth r).contDiffOn
      hR.contDiffOn hRbound
    have h := hprod j hj x hx
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx] at h
    have hpow : r^2 ≤ r^j := pow_le_pow_of_le_one hr.le hr1 hj
    apply (mul_le_mul_iff_right₀ (pow_pos hr j)).mp
    calc
      _ ≤ (2:ℝ)^2*C*(M*r^2) := h
      _ = (4*C*M)*r^2 := by ring
      _ ≤ (4*C*M)*r^j := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  · have hnot : x ∉ tsupport Q := by
      intro hm
      have hsmall := hsupp hm
      apply hx
      rw [mem_ball,dist_zero_right]
      have hnorm : ‖x‖ ≤ r/2 := by simpa only [mem_closedBall,dist_zero_right] using hsmall
      linarith
    have he := ((notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv ℝ j).eq_of_nhds
    change ‖iteratedFDeriv ℝ j Q x‖ ≤ _
    rw [he]
    simpa only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using mul_nonneg (by positivity : 0 ≤ 4*C) hM
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def surfaceQuadratic (B : Base →L[ℝ] Base →L[ℝ] ProjectionTarget 3) (x : Base) :
    ProjectionTarget 3 := (1/2 : ℝ) • B x x
lemma surfaceQuadratic_smooth (B : Base →L[ℝ] Base →L[ℝ] ProjectionTarget 3) :
    ContDiff ℝ ∞ (surfaceQuadratic B) :=
  (B.contDiff.clm_apply contDiff_id).const_smul _
lemma surfaceQuadratic_hasFDerivAt (B : Base →L[ℝ] Base →L[ℝ] ProjectionTarget 3)
    (hB : ∀ v w, B v w = B w v) (x : Base) :
    HasFDerivAt (surfaceQuadratic B) (B x) x := by
  have hd := (B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_smul (1/2 : ℝ)
  change HasFDerivAt (surfaceQuadratic B) _ x at hd
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change (1/2 : ℝ) • (B x v + B v x) = B x v
  rw [hB v x]
  module
public def surfaceTaylorTwo (f : Base → ProjectionTarget 3) (x : Base) : ProjectionTarget 3 :=
  f 0+fderiv ℝ f 0 x+surfaceQuadratic (fderiv ℝ (fderiv ℝ f) 0) x
lemma surfaceTaylorTwo_smooth (f : Base → ProjectionTarget 3) :
    ContDiff ℝ ∞ (surfaceTaylorTwo f) :=
  (contDiff_const.add (fderiv ℝ f 0).contDiff).add (surfaceQuadratic_smooth _)
lemma surfaceTaylorTwo_fderiv {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (x : Base) :
    fderiv ℝ (surfaceTaylorTwo f) x = fderiv ℝ f 0+fderiv ℝ (fderiv ℝ f) 0 x := by
  have hB : ∀ v w, fderiv ℝ (fderiv ℝ f) 0 v w = fderiv ℝ (fderiv ℝ f) 0 w v :=
    fun v w => hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w
  have hd := ((fderiv ℝ f 0).hasFDerivAt.const_add (f 0)).add
    (surfaceQuadratic_hasFDerivAt _ hB x)
  exact hd.fderiv
lemma surfaceTaylorTwo_second {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (x : Base) :
    fderiv ℝ (fderiv ℝ (surfaceTaylorTwo f)) x = fderiv ℝ (fderiv ℝ f) 0 := by
  have he : fderiv ℝ (surfaceTaylorTwo f) =
      fun y => fderiv ℝ f 0+fderiv ℝ (fderiv ℝ f) 0 y := funext (surfaceTaylorTwo_fderiv hf)
  rw [he]
  exact ((fderiv ℝ (fderiv ℝ f) 0).hasFDerivAt.const_add (fderiv ℝ f 0)).fderiv
lemma surfaceTaylorTwo_remainder_jets {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) :
    (f-surfaceTaylorTwo f) 0 = 0 ∧ fderiv ℝ (f-surfaceTaylorTwo f) 0 = 0 ∧
      fderiv ℝ (fderiv ℝ (f-surfaceTaylorTwo f)) 0 = 0 := by
  have hT := surfaceTaylorTwo_smooth f
  have hfirst : fderiv ℝ (f-surfaceTaylorTwo f) =
      fderiv ℝ f-fderiv ℝ (surfaceTaylorTwo f) := by
    funext x
    exact fderiv_sub (hf.differentiable (by simp) x) (hT.differentiable (by simp) x)
  refine ⟨?_,?_,?_⟩
  · simp [surfaceTaylorTwo,surfaceQuadratic]
  · rw [hfirst]
    simp [surfaceTaylorTwo_fderiv hf]
  · rw [hfirst,fderiv_sub
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0)
      ((hT.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0),
      surfaceTaylorTwo_second hf,sub_self]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance firstJetNormed : NormedAddCommGroup (Base →L[ℝ] ProjectionTarget 3) := inferInstance
local instance firstJetSpace : NormedSpace ℝ (Base →L[ℝ] ProjectionTarget 3) := inferInstance
local instance secondJetNormed : NormedAddCommGroup (Base →L[ℝ] Base →L[ℝ] ProjectionTarget 3) := inferInstance
local instance secondJetSpace : NormedSpace ℝ (Base →L[ℝ] Base →L[ℝ] ProjectionTarget 3) := inferInstance
theorem exists_local_quadratic_replacement {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ g : Base → ProjectionTarget 3, ContDiff ℝ ∞ g ∧
      g =ᶠ[𝓝 (0 : Base)] surfaceTaylorTwo f ∧
      (∀ x, ρ ≤ ‖x‖ → g x = f x) ∧
      tsupport (g-f) ⊆ closedBall (0 : Base) (ρ/2) ∧
      ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (g-f) x‖ ≤ ε := by
  obtain ⟨C,hC,hbound⟩ := cutoff_flat_jet_bound
  let R := f-surfaceTaylorTwo f
  have hR : ContDiff ℝ ∞ R := hf.sub (surfaceTaylorTwo_smooth f)
  obtain ⟨h0,hD0,hD20⟩ := surfaceTaylorTwo_remainder_jets hf
  let M := ε/(C+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C*M ≤ ε := by
    dsimp [M]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ R)) 0 :=
    ((hR.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousAt
  have hevent : ∀ᶠ x in 𝓝 (0 : Base), ‖fderiv ℝ (fderiv ℝ R) x‖ < M := by
    change fderiv ℝ (fderiv ℝ R) 0 = 0 at hD20
    have hn : ‖fderiv ℝ (fderiv ℝ R) 0‖ < M := by simpa only [hD20,norm_zero] using hM
    exact hc.norm.eventually (isOpen_Iio.mem_nhds hn)
  obtain ⟨η,hη,hηbound⟩ := Metric.eventually_nhds_iff.mp hevent
  let r := min ρ (min 1 (η/2))
  have hr : 0 < r := lt_min hρ (lt_min zero_lt_one (half_pos hη))
  have hrρ : r ≤ ρ := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrη : r < η := by
    have h := (min_le_right ρ (min 1 (η/2))).trans (min_le_right 1 (η/2))
    linarith
  have hsecond : ∀ x ∈ closedBall (0 : Base) r, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M := by
    intro x hx
    exact (hηbound ((mem_closedBall.mp hx).trans_lt hrη)).le
  let Q : Base → ProjectionTarget 3 := fun x => shrinkingJetCutoff r x • R x
  have hQ : ContDiff ℝ ∞ Q := (shrinkingJetCutoff_smooth r).smul hR
  have hqbound := hbound R hR h0 hD0 r M hr hr1 hM.le hsecond
  let g := f-Q
  refine ⟨g,hf.sub hQ,?_,?_,?_,?_⟩
  · filter_upwards [shrinkingJetCutoff_germ r] with x hx
    change f x-shrinkingJetCutoff r x • (f x-surfaceTaylorTwo f x) = surfaceTaylorTwo f x
    rw [hx]
    change f x-(1 : ℝ) • (f x-surfaceTaylorTwo f x) = surfaceTaylorTwo f x
    rw [one_smul]
    abel
  · intro x hx
    have hnot : x ∉ tsupport (shrinkingJetCutoff r) := by
      intro hs
      have hm := shrinkingJetCutoff_tsupport hr hs
      have hl : ‖x‖ ≤ r/2 := by simpa only [mem_closedBall,dist_zero_right] using hm
      linarith
    change f x-shrinkingJetCutoff r x • R x = f x
    rw [image_eq_zero_of_notMem_tsupport hnot,zero_smul,sub_zero]
  · have he : g-f = -Q := by
      funext y
      change (f y-Q y)-f y = -Q y
      abel
    rw [he,tsupport_neg]
    exact ((tsupport_smul_subset_left _ _).trans (shrinkingJetCutoff_tsupport hr)).trans
      (closedBall_subset_closedBall (div_le_div_of_nonneg_right hrρ (by norm_num)))
  · intro j hj x
    have he : g-f = -Q := by
      funext y
      change (f y-Q y)-f y = -Q y
      abel
    rw [he,iteratedFDeriv_neg_apply,norm_neg]
    exact (hqbound j hj x).trans hCM
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma surface_second_derivative_sub {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Base) :
    fderiv ℝ (fderiv ℝ (g-f)) x =
      fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x := by
  have he : fderiv ℝ (g-f) = fderiv ℝ g-fderiv ℝ f := by
    funext y
    exact fderiv_sub (hg.differentiable (by simp) y) (hf.differentiable (by simp) y)
  rw [he]
  exact fderiv_sub ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
lemma surface_C2_difference {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {ε : ℝ}
    (hbound : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (g-f) x‖ ≤ ε) (x : Base) :
    ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
  constructor
  · have h := hbound 1 (by decide) x
    rwa [norm_iteratedFDeriv_one,fderiv_sub (hg.differentiable (by simp) x)
      (hf.differentiable (by simp) x)] at h
  · have h := hbound 2 (by decide) x
    rwa [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,
      surface_second_derivative_sub hf hg] at h
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance : ContinuousSMul ℝ (Base × ℝ) := Prod.continuousSMul
lemma near_equiv_derivative_injOn (L : (Base × ℝ) ≃L[ℝ] ProjectionTarget 3)
    {g : Base × ℝ → ProjectionTarget 3} {S : Set (Base × ℝ)}
    (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) (hS : Convex ℝ S)
    {c : ℝ} (_hc : 0 ≤ c) (hsmall : ‖L.symm.toContinuousLinearMap‖*c < 1)
    (hbound : ∀ x ∈ S, ‖fderiv ℝ g x-L.toContinuousLinearMap‖ ≤ c) :
    S.InjOn g := by
  intro x hx y hy heq
  have hd : ∀ z ∈ S, DifferentiableAt ℝ (fun z => g z-L z) z :=
    fun z hz => (hg z hz).sub L.differentiableAt
  have hb : ∀ z ∈ S, ‖fderiv ℝ (fun z => g z-L z) z‖ ≤ c := by
    intro z hz
    rw [fderiv_fun_sub (hg z hz) L.differentiableAt,L.fderiv]
    exact hbound z hz
  have herr := hS.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy
  have hL : ‖L (y-x)‖ ≤ c*‖y-x‖ := by
    have he : (g y-L y)-(g x-L x) = -L (y-x) := by
      rw [← heq,map_sub]
      abel
    rw [he,norm_neg] at herr
    exact herr
  have hback : ‖y-x‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖L (y-x)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] using
      L.symm.toContinuousLinearMap.le_opNorm (L (y-x))
  have hn : ‖y-x‖ = 0 := by
    have hh := hback.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
    nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
theorem local_linearization_stability_on
    {f : Base × ℝ → ProjectionTarget 3} (hf : ContDiff ℝ ∞ f) (z : Base × ℝ)
    (hreg : Function.Bijective (fderiv ℝ f z)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
      ∀ S : Set (Base × ℝ), Convex ℝ S → S ⊆ Metric.ball z r →
      ∀ g : Base × ℝ → ProjectionTarget 3, ContDiff ℝ ∞ g →
        (∀ x ∈ S, ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε) → S.InjOn g := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hreg.1) (LinearMap.range_eq_top.mpr hreg.2)
  let c := (2*(‖L.symm.toContinuousLinearMap‖+1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : ‖L.symm.toContinuousLinearMap‖*c < 1 := by
    dsimp [c]
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [norm_nonneg L.symm.toContinuousLinearMap]
  have hcont : ContinuousAt (fderiv ℝ f) z := (hf.continuous_fderiv (by simp)).continuousAt
  have hevent : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ f x-fderiv ℝ f z‖ < c/2 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hcont.eventually (Metric.ball_mem_nhds _ (half_pos hc))
  obtain ⟨r,hr,hclose⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨r,c/2,hr,half_pos hc,?_⟩
  intro S hS hsub g hg hnear
  apply near_equiv_derivative_injOn L
    (fun x _ => hg.differentiable (by simp) x) hS hc.le hsmall
  intro x hx
  have hx' : dist x z < r := hsub hx
  change ‖fderiv ℝ g x-fderiv ℝ f z‖ ≤ c
  calc
    _ ≤ ‖fderiv ℝ g x-fderiv ℝ f x‖+‖fderiv ℝ f x-fderiv ℝ f z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ c/2+c/2 := add_le_add (hnear x hx) (hclose hx').le
    _ = c := by ring
theorem local_linearization_stability
    {f : Base × ℝ → ProjectionTarget 3} (hf : ContDiff ℝ ∞ f) (z : Base × ℝ)
    (hreg : Function.Bijective (fderiv ℝ f z)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
      ∀ g : Base × ℝ → ProjectionTarget 3, ContDiff ℝ ∞ g →
        (∀ x ∈ Metric.ball z r, ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε) →
        (Metric.ball z r).InjOn g := by
  obtain ⟨r,ε,hr,hε,h⟩ := local_linearization_stability_on hf z hreg
  exact ⟨r,ε,hr,hε,h _ (convex_ball z r) Subset.rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma surfaceDirectionLinearization_sub_apply (f g : Base → ProjectionTarget 3)
    (b : Bool) (z w : Base × ℝ) :
    (surfaceDirectionLinearization g b z-surfaceDirectionLinearization f b z) w =
      w.2 • ((fderiv ℝ g z.1-fderiv ℝ f z.1) (tangentRayVelocity b)) +
      (fderiv ℝ (fderiv ℝ g) z.1-fderiv ℝ (fderiv ℝ f) z.1) w.1 (tangentRay b z.2) := by
  change (fderiv ℝ g z.1 (w.2 • tangentRayVelocity b) +
    fderiv ℝ (fderiv ℝ g) z.1 w.1 (tangentRay b z.2)) -
      (fderiv ℝ f z.1 (w.2 • tangentRayVelocity b) +
        fderiv ℝ (fderiv ℝ f) z.1 w.1 (tangentRay b z.2)) = _
  simp only [sub_apply,smul_sub,map_smul]
  abel
lemma norm_surfaceJet_operator
    (A : Base →L[ℝ] ProjectionTarget 3)
    (B : Base →L[ℝ] Base →L[ℝ] ProjectionTarget 3) (u v : Base)
    (L : Base × ℝ →L[ℝ] ProjectionTarget 3)
    (hL : ∀ w : Base × ℝ, L w = w.2 • A v+B w.1 u) :
    ‖L‖ ≤ ‖A‖*‖v‖+‖B‖*‖u‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro w
  rw [hL]
  have hb : ‖B w.1 u‖ ≤ ‖B‖*‖w.1‖*‖u‖ := by
    calc
      _ ≤ ‖B w.1‖*‖u‖ := (B w.1).le_opNorm _
      _ ≤ (‖B‖*‖w.1‖)*‖u‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
  calc
    _ ≤ ‖w.2 • A v‖+‖B w.1 u‖ := norm_add_le _ _
    _ ≤ ‖w.2‖*(‖A‖*‖v‖)+‖B‖*‖w.1‖*‖u‖ := by
      rw [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) hb
    _ ≤ ‖w‖*(‖A‖*‖v‖)+‖B‖*‖w‖*‖u‖ := by
      gcongr
      · exact norm_snd_le w
      · exact norm_fst_le w
    _ = _ := by ring
lemma norm_surfaceDirection_fderiv_sub {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (b : Bool) (z : Base × ℝ) :
    ‖fderiv ℝ (surfaceDirection g b) z-fderiv ℝ (surfaceDirection f b) z‖ ≤
      ‖fderiv ℝ g z.1-fderiv ℝ f z.1‖*‖tangentRayVelocity b‖ +
      ‖fderiv ℝ (fderiv ℝ g) z.1-fderiv ℝ (fderiv ℝ f) z.1‖*‖tangentRay b z.2‖ := by
  have hdg := (surfaceDirection_hasFDerivAt hg b z).fderiv
  have hdf := (surfaceDirection_hasFDerivAt hf b z).fderiv
  rw [hdg,hdf]
  exact norm_surfaceJet_operator _ _ _ _ _
    (surfaceDirectionLinearization_sub_apply f g b z)
lemma tangentRay_norm_le (b : Bool) (t : ℝ) : ‖tangentRay b t‖ ≤ |t|+1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases b <;> fin_cases i <;> simp [tangentRay]
lemma tangentRayVelocity_norm (b : Bool) : ‖tangentRayVelocity b‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    cases b <;> fin_cases i <;> simp [tangentRayVelocity]
  · cases b
    · simpa [tangentRayVelocity] using
        (norm_le_pi_norm (tangentRayVelocity false) (1 : Fin 2))
    · simpa [tangentRayVelocity] using
        (norm_le_pi_norm (tangentRayVelocity true) (0 : Fin 2))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem crosscap_jet_stability {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) (z : Base × ℝ)
    (hzero : surfaceDirection f b z = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) z)) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      ∀ g : Base → ProjectionTarget 3, ContDiff ℝ ∞ g →
        fderiv ℝ g z.1 = fderiv ℝ f z.1 →
        (∀ x ∈ Metric.ball z.1 r,
          ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ δ ∧
          ‖fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ δ) →
        ∀ w ∈ Metric.ball z r, surfaceDirection g b w = 0 ↔ w = z := by
  obtain ⟨r₀,ε,hr₀,hε,hstable⟩ :=
    local_linearization_stability_on (surfaceDirection_smooth hf b) z hreg
  let r := min r₀ 1
  let δ := ε/(|z.2|+3)
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨r,δ,hr,hδ,?_⟩
  intro g hg hfix hnear
  have hzeroG : surfaceDirection g b z = 0 := by
    simpa only [surfaceDirection,hfix] using hzero
  have hclose : ∀ w ∈ Metric.ball z r,
      ‖fderiv ℝ (surfaceDirection g b) w-fderiv ℝ (surfaceDirection f b) w‖ ≤ ε := by
    intro w hw
    have hw' : ‖w-z‖ < r := by simpa only [Metric.mem_ball,dist_eq_norm] using hw
    have hwbase : w.1 ∈ Metric.ball z.1 r := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (norm_fst_le (w-z)).trans_lt hw'
    have hθ : |w.2| ≤ |z.2|+1 := by
      have hd : |w.2-z.2| ≤ 1 := by
        have hh := (norm_snd_le (w-z)).trans hw'.le
        change |w.2-z.2| ≤ r at hh
        exact hh.trans (min_le_right _ _)
      calc
        _ ≤ |w.2-z.2|+|z.2| := by simpa using abs_add_le (w.2-z.2) z.2
        _ ≤ |z.2|+1 := by linarith
    obtain ⟨h₁,h₂⟩ := hnear w.1 hwbase
    calc
      _ ≤ ‖fderiv ℝ g w.1-fderiv ℝ f w.1‖*‖tangentRayVelocity b‖ +
          ‖fderiv ℝ (fderiv ℝ g) w.1-fderiv ℝ (fderiv ℝ f) w.1‖*‖tangentRay b w.2‖ :=
        norm_surfaceDirection_fderiv_sub hf hg b w
      _ ≤ δ*1+δ*(|z.2|+2) := by
        rw [tangentRayVelocity_norm]
        gcongr
        exact (tangentRay_norm_le b w.2).trans (by linarith)
      _ = ε := by dsimp [δ]; field_simp; ring
  have hinj : (Metric.ball z r).InjOn (surfaceDirection g b) := by
    exact hstable _ (convex_ball z r) (Metric.ball_subset_ball (min_le_left _ _))
      _ (surfaceDirection_smooth hg b) hclose
  intro w hw
  constructor
  · intro h
    exact hinj hw (Metric.mem_ball_self hr) (h.trans hzeroG.symm)
  · rintro rfl
    exact hzeroG
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma tangentRay_sub (b : Bool) (s t : ℝ) :
    tangentRay b s-tangentRay b t = (s-t) • tangentRayVelocity b := by
  cases b <;> ext i <;> fin_cases i <;> simp [tangentRay,tangentRayVelocity]
lemma exists_fixed_tangentRay_kernel (L : Base →L[ℝ] ProjectionTarget 3)
    (b : Bool) (hL : ¬ Function.Injective L) (hv : L (tangentRayVelocity b) ≠ 0) :
    ∃ t : ℝ, L (tangentRay b t) = 0 := by
  change ¬ (∀ u v : Base, L u = L v → u = v) at hL
  push Not at hL
  obtain ⟨u,v,he,hne⟩ := hL
  have hn : u-v ≠ 0 := sub_ne_zero.mpr hne
  have hz : L (u-v) = 0 := by rw [map_sub,he,sub_self]
  let w := u-v
  have hw : w ≠ 0 := hn
  change L w = 0 at hz
  cases b
  · have h0 : w 0 ≠ 0 := by
      intro h0
      have hew : w = w 1 • tangentRayVelocity false := by
        ext i
        fin_cases i <;> simp [tangentRayVelocity,h0]
      rw [hew,map_smul] at hz
      have h1 := (smul_eq_zero.mp hz).resolve_right hv
      apply hw
      ext i
      fin_cases i <;> simp [h0,h1]
    refine ⟨w 1/w 0,?_⟩
    have hew : w = w 0 • tangentRay false (w 1/w 0) := by
      ext i
      fin_cases i
      · simp [tangentRay]
      · change w 1 = w 0*(w 1/w 0)
        field_simp
    rw [hew,map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left h0
  · have h1 : w 1 ≠ 0 := by
      intro h1
      have hew : w = w 0 • tangentRayVelocity true := by
        ext i
        fin_cases i <;> simp [tangentRayVelocity,h1]
      rw [hew,map_smul] at hz
      have h0 := (smul_eq_zero.mp hz).resolve_right hv
      apply hw
      ext i
      fin_cases i <;> simp [h0,h1]
    refine ⟨w 0/w 1,?_⟩
    have hew : w = w 1 • tangentRay true (w 0/w 1) := by
      ext i
      fin_cases i
      · change w 0 = w 1*(w 0/w 1)
        field_simp
      · simp [tangentRay]
    rw [hew,map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left h1
lemma exists_near_tangentRay_kernel (L : Base →L[ℝ] ProjectionTarget 3)
    (b : Bool) (t₀ η : ℝ) (hL : ¬ Function.Injective L)
    (hv : L (tangentRayVelocity b) ≠ 0)
    (hsmall : ‖L (tangentRay b t₀)‖ < η*‖L (tangentRayVelocity b)‖) :
    ∃ t : ℝ, |t-t₀| < η ∧ L (tangentRay b t) = 0 := by
  obtain ⟨t,ht⟩ := exists_fixed_tangentRay_kernel L b hL hv
  refine ⟨t,?_,ht⟩
  have he : L (tangentRay b t₀) = (t₀-t) • L (tangentRayVelocity b) := by
    calc
      _ = L (tangentRay b t₀)-L (tangentRay b t) := by rw [ht,sub_zero]
      _ = L (tangentRay b t₀-tangentRay b t) := (map_sub L _ _).symm
      _ = _ := by rw [tangentRay_sub,map_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_sub_comm] at hsmall
  exact (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hsmall
theorem kernel_capture_near (L : Base →L[ℝ] ProjectionTarget 3)
    (b : Bool) (t₀ : ℝ) (hzero : L (tangentRay b t₀) = 0)
    (hv : L (tangentRayVelocity b) ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : Base →L[ℝ] ProjectionTarget 3,
      ‖H-L‖ < δ → ¬ Function.Injective H →
      ∃ t : ℝ, |t-t₀| < η ∧ H (tangentRay b t) = 0 := by
  let U := {H : Base →L[ℝ] ProjectionTarget 3 |
    ‖H (tangentRay b t₀)‖ < η*‖H (tangentRayVelocity b)‖}
  have hU : IsOpen U := isOpen_lt
    (ContinuousLinearMap.apply ℝ (ProjectionTarget 3) (tangentRay b t₀)).continuous.norm
    (continuous_const.mul
      (ContinuousLinearMap.apply ℝ (ProjectionTarget 3) (tangentRayVelocity b)).continuous.norm)
  have hL : L ∈ U := by
    change ‖L (tangentRay b t₀)‖ < η*‖L (tangentRayVelocity b)‖
    rw [hzero,norm_zero]
    exact mul_pos hη (norm_pos_iff.mpr hv)
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hL)
  refine ⟨δ,hδ,?_⟩
  intro H hnear hH
  have hHU : H ∈ U := hδU (by simpa only [mem_ball,dist_eq_norm] using hnear)
  have hHv : H (tangentRayVelocity b) ≠ 0 := by
    intro hn
    change ‖H (tangentRay b t₀)‖ < η*‖H (tangentRayVelocity b)‖ at hHU
    rw [hn,norm_zero,mul_zero] at hHU
    exact (not_lt_of_ge (norm_nonneg _)) hHU
  exact exists_near_tangentRay_kernel H b t₀ η hH hHv hHU
lemma crosscap_transverse_derivative_ne_zero {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) (z : Base × ℝ)
    (hreg : Function.Injective (fderiv ℝ (surfaceDirection f b) z)) :
    fderiv ℝ f z.1 (tangentRayVelocity b) ≠ 0 := by
  intro hn
  rw [(surfaceDirection_hasFDerivAt hf b z).fderiv] at hreg
  have hval : surfaceDirectionLinearization f b z ((0 : Base),1) = 0 := by
    change fderiv ℝ f z.1 ((1:ℝ) • tangentRayVelocity b)+
      fderiv ℝ (fderiv ℝ f) z.1 0 (tangentRay b z.2) = 0
    simp [hn]
  have he := hreg (hval.trans (map_zero _).symm)
  have hh := congrArg Prod.snd he
  exact one_ne_zero hh
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem quadratic_crosscap_preparation {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) (t₀ : ℝ)
    (hzero : surfaceDirection f b (0,t₀) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) (0,t₀)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (g : Base → ProjectionTarget 3), 0 < r ∧ r ≤ ρ ∧
      ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (0 : Base)] surfaceTaylorTwo f ∧
      (∀ x, r ≤ ‖x‖ → g x = f x) ∧
      tsupport (g-f) ⊆ closedBall (0 : Base) (r/2) ∧
      ∀ x ∈ ball (0 : Base) r, (¬ Function.Injective (fderiv ℝ g x) ↔ x = 0) := by
  obtain ⟨r₀,δ₀,hr₀,hδ₀,hstable⟩ := crosscap_jet_stability hf b (0,t₀) hzero hreg
  have hv := crosscap_transverse_derivative_ne_zero hf b (0,t₀) hreg.1
  obtain ⟨δ₁,hδ₁,hcapture⟩ := kernel_capture_near (fderiv ℝ f 0) b t₀ hzero hv (half_pos hr₀)
  have hc : ContinuousAt (fderiv ℝ f) 0 := (hf.continuous_fderiv (by simp)).continuousAt
  have hevent : ∀ᶠ x in 𝓝 (0 : Base), ‖fderiv ℝ f x-fderiv ℝ f 0‖ < δ₁/2 := by
    simpa only [mem_ball,dist_eq_norm] using hc.eventually (ball_mem_nhds _ (half_pos hδ₁))
  obtain ⟨η,hη,hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let r := min ρ (min η (r₀/2))
  have hr : 0 < r := lt_min hρ (lt_min hη (half_pos hr₀))
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₀ : r ≤ r₀/2 := (min_le_right _ _).trans (min_le_right _ _)
  let ε := min δ₀ (δ₁/4)
  have hε : 0 < ε := lt_min hδ₀ (by positivity)
  obtain ⟨g,hg,hgerm,houtside,hsupport,hC2⟩ := exists_local_quadratic_replacement hf hε hr
  have hfix : fderiv ℝ g 0 = fderiv ℝ f 0 := by
    rw [hgerm.fderiv_eq,surfaceTaylorTwo_fderiv hf]
    simp
  have hest := surface_C2_difference hf hg hC2
  have hnear' : ∀ x ∈ ball (0 : Base) r₀,
      ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ δ₀ ∧
      ‖fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ δ₀ := by
    intro x _
    exact ⟨(hest x).1.trans (min_le_left _ _),(hest x).2.trans (min_le_left _ _)⟩
  have hisolated := hstable g hg hfix hnear'
  refine ⟨r,g,hr,min_le_left _ _,hg,hgerm,houtside,hsupport,?_⟩
  intro x hx
  constructor
  · intro hbad
    have hxη : dist x 0 < η := (mem_ball.mp hx).trans_le hrη
    have hclose : ‖fderiv ℝ g x-fderiv ℝ f 0‖ < δ₁ := by
      calc
        _ ≤ ‖fderiv ℝ g x-fderiv ℝ f x‖+‖fderiv ℝ f x-fderiv ℝ f 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε+δ₁/2 := add_lt_add_of_le_of_lt (hest x).1 (hnear hxη)
        _ < δ₁ := by have he := min_le_right δ₀ (δ₁/4); dsimp [ε]; linarith
    obtain ⟨t,ht,hker⟩ := hcapture (fderiv ℝ g x) hclose hbad
    have hball : (x,t) ∈ ball ((0 : Base),t₀) r₀ := by
      rw [mem_ball,dist_eq_norm,Prod.norm_def]
      apply max_lt
      · have hn : ‖x‖ < r₀/2 := by simpa only [dist_zero_right] using (mem_ball.mp hx).trans_le hrr₀
        simp only [Prod.fst_sub,sub_zero]
        linarith
      · change |t-t₀| < r₀
        linarith
    exact congrArg Prod.fst ((hisolated (x,t) hball).mp hker)
  · rintro rfl hI
    have hz : fderiv ℝ g 0 (tangentRay b t₀) = fderiv ℝ g 0 0 := by
      rw [hfix,map_zero]
      exact hzero
    exact tangentRay_ne_zero b t₀ (hI hz)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def translatedSurface (f : Base → ProjectionTarget 3) (a : Base) : Base → ProjectionTarget 3 :=
  fun x => f (x+a)
public def centeredSurfaceTaylor (f : Base → ProjectionTarget 3) (a : Base) (x : Base) : ProjectionTarget 3 :=
  surfaceTaylorTwo (translatedSurface f a) (x-a)
lemma surfaceDirection_translated (f : Base → ProjectionTarget 3) (a : Base)
    (b : Bool) (z : Base × ℝ) :
    surfaceDirection (translatedSurface f a) b z = surfaceDirection f b (z+(a,0)) := by
  unfold surfaceDirection translatedSurface
  rw [fderiv_comp_add_right]
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
lemma surfaceDirection_translated_fderiv (f : Base → ProjectionTarget 3) (a : Base)
    (b : Bool) (z : Base × ℝ) :
    fderiv ℝ (surfaceDirection (translatedSurface f a) b) z =
      fderiv ℝ (surfaceDirection f b) (z+(a,0)) := by
  have he : surfaceDirection (translatedSurface f a) b =
      fun w => surfaceDirection f b (w+(a,0)) := funext (surfaceDirection_translated f a b)
  rw [he,fderiv_comp_add_right]
theorem centered_quadratic_crosscap_preparation {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) (a : Base) (t₀ : ℝ)
    (hzero : surfaceDirection f b (a,t₀) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) (a,t₀)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (g : Base → ProjectionTarget 3), 0 < r ∧ r ≤ ρ ∧
      ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 a] centeredSurfaceTaylor f a ∧
      (∀ x, r ≤ ‖x-a‖ → g x = f x) ∧
      tsupport (g-f) ⊆ closedBall a (r/2) ∧
      ∀ x ∈ ball a r, (¬ Function.Injective (fderiv ℝ g x) ↔ x = a) := by
  have htrans : ContDiff ℝ ∞ (translatedSurface f a) := hf.comp (contDiff_id.add contDiff_const)
  have hzero' : surfaceDirection (translatedSurface f a) b (0,t₀) = 0 := by
    simpa only [surfaceDirection_translated,Prod.mk_add_mk,zero_add,add_zero] using hzero
  have hreg' : Function.Bijective (fderiv ℝ (surfaceDirection (translatedSurface f a) b) (0,t₀)) := by
    simpa only [surfaceDirection_translated_fderiv,Prod.mk_add_mk,zero_add,add_zero] using hreg
  obtain ⟨r,g,hr,hrρ,hg,he,hout,hsupp,hlocal⟩ :=
    quadratic_crosscap_preparation htrans b t₀ hzero' hreg' hρ
  refine ⟨r,(fun x => g (x-a)),hr,hrρ,hg.comp (contDiff_id.sub contDiff_const),?_,?_,?_,?_⟩
  · have ht : Tendsto (fun x : Base => x-a) (𝓝 a) (𝓝 0) := by
        have hc : Continuous (fun x : Base => x-a) := by fun_prop
        simpa only [sub_self] using hc.tendsto a
    exact he.comp_tendsto ht
  · intro x hx
    have h := hout (x-a) hx
    simpa only [translatedSurface,sub_add_cancel] using h
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hnot : x-a ∉ tsupport (g-translatedSurface f a) := by
      intro hm
      apply hn
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hsupp hm
    have hz := image_eq_zero_of_notMem_tsupport hnot
    change g (x-a)-translatedSurface f a (x-a) = 0 at hz
    have hx' : g (x-a)-f x ≠ 0 := hx
    exact hx' (by simpa only [translatedSurface,sub_add_cancel] using hz)
  · intro x hx
    rw [fderiv_comp_sub]
    have h := hlocal (x-a) (by simpa only [mem_ball,dist_eq_norm,sub_zero] using hx)
    exact h.trans sub_eq_zero
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
theorem prepare_surface_crosscap {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (p q : M) (hp : p ∈ (chart q).source)
    (hbadp : ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p))
    {φ : Base → ProjectionTarget 3} (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 (chart q p)] f ∘ (chart q).symm) (b : Bool) (t : ℝ)
    (hz : surfaceDirection φ b (chart q p,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t)))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      tsupport (g-f) ⊆ U ∧
      {x | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x)} ⊆
        {x | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)} ∧
      (¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g p)) ∧
      g =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q := by
  let a := chart q p
  obtain ⟨W,hWeq,hW,haW⟩ := _root_.mem_nhds_iff.mp heq
  let O := ((chart q).target ∩ (chart q).symm ⁻¹' U) ∩ W
  have hO : IsOpen O := ((chart q).isOpen_inter_preimage_symm hU).inter hW
  have haO : a ∈ O := by
    refine ⟨⟨(chart q).map_source hp,?_⟩,haW⟩
    change (chart q).symm (chart q p) ∈ U
    rwa [(chart q).left_inv hp]
  obtain ⟨ρ,hρ,hρO⟩ := nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds haO)
  obtain ⟨r,G,hr,hrρ,hG,hGT,_hout,hGS,hGlocal⟩ :=
    centered_quadratic_crosscap_preparation hφ b a t hz hreg hρ
  have hSO : tsupport (G-φ) ⊆ O := by
    apply hGS.trans
    apply Subset.trans _ hρO
    apply closedBall_subset_closedBall
    linarith
  have hST : tsupport (G-φ) ⊆ (chart q).target := fun x hx => (hSO hx).1.1
  have hcompact : HasCompactSupport (G-φ) :=
    (isCompact_closedBall a (r/2)).of_isClosed_subset (isClosed_tsupport _) hGS
  obtain ⟨g,hg,hmodel,hext⟩ := chart_map_replacement q hf hG hφ hcompact hST hW
    (fun x hx => (hWeq hx).symm)
  let K := (chart q).symm '' tsupport (G-φ)
  have hK : IsCompact K := hcompact.image_of_continuousOn
    ((chart q).symm.continuousOn.mono hST)
  have hKS : tsupport (g-f) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr ((hext x hn).self_of_nhds))
  have hKU : K ⊆ U := by
    rintro x ⟨y,hy,rfl⟩
    exact (hSO hy).1.2
  have hpmodel : g =ᶠ[𝓝 p] G ∘ chart q := hmodel p hp haW
  refine ⟨g,hg,hKS.trans hKU,?_,?_,?_⟩
  · intro x hbad
    by_cases hx : x ∈ K
    · obtain ⟨y,hy,rfl⟩ := hx
      have hyT := hST hy
      have hs := (chart q).map_target hyT
      have hyW : chart q ((chart q).symm y) ∈ W := by
        rw [(chart q).right_inv hyT]
        exact (hSO hy).2
      have hgm := hmodel _ hs hyW
      have hbadG : ¬ Function.Injective (fderiv ℝ G y) := by
        intro hi
        apply hbad
        apply (chart_germ_immersion_iff q hs hG hgm).mpr
        simpa only [(chart q).right_inv hyT] using hi
      have hyball : y ∈ ball a r := by
        have hyhalf := hGS hy
        have hd : dist y a ≤ r/2 := hyhalf
        rw [mem_ball]
        linarith
      have hya := (hGlocal y hyball).mp hbadG
      have hp' : (chart q).symm y = p := by rw [hya]; exact (chart q).left_inv hp
      change ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f ((chart q).symm y))
      exact (congrArg (fun w : M => ¬ Function.Injective
        (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f w)) hp').mpr hbadp
    · intro hgood
      exact hbad (by rw [(hext x hx).mfderiv_eq]; exact hgood)
  · intro hgood
    have hi := (chart_germ_immersion_iff q hp hG hpmodel).mp hgood
    exact ((hGlocal a (mem_ball_self hr)).mpr rfl) hi
  · exact hpmodel.trans (hGT.comp_tendsto ((chart q).continuousAt hp))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem finite_germ_separator (S : Finset M) (x y : M) (hxy : x ≠ y) :
    ∃ χ : M → ℝ, ContMDiff planeModel 𝓘(ℝ) ∞ χ ∧
      (∀ p, χ p ∈ Icc 0 1) ∧ χ =ᶠ[𝓝 x] (fun _ => 1) ∧
      χ =ᶠ[𝓝 y] (fun _ => 0) ∧
      ∀ p ∈ S, (χ =ᶠ[𝓝 p] (fun _ => 0)) ∨ (χ =ᶠ[𝓝 p] (fun _ => 1)) := by
  classical
  let A : Set M := ((S.erase x : Finset M) : Set M) ∪ {y}
  have hA : IsClosed A := (S.erase x).finite_toSet.isClosed.union isClosed_singleton
  have hdis : Disjoint A ({x} : Set M) := by
    rw [Set.disjoint_singleton_right]
    rintro (hx | hx)
    · exact (Finset.mem_erase.mp hx).1 rfl
    · exact hxy (mem_singleton_iff.mp hx)
  obtain ⟨χ,hχ0,hχ1,hχrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    planeModel hA isClosed_singleton hdis (n := (⊤ : ℕ∞))
  have h1 : (χ : M → ℝ) =ᶠ[𝓝 x] (fun _ => 1) :=
    hχ1.filter_mono (nhds_le_nhdsSet (mem_singleton x))
  have h0 (p : M) (hp : p ∈ A) : (χ : M → ℝ) =ᶠ[𝓝 p] (fun _ => 0) :=
    hχ0.filter_mono (nhds_le_nhdsSet hp)
  refine ⟨χ,χ.contMDiff,hχrange,h1,h0 y (Or.inr (mem_singleton y)),?_⟩
  intro p hp
  by_cases hpx : p = x
  · exact Or.inr (hpx ▸ h1)
  · exact Or.inl (h0 p (Or.inl (Finset.mem_erase.mpr ⟨hpx,hp⟩)))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def surfaceTranslation (f : M → ProjectionTarget 3) (χ : M → ℝ)
    (a : ProjectionTarget 3) : M → ProjectionTarget 3 := fun p => f p + χ p • a
omit [IsManifold planeModel ∞ M] in
theorem surfaceTranslation_smooth {f : M → ProjectionTarget 3} {χ : M → ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ) (a : ProjectionTarget 3) :
    ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ (surfaceTranslation f χ a) :=
  hf.add (hχ.smul contMDiff_const)
omit [ChartedSpace Plane M] [IsManifold planeModel ∞ M] in
theorem surfaceTranslation_germ {f : M → ProjectionTarget 3} {χ : M → ℝ}
    {p : M} {c : ℝ} (hχ : χ =ᶠ[𝓝 p] (fun _ => c)) (a : ProjectionTarget 3) :
    surfaceTranslation f χ a =ᶠ[𝓝 p] (fun q => f q+c • a) := by
  filter_upwards [hχ] with q hq
  simp only [surfaceTranslation,hq]
omit [IsManifold planeModel ∞ M] in
theorem surfaceTranslation_mfderiv {f : M → ProjectionTarget 3} {χ : M → ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {p : M} {c : ℝ} (hχ : χ =ᶠ[𝓝 p] (fun _ => c)) (a : ProjectionTarget 3) :
    mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (surfaceTranslation f χ a) p =
      mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p := by
  rw [(surfaceTranslation_germ hχ a).mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (f + fun _ => c • a) p) v = _
  rw [mfderiv_add ((hf p).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const]
  change (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) v + 0 = _
  exact add_zero _
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def surfacePairDerivative (f : M → ProjectionTarget 3) (x y : M) :
    (TangentSpace planeModel x × TangentSpace planeModel y) →L[ℝ] ProjectionTarget 3 :=
  (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x).comp (ContinuousLinearMap.fst ℝ _ _) -
    (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f y).comp (ContinuousLinearMap.snd ℝ _ _)
lemma chart_germ_mfderiv (p : M) {x : M} (hx : x ∈ (chart p).source)
    {f : M → ProjectionTarget 3} {F : Base → ProjectionTarget 3}
    (hF : ContDiff ℝ ∞ F) (he : f =ᶠ[𝓝 x] F ∘ chart p) :
    (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x :
      TangentSpace planeModel x →L[ℝ] ProjectionTarget 3) =
      (fderiv ℝ F (chart p x)).comp (mfderiv planeModel 𝓘(ℝ,Base) (chart p) x) := by
  have hFc : ContMDiff 𝓘(ℝ,Base) 𝓘(ℝ,ProjectionTarget 3) ∞ F := hF.contMDiff
  apply ContinuousLinearMap.ext
  intro v
  rw [he.mfderiv_eq,mfderiv_comp x (hFc.mdifferentiable (by simp)).mdifferentiableAt
    ((chart_mdifferentiable p).mdifferentiableAt hx),mfderiv_eq_fderiv]
  rfl
theorem surface_pair_coordinate_regular_iff (p q : M) {x y : M}
    (hx : x ∈ (chart p).source) (hy : y ∈ (chart q).source)
    {f : M → ProjectionTarget 3} {F G : Base → ProjectionTarget 3}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (heF : f =ᶠ[𝓝 x] F ∘ chart p) (heG : f =ᶠ[𝓝 y] G ∘ chart q) :
    Function.Surjective (surfacePairDerivative f x y) ↔
      Function.Surjective (fderiv ℝ (fun z : Base × Base => F z.1-G z.2)
        (chart p x,chart q y)) := by
  let C₁ : TangentSpace planeModel x →L[ℝ] Base := mfderiv planeModel 𝓘(ℝ,Base) (chart p) x
  let C₂ : TangentSpace planeModel y →L[ℝ] Base := mfderiv planeModel 𝓘(ℝ,Base) (chart q) y
  let C : (TangentSpace planeModel x × TangentSpace planeModel y) →L[ℝ] (Base × Base) := C₁.prodMap C₂
  have hC : Function.Surjective C := by
    rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := (chart_mdifferentiable p).mfderiv_surjective hx a
    obtain ⟨w,hw⟩ := (chart_mdifferentiable q).mfderiv_surjective hy b
    exact ⟨(v,w),Prod.ext hv hw⟩
  have hd := (((hF.differentiable (by simp) (chart p x)).hasFDerivAt.comp
      (chart p x,chart q y) ((ContinuousLinearMap.fst ℝ Base Base).hasFDerivAt)).sub
    ((hG.differentiable (by simp) (chart q y)).hasFDerivAt.comp
      (chart p x,chart q y) ((ContinuousLinearMap.snd ℝ Base Base).hasFDerivAt))).fderiv
  change fderiv ℝ (fun z : Base × Base => F z.1-G z.2) (chart p x,chart q y) = _ at hd
  have he : surfacePairDerivative f x y =
      (fderiv ℝ (fun z : Base × Base => F z.1-G z.2) (chart p x,chart q y)).comp C := by
    rw [hd]
    apply ContinuousLinearMap.ext
    intro v
    simp only [surfacePairDerivative,sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    rw [chart_germ_mfderiv p hx hF heF,chart_germ_mfderiv q hy hG heG]
    rfl
  rw [he]
  constructor
  · intro h z
    obtain ⟨v,hv⟩ := h z
    exact ⟨C v,hv⟩
  · exact fun h => h.comp hC
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_chart_representative {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) (p : M) :
    ∃ (U : Set M) (F : Base → ProjectionTarget 3), IsOpen U ∧ p ∈ U ∧
      U ⊆ (chart p).source ∧ ContDiff ℝ ∞ F ∧ EqOn f (F ∘ chart p) U := by
  have hp : p ∈ (chart p).source := by simpa only [chart_source] using mem_chart_source Plane p
  have hlocal : ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target :=
    (hf.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  obtain ⟨W,hW,hpW,hWT,F,hF,hFF⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := chart p p)) (chart p).open_target
    (singleton_subset_iff.mpr ((chart p).map_source hp)) hlocal
  let U := (chart p).source ∩ (chart p) ⁻¹' W
  refine ⟨U,F,(chart p).isOpen_inter_preimage hW,⟨hp,hpW (mem_singleton _)⟩,
    inter_subset_left,hF,?_⟩
  intro x hx
  change f x = F (chart p x)
  rw [hFF hx.2]
  change f x = f ((chart p).symm (chart p x))
  rw [(chart p).left_inv hx.1]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def tangentRayCoefficient (b : Bool) (x : Base) : ℝ := if b then x 1 else x 0
public def tangentTransverseCoefficient (b : Bool) (t : ℝ) (x : Base) : ℝ :=
  if b then x 0-t*x 1 else x 1-t*x 0
lemma tangentRay_decomposition (b : Bool) (t : ℝ) (x : Base) :
    x = tangentTransverseCoefficient b t x • tangentRayVelocity b +
      tangentRayCoefficient b x • tangentRay b t := by
  cases b <;> ext i <;> fin_cases i <;>
    simp [tangentTransverseCoefficient,tangentRayCoefficient,tangentRayVelocity,tangentRay] <;> ring
lemma kernel_eq_tangentRay_line (L : Base →L[ℝ] ProjectionTarget 3)
    (b : Bool) (t : ℝ) (hz : L (tangentRay b t) = 0)
    (hv : L (tangentRayVelocity b) ≠ 0) (x : Base) :
    L x = 0 ↔ x = tangentRayCoefficient b x • tangentRay b t := by
  constructor
  · intro hx
    have h := congrArg L (tangentRay_decomposition b t x)
    simp only [hx,map_add,map_smul,hz,smul_zero,add_zero] at h
    have ht : tangentTransverseCoefficient b t x = 0 :=
      (smul_eq_zero.mp h.symm).resolve_right hv
    simpa only [ht,zero_smul,zero_add] using tangentRay_decomposition b t x
  · intro hx
    rw [hx,map_smul,hz,smul_zero]
lemma crosscap_kernel_line {f : Base → ProjectionTarget 3} (hf : ContDiff ℝ ∞ f)
    (b : Bool) (z : Base × ℝ) (hz : surfaceDirection f b z = 0)
    (hreg : Function.Injective (fderiv ℝ (surfaceDirection f b) z)) (x : Base) :
    fderiv ℝ f z.1 x = 0 ↔ x = tangentRayCoefficient b x • tangentRay b z.2 :=
  kernel_eq_tangentRay_line _ b z.2 hz (crosscap_transverse_derivative_ne_zero hf b z hreg) x
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma centeredSurfaceTaylor_smooth (f : Base → ProjectionTarget 3) (a : Base) :
    ContDiff ℝ ∞ (centeredSurfaceTaylor f a) :=
  (surfaceTaylorTwo_smooth _).comp (contDiff_id.sub contDiff_const)
lemma centeredSurfaceTaylor_fderiv {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a x : Base) :
    fderiv ℝ (centeredSurfaceTaylor f a) x =
      fderiv ℝ f a + fderiv ℝ (fderiv ℝ f) a (x-a) := by
  have htrans : ContDiff ℝ ∞ (translatedSurface f a) := hf.comp (contDiff_id.add contDiff_const)
  change fderiv ℝ (fun y => surfaceTaylorTwo (translatedSurface f a) (y-a)) x = _
  rw [fderiv_comp_sub,surfaceTaylorTwo_fderiv htrans]
  have hfirst : fderiv ℝ (translatedSurface f a) = fun y => fderiv ℝ f (y+a) := by
    funext y
    exact fderiv_comp_add_right a
  rw [hfirst,fderiv_comp_add_right]
  simp only [zero_add]
lemma centeredSurfaceTaylor_second {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a x : Base) :
    fderiv ℝ (fderiv ℝ (centeredSurfaceTaylor f a)) x = fderiv ℝ (fderiv ℝ f) a := by
  have he : fderiv ℝ (centeredSurfaceTaylor f a) =
      fun y => fderiv ℝ f a+fderiv ℝ (fderiv ℝ f) a (y-a) :=
    funext (centeredSurfaceTaylor_fderiv hf a)
  rw [he]
  exact ((fderiv ℝ (fderiv ℝ f) a).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const a) |>.const_add (fderiv ℝ f a)).fderiv
lemma surfaceDirection_congr_twoJet {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (b : Bool) (z : Base × ℝ)
    (hfirst : fderiv ℝ f z.1 = fderiv ℝ g z.1)
    (hsecond : fderiv ℝ (fderiv ℝ f) z.1 = fderiv ℝ (fderiv ℝ g) z.1) :
    surfaceDirection f b z = surfaceDirection g b z ∧
      fderiv ℝ (surfaceDirection f b) z = fderiv ℝ (surfaceDirection g b) z := by
  constructor
  · simp only [surfaceDirection,hfirst]
  · rw [(surfaceDirection_hasFDerivAt hf b z).fderiv,
      (surfaceDirection_hasFDerivAt hg b z).fderiv]
    simp only [surfaceDirectionLinearization,hfirst,hsecond]
lemma centeredSurfaceTaylor_direction {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ) :
    surfaceDirection (centeredSurfaceTaylor f a) b (a,t) = surfaceDirection f b (a,t) ∧
      fderiv ℝ (surfaceDirection (centeredSurfaceTaylor f a) b) (a,t) =
        fderiv ℝ (surfaceDirection f b) (a,t) := by
  apply surfaceDirection_congr_twoJet (centeredSurfaceTaylor_smooth f a) hf
  · simpa only [Prod.fst,sub_self,map_zero,add_zero] using centeredSurfaceTaylor_fderiv hf a a
  · exact centeredSurfaceTaylor_second hf a a
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma surfaceTaylorTwo_midpoint_identity {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (x y : Base) :
    fderiv ℝ (surfaceTaylorTwo f) ((1/2 : ℝ) • (x+y)) (x-y) =
      surfaceTaylorTwo f x-surfaceTaylorTwo f y := by
  have hB : ∀ v w, fderiv ℝ (fderiv ℝ f) 0 v w = fderiv ℝ (fderiv ℝ f) 0 w v :=
    fun v w => hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w
  rw [surfaceTaylorTwo_fderiv hf]
  simp only [surfaceTaylorTwo,surfaceQuadratic,add_apply,
    map_smul,map_add,map_sub,smul_apply]
  rw [hB y x]
  module
lemma centeredSurfaceTaylor_midpoint_identity {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a x y : Base) :
    fderiv ℝ (centeredSurfaceTaylor f a) ((1/2 : ℝ) • (x+y)) (x-y) =
      centeredSurfaceTaylor f a x-centeredSurfaceTaylor f a y := by
  have ht : ContDiff ℝ ∞ (translatedSurface f a) := hf.comp (contDiff_id.add contDiff_const)
  change fderiv ℝ (fun z => surfaceTaylorTwo (translatedSurface f a) (z-a)) _ _ = _
  rw [fderiv_comp_sub]
  have hm : (1/2 : ℝ) • (x+y)-a = (1/2 : ℝ) • ((x-a)+(y-a)) := by module
  have hd : x-y = (x-a)-(y-a) := by abel
  rw [hm,hd,surfaceTaylorTwo_midpoint_identity ht]
  rfl
lemma centeredSurfaceTaylor_double_midpoint_singular {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a x y : Base) (hne : x ≠ y)
    (heq : centeredSurfaceTaylor f a x = centeredSurfaceTaylor f a y) :
    ¬ Function.Injective (fderiv ℝ (centeredSurfaceTaylor f a) ((1/2 : ℝ) • (x+y))) := by
  intro hinj
  have hz : fderiv ℝ (centeredSurfaceTaylor f a) ((1/2 : ℝ) • (x+y)) (x-y) =
      fderiv ℝ (centeredSurfaceTaylor f a) ((1/2 : ℝ) • (x+y)) 0 := by
    rw [centeredSurfaceTaylor_midpoint_identity hf,heq,sub_self,map_zero]
  exact hne (sub_eq_zero.mp (hinj hz))
theorem centeredSurfaceTaylor_double_reflection {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) {r : ℝ}
    (hsing : ∀ z ∈ ball a r,
      ¬ Function.Injective (fderiv ℝ (centeredSurfaceTaylor f a) z) → z = a)
    {x y : Base} (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hne : x ≠ y)
    (heq : centeredSurfaceTaylor f a x = centeredSurfaceTaylor f a y) :
    y = (2 : ℝ) • a-x := by
  have hm : (1/2 : ℝ) • (x+y) ∈ ball a r := by
    have h := (convex_ball a r) hx hy (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ)+(1/2) = 1)
    simpa only [smul_add] using h
  have he := hsing _ hm (centeredSurfaceTaylor_double_midpoint_singular hf a x y hne heq)
  have hsum : x+y = (2 : ℝ) • a := by
    have hh := congrArg (fun v : Base => (2 : ℝ) • v) he
    simpa only [smul_smul,show (2 : ℝ)*(1/2) = 1 by norm_num,one_smul] using hh
  calc
    y = (x+y)-x := by abel
    _ = (2 : ℝ) • a-x := by rw [hsum]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem centeredSurfaceTaylor_isolated_crosscap {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ)
    (hz : surfaceDirection f b (a,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) (a,t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball a r,
      (¬ Function.Injective (fderiv ℝ (centeredSurfaceTaylor f a) x) ↔ x = a) := by
  obtain ⟨r,g,hr,_hr1,_hg,he,_hout,_hsupp,hiso⟩ :=
    centered_quadratic_crosscap_preparation hf b a t hz hreg zero_lt_one
  obtain ⟨s,hs,hsg⟩ := Metric.eventually_nhds_iff.mp he.eventuallyEq_nhds
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro x hx
  have hxr : x ∈ ball a r := ball_subset_ball (min_le_left _ _) hx
  have hxs : dist x a < s := (mem_ball.mp hx).trans_le (min_le_right _ _)
  rw [← (hsg hxs).fderiv_eq]
  exact hiso x hxr
lemma centeredSurfaceTaylor_reflected_difference {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a v : Base) :
    centeredSurfaceTaylor f a (a+v)-centeredSurfaceTaylor f a (a-v) =
      (2 : ℝ) • fderiv ℝ f a v := by
  have h := centeredSurfaceTaylor_midpoint_identity hf a (a+v) (a-v)
  have hm : (1/2 : ℝ) • ((a+v)+(a-v)) = a := by module
  have hd : (a+v)-(a-v) = (2 : ℝ) • v := by module
  rw [hm,hd,centeredSurfaceTaylor_fderiv hf] at h
  simpa only [sub_self,map_zero,add_zero,map_smul] using h.symm
lemma centeredSurfaceTaylor_reflected_eq_iff {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a v : Base) :
    centeredSurfaceTaylor f a (a+v) = centeredSurfaceTaylor f a (a-v) ↔
      fderiv ℝ f a v = 0 := by
  rw [← sub_eq_zero,centeredSurfaceTaylor_reflected_difference hf]
  exact smul_eq_zero.trans (or_iff_right (by norm_num : (2 : ℝ) ≠ 0))
theorem quadratic_crosscap_double_points {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ)
    (hz : surfaceDirection f b (a,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) (a,t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball a r, ∀ y ∈ ball a r, x ≠ y →
      (centeredSurfaceTaylor f a x = centeredSurfaceTaylor f a y ↔
        ∃ s : ℝ, s ≠ 0 ∧ x = a+s • tangentRay b t ∧ y = a-s • tangentRay b t) := by
  obtain ⟨r,hr,hiso⟩ := centeredSurfaceTaylor_isolated_crosscap hf a b t hz hreg
  refine ⟨r,hr,?_⟩
  intro x hx y hy hne
  constructor
  · intro hxy
    have hreflect := centeredSurfaceTaylor_double_reflection hf a
      (fun z hz h => (hiso z hz).mp h) hx hy hne hxy
    have hy' : y = a-(x-a) := by rw [hreflect]; module
    have hx' : x = a+(x-a) := by abel
    have hker : fderiv ℝ f a (x-a) = 0 := by
      apply (centeredSurfaceTaylor_reflected_eq_iff hf a (x-a)).mp
      simpa only [← hx',← hy'] using hxy
    have hline := (crosscap_kernel_line hf b (a,t) hz hreg.1 (x-a)).mp hker
    let s := tangentRayCoefficient b (x-a)
    have hxline : x = a+s • tangentRay b t := by
      change x = a+tangentRayCoefficient b (x-a) • tangentRay b t
      rw [← hline]
      abel
    have hyline : y = a-s • tangentRay b t := by rw [hy',hline]
    refine ⟨s,?_,hxline,hyline⟩
    intro hs
    apply hne
    rw [hxline,hyline,hs,zero_smul,add_zero,sub_zero]
  · rintro ⟨s,_hs,rfl,rfl⟩
    apply (centeredSurfaceTaylor_reflected_eq_iff hf a _).mpr
    rw [map_smul]
    change s • surfaceDirection f b (a,t) = 0
    rw [hz,smul_zero]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma crosscap_kernel_acceleration_ne_zero {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (b : Bool) (z : Base × ℝ)
    (hreg : Function.Injective (fderiv ℝ (surfaceDirection f b) z)) :
    fderiv ℝ (fderiv ℝ f) z.1 (tangentRay b z.2) (tangentRay b z.2) ≠ 0 := by
  intro hz
  rw [(surfaceDirection_hasFDerivAt hf b z).fderiv] at hreg
  have he : surfaceDirectionLinearization f b z (tangentRay b z.2,0) =
      surfaceDirectionLinearization f b z 0 := by
    change fderiv ℝ f z.1 ((0:ℝ) • tangentRayVelocity b)+
      fderiv ℝ (fderiv ℝ f) z.1 (tangentRay b z.2) (tangentRay b z.2) = _
    simp only [hz,zero_smul,map_zero,add_zero]
  have hzero := congrArg Prod.fst (hreg he)
  exact tangentRay_ne_zero b z.2 hzero
lemma centeredSurfaceTaylor_value {f : Base → ProjectionTarget 3}
    (a v : Base) :
    centeredSurfaceTaylor f a (a+v) =
      f a+fderiv ℝ f a v+(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) a v v := by
  have hfirst : fderiv ℝ (translatedSurface f a) = fun y => fderiv ℝ f (y+a) := by
    funext y
    exact fderiv_comp_add_right a
  unfold centeredSurfaceTaylor surfaceTaylorTwo surfaceQuadratic
  rw [hfirst,fderiv_comp_add_right]
  simp only [translatedSurface,zero_add,add_sub_cancel_left]
lemma crosscap_kernel_image {f : Base → ProjectionTarget 3}
    (a : Base) (b : Bool) (t : ℝ)
    (hz : surfaceDirection f b (a,t) = 0) (s : ℝ) :
    centeredSurfaceTaylor f a (a+s • tangentRay b t) =
      f a+((s*s)/2) • fderiv ℝ (fderiv ℝ f) a (tangentRay b t) (tangentRay b t) := by
  rw [centeredSurfaceTaylor_value]
  have hker : fderiv ℝ f a (tangentRay b t) = 0 := hz
  simp only [map_smul,hker,smul_zero,add_zero,smul_apply,smul_smul]
  congr 1
  congr 1
  ring
lemma crosscap_double_ray_injective {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ)
    (hreg : Function.Injective (fderiv ℝ (surfaceDirection f b) (a,t))) :
    Function.Injective (fun u : ℝ =>
      f a+u • fderiv ℝ (fderiv ℝ f) a (tangentRay b t) (tangentRay b t)) := by
  intro u v he
  have hn := crosscap_kernel_acceleration_ne_zero hf b (a,t) hreg
  have hs : (u-v) • fderiv ℝ (fderiv ℝ f) a (tangentRay b t) (tangentRay b t) = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hn)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def quadraticDoubleDifference (f : Base → ProjectionTarget 3) (a : Base)
    (z : Base × Base) : ProjectionTarget 3 :=
  centeredSurfaceTaylor f a z.1-centeredSurfaceTaylor f a z.2
lemma quadraticDoubleDifference_smooth (f : Base → ProjectionTarget 3) (a : Base) :
    ContDiff ℝ ∞ (quadraticDoubleDifference f a) :=
  ((centeredSurfaceTaylor_smooth f a).comp contDiff_fst).sub
    ((centeredSurfaceTaylor_smooth f a).comp contDiff_snd)
lemma quadraticDoubleDifference_fderiv (f : Base → ProjectionTarget 3)
    (a : Base) (z : Base × Base) (v : Base × Base) :
    fderiv ℝ (quadraticDoubleDifference f a) z v =
      fderiv ℝ (centeredSurfaceTaylor f a) z.1 v.1-
        fderiv ℝ (centeredSurfaceTaylor f a) z.2 v.2 := by
  have hQ := (centeredSurfaceTaylor_smooth f a).differentiable (by simp)
  exact congrArg (fun L : (Base × Base) →L[ℝ] ProjectionTarget 3 => L v)
    (((hQ z.1).hasFDerivAt.comp z hasFDerivAt_fst).sub
      ((hQ z.2).hasFDerivAt.comp z hasFDerivAt_snd)).fderiv
lemma quadraticDoubleDifference_at_kernel {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a w : Base) (s : ℝ) (u v : Base) :
    fderiv ℝ (quadraticDoubleDifference f a) (a+s • w,a-s • w) (u,v) =
      fderiv ℝ f a (u-v)+fderiv ℝ (fderiv ℝ f) a w (s • (u+v)) := by
  rw [quadraticDoubleDifference_fderiv,centeredSurfaceTaylor_fderiv hf,
    centeredSurfaceTaylor_fderiv hf]
  simp only [add_sub_cancel_left,sub_sub_cancel_left,
    map_smul,map_neg,add_apply,smul_apply,neg_apply,map_sub,map_add]
  module
theorem quadratic_crosscap_double_transverse {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ)
    (hreg : Function.Surjective (fderiv ℝ (surfaceDirection f b) (a,t)))
    {s : ℝ} (hs : s ≠ 0) :
    Function.Surjective (fderiv ℝ (quadraticDoubleDifference f a)
      (a+s • tangentRay b t,a-s • tangentRay b t)) := by
  intro y
  obtain ⟨z,hz⟩ := hreg y
  let A : Base := z.2 • tangentRayVelocity b
  let C : Base := s⁻¹ • z.1
  let u := (1/2 : ℝ) • (A+C)
  let v := (1/2 : ℝ) • (C-A)
  have hd : u-v = A := by dsimp [u,v]; module
  have ha : s • (u+v) = z.1 := by
    have huv : u+v = C := by dsimp [u,v]; module
    rw [huv]
    dsimp [C]
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  refine ⟨(u,v),?_⟩
  rw [quadraticDoubleDifference_at_kernel hf,hd,ha]
  rw [(surfaceDirection_hasFDerivAt hf b (a,t)).fderiv] at hz
  have hsym : fderiv ℝ (fderiv ℝ f) a (tangentRay b t) z.1 =
      fderiv ℝ (fderiv ℝ f) a z.1 (tangentRay b t) :=
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) _ _
  rw [hsym]
  exact hz
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem double_locus_linear_augmentation (K : (Base × Base) →L[ℝ] ProjectionTarget 3)
    (hK : Function.Surjective K) :
    ∃ ℓ : (Base × Base) →L[ℝ] ℝ, Function.Bijective (K.prod ℓ) := by
  have hdim : Module.finrank ℝ K.ker = 1 := by
    have h := K.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hK,finrank_top] at h
    have hE : Module.finrank ℝ (Base × Base) = 4 := by simp [Base]
    have hF : Module.finrank ℝ (ProjectionTarget 3) = 3 := by simp [ProjectionTarget]
    rw [hE,hF] at h
    omega
  let e : K.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨P,hP⟩ := K.ker.exists_isCompl
  let π : (Base × Base) →L[ℝ] K.ker := (K.ker.projectionOnto P hP).toContinuousLinearMap
  let ℓ : (Base × Base) →L[ℝ] ℝ := e.toContinuousLinearMap.comp π
  have hzero (x : Base × Base) (hx : K x = 0) (hℓ : ℓ x = 0) : x = 0 := by
    have hmem : x ∈ K.ker := hx
    have hπ : π x = ⟨x,hmem⟩ := by
      exact Submodule.projectionOnto_apply_of_mem_left hP hmem
    have he : e (⟨x,hmem⟩ : K.ker) = e 0 := by
      simpa only [ℓ,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hπ,map_zero] using hℓ
    exact congrArg Subtype.val (e.injective he)
  have hi : Function.Injective (K.prod ℓ) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  refine ⟨ℓ,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (K.prod ℓ).toLinearMap) _).mp hi
  simp [Base,ProjectionTarget]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem double_locus_submersion_chart {f : Base × Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (p : Base × Base)
    (hsurj : Function.Surjective (fderiv ℝ f p)) :
    ∃ e : OpenPartialHomeomorph (Base × Base) (ProjectionTarget 3 × ℝ), p ∈ e.source ∧
      (∀ x, (e x).1 = f x) ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨ℓ,hℓ⟩ := double_locus_linear_augmentation (fderiv ℝ f p) hsurj
  let L := ContinuousLinearEquiv.ofBijective ((fderiv ℝ f p).prod ℓ)
    (LinearMap.ker_eq_bot.mpr hℓ.1) (LinearMap.range_eq_top.mpr hℓ.2)
  let g : Base × Base → ProjectionTarget 3 × ℝ := fun x => (f x,ℓ x)
  have hg : ContDiff ℝ ∞ g := hf.prodMk ℓ.contDiff
  have hd : HasFDerivAt g L.toContinuousLinearMap p :=
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk ℓ.hasFDerivAt
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W : Set (Base × Base) := {x | IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g x))}
  have hcont : Continuous (fun x => L.symm.toContinuousLinearMap.comp (fderiv ℝ g x)) :=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW : IsOpen W := Units.isOpen.preimage hcont
  have hpW : p ∈ W := by
    change IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g p))
    rw [hd.fderiv]
    have heq : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Base × Base) := by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    rw [heq]
    exact isUnit_one
  let e := e₀.restrOpen W hW
  have he : (e : Base × Base → ProjectionTarget 3 × ℝ) = g := rfl
  refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),hpW⟩,
    (fun _ => rfl),?_,?_⟩
  · simpa only [he] using hg
  · intro y hy
    have hunit : IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g (e.symm y))) :=
      (e.map_target hy).2
    obtain ⟨u,hu⟩ := hunit
    let D := (ContinuousLinearEquiv.ofUnit u).trans L
    have heq : D.toContinuousLinearMap = fderiv ℝ g (e.symm y) := by
      apply ContinuousLinearMap.ext
      intro v
      change L ((u : (Base × Base) →L[ℝ] (Base × Base)) v) = _
      rw [hu]
      exact L.apply_symm_apply _
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he,heq]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem double_locus_local_arc {f : Base × Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (p : Base × Base) (hp : f p = 0)
    (hsurj : Function.Surjective (fderiv ℝ f p)) :
    ∃ (U : Set (Base × Base)) (ε : ℝ) (γ : ℝ → Base × Base),
      IsOpen U ∧ p ∈ U ∧ 0 < ε ∧ γ 0 = p ∧
      ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) ∧ (Ioo (-ε) ε).InjOn γ ∧
      γ '' Ioo (-ε) ε = U ∩ f ⁻¹' {0} := by
  obtain ⟨e,hpe,hef,he,heinv⟩ := double_locus_submersion_chart hf p hsurj
  let c := (e p).2
  let τ : ℝ → ProjectionTarget 3 × ℝ := fun t => (0,c+t)
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.prodMk (contDiff_const.add contDiff_id)
  have hτ0 : τ 0 = e p := by
    apply Prod.ext
    · exact (hef p).trans hp |>.symm
    · simp [τ,c]
  have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), τ t ∈ e.target :=
    hτ.continuous.continuousAt.preimage_mem_nhds (by rw [hτ0]; exact e.open_target.mem_nhds (e.map_source hpe))
  obtain ⟨ε,hε,hεtarget⟩ := Metric.eventually_nhds_iff.mp hpre
  let J := Ioo (-ε) ε
  have hJ (t : ℝ) (ht : t ∈ J) : τ t ∈ e.target := by
    apply hεtarget
    rw [dist_zero_right,Real.norm_eq_abs,abs_lt]
    exact ht
  let U := e.source ∩ e ⁻¹' {z | z.2 ∈ Ioo (c-ε) (c+ε)}
  let γ : ℝ → Base × Base := e.symm ∘ τ
  have hU : IsOpen U := e.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_snd)
  have hpU : p ∈ U := by
    refine ⟨hpe,?_⟩
    change c ∈ Ioo (c-ε) (c+ε)
    constructor <;> linarith
  have hγ0 : γ 0 = p := by
    change e.symm (τ 0) = p
    rw [hτ0,e.left_inv hpe]
  have hγ : ContDiffOn ℝ ∞ γ J := heinv.comp hτ.contDiffOn hJ
  have hinj : J.InjOn γ := by
    intro s hs t ht hst
    have hh := e.symm.injOn (hJ s hs) (hJ t ht) hst
    have hsec := congrArg Prod.snd hh
    exact add_left_cancel hsec
  refine ⟨U,ε,γ,hU,hpU,hε,hγ0,hγ,hinj,?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨t,ht,rfl⟩
    have htT := hJ t ht
    have hback : e (γ t) = τ t := e.right_inv htT
    refine ⟨⟨e.map_target htT,?_⟩,?_⟩
    · change (e (γ t)).2 ∈ Ioo (c-ε) (c+ε)
      rw [hback]
      change c+t ∈ Ioo (c-ε) (c+ε)
      constructor <;> have := ht.1 <;> have := ht.2 <;> linarith
    · change f (γ t) = 0
      rw [← hef,hback]
  · intro x hx
    have hxt : (e x).2 ∈ Ioo (c-ε) (c+ε) := hx.1.2
    let t := (e x).2-c
    have ht : t ∈ J := by
      constructor <;> dsimp [t] <;> have := hxt.1 <;> have := hxt.2 <;> linarith
    refine ⟨t,ht,?_⟩
    change e.symm (τ t) = x
    have hτt : τ t = e x := by
      apply Prod.ext
      · exact ((hef x).trans hx.2).symm
      · change c+((e x).2-c) = (e x).2
        ring
    rw [hτt,e.left_inv hx.1.1]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance scalarFirstNormed : NormedAddCommGroup (Base →L[ℝ] ℝ) := inferInstance
local instance scalarFirstSpace : NormedSpace ℝ (Base →L[ℝ] ℝ) := inferInstance
local instance scalarSecondNormed : NormedAddCommGroup (Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance scalarSecondSpace : NormedSpace ℝ (Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance scalarThirdNormed : NormedAddCommGroup (Base →L[ℝ] Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance scalarThirdSpace : NormedSpace ℝ (Base →L[ℝ] Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
lemma scalar_flat_cubic_bound {f : Base → ℝ} (hf : ContDiff ℝ ∞ f)
    (x y : Base) (hfirst : fderiv ℝ f x = 0)
    (hsecond : fderiv ℝ (fderiv ℝ f) x = 0) {M : ℝ} (hM : 0 ≤ M)
    (hthird : ∀ z ∈ closedBall x ‖y-x‖,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M) :
    ‖f y-f x‖ ≤ M*‖y-x‖^3 := by
  let d := ‖y-x‖
  have hd : 0 ≤ d := norm_nonneg _
  let B := closedBall x d
  have hx : x ∈ B := mem_closedBall_self hd
  have hy : y ∈ B := by simp only [B,d,mem_closedBall,dist_eq_norm,le_refl]
  have hD := hf.fderiv_right (m := ∞) (by simp)
  have hDD := hD.fderiv_right (m := ∞) (by simp)
  have hsecond_bound (z : Base) (hz : z ∈ B) :
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M*d := by
    have h := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hDD.differentiable (by simp) w) hthird hx hz
    rw [hsecond,sub_zero] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hM
  have hfirst_bound (z : Base) (hz : z ∈ B) : ‖fderiv ℝ f z‖ ≤ (M*d)*d := by
    have h := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hD.differentiable (by simp) w) hsecond_bound hx hz
    rw [hfirst,sub_zero] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (mul_nonneg hM hd)
  have h := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hf.differentiable (by simp) w) hfirst_bound hx hy
  calc
    _ ≤ (M*d*d)*‖y-x‖ := h
    _ = M*‖y-x‖^3 := by dsimp [d]; ring
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology NNReal ENNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance holderFirstNormed : NormedAddCommGroup (Base →L[ℝ] ℝ) := inferInstance
local instance holderFirstSpace : NormedSpace ℝ (Base →L[ℝ] ℝ) := inferInstance
local instance holderSecondNormed : NormedAddCommGroup (Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance holderSecondSpace : NormedSpace ℝ (Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance holderThirdNormed : NormedAddCommGroup (Base →L[ℝ] Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance holderThirdSpace : NormedSpace ℝ (Base →L[ℝ] Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
public def scalarFlatTwo (f : Base → ℝ) : Set Base :=
  {x | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
theorem scalarFlatTwo_local_holder {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (p : Base) :
    ∃ C : ℝ≥0, HolderOnWith C 3 f (scalarFlatTwo f ∩ ball p (1/4)) := by
  have hD := hf.fderiv_right (m := ∞) (by simp)
  have hDD := hD.fderiv_right (m := ∞) (by simp)
  have hc := hDD.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn hc.continuousOn
  let C : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  refine ⟨C,?_⟩
  intro x hx y hy
  have hsub : closedBall y ‖x-y‖ ⊆ closedBall p 1 := by
    intro z hz
    have hzp := dist_triangle z y p
    have hxy := dist_triangle x p y
    have hz' : dist z y ≤ dist x y := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hxp : dist x p < 1/4 := hx.2
    have hyp : dist y p < 1/4 := hy.2
    rw [dist_comm p y] at hxy
    change dist z p ≤ 1
    linarith
  have hbound : ‖f x-f y‖ ≤ (C:ℝ)*‖x-y‖^3 :=
    scalar_flat_cubic_bound hf y x hy.1.1 hy.1.2 C.2 (fun z hz =>
      (hM z (hsub hz)).trans (le_max_left _ _))
  change edist (f x) (f y) ≤ (C : ℝ≥0∞)*edist x y ^ (3 : ℝ)
  rw [edist_dist,edist_dist,show (3 : ℝ) = (3 : ℕ) by norm_num,ENNReal.rpow_natCast]
  have he := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (p := (C:ℝ)) C.2,
    ENNReal.ofReal_pow (norm_nonneg (x-y)) 3,ENNReal.ofReal_coe_nnreal] at he
  simpa only [dist_eq_norm] using he
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem scalarFlatTwo_image_dimH {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) :
    dimH (f '' scalarFlatTwo f) ≤ (2 : ℝ≥0∞)/3 := by
  have hholder : dimH (f '' scalarFlatTwo f) ≤ dimH (scalarFlatTwo f)/(3 : ℝ≥0∞) := by
    apply dimH_image_le_of_locally_holder_on (by norm_num : (0 : ℝ≥0) < 3)
    intro p hp
    obtain ⟨C,hC⟩ := scalarFlatTwo_local_holder hf p
    refine ⟨C,scalarFlatTwo f ∩ ball p (1/4),?_,hC⟩
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ (by norm_num))
  have hdim : dimH (scalarFlatTwo f) ≤ (2 : ℝ≥0∞) := by
    have h := dimH_mono (subset_univ (scalarFlatTwo f))
    simpa [Base,Real.dimH_univ_pi_fin] using h
  exact hholder.trans (ENNReal.div_le_div_right hdim _)
theorem scalarFlatTwo_image_volume_zero {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) :
    volume (f '' scalarFlatTwo f) = 0 := by
  have hd : dimH (f '' scalarFlatTwo f) < (1 : ℝ≥0∞) :=
    (scalarFlatTwo_image_dimH hf).trans_lt (by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num : (3 : ℝ≥0∞) ≠ 0)) (Or.inl (by simp))]
      norm_num)
  have hm := hausdorffMeasure_of_dimH_lt (d := (1 : ℝ≥0)) hd
  simpa using hm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance flatFirstNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance flatFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance flatSecondNormed : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance flatSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [FiniteDimensional ℝ E] in
lemma flat_first_quadratic_bound {f : E → F} (hf : ContDiff ℝ ∞ f)
    (x y : E) (hfirst : fderiv ℝ f x = 0) {M : ℝ} (hM : 0 ≤ M)
    (hsecond : ∀ z ∈ closedBall x ‖y-x‖, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    ‖f y-f x‖ ≤ M*‖y-x‖^2 := by
  let d := ‖y-x‖
  have hd : 0 ≤ d := norm_nonneg _
  let B := closedBall x d
  have hx : x ∈ B := mem_closedBall_self hd
  have hy : y ∈ B := by simp only [B,d,mem_closedBall,dist_eq_norm,le_refl]
  have hD := hf.fderiv_right (m := ∞) (by simp)
  have hfirst_bound (z : E) (hz : z ∈ B) : ‖fderiv ℝ f z‖ ≤ M*d := by
    have h := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hD.differentiable (by simp) w) hsecond hx hz
    rw [hfirst,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (mem_closedBall.mp hz)) hM)
  have h := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hf.differentiable (by simp) w) hfirst_bound hx hy
  calc
    _ ≤ (M*d)*‖y-x‖ := h
    _ = M*‖y-x‖^2 := by dsimp [d]; ring
theorem flat_first_local_holder {f : E → F} (hf : ContDiff ℝ ∞ f) (p : E) :
    ∃ C : ℝ≥0, HolderOnWith C 2 f ({x | fderiv ℝ f x = 0} ∩ ball p (1/4)) := by
  have hD := hf.fderiv_right (m := ∞) (by simp)
  have hc := hD.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn hc.continuousOn
  let C : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  refine ⟨C,?_⟩
  intro x hx y hy
  have hsub : closedBall y ‖x-y‖ ⊆ closedBall p 1 := by
    intro z hz
    have hzp := dist_triangle z y p
    have hxy := dist_triangle x p y
    have hz' : dist z y ≤ dist x y := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hxp : dist x p < 1/4 := hx.2
    have hyp : dist y p < 1/4 := hy.2
    rw [dist_comm p y] at hxy
    change dist z p ≤ 1
    linarith
  have hbound : ‖f x-f y‖ ≤ (C:ℝ)*‖x-y‖^2 :=
    flat_first_quadratic_bound hf y x hy.1 C.2 (fun z hz =>
      (hM z (hsub hz)).trans (le_max_left _ _))
  change edist (f x) (f y) ≤ (C : ℝ≥0∞)*edist x y ^ (2 : ℝ)
  rw [edist_dist,edist_dist,show (2 : ℝ) = (2 : ℕ) by norm_num,ENNReal.rpow_natCast]
  have he := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (p := (C:ℝ)) C.2,
    ENNReal.ofReal_pow (norm_nonneg (x-y)) 2,ENNReal.ofReal_coe_nnreal] at he
  simpa only [dist_eq_norm] using he
theorem flat_first_image_dimH {f : E → F} (hf : ContDiff ℝ ∞ f) :
    dimH (f '' {x | fderiv ℝ f x = 0}) ≤ (Module.finrank ℝ E : ℝ≥0∞)/2 := by
  have hholder : dimH (f '' {x | fderiv ℝ f x = 0}) ≤
      dimH {x | fderiv ℝ f x = 0}/(2 : ℝ≥0∞) := by
    apply dimH_image_le_of_locally_holder_on (by norm_num : (0 : ℝ≥0) < 2)
    intro p hp
    obtain ⟨C,hC⟩ := flat_first_local_holder hf p
    exact ⟨C,_,inter_mem_nhdsWithin _ (ball_mem_nhds _ (by norm_num)),hC⟩
  have hdim : dimH {x | fderiv ℝ f x = 0} ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
    exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E)
  exact hholder.trans (ENNReal.div_le_div_right hdim _)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology ENNReal NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local instance flatNullFirstNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance flatNullFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
theorem flat_first_image_null (μ : Measure F) [Measure.IsAddHaarMeasure μ]
    {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hdim : (Module.finrank ℝ E : ℝ≥0∞)/2 < Module.finrank ℝ F) :
    μ (f '' {x | fderiv ℝ f x = 0}) = 0 := by
  let : SecondCountableTopology F := inferInstance
  let : LocallyCompactSpace F := inferInstance
  let : SigmaFinite μ := inferInstance
  have hd : dimH (f '' {x | fderiv ℝ f x = 0}) < Module.finrank ℝ F :=
    (flat_first_image_dimH hf).trans_lt hdim
  have hd' : dimH (f '' {x | fderiv ℝ f x = 0}) <
      ((Module.finrank ℝ F : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_natCast] using hd
  have hh' := hausdorffMeasure_of_dimH_lt (d := (Module.finrank ℝ F : ℝ≥0)) hd'
  have hh : μH[(Module.finrank ℝ F : ℝ)] (f '' {x | fderiv ℝ f x = 0}) = 0 := by
    simpa only [NNReal.coe_natCast] using hh'
  have hμ : μ ≪ (μH[(Module.finrank ℝ F : ℝ)] : Measure F) :=
    Measure.absolutelyContinuous_isAddHaarMeasure μ (μH[(Module.finrank ℝ F : ℝ)] : Measure F)
  exact hμ hh
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]
theorem linear_equiv_null_image (e : E ≃L[ℝ] F)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    {s : Set E} (hs : μ s = 0) : ν (e '' s) = 0 := by
  have hm : ν.map e.symm ≪ μ :=
    Measure.absolutelyContinuous_isAddHaarMeasure (ν.map e.symm) μ
  have hz := hm hs
  have he : MeasurableEmbedding (e.symm : F → E) := e.symm.toHomeomorph.measurableEmbedding
  rw [he.map_apply] at hz
  simpa only [e.image_eq_preimage_symm] using hz
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set MeasureTheory Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance : (volume : Measure (Plane × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
theorem euclidean_surface_image_null (f : Base → ProjectionTarget 3) (hf : ContDiff ℝ ∞ f) :
    volume (range f) = 0 := by
  let L : Plane ≃L[ℝ] Base := ContinuousLinearEquiv.ofFinrankEq (by simp [Base])
  let T : ProjectionTarget 3 ≃L[ℝ] Plane × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hnull := PublishedInputs.smooth_surface_image_volume_zero (T ∘ f ∘ L)
    (T.contDiff.comp (hf.comp L.contDiff))
  have hnull' := linear_equiv_null_image T.symm volume volume hnull
  have he : T.symm '' range (T ∘ f ∘ L) = range f := by
    ext y
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨L x,by simp⟩
    · rintro ⟨x,rfl⟩
      exact ⟨T (f x),⟨L.symm x,by simp⟩,by simp⟩
  rwa [he] at hnull'
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
theorem compact_surface_image_null (f : M → ProjectionTarget 3)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) : volume (range f) = 0 := by
  choose U F hU hp hsrc hF he using fun p => surface_chart_representative hf p
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  have hsub : range f ⊆ ⋃ p ∈ s, range (F p) := by
    rintro y ⟨x,rfl⟩
    obtain ⟨p,hps,hxp⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion₂.mpr ⟨p,hps,⟨chart p x,(he p hxp).symm⟩⟩
  apply measure_mono_null hsub
  exact (measure_biUnion_null_iff s.finite_toSet.countable).mpr (fun p _ => euclidean_surface_image_null (F p) (hF p))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem exists_curve_transverse_vector (v : ℝ → (Fin 3 → ℝ))
    (hv : ContDiff ℝ ∞ v) :
    ∃ a : Fin 3 → ℝ, ∀ t r : ℝ, r • v t ≠ a := by
  let E := EuclideanSpace.equiv (Fin 3) ℝ
  let f : Base → ProjectionTarget 3 := fun x => E.symm (x 0 • v (x 1))
  have hf : ContDiff ℝ ∞ f :=
    E.symm.contDiff.comp ((contDiff_apply ℝ ℝ 0).smul (hv.comp (contDiff_apply ℝ ℝ 1)))
  have hn : volume (range f) = 0 := euclidean_surface_image_null f hf
  have hae : ∀ᵐ x ∂volume, x ∉ range f := by
    simp only [ae_iff,not_not]
    exact hn
  obtain ⟨a,_,ha⟩ := (Measure.dense_of_ae hae).inter_open_nonempty
    univ isOpen_univ Set.univ_nonempty
  refine ⟨E a,?_⟩
  intro t r heq
  apply ha
  refine ⟨![r,t],?_⟩
  change E.symm (r • v t) = a
  rw [heq,E.symm_apply_apply]
lemma curve_transverse_vector_independent {v a : Fin 3 → ℝ}
    (hv : v ≠ 0) (ha : ∀ r : ℝ, r • v ≠ a) : LinearIndependent ℝ ![v,a] :=
  (LinearIndependent.pair_iff' hv).mpr ha
lemma curve_transverse_cross_ne_zero {v a : Fin 3 → ℝ}
    (hv : v ≠ 0) (ha : ∀ r : ℝ, r • v ≠ a) : v ⨯₃ a ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.mpr (curve_transverse_vector_independent hv ha)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def curveNormalLinear (v a : Fin 3 → ℝ) : (Base × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.snd ℝ Base ℝ).smulRight v +
    ((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Base ℝ)).smulRight a +
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Base ℝ)).smulRight (v ⨯₃ a)
lemma curveNormalLinear_apply (v a : Fin 3 → ℝ) (z : Base × ℝ) :
    curveNormalLinear v a z = z.2 • v+z.1 0 • a+z.1 1 • (v ⨯₃ a) := rfl
lemma curveNormalLinear_bijective {v a : Fin 3 → ℝ}
    (hv : v ≠ 0) (ha : ∀ r : ℝ, r • v ≠ a) :
    Function.Bijective (curveNormalLinear v a) := by
  have hli := curve_transverse_vector_independent hv ha
  have hw := curve_transverse_cross_ne_zero hv ha
  have hwv : (v ⨯₃ a) ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_self_cross v a
  have hwa : (v ⨯₃ a) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact dot_cross_self v a
  have hww : (v ⨯₃ a) ⬝ᵥ (v ⨯₃ a) ≠ 0 := (dotProduct_self_eq_zero).not.mpr hw
  have hz : ∀ z : Base × ℝ, curveNormalLinear v a z = 0 → z = 0 := by
    intro z h
    have hd := congrArg (fun w => (v ⨯₃ a) ⬝ᵥ w) h
    rw [curveNormalLinear_apply] at hd
    simp only [dotProduct_add,dotProduct_smul,hwv,hwa,smul_eq_mul,mul_zero,zero_add,dotProduct_zero] at hd
    have hz1 : z.1 1 = 0 := (mul_eq_zero.mp hd).resolve_right hww
    have hsum : z.2 • v+z.1 0 • a = 0 := by
      simpa only [curveNormalLinear_apply,hz1,zero_smul,add_zero] using h
    obtain ⟨hz2,hz0⟩ := (LinearIndependent.pair_iff.mp hli) z.2 (z.1 0) hsum
    apply Prod.ext
    · ext i
      fin_cases i
      · exact hz0
      · exact hz1
    · exact hz2
  have hi : Function.Injective (curveNormalLinear v a) := by
    intro z w h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,h,sub_self]
  refine ⟨hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (curveNormalLinear v a).toLinearMap) _).mp hi
  simp [Base]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
theorem compact_local_injectivity {f : X → Y} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) (hi : K.InjOn f)
    (hloc : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.InjOn f) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V.InjOn f := by
  classical
  let S := {U : Set X // IsOpen U ∧ U.InjOn f}
  let A : Set (X × X) := {z | f z.1 ≠ f z.2} ∪ ⋃ U : S, (U: Set X) ×ˢ (U: Set X)
  have hA : IsOpen A := (isOpen_ne_fun (hf.comp continuous_fst)
    (hf.comp continuous_snd)).union (isOpen_iUnion fun U => U.property.1.prod U.property.1)
  have hKA : K ×ˢ K ⊆ A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hxy : f x = f y
    · have heq := hi hx hy hxy
      change x = y at heq
      subst y
      obtain ⟨U,hU,hxU,hUi⟩ := hloc x hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨U,hU,hUi⟩,hxU,hxU⟩)
    · exact Or.inl hxy
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩ := generalized_tube_lemma hK hK hA hKA
  refine ⟨U ∩ V,hU.inter hV,subset_inter hKU hKV,?_⟩
  intro x hx y hy hxy
  rcases hUV (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩) with hn | hn
  · exact False.elim (hn hxy)
  · obtain ⟨W,hxW,hyW⟩ := mem_iUnion.mp hn
    exact W.property.2 hxW hyW hxy
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]
theorem compact_local_chart_with_property (R : OpenPartialHomeomorph X Y → Prop) {f : X → Y} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) (hi : K.InjOn f)
    (hloc : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ EqOn e f e.source ∧ R e) :
    ∃ e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ (e : X → Y) = f ∧
      ∀ x ∈ e.source, ∃ d : OpenPartialHomeomorph X Y, x ∈ d.source ∧ EqOn d f d.source ∧ R d := by
  classical
  let S := {e : OpenPartialHomeomorph X Y // EqOn e f e.source ∧ R e}
  let U : Set X := ⋃ e : S, e.val.source
  have hU : IsOpen U := isOpen_iUnion fun e => e.val.open_source
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨e,hxe,he,hR⟩ := hloc x hx
    exact mem_iUnion.mpr ⟨⟨e,he,hR⟩,hxe⟩
  obtain ⟨V,hV,hKV,hVI⟩ := compact_local_injectivity hf hK hi (by
    intro x hx
    obtain ⟨e,hxe,he,hR⟩ := hloc x hx
    refine ⟨e.source,e.open_source,hxe,?_⟩
    intro y hy z hz hyz
    exact e.injOn hy hz ((he hy).trans (hyz.trans (he hz).symm)))
  let W := V ∩ U
  have hW : IsOpen W := hV.inter hU
  have hKW : K ⊆ W := subset_inter hKV hKU
  have hWI : W.InjOn f := hVI.mono inter_subset_left
  have hopen : ∀ A : Set X, IsOpen A → A ⊆ W → IsOpen (f '' A) := by
    intro A hA hAW
    have heq : f '' A = ⋃ e : S, e.val '' (A ∩ e.val.source) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨e,hxe⟩ := mem_iUnion.mp (hAW hx).2
        exact mem_iUnion.mpr ⟨e,x,⟨hx,hxe⟩,e.property.1 hxe⟩
      · intro hy
        obtain ⟨e,x,⟨hx,hxe⟩,hxy⟩ := mem_iUnion.mp hy
        exact ⟨x,hx,(e.property.1 hxe).symm.trans hxy⟩
    rw [heq]
    exact isOpen_iUnion fun e => e.val.isOpen_image_of_subset_source
      (hA.inter e.val.open_source) inter_subset_right
  let p := hWI.toPartialEquiv f W
  have hpOpen : IsOpenMap (p.source.domRestrict p) := by
    change IsOpenMap (W.domRestrict f)
    intro A hA
    have himage := hopen (Subtype.val '' A) (hW.isOpenMap_subtype_val A hA)
      (by rintro x ⟨y,hy,rfl⟩; exact y.property)
    change IsOpen ((fun x : W => f x) '' A)
    simpa only [Set.image_image] using himage
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict p hf.continuousOn hpOpen hW
  refine ⟨e,hKW,rfl,?_⟩
  intro x hx
  obtain ⟨d,hxd⟩ := mem_iUnion.mp hx.2
  exact ⟨d.val,hxd,d.property⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M]
theorem coordinate_inverse_germ (e d : OpenPartialHomeomorph M Base)
    {y : Base} (hy : y ∈ e.target) (hx : e.symm y ∈ d.source)
    (heq : EqOn d e d.source) :
    y ∈ d.target ∧ e.symm =ᶠ[𝓝 y] d.symm := by
  have hvalue : d (e.symm y) = y := (heq hx).trans (e.right_inv hy)
  have hyd : y ∈ d.target := hvalue ▸ d.map_source hx
  refine ⟨hyd,?_⟩
  filter_upwards [e.open_target.mem_nhds hy,
    e.symm.continuousAt hy |>.eventually (d.open_source.mem_nhds hx)] with z hz hzd
  calc
    e.symm z = d.symm (d (e.symm z)) := (d.left_inv hzd).symm
    _ = d.symm (e (e.symm z)) := congrArg d.symm (heq hzd)
    _ = d.symm z := congrArg d.symm (e.right_inv hz)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def crosscapSourceLinear (b : Bool) (t : ℝ) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.proj (0 : Fin 2)).smulRight (tangentRayVelocity b) +
    (ContinuousLinearMap.proj (1 : Fin 2)).smulRight (tangentRay b t)
lemma crosscapSourceLinear_apply (b : Bool) (t : ℝ) (x : Base) :
    crosscapSourceLinear b t x = x 0 • tangentRayVelocity b + x 1 • tangentRay b t := rfl
lemma crosscapSourceLinear_coordinates (b : Bool) (t : ℝ) (x : Base) :
    tangentTransverseCoefficient b t (crosscapSourceLinear b t x) = x 0 ∧
      tangentRayCoefficient b (crosscapSourceLinear b t x) = x 1 := by
  cases b <;> simp [crosscapSourceLinear_apply,tangentTransverseCoefficient,
    tangentRayCoefficient,tangentRayVelocity,tangentRay] <;> ring
lemma crosscapSourceLinear_bijective (b : Bool) (t : ℝ) :
    Function.Bijective (crosscapSourceLinear b t) := by
  constructor
  · intro x y h
    have h0 := congrArg (tangentTransverseCoefficient b t) h
    have h1 := congrArg (tangentRayCoefficient b) h
    rw [(crosscapSourceLinear_coordinates b t x).1,
      (crosscapSourceLinear_coordinates b t y).1] at h0
    rw [(crosscapSourceLinear_coordinates b t x).2,
      (crosscapSourceLinear_coordinates b t y).2] at h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro x
    refine ⟨![tangentTransverseCoefficient b t x,tangentRayCoefficient b x],?_⟩
    simpa only [crosscapSourceLinear_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (tangentRay_decomposition b t x).symm
public def crosscapSourceEquiv (b : Bool) (t : ℝ) : Base ≃L[ℝ] Base :=
  ContinuousLinearEquiv.ofBijective (crosscapSourceLinear b t)
    (LinearMap.ker_eq_bot.mpr (crosscapSourceLinear_bijective b t).1)
    (LinearMap.range_eq_top.mpr (crosscapSourceLinear_bijective b t).2)
public def crosscapParameterLinear (b : Bool) (t : ℝ) :
    (Base × ℝ) →L[ℝ] (Base × ℝ) :=
  (((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Base ℝ)).smulRight
      (tangentRayVelocity b) +
    ((1/2 : ℝ) • ((ContinuousLinearMap.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ Base ℝ))).smulRight (tangentRay b t)).prod
    (ContinuousLinearMap.snd ℝ Base ℝ)
lemma crosscapParameterLinear_apply (b : Bool) (t : ℝ) (z : Base × ℝ) :
    crosscapParameterLinear b t z =
      (z.1 0 • tangentRayVelocity b + (z.1 1/2) • tangentRay b t,z.2) := by
  change (z.1 0 • tangentRayVelocity b + ((1/2 : ℝ)*z.1 1) • tangentRay b t,z.2) = _
  congr 2
  congr 1
  ring
lemma crosscapParameterLinear_bijective (b : Bool) (t : ℝ) :
    Function.Bijective (crosscapParameterLinear b t) := by
  have hcoord (z : Base × ℝ) :
      tangentTransverseCoefficient b t (crosscapParameterLinear b t z).1 = z.1 0 ∧
      tangentRayCoefficient b (crosscapParameterLinear b t z).1 = z.1 1/2 := by
    have h := crosscapSourceLinear_coordinates b t (![z.1 0,z.1 1/2] : Base)
    simpa only [crosscapParameterLinear_apply,crosscapSourceLinear_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using h
  constructor
  · intro z w h
    have he := congrArg Prod.fst h
    have h0 := congrArg (tangentTransverseCoefficient b t) he
    have h1 := congrArg (tangentRayCoefficient b) he
    rw [(hcoord z).1,(hcoord w).1] at h0
    rw [(hcoord z).2,(hcoord w).2] at h1
    apply Prod.ext
    · ext i
      fin_cases i
      · exact h0
      · change z.1 1 = w.1 1
        linarith
    · simpa only [crosscapParameterLinear_apply] using congrArg Prod.snd h
  · intro z
    refine ⟨(![tangentTransverseCoefficient b t z.1,2*tangentRayCoefficient b z.1],z.2),?_⟩
    rw [crosscapParameterLinear_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply Prod.ext
    · convert (tangentRay_decomposition b t z.1).symm using 1
    · rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def planeCurveLinear (v w : Base) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.proj (0 : Fin 2)).smulRight v +
    (ContinuousLinearMap.proj (1 : Fin 2)).smulRight w
lemma planeCurveLinear_apply (v w x : Base) :
    planeCurveLinear v w x = x 0 • v+x 1 • w := rfl
theorem exists_plane_curve_frame {w : Base} (hw : w ≠ 0) :
    ∃ v : Base, Function.Bijective (planeCurveLinear v w) := by
  obtain ⟨v,hli⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (R := ℝ) (M := Base) (by simp [Base]) hw
  refine ⟨v,?_⟩
  have hz : ∀ x, planeCurveLinear v w x = 0 → x = 0 := by
    intro x hx
    have he : x 1 • w+x 0 • v = 0 := by
      rw [add_comm]
      exact hx
    obtain ⟨h1,h0⟩ := (LinearIndependent.pair_iff.mp hli) (x 1) (x 0) he
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hi : Function.Injective (planeCurveLinear v w) := by
    intro x y he
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,he,sub_self]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (planeCurveLinear v w).toLinearMap) rfl).mp hi⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def planeCurveTube (c : ℝ → Base) (v : Base) (x : Base) : Base := c (x 1)+x 0 • v
lemma planeCurveTube_smooth {c : ℝ → Base} (hc : ContDiff ℝ ∞ c) (v : Base) :
    ContDiff ℝ ∞ (planeCurveTube c v) :=
  (hc.comp (contDiff_apply ℝ ℝ 1)).add ((contDiff_apply ℝ ℝ 0).smul contDiff_const)
lemma planeCurveTube_fderiv {c : ℝ → Base} (hc : ContDiff ℝ ∞ c) (v : Base) (t : ℝ) :
    fderiv ℝ (planeCurveTube c v) ![0,t] = planeCurveLinear v (deriv c t) := by
  have hC := ((hc.differentiable (by simp) t).hasFDerivAt).comp ![0,t]
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) ![0,t])
  have hV := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) ![0,t]).smul_const v
  have hd := hC.add hV
  change HasFDerivAt (planeCurveTube c v) _ ![0,t] at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro x
  simp [planeCurveLinear_apply,fderiv_eq_smul_deriv,add_comm]
theorem plane_curve_coordinates {c : ℝ → Base} (hc : ContDiff ℝ ∞ c)
    (t : ℝ) (ht : deriv c t ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Base Base) (U : Set ℝ),
      IsOpen U ∧ t ∈ U ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ s ∈ U, (![0,s] : Base) ∈ e.source ∧ e ![0,s] = c s := by
  obtain ⟨v,hbij⟩ := exists_plane_curve_frame ht
  let T := planeCurveTube c v
  have hT : ContDiff ℝ ∞ T := planeCurveTube_smooth hc v
  have hD : Function.Bijective (fderiv ℝ T ![0,t]) := by
    rw [planeCurveTube_fderiv hc]
    exact hbij
  let R : Base ≃L[ℝ] Base := ContinuousLinearEquiv.ofBijective (fderiv ℝ T ![0,t])
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hd : HasFDerivAt T R.toContinuousLinearMap ![0,t] :=
    (hT.differentiable (by simp) _).hasFDerivAt
  let e₀ := hT.contDiffAt.toOpenPartialHomeomorph T hd (by simp)
  let W := {x : Base | IsUnit (fderiv ℝ T x)}
  have hW : IsOpen W := Units.isOpen.preimage (hT.continuous_fderiv (by simp))
  let e := e₀.restrOpen W hW
  have he : (e : Base → Base) = T := rfl
  have htE : (![0,t] : Base) ∈ e.source :=
    ⟨hT.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
      ContinuousLinearMap.isUnit_iff_bijective.mpr hD⟩
  let U := (fun s => (![0,s] : Base)) ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage (by fun_prop)
  refine ⟨e,U,hU,htE,by simpa only [he] using hT,?_,?_⟩
  · intro y hy
    obtain ⟨u,hu⟩ := (e.map_target hy).2
    let D := ContinuousLinearEquiv.ofUnit u
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he]
      have hfd := (hT.differentiable (by simp) (e.symm y)).hasFDerivAt
      rw [← hu] at hfd; exact hfd
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hT.contDiffAt)).contDiffWithinAt
  · intro s hs
    refine ⟨hs,?_⟩
    change planeCurveTube c v ![0,s] = c s
    simp [planeCurveTube]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem regular_plane_chart {F : Base → Base} (hF : ContDiff ℝ ∞ F)
    (p : Base) (hreg : Function.Bijective (fderiv ℝ F p)) :
    ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
      (e : Base → Base) = F ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let R : Base ≃L[ℝ] Base := ContinuousLinearEquiv.ofBijective (fderiv ℝ F p)
    (LinearMap.ker_eq_bot.mpr hreg.1) (LinearMap.range_eq_top.mpr hreg.2)
  have hd : HasFDerivAt F R.toContinuousLinearMap p := (hF.differentiable (by simp) p).hasFDerivAt
  let e₀ := hF.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
  let W : Set Base := {x | IsUnit (fderiv ℝ F x)}
  have hW : IsOpen W := Units.isOpen.preimage (hF.continuous_fderiv (by simp))
  let e := e₀.restrOpen W hW
  have he : (e : Base → Base) = F := rfl
  refine ⟨e,⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
    ContinuousLinearMap.isUnit_iff_bijective.mpr hreg⟩,he,?_⟩
  intro y hy
  obtain ⟨u,hu⟩ := (e.map_target hy).2
  let D := ContinuousLinearEquiv.ofUnit u
  have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
    rw [he]
    have hfd := (hF.differentiable (by simp) (e.symm y)).hasFDerivAt
    rw [← hu] at hfd; exact hfd
  exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hF.contDiffAt)).contDiffWithinAt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_local_coordinate_map {f : M → Base}
    (hf : ContMDiff planeModel 𝓘(ℝ,Base) ∞ f) (p : M)
    (hp : Function.Bijective (mfderiv planeModel 𝓘(ℝ,Base) f p)) :
    ∃ d : OpenPartialHomeomorph M Base, p ∈ d.source ∧ EqOn d f d.source ∧
      ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ d.symm d.target := by
  let c := chart p
  let a := c p
  have hpc : p ∈ c.source := by simpa only [c,chart_source] using mem_chart_source Plane p
  have ha : a ∈ c.target := c.map_source hpc
  have hlocal : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  obtain ⟨V,hV,haV,hVc,φ,hφ,hφEq⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := a)) c.open_target (singleton_subset_iff.mpr ha) hlocal
  have haV' : a ∈ V := haV (mem_singleton _)
  have heφ : φ =ᶠ[𝓝 a] f ∘ c.symm := hφEq.eventuallyEq_of_mem (hV.mem_nhds haV')
  have hcp : c.symm a = p := c.left_inv hpc
  have hcD : c.symm.MDifferentiable 𝓘(ℝ,Base) planeModel :=
    ⟨(chart_symm_smooth p).mdifferentiableOn (by simp),(chart_smooth p).mdifferentiableOn (by simp)⟩
  have hφbij : Function.Bijective (fderiv ℝ φ a) := by
    rw [heφ.fderiv_eq,← mfderiv_eq_fderiv,mfderiv_comp a
      (hf.mdifferentiable (by simp) _) (hcD.mdifferentiableAt ha)]
    exact (hcp.symm ▸ hp).comp (hcD.mfderiv_bijective ha)
  obtain ⟨e,hae,he,hei⟩ := regular_plane_chart hφ a hφbij
  let d₀ := c.trans e
  let O := c.source ∩ c ⁻¹' V
  have hO : IsOpen O := c.isOpen_inter_preimage hV
  let d := d₀.restrOpen O hO
  have hps : p ∈ d.source := ⟨⟨hpc,hae⟩,hpc,haV'⟩
  have hds₀ : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ d₀ d₀.source :=
    (he ▸ hφ.contMDiff).comp_contMDiffOn ((chart_smooth p).mono inter_subset_left)
  have hdi₀ : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ d₀.symm d₀.target :=
    (chart_symm_smooth p).comp (hei.contMDiffOn.mono inter_subset_left) (fun _ hx => hx.2)
  refine ⟨d,hps,?_,hds₀.mono (fun _ hx => hx.1),hdi₀.mono (fun _ hx => hx.1)⟩
  intro x hx
  change e (c x) = f x
  rw [he,hφEq hx.2.2]
  change f (c.symm (c x)) = f x
  rw [c.left_inv hx.1.1]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [Nonempty M]
theorem surface_compact_coordinate_map {f : M → Base}
    (hf : ContMDiff planeModel 𝓘(ℝ,Base) ∞ f) {K : Set M}
    (hK : IsCompact K) (hi : K.InjOn f)
    (hreg : ∀ x ∈ K, Function.Bijective (mfderiv planeModel 𝓘(ℝ,Base) f x)) :
    ∃ e : OpenPartialHomeomorph M Base, K ⊆ e.source ∧ (e : M → Base) = f ∧
      ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ e.symm e.target := by
  obtain ⟨e,hKe,he,hcover⟩ := compact_local_chart_with_property
    (fun d : OpenPartialHomeomorph M Base => ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ d.symm d.target)
    hf.continuous hK hi (by
      intro x hx
      obtain ⟨d,hd,heq,_,hdi⟩ := surface_local_coordinate_map hf x (hreg x hx)
      exact ⟨d,hd,heq,hdi⟩)
  refine ⟨e,hKe,he,?_⟩
  intro y hy
  obtain ⟨d,hd,heq,hdi⟩ := hcover (e.symm y) (e.map_target hy)
  have hde : EqOn d e d.source := by intro x hx; rw [he]; exact heq hx
  obtain ⟨hyd,hgerm⟩ := coordinate_inverse_germ e d hy hd hde
  exact ((hdi.contMDiffAt (d.open_target.mem_nhds hyd)).congr_of_eventuallyEq hgerm).contMDiffWithinAt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_curve_coordinates {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContMDiffOn 𝓘(ℝ) planeModel ∞ γ I) {t : ℝ} (ht : t ∈ I)
    (hreg : Function.Injective (mfderiv 𝓘(ℝ) planeModel γ t)) :
    ∃ (c : OpenPartialHomeomorph M Base) (U : Set ℝ),
      IsOpen U ∧ t ∈ U ∧ U ⊆ I ∧
      ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target ∧
      ∀ s ∈ U, γ s ∈ c.source ∧ c (γ s) = ![0,s] := by
  let p := γ t
  have hp : p ∈ (chart p).source := by
    simpa only [chart_source] using mem_chart_source Plane p
  let W := I ∩ γ ⁻¹' (chart p).source
  have hW : IsOpen W := hγ.continuousOn.isOpen_inter_preimage hI (chart p).open_source
  have htW : t ∈ W := ⟨ht,hp⟩
  have hγt := hγ.contMDiffAt (hI.mem_nhds ht)
  let φ : ℝ → Base := chart p ∘ γ
  have hφ : ContDiffOn ℝ ∞ φ W :=
    ((chart_smooth p).comp (hγ.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  have hφI : Function.Injective (fderiv ℝ φ t) := by
    have hc := ((chart_smooth p).contMDiffAt ((chart p).open_source.mem_nhds hp))
    rw [← mfderiv_eq_fderiv,mfderiv_comp t (hc.mdifferentiableAt (by simp))
      (hγt.mdifferentiableAt (by simp))]
    exact ((chart_mdifferentiable p).mfderiv_injective hp).comp hreg
  obtain ⟨V,hV,htV,hVW,F,hF,hFφ⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := t)) hW (singleton_subset_iff.mpr htW) hφ
  have hFe : F =ᶠ[𝓝 t] φ := hFφ.eventuallyEq_of_mem (hV.mem_nhds (htV (by simp)))
  have hFI : Function.Injective (fderiv ℝ F t) := by rw [hFe.fderiv_eq]; exact hφI
  have hFt : deriv F t ≠ 0 := by
    intro hz
    have he : fderiv ℝ F t 1 = fderiv ℝ F t 0 := by
      rw [fderiv_apply_one_eq_deriv,hz,map_zero]
    have hn := hFI he
    norm_num at hn
  obtain ⟨e,J,hJ,htJ,hes,hei,heaxis⟩ := plane_curve_coordinates hF t hFt
  let c := (chart p).trans e.symm
  have hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source := by
    exact hei.contMDiffOn.comp ((chart_smooth p).mono inter_subset_left) (fun _ hx => hx.2)
  have hci : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target := by
    exact (chart_symm_smooth p).comp hes.contMDiff.contMDiffOn (fun _ hx => hx.2)
  refine ⟨c,V ∩ J,hV.inter hJ,⟨htV (by simp),htJ⟩,
    inter_subset_left.trans (hVW.trans inter_subset_left),hcs,hci,?_⟩
  intro s hs
  have hsW := hVW hs.1
  have hmodel : e ![0,s] = chart p (γ s) := (heaxis s hs.2).2.trans (hFφ hs.1)
  have hsource : γ s ∈ c.source := by
    refine ⟨hsW.2,?_⟩
    change chart p (γ s) ∈ e.target
    rw [← hmodel]
    exact e.map_source (heaxis s hs.2).1
  refine ⟨hsource,?_⟩
  change e.symm (chart p (γ s)) = ![0,s]
  rw [← hmodel]
  exact e.left_inv (heaxis s hs.2).1
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
theorem increasing_smooth_germ_extension {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (a : ℝ) (ha : 0 < deriv h a) :
    ∃ (g : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ g ∧ StrictMono g ∧
      g =ᶠ[𝓝 a] h ∧ (∀ x, 0 < deriv g x) ∧ IsCompact K ∧
      ∀ x ∉ K, deriv g x = 1 := by
  have hd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  let U := {x | 0 < deriv h x}
  have hU : IsOpen U := isOpen_lt continuous_const hd.continuous
  obtain ⟨W,hW,haW,hWU,φ,χ,hφ,hχ,hφc,hχc,hφr,hχr,hχs,hφs,hφone,hχone⟩ :=
    CollarVelocity.nested_compact_cutoffs (isCompact_singleton (x := a)) hU
      (singleton_subset_iff.mpr ha)
  let v : ℝ → ℝ := fun x => φ x * deriv h x + (1-φ x)
  have hv : ContDiff ℝ ∞ v := (hφ.mul hd).add (contDiff_const.sub hφ)
  have hvpos : ∀ x, 0 < v x := by
    intro x
    by_cases hx : x ∈ U
    · have hdpos : 0 < deriv h x := hx
      have hφnonneg := (hφr x).1
      have hφle := (hφr x).2
      by_cases hzero : φ x = 0
      · simp [v,hzero]
      · have hφpos : 0 < φ x := lt_of_le_of_ne hφnonneg (Ne.symm hzero)
        have hmul := mul_pos hφpos hdpos
        dsimp [v]
        linarith
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hin => hx (hφs hin))
      simp [v,hz]
  let g : ℝ → ℝ := fun x => h a +
    PeriodicPrimitive.rawPrimitive v x - PeriodicPrimitive.rawPrimitive v a
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.add (PeriodicPrimitive.rawPrimitive_contDiff hv)).sub contDiff_const
  have hgder : ∀ x, deriv g x = v x := by
    intro x
    exact (((PeriodicPrimitive.rawPrimitive_hasDerivAt hv.continuous x).const_add (h a)).sub_const _).deriv
  have hag : g a = h a := by dsimp [g]; ring
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW a (haW (by simp))
  have heq : EqOn g h (Metric.ball a r) := by
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball a r).isPreconnected
      (hg.differentiable (by simp)).differentiableOn (hh.differentiable (by simp)).differentiableOn
    · intro x hx
      rw [hgder]
      dsimp [v]
      rw [hφone x (hrW hx)]
      ring
    · exact Metric.mem_ball_self hr
    · exact hag
  refine ⟨g,tsupport φ,hg,strictMono_of_deriv_pos (fun x => (hgder x) ▸ hvpos x),
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
    fun x => (hgder x) ▸ hvpos x,hφc,?_⟩
  intro x hx
  rw [hgder]
  have hz := image_eq_zero_of_notMem_tsupport hx
  simp [v,hz]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
lemma affine_tails_of_deriv_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {K : Set ℝ} (hK : IsCompact K) (hd : ∀ x ∉ K, deriv g x = 1) :
    ∃ R cPos cNeg : ℝ, (∀ x, R < x → g x = x+cPos) ∧
      ∀ x, x < -R → g x = x+cNeg := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  let R := |C|+1
  have hout : ∀ x, R < |x| → x ∉ K := by
    intro x hx hin
    have hb := hC x hin
    change ‖x‖ ≤ C at hb
    rw [Real.norm_eq_abs] at hb
    have hc := le_abs_self C
    dsimp [R] at hx
    linarith
  have hplus : EqOn g (fun x => x+(g (R+1)-(R+1))) (Ioi R) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi R).isPreconnected
      (hg.differentiable (by simp)).differentiableOn
      (differentiable_id.add_const _).differentiableOn
    · intro x hx
      rw [hd x (hout x (lt_of_lt_of_le hx (le_abs_self x)))]
      simp
    · change R < R+1
      linarith
    · dsimp only [id]
      ring
  have hminus : EqOn g (fun x => x+(g (-R-1)-(-R-1))) (Iio (-R)) := by
    apply isOpen_Iio.eqOn_of_deriv_eq (convex_Iio (-R)).isPreconnected
      (hg.differentiable (by simp)).differentiableOn
      (differentiable_id.add_const _).differentiableOn
    · intro x hx
      have hxr : x < -R := hx
      have habs : R < |x| := by linarith [neg_le_abs x]
      rw [hd x (hout x habs)]
      simp
    · change -R-1 < -R
      linarith
    · dsimp only [id]
      ring
  exact ⟨R,g (R+1)-(R+1),g (-R-1)-(-R-1),fun x hx => hplus hx,fun x hx => hminus hx⟩
lemma surjective_of_deriv_one_off_compact {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {K : Set ℝ} (hK : IsCompact K) (hd : ∀ x ∉ K, deriv g x = 1) :
    Function.Surjective g := by
  obtain ⟨R,cPos,cNeg,hplus,hminus⟩ := affine_tails_of_deriv_one hg hK hd
  have htop : Tendsto g atTop atTop := by
    apply (tendsto_atTop_add_const_right atTop cPos tendsto_id).congr'
    filter_upwards [eventually_gt_atTop R] with x hx
    exact (hplus x hx).symm
  have hbot : Tendsto g atBot atBot := by
    apply (tendsto_atBot_add_const_right atBot cNeg tendsto_id).congr'
    filter_upwards [eventually_lt_atBot (-R)] with x hx
    exact (hminus x hx).symm
  exact hg.continuous.surjective htop hbot
theorem increasing_smooth_germ_diffeomorphism {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (a : ℝ) (ha : 0 < deriv h a) :
    ∃ e : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      StrictMono e ∧ e =ᶠ[𝓝 a] h := by
  obtain ⟨g,K,hg,hmono,he,hpos,hK,hd⟩ := increasing_smooth_germ_extension hh a ha
  have hsurj := surjective_of_deriv_one_off_compact hg hK hd
  let e := (hmono.orderIsoOfSurjective g hsurj).toHomeomorph
  have heq : (e : ℝ → ℝ) = g := rfl
  refine ⟨e,by simpa only [heq] using hg,?_,by simpa only [heq] using hmono,by simpa only [heq] using he⟩
  apply e.contDiff_symm_deriv (f' := deriv g)
  · intro x
    exact ne_of_gt (hpos x)
  · intro x
    change HasDerivAt g (deriv g x) x
    exact (hg.differentiable (by simp) x).hasDerivAt
  · simpa only [heq] using hg
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
theorem local_increasing_diffeomorphism {h : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) {a : ℝ}
    (haU : a ∈ U) (ha : 0 < deriv h a) :
    ∃ e : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      StrictMono e ∧ e =ᶠ[𝓝 a] h := by
  obtain ⟨W,hW,haW,hWU,H,hH,heq⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := a)) hU (singleton_subset_iff.mpr haU) hh
  have he : H =ᶠ[𝓝 a] h := heq.eventuallyEq_of_mem (hW.mem_nhds (haW (by simp)))
  have hd : 0 < deriv H a := by rw [he.deriv_eq]; exact ha
  obtain ⟨e,hes,hei,hem,hee⟩ := increasing_smooth_germ_diffeomorphism hH a hd
  exact ⟨e,hes,hei,hem,hee.trans he⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*}
public def joinedCurve (a : ℝ) (γ δ : ℝ → M) (t : ℝ) : M := if t ≤ a then γ t else δ t
lemma joinedCurve_germ_left (a : ℝ) (γ δ : ℝ → M) {t : ℝ} (ht : t < a) :
    joinedCurve a γ δ =ᶠ[𝓝 t] γ := by
  filter_upwards [eventually_lt_nhds ht] with s hs
  simp only [joinedCurve,if_pos hs.le]
lemma joinedCurve_germ_right (a : ℝ) (γ δ : ℝ → M) {t : ℝ} (ht : a < t) :
    joinedCurve a γ δ =ᶠ[𝓝 t] δ := by
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp only [joinedCurve,if_neg (not_le.mpr hs)]
lemma joinedCurve_germ_center (a : ℝ) {γ δ : ℝ → M} (he : γ =ᶠ[𝓝 a] δ) :
    joinedCurve a γ δ =ᶠ[𝓝 a] γ := by
  filter_upwards [he] with s hs
  dsimp only [joinedCurve]
  split_ifs
  · rfl
  · exact hs.symm
section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
theorem joinedCurve_smooth_on (a : ℝ) {γ δ : ℝ → M} {U : Set ℝ}
    (hγ : ∀ t ∈ U, t ≤ a → ContMDiffAt 𝓘(ℝ) I ∞ γ t)
    (hδ : ∀ t ∈ U, a ≤ t → ContMDiffAt 𝓘(ℝ) I ∞ δ t)
    (he : γ =ᶠ[𝓝 a] δ) :
    ContMDiffOn 𝓘(ℝ) I ∞ (joinedCurve a γ δ) U := by
  intro t ht
  rcases lt_trichotomy t a with h | heq | h
  · exact ((hγ t ht h.le).congr_of_eventuallyEq (joinedCurve_germ_left a γ δ h)).contMDiffWithinAt
  · subst t
    exact ((hγ a ht le_rfl).congr_of_eventuallyEq (joinedCurve_germ_center a he)).contMDiffWithinAt
  · exact ((hδ t ht h.le).congr_of_eventuallyEq (joinedCurve_germ_right a γ δ h)).contMDiffWithinAt
theorem joinedCurve_regular_on (a : ℝ) {γ δ : ℝ → M} {U : Set ℝ}
    (hγ : ∀ t ∈ U, t ≤ a → Function.Injective (mfderiv 𝓘(ℝ) I γ t))
    (hδ : ∀ t ∈ U, a ≤ t → Function.Injective (mfderiv 𝓘(ℝ) I δ t))
    (he : γ =ᶠ[𝓝 a] δ) :
    ∀ t ∈ U, Function.Injective (mfderiv 𝓘(ℝ) I (joinedCurve a γ δ) t) := by
  intro t ht
  rcases lt_trichotomy t a with h | heq | h
  · rw [(joinedCurve_germ_left a γ δ h).mfderiv_eq]
    exact hγ t ht h.le
  · subst t
    rw [(joinedCurve_germ_center a he).mfderiv_eq]
    exact hγ a ht le_rfl
  · rw [(joinedCurve_germ_right a γ δ h).mfderiv_eq]
    exact hδ t ht h.le
end Smooth
theorem joinedCurve_injective_on (a : ℝ) (γ δ : ℝ → M) (U : Set ℝ)
    (hγ : (U ∩ Iic a).InjOn γ) (hδ : (U ∩ Ioi a).InjOn δ)
    (hcross : ∀ s ∈ U, s ≤ a → ∀ t ∈ U, a < t → γ s ≠ δ t) :
    U.InjOn (joinedCurve a γ δ) := by
  intro s hs t ht he
  by_cases hsa : s ≤ a <;> by_cases hta : t ≤ a
  · exact hγ ⟨hs,hsa⟩ ⟨ht,hta⟩ (by simpa [joinedCurve,hsa,hta] using he)
  · exact False.elim (hcross s hs hsa t ht (lt_of_not_ge hta) (by simpa [joinedCurve,hsa,hta] using he))
  · exact False.elim (hcross t ht hta s hs (lt_of_not_ge hsa) (by simpa [joinedCurve,hsa,hta] using he.symm))
  · exact hδ ⟨hs,lt_of_not_ge hsa⟩ ⟨ht,lt_of_not_ge hta⟩ (by simpa [joinedCurve,hsa,hta] using he)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {N : Type*}
theorem joinedCurve_compact_image (γ δ : ℝ → N) (e : ℝ ≃ₜ ℝ)
    (he : StrictMono e) {l a d : ℝ} (hla : l ≤ a) (had : e a < d)
    (hpoint : γ a = δ (e a)) :
    joinedCurve a γ (δ ∘ e) '' Icc l (e.symm d) =
      γ '' Icc l a ∪ δ '' Icc (e a) d := by
  have haw : a < e.symm d := by
    apply he.lt_iff_lt.mp
    simpa only [e.apply_symm_apply] using had
  apply Set.Subset.antisymm
  · rintro y ⟨t,ht,rfl⟩
    by_cases hta : t ≤ a
    · exact Or.inl ⟨t,⟨ht.1,hta⟩,by simp only [joinedCurve,if_pos hta]⟩
    · refine Or.inr ⟨e t,⟨he.monotone (le_of_not_ge hta),?_⟩,?_⟩
      · simpa only [e.apply_symm_apply] using he.monotone ht.2
      · simp only [joinedCurve,if_neg hta,Function.comp_apply]
  · rintro y (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,ht.2.trans haw.le⟩,by simp only [joinedCurve,if_pos ht.2]⟩
    · have hlow : a ≤ e.symm t := by
        apply he.le_iff_le.mp
        simpa only [e.apply_symm_apply] using ht.1
      have hhigh : e.symm t ≤ e.symm d := (he.le_iff_le).mp (by simpa using ht.2)
      refine ⟨e.symm t,⟨hla.trans hlow,hhigh⟩,?_⟩
      by_cases hta : e.symm t ≤ a
      · have hta' : e.symm t = a := le_antisymm hta hlow
        have ht' : t = e a := by simpa only [e.apply_symm_apply] using congrArg e hta'
        rw [hta',ht']
        simpa only [joinedCurve,le_refl,ite_true] using hpoint
      · simp only [joinedCurve,if_neg hta,Function.comp_apply,e.apply_symm_apply]
theorem joinedCurve_compact_injective (γ δ : ℝ → N) (e : ℝ ≃ₜ ℝ)
    (he : StrictMono e) {l a d : ℝ}
    (hγ : (Icc l a).InjOn γ) (hδ : (Icc (e a) d).InjOn δ)
    (hcross : ∀ s ∈ Icc l a, ∀ t ∈ Ioc (e a) d, γ s ≠ δ t) :
    (Icc l (e.symm d)).InjOn (joinedCurve a γ (δ ∘ e)) := by
  apply joinedCurve_injective_on
  · intro x hx y hy hxy
    exact hγ ⟨hx.1.1,hx.2⟩ ⟨hy.1.1,hy.2⟩ hxy
  · intro x hx y hy hxy
    apply e.injective
    apply hδ _ _ hxy
    · exact ⟨(he hx.2).le,by simpa only [e.apply_symm_apply] using he.monotone hx.1.2⟩
    · exact ⟨(he hy.2).le,by simpa only [e.apply_symm_apply] using he.monotone hy.1.2⟩
  · intro x hx hxa y hy hay
    exact hcross x ⟨hx.1,hxa⟩ (e y)
      ⟨he hay,by simpa only [e.apply_symm_apply] using he.monotone hy.2⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (N : Type*) [TopologicalSpace N] [ChartedSpace H N]
public structure SmoothCompactArc where
  curve : ℝ → N
  start : ℝ
  finish : ℝ
  start_lt_finish : start < finish
  domain : Set ℝ
  domain_open : IsOpen domain
  interval_subset : Icc start finish ⊆ domain
  smooth : ContMDiffOn 𝓘(ℝ) I ∞ curve domain
  regular : ∀ t ∈ domain, Function.Injective (mfderiv 𝓘(ℝ) I curve t)
  injective : (Icc start finish).InjOn curve
namespace SmoothCompactArc
variable {I N}
theorem join_with_parameter (P Q : SmoothCompactArc I N) (e : ℝ ≃ₜ ℝ)
    (hes : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (hem : StrictMono e)
    (hea : e P.finish = Q.start)
    (hmatch : P.curve =ᶠ[𝓝 P.finish] Q.curve ∘ e)
    (hcross : ∀ s ∈ Icc P.start P.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P.curve s ≠ Q.curve t) :
    ∃ R : SmoothCompactArc I N,
      R.start = P.start ∧ R.finish = e.symm Q.finish ∧
      R.curve = joinedCurve P.finish P.curve (Q.curve ∘ e) ∧
      R.curve '' Icc R.start R.finish =
        P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish := by
  have haw : P.finish < e.symm Q.finish := by
    apply hem.lt_iff_lt.mp
    rw [e.apply_symm_apply,hea]
    exact Q.start_lt_finish
  let V := e ⁻¹' Q.domain
  let U := (P.domain ∩ Iio P.finish) ∪ (V ∩ Ioi P.finish) ∪ (P.domain ∩ V)
  have hV : IsOpen V := Q.domain_open.preimage e.continuous
  have hU : IsOpen U := (P.domain_open.inter isOpen_Iio).union (hV.inter isOpen_Ioi) |>.union (P.domain_open.inter hV)
  have hleft : ∀ t ∈ U, t ≤ P.finish → t ∈ P.domain := by
    intro t ht hta
    rcases ht with (ht | ht) | ht
    · exact ht.1
    · exact False.elim (not_lt_of_ge hta ht.2)
    · exact ht.1
  have hright : ∀ t ∈ U, P.finish ≤ t → e t ∈ Q.domain := by
    intro t ht hat
    rcases ht with (ht | ht) | ht
    · exact False.elim (not_lt_of_ge hat ht.2)
    · exact ht.1
    · exact ht.2
  have hsub : Icc P.start (e.symm Q.finish) ⊆ U := by
    intro t ht
    rcases lt_trichotomy t P.finish with h | rfl | h
    · exact Or.inl (Or.inl ⟨P.interval_subset ⟨ht.1,h.le⟩,h⟩)
    · exact Or.inr ⟨P.interval_subset (right_mem_Icc.mpr P.start_lt_finish.le),by
        change e P.finish ∈ Q.domain
        rw [hea]
        exact Q.interval_subset (left_mem_Icc.mpr Q.start_lt_finish.le)⟩
    · refine Or.inl (Or.inr ⟨?_,h⟩)
      apply Q.interval_subset
      refine ⟨?_,?_⟩
      · rw [← hea]; exact (hem h).le
      · simpa only [e.apply_symm_apply] using hem.monotone ht.2
  have hdif : e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ) :=
    ⟨hes.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn,
      hei.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ) I ∞ (joinedCurve P.finish P.curve (Q.curve ∘ e)) U := by
    apply joinedCurve_smooth_on
    · intro t ht hta
      exact P.smooth.contMDiffAt (P.domain_open.mem_nhds (hleft t ht hta))
    · intro t ht hat
      exact (Q.smooth.contMDiffAt (Q.domain_open.mem_nhds (hright t ht hat))).comp t hes.contMDiff.contMDiffAt
    · exact hmatch
  have hregular : ∀ t ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ) I (joinedCurve P.finish P.curve (Q.curve ∘ e)) t) := by
    apply joinedCurve_regular_on
    · intro t ht hta
      exact P.regular t (hleft t ht hta)
    · intro t ht hat
      rw [mfderiv_comp t
        ((Q.smooth.contMDiffAt (Q.domain_open.mem_nhds (hright t ht hat))).mdifferentiableAt (by simp))
        (hes.contMDiff.mdifferentiable (by simp) t)]
      exact (Q.regular _ (hright t ht hat)).comp (hdif.mfderiv_injective (mem_univ t))
    · exact hmatch
  have hinj := joinedCurve_compact_injective P.curve Q.curve e hem P.injective
    (by simpa only [hea] using Q.injective) (by simpa only [hea] using hcross)
  let R : SmoothCompactArc I N := ⟨_,P.start,e.symm Q.finish,
    P.start_lt_finish.trans haw,U,hU,hsub,hsmooth,hregular,hinj⟩
  refine ⟨R,rfl,rfl,rfl,?_⟩
  exact (joinedCurve_compact_image P.curve Q.curve e hem P.start_lt_finish.le
    (by rw [hea]; exact Q.start_lt_finish) hmatch.eq_of_nhds).trans (by rw [hea])
theorem join (P Q : SmoothCompactArc I N) {h : ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ ∞ h V) (haV : P.finish ∈ V)
    (hpos : 0 < deriv h P.finish) (hea : h P.finish = Q.start)
    (hmatch : P.curve =ᶠ[𝓝 P.finish] Q.curve ∘ h)
    (hcross : ∀ s ∈ Icc P.start P.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P.curve s ≠ Q.curve t) :
    ∃ (R : SmoothCompactArc I N) (e : ℝ ≃ₜ ℝ),
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ StrictMono e ∧
      e P.finish = Q.start ∧ R.start = P.start ∧ R.finish = e.symm Q.finish ∧
      R.curve = joinedCurve P.finish P.curve (Q.curve ∘ e) ∧
      R.curve '' Icc R.start R.finish =
        P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish := by
  obtain ⟨e,hes,hei,hem,he⟩ := local_increasing_diffeomorphism hV hh haV hpos
  have he' : e P.finish = Q.start := he.eq_of_nhds.trans hea
  have hm : P.curve =ᶠ[𝓝 P.finish] Q.curve ∘ e := by
    filter_upwards [hmatch,he] with t ht ht'
    exact ht.trans (congrArg Q.curve ht'.symm)
  obtain ⟨R,hR⟩ := P.join_with_parameter Q e hes hei hem he' hm hcross
  exact ⟨R,e,hes,hei,hem,he',hR⟩
end SmoothCompactArc
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
namespace SmoothCompactArc
theorem local_neighborhood (P : SmoothCompactArc I N) {t : ℝ}
    (ht : t ∈ Icc P.start P.finish) {U : Set ℝ} (hU : IsOpen U) (htU : t ∈ U)
    {O : Set N} (hO : IsOpen O) (htO : P.curve t ∈ O) :
    ∃ V : Set N, IsOpen V ∧ P.curve t ∈ V ∧ V ⊆ O ∧
      ∀ s ∈ Icc P.start P.finish, P.curve s ∈ V → s ∈ U := by
  let A := Icc P.start P.finish \ U
  have hA : IsCompact A := isCompact_Icc.diff hU
  have hAD : A ⊆ P.domain := fun _ hx => P.interval_subset hx.1
  have hK : IsCompact (P.curve '' A) := hA.image_of_continuousOn (P.smooth.continuousOn.mono hAD)
  have htK : P.curve t ∉ P.curve '' A := by
    rintro ⟨s,hs,he⟩
    have hst := P.injective hs.1 ht he
    exact hs.2 (hst ▸ htU)
  refine ⟨O \ (P.curve '' A),hO.sdiff hK.isClosed,⟨htO,htK⟩,sdiff_subset,?_⟩
  intro s hs hsV
  by_contra hn
  exact hsV.2 ⟨s,⟨hs,hn⟩,rfl⟩
end SmoothCompactArc
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
theorem smooth_arc_parameter_extension (P : SmoothCompactArc planeModel M) :
    ∃ F : M → ℝ, ContMDiff planeModel 𝓘(ℝ) ∞ F ∧
      ∀ t ∈ Icc P.start P.finish, F (P.curve t) = t := by
  let K := P.curve '' Icc P.start P.finish
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    (P.smooth.continuousOn.mono P.interval_subset)
  let C : M → Set ℝ := fun x => {v | ∀ t ∈ Icc P.start P.finish, P.curve t = x → v = t}
  have hC : ∀ x, Convex ℝ (C x) := by
    intro x a ha b hb α β hα hβ hsum t ht he
    rw [ha t ht he,hb t ht he]
    simp only [smul_eq_mul,← add_mul,hsum,one_mul]
  have hloc : ∀ x : M, ∃ V ∈ 𝓝 x, ∃ g : M → ℝ,
      ContMDiffOn planeModel 𝓘(ℝ) ∞ g V ∧ ∀ y ∈ V, g y ∈ C y := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨t,ht,rfl⟩ := hx
      obtain ⟨c,U,hU,htU,_,hcs,_,hcoords⟩ := surface_curve_coordinates
        P.domain_open P.smooth (P.interval_subset ht) (P.regular t (P.interval_subset ht))
      obtain ⟨V,hV,htV,hVc,hVU⟩ := P.local_neighborhood ht hU htU c.open_source (hcoords t htU).1
      refine ⟨V,hV.mem_nhds htV,fun y => c y 1,?_,?_⟩
      · exact (contDiff_apply ℝ ℝ (1:Fin 2)).contMDiff.comp_contMDiffOn (hcs.mono hVc)
      · intro y hy u hu he
        have huV : P.curve u ∈ V := he ▸ hy
        have hh := (hcoords u (hVU u hu huV)).2
        change c y 1 = u
        rw [← he,hh]
        simp
    · refine ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy t ht he
      exact False.elim (hy ⟨t,ht,he⟩)
  obtain ⟨F,hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local planeModel hC hloc
  exact ⟨F,F.contMDiff,fun t ht => hF (P.curve t) t ht rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_surface_smooth_extension {K U : Set M} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : M → E}
    (hf : ContMDiffOn planeModel 𝓘(ℝ,E) ∞ f U) :
    ∃ (g : M → E) (V : Set M), ContMDiff planeModel 𝓘(ℝ,E) ∞ g ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn g f V := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨V,hV,hKV,hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  let C : M → Set E := fun x => if x ∈ closure V then {f x} else univ
  have hC : ∀ x, Convex ℝ (C x) := by
    intro x
    dsimp only [C]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hloc : ∀ x : M, ∃ W ∈ 𝓝 x, ∃ q : M → E,
      ContMDiffOn planeModel 𝓘(ℝ,E) ∞ q W ∧ ∀ y ∈ W, q y ∈ C y := by
    intro x
    by_cases hx : x ∈ closure V
    · refine ⟨U,hU.mem_nhds (hVU hx),f,hf,?_⟩
      intro y hy
      dsimp only [C]
      split_ifs <;> simp
    · refine ⟨(closure V)ᶜ,isClosed_closure.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      have hy' : y ∉ closure V := hy
      simp [C,hy']
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local planeModel hC hloc
  refine ⟨g,V,g.contMDiff,hV,hKV,subset_closure.trans hVU,?_⟩
  intro x hx
  have h := hg x
  simpa [C,subset_closure hx] using h
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance tripleNormed : NormedAddCommGroup (Base × ℝ) := inferInstance
local instance tripleSpace : NormedSpace ℝ (Base × ℝ) := inferInstance
public def standardCrosscap (x : Base) : Base × ℝ := (![x 0*x 1,(x 1)^2],x 0)
lemma standardCrosscap_smooth : ContDiff ℝ ∞ standardCrosscap := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [standardCrosscap] <;> fun_prop
  · change ContDiff ℝ ∞ (fun x : Base => x 0)
    fun_prop
public def crosscapTargetShear (β : Base × ℝ) (z : Base × ℝ) : Base × ℝ :=
  z + z.2^2 • β
lemma crosscapTargetShear_smooth (β : Base × ℝ) :
    ContDiff ℝ ∞ (crosscapTargetShear β) := by
  exact contDiff_id.add ((contDiff_snd.pow 2).smul contDiff_const)
lemma crosscapTargetShear_fderiv (β : Base × ℝ) :
    fderiv ℝ (crosscapTargetShear β) 0 = ContinuousLinearMap.id ℝ (Base × ℝ) := by
  have h := (hasFDerivAt_id (0 : Base × ℝ)).add
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Base × ℝ))).pow 2).smul_const β)
  have he : (id + fun z : Base × ℝ => z.2^2 • β) = crosscapTargetShear β := by
    funext z
    rfl
  rw [he] at h
  simpa using h.fderiv
lemma quadratic_crosscap_factorization {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ)
    (hz : surfaceDirection f b (a,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) (a,t))) :
    ∃ (R : (Base × ℝ) ≃L[ℝ] ProjectionTarget 3) (β : Base × ℝ),
      ∀ x, centeredSurfaceTaylor f a (a+crosscapSourceEquiv b t x) =
        f a + R (crosscapTargetShear β (standardCrosscap x)) := by
  let H := fderiv ℝ (surfaceDirection f b) (a,t)
  let R : (Base × ℝ) ≃L[ℝ] ProjectionTarget 3 :=
    ContinuousLinearEquiv.ofBijective (H.comp (crosscapParameterLinear b t))
      (LinearMap.ker_eq_bot.mpr (hreg.comp (crosscapParameterLinear_bijective b t)).1)
      (LinearMap.range_eq_top.mpr (hreg.comp (crosscapParameterLinear_bijective b t)).2)
  let v := tangentRayVelocity b
  let k := tangentRay b t
  let B := fderiv ℝ (fderiv ℝ f) a
  let β := R.symm ((1/2 : ℝ) • B v v)
  have hsym : B k v = B v k := hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) k v
  have hker : fderiv ℝ f a k = 0 := hz
  refine ⟨R,β,?_⟩
  intro x
  have hR : R (standardCrosscap x) =
      x 0 • fderiv ℝ f a v + (x 0*x 1) • B v k + ((x 1)^2/2) • B k k := by
    change H (crosscapParameterLinear b t (standardCrosscap x)) = _
    rw [crosscapParameterLinear_apply]
    simp only [standardCrosscap,Matrix.cons_val_zero,Matrix.cons_val_one]
    dsimp only [H]
    rw [(surfaceDirection_hasFDerivAt hf b (a,t)).fderiv]
    change fderiv ℝ f a (x 0 • v) + B ((x 0*x 1) • v + ((x 1)^2/2) • k) k = _
    simp only [map_smul,map_add,add_apply,smul_apply]
    abel
  have hβ : R β = (1/2 : ℝ) • B v v := R.apply_symm_apply _
  rw [centeredSurfaceTaylor_value]
  change f a + fderiv ℝ f a (crosscapSourceLinear b t x) +
      (1/2 : ℝ) • B (crosscapSourceLinear b t x) (crosscapSourceLinear b t x) = _
  rw [crosscapSourceLinear_apply]
  change f a + fderiv ℝ f a (x 0 • v+x 1 • k) +
      (1/2 : ℝ) • B (x 0 • v+x 1 • k) (x 0 • v+x 1 • k) = _
  simp only [map_add,map_smul,smul_apply,add_apply,hker,smul_zero,add_zero,hsym]
  rw [crosscapTargetShear,map_add,map_smul,hR,hβ]
  simp only [standardCrosscap]
  module
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance standardBaseNormed : NormedAddCommGroup Base := inferInstance
local instance standardBaseSpace : NormedSpace ℝ Base := inferInstance
local instance standardTripleNormed : NormedAddCommGroup (Base × ℝ) := inferInstance
local instance standardTripleSpace : NormedSpace ℝ (Base × ℝ) := inferInstance
public def standardCrosscapDerivative (x : Base) : Base →L[ℝ] (Base × ℝ) :=
  (ContinuousLinearMap.pi ![
    x 1 • ContinuousLinearMap.proj (0 : Fin 2) + x 0 • ContinuousLinearMap.proj (1 : Fin 2),
    (2*x 1) • ContinuousLinearMap.proj (1 : Fin 2)]).prod (ContinuousLinearMap.proj (0 : Fin 2))
lemma standardCrosscap_hasFDerivAt (x : Base) :
    HasFDerivAt standardCrosscap (standardCrosscapDerivative x) x := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have h := (((h0.mul h1).smul_const ((![1,0],0) : Base × ℝ)).add
    ((h1.pow 2).smul_const ((![0,1],0) : Base × ℝ))).add
      (h0.smul_const ((0,1) : Base × ℝ))
  have he : (fun y : Base => (y 0*y 1) • ((![1,0],0) : Base × ℝ) +
      (y 1)^2 • ((![0,1],0) : Base × ℝ) + y 0 • ((0,1) : Base × ℝ)) =
      standardCrosscap := by
    funext y
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [standardCrosscap]
    · simp [standardCrosscap]
  change HasFDerivAt (fun y : Base => (y 0*y 1) • ((![1,0],0) : Base × ℝ) +
    (y 1)^2 • ((![0,1],0) : Base × ℝ) + y 0 • ((0,1) : Base × ℝ)) _ x at h
  rw [he] at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [standardCrosscapDerivative]
    ring
  · simp [standardCrosscapDerivative]
lemma standardCrosscap_immersion_iff (x : Base) :
    Function.Injective (fderiv ℝ standardCrosscap x) ↔ x ≠ 0 := by
  rw [(standardCrosscap_hasFDerivAt x).fderiv]
  constructor
  · intro h hx
    have he : standardCrosscapDerivative x (![0,1] : Base) = standardCrosscapDerivative x 0 := by
      subst x
      apply Prod.ext
      · ext i
        fin_cases i <;> simp [standardCrosscapDerivative]
      · rfl
    have hh := congrFun (h he) 1
    norm_num at hh
  · intro hx u v he
    have h0 : u 0 = v 0 := congrArg Prod.snd he
    have h1 : x 1 * u 0 + x 0 * u 1 = x 1 * v 0 + x 0 * v 1 := congrFun (congrArg Prod.fst he) 0
    have h2 : (2*x 1)*u 1 = (2*x 1)*v 1 := congrFun (congrArg Prod.fst he) 1
    have huv : u 1 = v 1 := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          intro hz
          apply hx
          ext i
          fin_cases i
          · exact hx0
          · exact hz
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hx1) h2
      · rw [h0] at h1
        exact mul_left_cancel₀ hx0 (add_left_cancel h1)
    ext i
    fin_cases i
    · exact h0
    · exact huv
lemma standardCrosscap_double_iff {x y : Base} (hne : x ≠ y) :
    standardCrosscap x = standardCrosscap y ↔
      x 0 = 0 ∧ y 0 = 0 ∧ x 1 = -y 1 ∧ x 1 ≠ 0 := by
  constructor
  · intro he
    have h0 : x 0 = y 0 := congrArg Prod.snd he
    have h1 : x 0*x 1 = y 0*y 1 := congrFun (congrArg Prod.fst he) 0
    have h2 : (x 1)^2 = (y 1)^2 := congrFun (congrArg Prod.fst he) 1
    have hxy1 : x 1 ≠ y 1 := by
      intro h
      apply hne
      ext i
      fin_cases i
      · exact h0
      · exact h
    have hx0 : x 0 = 0 := by
      by_contra h
      apply hxy1
      rw [← h0] at h1
      exact mul_left_cancel₀ h h1
    have hneg : x 1 = -y 1 := (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_left hxy1
    refine ⟨hx0,h0 ▸ hx0,hneg,?_⟩
    intro hx1
    apply hxy1
    linarith
  · rintro ⟨hx,hy,hneg,_⟩
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [standardCrosscap,hx,hy,hneg]
    · exact hx.trans hy.symm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem scalar_surface_chart_representative {f : M → ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ℝ) ∞ f) (p : M) :
    ∃ (U : Set M) (F : Base → ℝ), IsOpen U ∧ p ∈ U ∧
      U ⊆ (chart p).source ∧ ContDiff ℝ ∞ F ∧ EqOn f (F ∘ chart p) U := by
  have hp : p ∈ (chart p).source := by simpa only [chart_source] using mem_chart_source Plane p
  have hlocal : ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target :=
    (hf.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  obtain ⟨W,hW,hpW,hWT,F,hF,hFF⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := chart p p)) (chart p).open_target
    (singleton_subset_iff.mpr ((chart p).map_source hp)) hlocal
  let U := (chart p).source ∩ (chart p) ⁻¹' W
  refine ⟨U,F,(chart p).isOpen_inter_preimage hW,⟨hp,hpW (mem_singleton _)⟩,
    inter_subset_left,hF,?_⟩
  intro x hx
  change f x = F (chart p x)
  rw [hFF hx.2]
  change f x = f ((chart p).symm (chart p x))
  rw [(chart p).left_inv hx.1]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma surface_translation_chart_germ (p : M) {x : M}
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    {F : Base → ProjectionTarget 3} {ρ : Base → ℝ}
    (hF : f =ᶠ[𝓝 x] F ∘ chart p) (hρ : χ =ᶠ[𝓝 x] ρ ∘ chart p)
    (a : ProjectionTarget 3) :
    surfaceTranslation f χ a =ᶠ[𝓝 x] (fun z => F z+ρ z • a) ∘ chart p := by
  filter_upwards [hF,hρ] with y hy hρy
  change f y+χ y • a = F (chart p y)+ρ (chart p y) • a
  rw [hy,hρy]
  rfl
theorem surface_pair_translation_coordinate_iff (p q : M) {x y : M}
    (hx : x ∈ (chart p).source) (hy : y ∈ (chart q).source)
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    {F G : Base → ProjectionTarget 3} {ρ σ : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hρ : ContDiff ℝ ∞ ρ) (hσ : ContDiff ℝ ∞ σ)
    (heF : f =ᶠ[𝓝 x] F ∘ chart p) (heG : f =ᶠ[𝓝 y] G ∘ chart q)
    (heρ : χ =ᶠ[𝓝 x] ρ ∘ chart p) (heσ : χ =ᶠ[𝓝 y] σ ∘ chart q)
    (a : ProjectionTarget 3) :
    Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) x y) ↔
      Function.Surjective (fderiv ℝ
        (fun z : Base × Base => (F z.1-G z.2)+(ρ z.1-σ z.2) • a)
        (chart p x,chart q y)) := by
  have h := surface_pair_coordinate_regular_iff p q hx hy
    (hF.add (hρ.smul contDiff_const)) (hG.add (hσ.smul contDiff_const))
    (surface_translation_chart_germ p heF heρ a) (surface_translation_chart_germ q heG heσ a)
  have heq : (fun z : Base × Base => (F z.1+ρ z.1 • a)-(G z.2+σ z.2 • a)) =
      (fun z : Base × Base => (F z.1-G z.2)+(ρ z.1-σ z.2) • a) := by
    funext z
    rw [sub_smul]
    abel
  change Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) x y) ↔
    Function.Surjective (fderiv ℝ (fun z : Base × Base =>
      (F z.1+ρ z.1 • a)-(G z.2+σ z.2 • a)) (chart p x,chart q y)) at h
  rwa [heq] at h
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance chartScalarDerivNormed : NormedAddCommGroup (Base →L[ℝ] ℝ) := inferInstance
local instance chartScalarDerivSpace : NormedSpace ℝ (Base →L[ℝ] ℝ) := inferInstance
lemma surface_chart_translation_derivative (p : M)
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    (a : ProjectionTarget 3) {x : Base} (hx : x ∈ (chart p).target) :
    fderiv ℝ (surfaceTranslation f χ a ∘ (chart p).symm) x =
      fderiv ℝ (f ∘ (chart p).symm) x+
        (fderiv ℝ (χ ∘ (chart p).symm) x).smulRight a := by
  have hF : ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target :=
    (hf.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  have hC : ContDiffOn ℝ ∞ (χ ∘ (chart p).symm) (chart p).target :=
    (hχ.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  exact (((hF.contDiffAt ((chart p).open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.add
    (((hC.contDiffAt ((chart p).open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.smul_const a)).fderiv
theorem compact_chart_translation_bound (p : M) {χ : M → ℝ}
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    {S : Set Base} (hS : IsCompact S) (hST : S ⊆ (chart p).target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {f : M → ProjectionTarget 3},
      ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f →
      ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ x ∈ S,
        ‖fderiv ℝ (surfaceTranslation f χ a ∘ (chart p).symm) x-
          fderiv ℝ (f ∘ (chart p).symm) x‖ < ε := by
  have hC : ContDiffOn ℝ ∞ (χ ∘ (chart p).symm) (chart p).target :=
    (hχ.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  have hD : ContinuousOn (fderiv ℝ (χ ∘ (chart p).symm)) S :=
    (hC.continuousOn_fderiv_of_isOpen (chart p).open_target (by simp)).mono hST
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hD
  let B := max C 0+1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right C 0]
  refine ⟨ε/B,div_pos hε hB,?_⟩
  intro f hf a ha x hx
  rw [surface_chart_translation_derivative p hf hχ a (hST hx),add_sub_cancel_left,
    ContinuousLinearMap.norm_smulRight_apply]
  have hb : ‖fderiv ℝ (χ ∘ (chart p).symm) x‖ ≤ B :=
    (hC x hx).trans (by dsimp [B]; linarith [le_max_left C 0])
  calc
    _ ≤ B*‖a‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg a)
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hB).mp ha
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem one_fiber_linear_augmentation (hdimEF : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (K : E →L[ℝ] F)
    (hK : Function.Surjective K) :
    ∃ ℓ : E →L[ℝ] ℝ, Function.Bijective (K.prod ℓ) := by
  have hdim : Module.finrank ℝ K.ker = 1 := by
    have h := K.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hK,finrank_top] at h
    omega
  let e : K.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨P,hP⟩ := K.ker.exists_isCompl
  let π : E →L[ℝ] K.ker := (K.ker.projectionOnto P hP).toContinuousLinearMap
  let ℓ : E →L[ℝ] ℝ := e.toContinuousLinearMap.comp π
  have hzero (x : E) (hx : K x = 0) (hℓ : ℓ x = 0) : x = 0 := by
    have hmem : x ∈ K.ker := hx
    have hπ : π x = ⟨x,hmem⟩ := by
      exact Submodule.projectionOnto_apply_of_mem_left hP hmem
    have he : e (⟨x,hmem⟩ : K.ker) = e 0 := by
      simpa only [ℓ,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hπ,map_zero] using hℓ
    exact congrArg Subtype.val (e.injective he)
  have hi : Function.Injective (K.prod ℓ) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  refine ⟨ℓ,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (K.prod ℓ).toLinearMap) _).mp hi
  simpa using hdimEF
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem one_fiber_submersion_chart (hdimEF : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    {f : E → F}
    (hf : ContDiff ℝ ∞ f) (p : E)
    (hsurj : Function.Surjective (fderiv ℝ f p)) :
    ∃ e : OpenPartialHomeomorph E (F × ℝ), p ∈ e.source ∧
      (∀ x, (e x).1 = f x) ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨ℓ,hℓ⟩ := one_fiber_linear_augmentation hdimEF (fderiv ℝ f p) hsurj
  let L := ContinuousLinearEquiv.ofBijective ((fderiv ℝ f p).prod ℓ)
    (LinearMap.ker_eq_bot.mpr hℓ.1) (LinearMap.range_eq_top.mpr hℓ.2)
  let g : E → F × ℝ := fun x => (f x,ℓ x)
  have hg : ContDiff ℝ ∞ g := hf.prodMk ℓ.contDiff
  have hd : HasFDerivAt g L.toContinuousLinearMap p :=
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk ℓ.hasFDerivAt
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W : Set E := {x | IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g x))}
  have hcont : Continuous (fun x => L.symm.toContinuousLinearMap.comp (fderiv ℝ g x)) :=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW : IsOpen W := Units.isOpen.preimage hcont
  have hpW : p ∈ W := by
    change IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g p))
    rw [hd.fderiv]
    have heq : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    rw [heq]
    exact isUnit_one
  let e := e₀.restrOpen W hW
  have he : (e : E → F × ℝ) = g := rfl
  refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),hpW⟩,
    (fun _ => rfl),?_,?_⟩
  · simpa only [he] using hg
  · intro y hy
    have hunit : IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g (e.symm y))) :=
      (e.map_target hy).2
    obtain ⟨u,hu⟩ := hunit
    let D := (ContinuousLinearEquiv.ofUnit u).trans L
    have heq : D.toContinuousLinearMap = fderiv ℝ g (e.symm y) := by
      apply ContinuousLinearMap.ext
      intro v
      change L ((u : E →L[ℝ] E) v) = _
      rw [hu]
      exact L.apply_symm_apply _
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he,heq]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
theorem null_image_of_locally_null {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] (μ : Measure Y)
    (f : X → Y) (s : Set X)
    (h : ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ (f '' (s ∩ U)) = 0) :
    μ (f '' s) = 0 := by
  choose U ho hm hn using fun x : s => h x x.property
  have hcover : s ⊆ ⋃ x : s, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
  obtain ⟨A,hAc,hA⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover U ho hcover
  have hsub : f '' s ⊆ ⋃ x ∈ A, f '' (s ∩ U x) := by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hA hx)
    exact mem_iUnion₂.mpr ⟨i,hi,⟨x,⟨hx,hxi⟩,rfl⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hAc).mpr fun x _ => hn x)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem scalar_critical_curve_local_null {f g : Base → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Base)
    (hdg : fderiv ℝ g p ≠ 0) :
    ∃ U : Set Base, IsOpen U ∧ p ∈ U ∧
      volume (f '' ({x | fderiv ℝ f x = 0 ∧ g x = 0} ∩ U)) = 0 := by
  have hs : Function.Surjective (fderiv ℝ g p) :=
    surjective_of_nonzero_of_finrank_eq_one (by simp : Module.finrank ℝ ℝ = 1)
      (show (fderiv ℝ g p).toLinearMap ≠ 0 from fun h => hdg (by ext x; exact congrArg (fun L => L x) h))
  obtain ⟨e,hpe,he,hsm,hinv⟩ := one_fiber_submersion_chart (by simp [Base]) hg p hs
  let τ : ℝ → ℝ × ℝ := fun t => (0,t)
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.prodMk contDiff_id
  let h : ℝ → ℝ := f ∘ e.symm ∘ τ
  let S : Set ℝ := {t | τ t ∈ e.target ∧ fderiv ℝ f (e.symm (τ t)) = 0}
  have hh (t : ℝ) (ht : t ∈ S) : HasFDerivAt h (0 : ℝ →L[ℝ] ℝ) t := by
    have hi : DifferentiableAt ℝ e.symm (τ t) :=
      (hinv.contDiffAt (e.open_target.mem_nhds ht.1)).differentiableAt (by simp)
    have hf0 : HasFDerivAt f (0 : Base →L[ℝ] ℝ) (e.symm (τ t)) := by
      simpa only [ht.2] using (hf.differentiable (by simp) (e.symm (τ t))).hasFDerivAt
    simpa only [ContinuousLinearMap.zero_comp] using
      hf0.comp t (hi.hasFDerivAt.comp t (hτ.differentiable (by simp) t).hasFDerivAt)
  have hn : volume (h '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun t ht => (hh t ht).hasFDerivWithinAt) (by simp)
  refine ⟨e.source,e.open_source,hpe,measure_mono_null ?_ hn⟩
  rintro y ⟨x,⟨hx,hxe⟩,rfl⟩
  have ht : τ ((e x).2) = e x := by
    apply Prod.ext
    · exact (he x |>.trans hx.2).symm
    · rfl
  refine ⟨(e x).2,?_,?_⟩
  · change τ ((e x).2) ∈ e.target ∧ fderiv ℝ f (e.symm (τ ((e x).2))) = 0
    rw [ht,e.left_inv hxe]
    exact ⟨e.map_source hxe,hx.1⟩
  · change f (e.symm (τ ((e x).2))) = f x
    rw [ht,e.left_inv hxe]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance nonflatFirstNormed : NormedAddCommGroup (Base →L[ℝ] ℝ) := inferInstance
local instance nonflatFirstSpace : NormedSpace ℝ (Base →L[ℝ] ℝ) := inferInstance
local instance nonflatSecondNormed : NormedAddCommGroup (Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
local instance nonflatSecondSpace : NormedSpace ℝ (Base →L[ℝ] Base →L[ℝ] ℝ) := inferInstance
theorem scalar_nonflat_critical_image_null {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}) = 0 := by
  apply null_image_of_locally_null
  intro p hp
  have hD := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hp.2
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp (show (fderiv ℝ (fderiv ℝ f) p) v ≠ 0 by simpa using hv)
  let g : Base → ℝ := fun x => fderiv ℝ f x w
  have hg : ContDiff ℝ ∞ g := hD.clm_apply contDiff_const
  have hdg : fderiv ℝ g p ≠ 0 := by
    intro hz
    have hd := ((hD.differentiable (by simp) p).hasFDerivAt.clm_apply
      (hasFDerivAt_const w p)).fderiv
    have he := congrArg (fun L : Base →L[ℝ] ℝ => L v) (hz.symm.trans hd)
    apply hw
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,zero_apply,map_zero,add_zero,zero_add] using he.symm
  obtain ⟨U,hU,hpU,hn⟩ := scalar_critical_curve_local_null hf hg p hdg
  refine ⟨U,hU,hpU,measure_mono_null (image_mono ?_) hn⟩
  rintro x ⟨hx,hxU⟩
  exact ⟨⟨hx.1,by simp [g,hx.1]⟩,hxU⟩
theorem scalar_surface_critical_values_null {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | fderiv ℝ f x = 0}) = 0 := by
  have hsub : {x | fderiv ℝ f x = 0} ⊆ scalarFlatTwo f ∪
      {x | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0} := by
    intro x hx
    by_cases h : fderiv ℝ (fderiv ℝ f) x = 0
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  apply measure_mono_null (image_mono hsub)
  rw [image_union]
  exact measure_union_null (scalarFlatTwo_image_volume_zero hf)
    (scalar_nonflat_critical_image_null hf)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F]
theorem local_critical_values_null (μ : Measure F)
    (hglobal : ∀ f : E → F, ContDiff ℝ ∞ f →
      μ (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)}) = 0)
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    μ (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  apply null_image_of_locally_null
  intro p hp
  obtain ⟨W,hW,hpW,hWU,g,hg,hgf⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := p)) hU (singleton_subset_iff.mpr hp.1) hf
  refine ⟨W,hW,hpW (mem_singleton p),measure_mono_null ?_ (hglobal g hg)⟩
  rintro y ⟨x,⟨hx,hxW⟩,rfl⟩
  have he : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_iff_exists_mem.mpr ⟨W,hW.mem_nhds hxW,hgf⟩
  refine ⟨x,?_,hgf hxW⟩
  change ¬ Function.Surjective (fderiv ℝ g x)
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact hx.2
theorem scalar_surface_local_critical_values_null {f : JetPolynomial.Base → ℝ}
    {U : Set JetPolynomial.Base} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  apply local_critical_values_null volume ?_ hU hf
  intro g hg
  apply measure_mono_null (image_mono ?_) (scalar_surface_critical_values_null hg)
  intro x hx
  by_contra hn
  exact hx (surjective_of_nonzero_of_finrank_eq_one
    (by simp : Module.finrank ℝ ℝ = 1)
    (show (fderiv ℝ g x).toLinearMap ≠ 0 from fun h => hn (by ext v; exact congrArg (fun L => L v) h)))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem split_linear_surjective {K : (ℝ × E) →L[ℝ] (ℝ × F)}
    (hfirst : ∀ v, (K v).1 = v.1)
    (hvert : Function.Surjective (fun v : E => (K (0,v)).2)) :
    Function.Surjective K := by
  rintro ⟨a,y⟩
  obtain ⟨v,hv⟩ := hvert (y-(K (a,0)).2)
  refine ⟨(a,v),?_⟩
  apply Prod.ext
  · exact hfirst _
  · have h := congrArg Prod.snd (map_add K (a,0) (0,v))
    simp only [Prod.mk_add_mk,add_zero,zero_add,Prod.snd_add] at h
    dsimp only at hv
    rw [h,hv]
    abel
theorem slice_derivative_not_surjective {f : (ℝ × E) → ℝ × F} {U : Set (ℝ × E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hfirst : ∀ z ∈ U, (f z).1 = z.1) (a : ℝ) (x : E) (hx : (a,x) ∈ U)
    (hcrit : ¬ Function.Surjective (fderiv ℝ f (a,x))) :
    ¬ Function.Surjective (fderiv ℝ (fun y : E => (f (a,y)).2) x) := by
  have hfd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun z => (f z).1) =ᶠ[𝓝 (a,x)] Prod.fst :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hx,hfirst⟩
  have he' : (ContinuousLinearMap.fst ℝ ℝ F).comp (fderiv ℝ f (a,x)) =
      ContinuousLinearMap.fst ℝ ℝ E := by
    rw [← fderiv.fst hfd,he.fderiv_eq (𝕜 := ℝ),fderiv_fst]
  have hpair : HasFDerivAt (fun y : E => (a,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have hv := ((hfd.hasFDerivAt.comp x hpair).snd).fderiv
  dsimp only [Function.comp_def] at hv
  intro hs
  apply hcrit
  apply split_linear_surjective (fun v => congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L v) he')
  intro y
  obtain ⟨v,hv'⟩ := hs y
  refine ⟨v,?_⟩
  rw [hv] at hv'
  exact hv'
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasureSpace F] [BorelSpace F] [SFinite (volume : Measure F)]
theorem split_sard_compact
    (hsard : ∀ (g : E → F) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ g V →
      volume (g '' {x | x ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g x)}) = 0)
    {f : (ℝ × E) → ℝ × F} {U K : Set (ℝ × E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hfirst : ∀ z ∈ U, (f z).1 = z.1)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hcrit : ∀ z ∈ K, ¬ Function.Surjective (fderiv ℝ f z)) :
    volume (f '' K) = 0 := by
  have him : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  apply Measure.measure_prod_null_of_ae_null him.measurableSet
  filter_upwards [] with a
  let g : E → F := fun x => (f (a,x)).2
  let V : Set E := {x | (a,x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hg : ContDiffOn ℝ ∞ g V :=
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => hx)).snd
  apply measure_mono_null _ (hsard g V hV hg)
  rintro y ⟨z,hz,heq⟩
  have ha : z.1 = a := (hfirst z (hKU hz)).symm.trans (congrArg Prod.fst heq)
  have hz' : z = (a,z.2) := by ext <;> simp [ha]
  refine ⟨z.2,⟨?_,?_⟩,?_⟩
  · change (a,z.2) ∈ U
    rw [← hz']
    exact hKU hz
  · apply slice_derivative_not_surjective hU hf hfirst a z.2
    · rw [← hz']; exact hKU hz
    · rw [← hz']; exact hcrit z hz
  · change (f (a,z.2)).2 = y
    rw [← hz']
    exact congrArg Prod.snd heq
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
theorem surjective_clm_open : IsOpen {K : E →L[ℝ] F | Function.Surjective K} := by
  rw [isOpen_iff_mem_nhds]
  intro K hK
  obtain ⟨R,hR⟩ := K.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hK)
  let R' : F →L[ℝ] E := R.toContinuousLinearMap
  have hKR : K.comp R' = ContinuousLinearMap.id ℝ F := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun L : F →ₗ[ℝ] F => L x) hR
  have hc : Continuous (fun L : E →L[ℝ] F => L.comp R') := continuous_id.clm_comp continuous_const
  have hn : ∀ᶠ L in 𝓝 K, IsUnit (L.comp R') := by
    change (fun L : E →L[ℝ] F => L.comp R') ⁻¹' {A | IsUnit A} ∈ 𝓝 K
    apply hc.continuousAt.preimage_mem_nhds
    apply Units.isOpen.mem_nhds
    rw [hKR]
    exact isUnit_one
  filter_upwards [hn] with L hL
  obtain ⟨u,hu⟩ := hL
  intro y
  refine ⟨R' ((↑u⁻¹ : F →L[ℝ] F) y),?_⟩
  have hval : L (R' ((↑u⁻¹ : F →L[ℝ] F) y)) =
      (↑u : F →L[ℝ] F) ((↑u⁻¹ : F →L[ℝ] F) y) := by rw [hu]; rfl
  rw [hval]
  change ((u : F →L[ℝ] F) * (↑u⁻¹ : F →L[ℝ] F)) y = y
  simp
theorem smooth_critical_set_closed {f : E → F} (hf : ContDiff ℝ ∞ f) :
    IsClosed {x | ¬ Function.Surjective (fderiv ℝ f x)} :=
  (surjective_clm_open.preimage (hf.continuous_fderiv (by simp))).isClosed_compl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local instance zeroJetNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance zeroJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
public def regularZeroJets : Set (F × (E →L[ℝ] F)) :=
  {z | z.1 ≠ 0 ∨ Function.Surjective z.2}
lemma regularZeroJets_open : IsOpen (regularZeroJets (E := E) (F := F)) :=
  (isOpen_compl_singleton.preimage continuous_fst).union
    (surjective_clm_open.preimage continuous_snd)
theorem compact_regular_zero_stability {f : E → F} (hf : ContDiff ℝ ∞ f)
    {K : Set E} (hK : IsCompact K)
    (hreg : ∀ x ∈ K, f x = 0 → Function.Surjective (fderiv ℝ f x)) :
    ∃ ε > 0, ∀ g : E → F,
      (∀ x ∈ K, ‖g x-f x‖ < ε) →
      (∀ x ∈ K, ‖fderiv ℝ g x-fderiv ℝ f x‖ < ε) →
      ∀ x ∈ K, g x = 0 → Function.Surjective (fderiv ℝ g x) := by
  let J : E → F × (E →L[ℝ] F) := fun x => (f x,fderiv ℝ f x)
  have hJ : Continuous J := hf.continuous.prodMk (hf.continuous_fderiv (by simp))
  have hsub : J '' K ⊆ regularZeroJets := by
    rintro z ⟨x,hx,rfl⟩
    by_cases h : f x = 0
    · exact Or.inr (hreg x hx h)
    · exact Or.inl h
  obtain ⟨ε,hε,hεsub⟩ := (hK.image hJ).exists_thickening_subset_open regularZeroJets_open hsub
  refine ⟨ε,hε,?_⟩
  intro g hv hd x hx hgx
  have hdist : dist (g x,fderiv ℝ g x) (J x) < ε := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa only [J,dist_eq_norm] using hv x hx)
      (by simpa only [J,dist_eq_norm] using hd x hx)
  have hm : (g x,fderiv ℝ g x) ∈ thickening ε (J '' K) :=
    mem_thickening_iff.mpr ⟨J x,⟨x,hx,rfl⟩,hdist⟩
  rcases hεsub hm with h | h
  · exact False.elim (h hgx)
  · exact h
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local instance translationScalarNormed : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance translationScalarSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance translationTargetNormed : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance translationTargetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
theorem compact_translation_stability {f : E → F} {χ : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    {K : Set E} (hK : IsCompact K)
    (hreg : ∀ x ∈ K, f x = 0 → Function.Surjective (fderiv ℝ f x)) :
    ∃ δ > 0, ∀ a : F, ‖a‖ < δ → ∀ x ∈ K, f x+χ x • a = 0 →
      Function.Surjective (fderiv ℝ (fun y => f y+χ y • a) x) := by
  obtain ⟨ε,hε,hεreg⟩ := compact_regular_zero_stability hf hK hreg
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨M₁,hM₁⟩ := hK.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
  let B := max M₀ (max M₁ 0)+1
  have hB : 0 < B := by dsimp [B]; have := le_max_right M₀ (max M₁ 0); have := le_max_right M₁ 0; linarith
  refine ⟨ε/B,div_pos hε hB,?_⟩
  intro a ha
  have hab : B*‖a‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hB).mp ha
  apply hεreg (fun y => f y+χ y • a)
  · intro x hx
    rw [add_sub_cancel_left,norm_smul]
    have hχB : ‖χ x‖ ≤ B := (hM₀ x hx).trans (by dsimp [B]; linarith [le_max_left M₀ (max M₁ 0)])
    exact (mul_le_mul_of_nonneg_right hχB (norm_nonneg a)).trans_lt hab
  · intro x hx
    have hd := ((hf.differentiable (by simp) x).hasFDerivAt.add
      ((hχ.differentiable (by simp) x).hasFDerivAt.smul_const a)).fderiv
    change ‖fderiv ℝ (f + fun y => χ y • a) x-fderiv ℝ f x‖ < ε
    rw [hd,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply]
    have hχB : ‖fderiv ℝ χ x‖ ≤ B := (hM₁ x hx).trans (by
      dsimp [B]; linarith [le_max_right M₀ (max M₁ 0),le_max_left M₁ 0])
    exact (mul_le_mul_of_nonneg_right hχB (norm_nonneg a)).trans_lt hab
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance injectiveScalarNormed : NormedAddCommGroup (Base →L[ℝ] ℝ) := inferInstance
local instance injectiveScalarSpace : NormedSpace ℝ (Base →L[ℝ] ℝ) := inferInstance
theorem compact_translation_immersion {f : Base → ProjectionTarget 3} {χ : Base → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    {K : Set Base} (hK : IsCompact K)
    (hI : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ x ∈ K,
      Function.Injective (fderiv ℝ (fun y => f y+χ y • a) x) := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨ε,hε,hstable⟩ := compact_injective_stability (hK.image hD)
    (by rintro L ⟨x,hx,rfl⟩; exact hI x hx)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
  let B := max M 0+1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right M 0]
  refine ⟨ε/B,div_pos hε hB,?_⟩
  intro a ha x hx
  apply hstable (fderiv ℝ f x) ⟨x,hx,rfl⟩
  have hd := ((hf.differentiable (by simp) x).hasFDerivAt.add
    ((hχ.differentiable (by simp) x).hasFDerivAt.smul_const a)).fderiv
  change ‖fderiv ℝ (f + fun y => χ y • a) x-fderiv ℝ f x‖ < ε
  rw [hd,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply]
  have hbound : ‖fderiv ℝ χ x‖ ≤ B := (hM x hx).trans (by dsimp [B]; linarith [le_max_left M 0])
  calc
    _ ≤ B*‖a‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg a)
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hB).mp ha
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem convex_injective_of_derivative_close
    {f : Base → ProjectionTarget 3} {L : Base →L[ℝ] ProjectionTarget 3}
    {K : NNReal} (hK : 0 < K) (hL : AntilipschitzWith K L)
    {S : Set Base} (hS : Convex ℝ S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hclose : ∀ x ∈ S, ‖fderiv ℝ f x-L‖ ≤ 1/(2*(K:ℝ))) :
    Set.InjOn f S := by
  intro x hx y hy he
  have hb := hS.norm_image_sub_le_of_norm_fderiv_le' hf hclose hx hy
  have hl := ZeroHomClass.bound_of_antilipschitz L hL (y-x)
  rw [he,sub_self,zero_sub,norm_neg] at hb
  have hKr : 0 < (K:ℝ) := hK
  have hnum : (K:ℝ)*(1/(2*(K:ℝ))) = 1/2 := by field_simp [ne_of_gt hKr]
  have hnorm : ‖y-x‖ ≤ (1/2)*‖y-x‖ := by
    calc
      ‖y-x‖ ≤ (K:ℝ)*‖L (y-x)‖ := hl
      _ ≤ (K:ℝ)*((1/(2*(K:ℝ)))*‖y-x‖) := mul_le_mul_of_nonneg_left hb hKr.le
      _ = (1/2)*‖y-x‖ := by rw [← mul_assoc,hnum]
  have hz : y-x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (y-x)])
  exact (sub_eq_zero.mp hz).symm
theorem exists_injective_coordinate_ball {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) {x : Base} (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ K : NNReal, 0 < K ∧ AntilipschitzWith K (fderiv ℝ f x) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall x r,
        ‖fderiv ℝ f y-fderiv ℝ f x‖ < 1/(4*(K:ℝ)) := by
  obtain ⟨K,hK,hL⟩ := (fderiv ℝ f x).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hi)
  have hp : 0 < 1/(4*(K:ℝ)) := by positivity
  have hn : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y-fderiv ℝ f x‖ < 1/(4*(K:ℝ)) :=
    by
      simpa only [dist_eq_norm] using
        (Metric.tendsto_nhds.mp (hf.continuous_fderiv (by simp)).continuousAt) _ hp
  obtain ⟨r,hr,hrn⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨K,hK,hL,r/2,half_pos hr,?_⟩
  intro y hy
  apply hrn
  exact (closedBall_subset_ball (by linarith : r/2 < r)) hy
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public structure SurfaceInjectivityPatch (f : M → ProjectionTarget 3) (p : M) where
  radius : ℝ
  radius_pos : 0 < radius
  target : closedBall (chart p p) radius ⊆ (chart p).target
  K : NNReal
  K_pos : 0 < K
  anti : AntilipschitzWith K (fderiv ℝ (f ∘ (chart p).symm) (chart p p))
  bound : ∀ y ∈ closedBall (chart p p) radius,
    ‖fderiv ℝ (f ∘ (chart p).symm) y-fderiv ℝ (f ∘ (chart p).symm) (chart p p)‖ < 1/(4*(K:ℝ))
public def SurfaceInjectivityPatch.region {f : M → ProjectionTarget 3} {p : M}
    (P : SurfaceInjectivityPatch f p) : Set M :=
  (chart p).source ∩ (chart p) ⁻¹' ball (chart p p) P.radius
omit [IsManifold planeModel ∞ M] in
lemma SurfaceInjectivityPatch.region_open {f : M → ProjectionTarget 3} {p : M}
    (P : SurfaceInjectivityPatch f p) : IsOpen P.region :=
  (chart p).isOpen_inter_preimage isOpen_ball
omit [IsManifold planeModel ∞ M] in
lemma SurfaceInjectivityPatch.mem_region {f : M → ProjectionTarget 3} {p : M}
    (P : SurfaceInjectivityPatch f p) : p ∈ P.region := by
  exact ⟨by simpa only [chart_source] using mem_chart_source Plane p,
    mem_ball_self P.radius_pos⟩
theorem exists_surface_injectivity_patch {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (p : M) (hi : Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)) :
    Nonempty (SurfaceInjectivityPatch f p) := by
  have hp : p ∈ (chart p).source := by simpa only [chart_source] using mem_chart_source Plane p
  have hxp := (chart p).map_source hp
  have hI : Function.Injective (fderiv ℝ (f ∘ (chart p).symm) (chart p p)) := by
    rw [fderiv_comp_chart_symm (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) p hxp,(chart p).left_inv hp]
    exact hi.comp ((chart_mdifferentiable p).symm.mfderiv_injective hxp)
  obtain ⟨K,hK,hL⟩ := (fderiv ℝ (f ∘ (chart p).symm) (chart p p)).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hI)
  have hF : ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target :=
    (hf.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  have hD := (hF.continuousOn_fderiv_of_isOpen (chart p).open_target (by simp)).continuousAt
    ((chart p).open_target.mem_nhds hxp)
  have hc : ∀ᶠ y in 𝓝 (chart p p),
      ‖fderiv ℝ (f ∘ (chart p).symm) y-fderiv ℝ (f ∘ (chart p).symm) (chart p p)‖ < 1/(4*(K:ℝ)) := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hD) (1/(4*(K:ℝ))) (by positivity)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((chart p).open_target.mem_nhds hxp) hc)
  refine ⟨⟨r/2,half_pos hr,?_,K,hK,hL,?_⟩⟩
  · intro y hy
    exact (hrb (closedBall_subset_ball (by linarith : r/2 < r) hy)).1
  · intro y hy
    exact (hrb (closedBall_subset_ball (by linarith : r/2 < r) hy)).2
theorem SurfaceInjectivityPatch.injective_of_close {f g : M → ProjectionTarget 3} {p : M}
    (P : SurfaceInjectivityPatch f p)
    (hg : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g)
    (hclose : ∀ y ∈ closedBall (chart p p) P.radius,
      ‖fderiv ℝ (g ∘ (chart p).symm) y-fderiv ℝ (f ∘ (chart p).symm) y‖ < 1/(4*(P.K:ℝ))) :
    InjOn g P.region := by
  have hG : ContDiffOn ℝ ∞ (g ∘ (chart p).symm) (chart p).target :=
    (hg.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  have hi : InjOn (g ∘ (chart p).symm) (closedBall (chart p p) P.radius) := by
    apply convex_injective_of_derivative_close P.K_pos P.anti (convex_closedBall _ _)
    · intro x hx
      exact (hG.contDiffAt ((chart p).open_target.mem_nhds (P.target hx))).differentiableAt (by simp)
    · intro x hx
      calc
        _ ≤ ‖fderiv ℝ (g ∘ (chart p).symm) x-fderiv ℝ (f ∘ (chart p).symm) x‖+
            ‖fderiv ℝ (f ∘ (chart p).symm) x-fderiv ℝ (f ∘ (chart p).symm) (chart p p)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1/(2*(P.K:ℝ)) := by
          have h1 := hclose x hx
          have h2 := P.bound x hx
          have hK : 0 < (P.K:ℝ) := P.K_pos
          have he : 1/(4*(P.K:ℝ))+1/(4*(P.K:ℝ)) = 1/(2*(P.K:ℝ)) := by ring
          linarith
  intro x hx y hy he
  apply (chart p).injOn hx.1 hy.1
  apply hi (ball_subset_closedBall hx.2) (ball_subset_closedBall hy.2)
  simpa only [Function.comp_apply,(chart p).left_inv hx.1,(chart p).left_inv hy.1] using he
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem finite_injectivity_cover {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {B : Set M} (hB : IsCompact B)
    (hI : ∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)) :
    ∃ (P : ∀ x : B, SurfaceInjectivityPatch f x.val) (s : Finset B),
      B ⊆ ⋃ x ∈ s, (P x).region := by
  classical
  let P : ∀ x : B, SurfaceInjectivityPatch f x.val := fun x =>
    Classical.choice (exists_surface_injectivity_patch hf x.val (hI x x.property))
  have hcover : B ⊆ ⋃ x : B, (P x).region :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(P ⟨x,hx⟩).mem_region⟩
  obtain ⟨s,hs⟩ := hB.elim_finite_subcover (fun x => (P x).region)
    (fun x => (P x).region_open) hcover
  exact ⟨P,s,hs⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M]
theorem compact_pair_avoidance_stability {f : M → ProjectionTarget 3} (hf : Continuous f)
    (χ : M → ℝ) (hχ : ∀ x, χ x ∈ Icc 0 1)
    {K : Set (M × M)} (hK : IsCompact K) (havoid : ∀ z ∈ K, f z.1 ≠ f z.2) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ z ∈ K,
      surfaceTranslation f χ a z.1 ≠ surfaceTranslation f χ a z.2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,by norm_num,by simp⟩
  have hc : Continuous (fun z : M × M => ‖f z.1-f z.2‖) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).norm
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hpos : 0 < ‖f z.1-f z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (havoid z hz))
  refine ⟨_,hpos,?_⟩
  intro a ha w hw heq
  change f w.1+χ w.1 • a = f w.2+χ w.2 • a at heq
  have hd : f w.1-f w.2 = (χ w.2-χ w.1) • a := by
    calc
      f w.1-f w.2 = (f w.1+χ w.1 • a)-(f w.2+χ w.1 • a) := by abel
      _ = (f w.2+χ w.2 • a)-(f w.2+χ w.1 • a) := by rw [heq]
      _ = (χ w.2-χ w.1) • a := by module
  have hb : |χ w.2-χ w.1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ w.1).2,(hχ w.2).1],
    by linarith [(hχ w.1).1,(hχ w.2).2]⟩
  have hnorm : ‖f w.1-f w.2‖ ≤ ‖a‖ := by
    rw [hd,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg a)).trans_eq (one_mul _)
  exact (not_lt_of_ge (hmin hw)) (hnorm.trans_lt ha)
variable [T2Space M]
theorem compact_finite_pair_avoidance_stability {f : M → ProjectionTarget 3} (hf : Continuous f)
    (χ : M → ℝ) (hχ : ∀ x, χ x ∈ Icc 0 1)
    {K : Set (M × M)} (hK : IsCompact K) {S : Set M} (hS : S.Finite)
    (havoid : ∀ z ∈ K, z.1 ∈ S ∨ z.2 ∈ S → f z.1 ≠ f z.2) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ z ∈ K,
      z.1 ∈ S ∨ z.2 ∈ S → surfaceTranslation f χ a z.1 ≠ surfaceTranslation f χ a z.2 := by
  have hclosed : IsClosed {z : M × M | z.1 ∈ S ∨ z.2 ∈ S} :=
    (hS.isClosed.preimage continuous_fst).union (hS.isClosed.preimage continuous_snd)
  obtain ⟨δ,hδ,hstable⟩ := compact_pair_avoidance_stability hf χ hχ
    (hK.inter_right hclosed) (fun z hz => havoid z hz.1 hz.2)
  exact ⟨δ,hδ,fun a ha z hz hS => hstable a ha z ⟨hz,hS⟩⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem closed_family_separator {ι : Type*} [Fintype ι]
    (A : ι → Set M) (hA : ∀ i, IsClosed (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p q : M) (hpq : p ≠ q) (hpair : ∀ i, ¬ (p ∈ A i ∧ q ∈ A i)) :
    ∃ χ : M → ℝ, ContMDiff planeModel 𝓘(ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ χ =ᶠ[𝓝 p] (fun _ => 1) ∧
      χ =ᶠ[𝓝 q] (fun _ => 0) ∧ ∀ i,
      (χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨ (χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1)) := by
  classical
  let B₀ : Set M := {q} ∪ ⋃ i, if p ∈ A i then ∅ else A i
  let B₁ : Set M := {p} ∪ ⋃ i, if p ∈ A i then A i else ∅
  have hB₀ : IsClosed B₀ := isClosed_singleton.union (isClosed_iUnion_of_finite fun i => by
    split_ifs <;> first | exact isClosed_empty | exact hA i)
  have hB₁ : IsClosed B₁ := isClosed_singleton.union (isClosed_iUnion_of_finite fun i => by
    split_ifs <;> first | exact isClosed_empty | exact hA i)
  have hBdis : Disjoint B₀ B₁ := by
    apply Set.disjoint_left.mpr
    intro x hx₀ hx₁
    rcases hx₀ with hxq | hx₀
    · have hx : x = q := mem_singleton_iff.mp hxq
      subst x
      rcases hx₁ with hqp | hx₁
      · exact hpq (mem_singleton_iff.mp hqp).symm
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx₁
        split_ifs at hi with hp
        · exact hpair i ⟨hp,hi⟩
        · exact hi
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx₀
      split_ifs at hi with hpi
      · exact hi
      rcases hx₁ with hxp | hx₁
      · exact hpi ((mem_singleton_iff.mp hxp) ▸ hi)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx₁
        split_ifs at hj with hpj
        · by_cases hij : i = j
          · subst j; exact hpi hpj
          · exact Set.disjoint_left.mp (hdis hij) hi hj
        · exact hj
  obtain ⟨χ,hχ0,hχ1,hχr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    planeModel hB₀ hB₁ hBdis (n := (⊤ : ℕ∞))
  have hpB : p ∈ B₁ := Or.inl (mem_singleton p)
  have hqB : q ∈ B₀ := Or.inl (mem_singleton q)
  refine ⟨χ,χ.contMDiff,hχr,
    hχ1.filter_mono (nhds_le_nhdsSet hpB),
    hχ0.filter_mono (nhds_le_nhdsSet hqB),?_⟩
  intro i
  by_cases hp : p ∈ A i
  · apply Or.inr
    apply hχ1.filter_mono
    apply nhdsSet_mono
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨i,by simpa [hp] using hx⟩)
  · apply Or.inl
    apply hχ0.filter_mono
    apply nhdsSet_mono
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨i,by simpa [hp] using hx⟩)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem surface_compact_representative {f : M → W}
    (hf : ContMDiff planeModel 𝓘(ℝ,W) ∞ f) (p : M)
    {K : Set M} (hK : IsCompact K) (hKp : K ⊆ (chart p).source) :
    ∃ F : Base → W, ContDiff ℝ ∞ F ∧ EqOn f (F ∘ chart p) K := by
  have hlocal : ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target :=
    (hf.comp_contMDiffOn (chart_symm_smooth p)).contDiffOn
  have hKc : IsCompact ((chart p) '' K) :=
    hK.image_of_continuousOn ((chart p).continuousOn.mono hKp)
  have hKT : (chart p) '' K ⊆ (chart p).target := by
    rintro z ⟨x,hx,rfl⟩
    exact (chart p).map_source (hKp hx)
  obtain ⟨U,hU,hKU,hUT,F,hF,hFF⟩ := CollarVelocity.compact_smooth_extension
    hKc (chart p).open_target hKT hlocal
  refine ⟨F,hF,?_⟩
  intro x hx
  change f x = F (chart p x)
  rw [hFF (hKU ⟨x,hx,rfl⟩)]
  change f x = f ((chart p).symm (chart p x))
  rw [(chart p).left_inv (hKp hx)]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem scalar_coordinate_augmentation (hdimEF : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (K : E →L[ℝ] ℝ)
    (hK : Function.Surjective K) :
    ∃ ℓ : E →L[ℝ] F, Function.Bijective (K.prod ℓ) := by
  have hdim : Module.finrank ℝ K.ker = Module.finrank ℝ F := by
    have h := K.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hK,finrank_top] at h
    simp only [Module.finrank_self] at h
    omega
  let e : K.ker ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨P,hP⟩ := K.ker.exists_isCompl
  let π : E →L[ℝ] K.ker := (K.ker.projectionOnto P hP).toContinuousLinearMap
  let ℓ : E →L[ℝ] F := e.toContinuousLinearMap.comp π
  have hzero (x : E) (hx : K x = 0) (hℓ : ℓ x = 0) : x = 0 := by
    have hmem : x ∈ K.ker := hx
    have hπ : π x = ⟨x,hmem⟩ := by
      exact Submodule.projectionOnto_apply_of_mem_left hP hmem
    have he : e (⟨x,hmem⟩ : K.ker) = e 0 := by
      simpa only [ℓ,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hπ,map_zero] using hℓ
    exact congrArg Subtype.val (e.injective he)
  have hi : Function.Injective (K.prod ℓ) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  refine ⟨ℓ,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (K.prod ℓ).toLinearMap) _).mp hi
  simpa [add_comm] using hdimEF
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem scalar_submersion_chart (hdimEF : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : E)
    (hsurj : Function.Surjective (fderiv ℝ f p)) :
    ∃ e : OpenPartialHomeomorph E (ℝ × F), p ∈ e.source ∧
      (∀ x, (e x).1 = f x) ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨ℓ,hℓ⟩ := scalar_coordinate_augmentation hdimEF (fderiv ℝ f p) hsurj
  let L := ContinuousLinearEquiv.ofBijective ((fderiv ℝ f p).prod ℓ)
    (LinearMap.ker_eq_bot.mpr hℓ.1) (LinearMap.range_eq_top.mpr hℓ.2)
  let g : E → ℝ × F := fun x => (f x,ℓ x)
  have hg : ContDiff ℝ ∞ g := hf.prodMk ℓ.contDiff
  have hd : HasFDerivAt g L.toContinuousLinearMap p :=
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk ℓ.hasFDerivAt
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W : Set E := {x | IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g x))}
  have hcont : Continuous (fun x => L.symm.toContinuousLinearMap.comp (fderiv ℝ g x)) :=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW : IsOpen W := Units.isOpen.preimage hcont
  have hpW : p ∈ W := by
    change IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g p))
    rw [hd.fderiv]
    have heq : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    rw [heq]
    exact isUnit_one
  let e := e₀.restrOpen W hW
  have he : (e : E → ℝ × F) = g := rfl
  refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),hpW⟩,
    (fun _ => rfl),?_,?_⟩
  · simpa only [he] using hg
  · intro y hy
    have hunit : IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g (e.symm y))) :=
      (e.map_target hy).2
    obtain ⟨u,hu⟩ := hunit
    let D := (ContinuousLinearEquiv.ofUnit u).trans L
    have heq : D.toContinuousLinearMap = fderiv ℝ g (e.symm y) := by
      apply ContinuousLinearMap.ext
      intro v
      change L ((u : E →L[ℝ] E) v) = _
      rw [hu]
      exact L.apply_symm_apply _
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he,heq]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G] [SFinite (volume : Measure G)]
theorem regular_coordinate_critical_local_null
    (hdim : Module.finrank ℝ E = Module.finrank ℝ H + 1)
    (hsard : ∀ (g : H → G) (V : Set H), IsOpen V → ContDiffOn ℝ ∞ g V →
      volume (g '' {x | x ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g x)}) = 0)
    {f : E → ℝ × G} (hf : ContDiff ℝ ∞ f) (p : E)
    (hn : fderiv ℝ (fun x => (f x).1) p ≠ 0) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      volume (f '' ({x | ¬ Function.Surjective (fderiv ℝ f x)} ∩ U)) = 0 := by
  have hs : Function.Surjective (fderiv ℝ (fun x => (f x).1) p) :=
    surjective_of_nonzero_of_finrank_eq_one (by simp : Module.finrank ℝ ℝ = 1)
      (show (fderiv ℝ (fun x => (f x).1) p).toLinearMap ≠ 0 from
        fun h => hn (by ext v; exact congrArg (fun L => L v) h))
  obtain ⟨e,hpe,he,hec,hei⟩ := scalar_submersion_chart hdim hf.fst p hs
  obtain ⟨r,hr,hrsub⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hpe)
  let C := {x | ¬ Function.Surjective (fderiv ℝ f x)}
  let K := C ∩ closedBall p r
  have hK : IsCompact K := (isCompact_closedBall p r).inter_left (smooth_critical_set_closed hf)
  let ψ : (ℝ × H) → ℝ × G := f ∘ e.symm
  have hψ : ContDiffOn ℝ ∞ ψ e.target := hf.comp_contDiffOn hei
  have hψfirst (z : ℝ × H) (hz : z ∈ e.target) : (ψ z).1 = z.1 := by
    change (f (e.symm z)).1 = z.1
    rw [← he,e.right_inv hz]
  have hKe : IsCompact (e '' K) := hK.image hec.continuous
  have hKeT : e '' K ⊆ e.target := by
    rintro z ⟨x,hx,rfl⟩
    exact e.map_source (hrsub hx.2)
  have hcrit (z : ℝ × H) (hz : z ∈ e '' K) :
      ¬ Function.Surjective (fderiv ℝ ψ z) := by
    rcases hz with ⟨x,hx,rfl⟩
    have hxS := hrsub hx.2
    have heinv := (hei.contDiffAt (e.open_target.mem_nhds (e.map_source hxS))).differentiableAt (by simp)
    have hd := ((hf.differentiable (by simp) (e.symm (e x))).hasFDerivAt.comp (e x) heinv.hasFDerivAt).fderiv
    rw [e.left_inv hxS] at hd
    intro hsurj
    apply hx.1
    intro y
    obtain ⟨v,hv⟩ := hsurj y
    rw [hd] at hv
    exact ⟨fderiv ℝ e.symm (e x) v,hv⟩
  have hnul : volume (ψ '' (e '' K)) = 0 :=
    split_sard_compact hsard e.open_target hψ hψfirst hKe hKeT hcrit
  have heq : ψ '' (e '' K) = f '' K := by
    rw [← image_comp]
    apply image_congr
    intro x hx
    exact congrArg f (e.left_inv (hrsub hx.2))
  rw [heq] at hnul
  refine ⟨ball p r,isOpen_ball,mem_ball_self hr,measure_mono_null (image_mono ?_) hnul⟩
  intro x hx
  exact ⟨hx.1,ball_subset_closedBall hx.2⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
theorem target_coordinate_choice (hdim : Module.finrank ℝ F = Module.finrank ℝ G + 1)
    (D : E →L[ℝ] F) (hD : D ≠ 0) :
    ∃ e : F ≃L[ℝ] (ℝ × G), (ContinuousLinearMap.fst ℝ ℝ G).comp
      (e.toContinuousLinearMap.comp D) ≠ 0 := by
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hD
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ (show D v ≠ 0 by simpa using hv)
  let L : F →L[ℝ] ℝ := ℓ.toContinuousLinearMap
  have hL : Function.Surjective L := by
    intro t
    refine ⟨t • D v,?_⟩
    change ℓ (t • D v) = t
    rw [map_smul,hℓ,smul_eq_mul,mul_one]
  obtain ⟨R,hR⟩ := scalar_coordinate_augmentation hdim L hL
  let e := ContinuousLinearEquiv.ofBijective (L.prod R)
    (LinearMap.ker_eq_bot.mpr hR.1) (LinearMap.range_eq_top.mpr hR.2)
  refine ⟨e,?_⟩
  intro hzero
  have hh := congrArg (fun A : E →L[ℝ] ℝ => A v) hzero
  change L (D v) = 0 at hh
  have hh' : L (D v) = 1 := hℓ
  linarith
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E H F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
theorem sard_dimension_step
    (hdomain : Module.finrank ℝ E = Module.finrank ℝ H + 1)
    (htarget : Module.finrank ℝ F = Module.finrank ℝ G + 1)
    (hsmall : (Module.finrank ℝ E : ℝ≥0∞)/2 < Module.finrank ℝ F)
    (hsard : ∀ (g : H → G) (V : Set H), IsOpen V → ContDiffOn ℝ ∞ g V →
      volume (g '' {x | x ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g x)}) = 0)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  let C : Set E := {x | ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}
  have hC : volume (f '' C) = 0 := by
    apply null_image_of_locally_null
    intro p hp
    obtain ⟨e,he⟩ := target_coordinate_choice htarget (fderiv ℝ f p) hp.2
    let g : E → ℝ × G := e ∘ f
    have hg : ContDiff ℝ ∞ g := e.contDiff.comp hf
    have hd (x : E) : fderiv ℝ g x = e.toContinuousLinearMap.comp (fderiv ℝ f x) :=
      (e.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    have hgp : fderiv ℝ (fun x => (g x).1) p ≠ 0 := by
      rw [fderiv.fst (hg.differentiable (by simp) p),hd]
      exact he
    obtain ⟨U,hU,hpU,hnull⟩ := regular_coordinate_critical_local_null hdomain hsard hg p hgp
    have hbad (x : E) (hx : ¬ Function.Surjective (fderiv ℝ f x)) :
        ¬ Function.Surjective (fderiv ℝ g x) := by
      intro hs
      apply hx
      intro y
      obtain ⟨v,hv⟩ := hs (e y)
      rw [hd] at hv
      exact ⟨v,e.injective hv⟩
    have him : volume (e '' (f '' (C ∩ U))) = 0 := by
      apply measure_mono_null _ hnull
      rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,⟨hbad x hx.1.1,hx.2⟩,rfl⟩
    refine ⟨U,hU,hpU,?_⟩
    let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × G)) := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure G))
      exact Measure.prod.instIsAddHaarMeasure _ _
    have hh := linear_equiv_null_image e.symm (volume : Measure (ℝ × G)) (volume : Measure F) him
    simpa only [e.symm_image_image] using hh
  have hzero := flat_first_image_null volume hf hsmall
  apply measure_mono_null (image_mono (show {x | ¬ Function.Surjective (fderiv ℝ f x)} ⊆
      {x | fderiv ℝ f x = 0} ∪ C from ?_))
  · rw [image_union]
    exact measure_union_null hzero hC
  · intro x hx
    by_cases h : fderiv ℝ f x = 0
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem three_two_critical_values_null {f : (Fin 3 → ℝ) → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  apply sard_dimension_step (H := Base) (G := ℝ) (by simp [Base]) (by simp) ?_
    (fun _ _ hV hg => scalar_surface_local_critical_values_null hV hg) hf
  simp only [Module.finrank_fin_fun,Module.finrank_prod,Module.finrank_self]
  norm_num only [Nat.cast_add,Nat.cast_one]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0)) (Or.inl (by simp))]
  norm_num
theorem three_two_local_critical_values_null {f : (Fin 3 → ℝ) → ℝ × ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 :=
  local_critical_values_null volume (fun _ hf => three_two_critical_values_null hf) hU hf
theorem pair_chart_critical_values_null {f : (Base × Base) → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  apply sard_dimension_step (H := Fin 3 → ℝ) (G := ℝ × ℝ)
    (by simp [Base]) (by simp [ProjectionTarget]) ?_
    (fun _ _ hV hg => three_two_local_critical_values_null hV hg) hf
  have hE : Module.finrank ℝ (Base × Base) = 4 := by simp [Base]
  have hF : Module.finrank ℝ (ProjectionTarget 3) = 3 := by simp [ProjectionTarget]
  rw [hE,hF]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0)) (Or.inl (by simp))]
  norm_num
theorem pair_chart_local_critical_values_null {f : (Base × Base) → ProjectionTarget 3}
    {U : Set (Base × Base)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 :=
  local_critical_values_null volume (fun _ hf => pair_chart_critical_values_null hf) hU hf
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem exists_regular_pair_translation {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (U V : Set Base) (hU : IsOpen U) (hV : IsOpen V)
    (A : Set (ProjectionTarget 3)) (hA : IsOpen A) (hAn : A.Nonempty) :
    ∃ a ∈ A, ∀ x ∈ U, ∀ y ∈ V, f x-g y = a →
      Function.Surjective (fderiv ℝ (fun z : Base × Base => f z.1-g z.2) (x,y)) := by
  let h : Base × Base → ProjectionTarget 3 := fun z => f z.1-g z.2
  let B := h '' {z | z ∈ U ×ˢ V ∧ ¬ Function.Surjective (fderiv ℝ h z)}
  have hh : ContDiff ℝ ∞ h := (hf.comp contDiff_fst).sub (hg.comp contDiff_snd)
  have hnull : volume B = 0 := pair_chart_local_critical_values_null (hU.prod hV) hh.contDiffOn
  have hae : ∀ᵐ a ∂volume, a ∉ B := by
    simp only [ae_iff,not_not]
    exact hnull
  obtain ⟨a,haA,ha⟩ := (Measure.dense_of_ae hae).inter_open_nonempty A hA hAn
  refine ⟨a,haA,?_⟩
  intro x hx y hy he
  by_contra hn
  exact ha ⟨(x,y),⟨⟨hx,hy⟩,hn⟩,he⟩
theorem exists_small_transverse_translation {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (U V : Set Base) (hU : IsOpen U) (hV : IsOpen V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧
      ∀ x ∈ U, ∀ y ∈ V, f x+a = g y →
        Function.Surjective (fderiv ℝ (fun z : Base × Base => f z.1-g z.2) (x,y)) := by
  obtain ⟨a,ha,hreg⟩ := exists_regular_pair_translation hf hg U V hU hV
    (Metric.ball 0 ε) Metric.isOpen_ball ⟨0,Metric.mem_ball_self hε⟩
  refine ⟨-a,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using ha
  · intro x hx y hy he
    apply hreg x hx y hy
    apply sub_eq_iff_eq_add.mpr
    calc
      f x = (f x + -a) + a := by abel
      _ = g y + a := by rw [he]
      _ = a + g y := add_comm _ _
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_pair_patch_translation (p q : M)
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    {F G : Base → ProjectionTarget 3} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUp : U ⊆ (chart p).source) (hVq : V ⊆ (chart q).source)
    (heF : EqOn f (F ∘ chart p) U) (heG : EqOn f (G ∘ chart q) V)
    (hχU : EqOn χ 1 U) (hχV : EqOn χ 0 V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧ ∀ x ∈ U, ∀ y ∈ V,
      surfaceTranslation f χ a x = surfaceTranslation f χ a y →
      Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) x y) := by
  obtain ⟨a,ha,hreg⟩ := exists_small_transverse_translation hF hG
    ((chart p) '' U) ((chart q) '' V)
    ((chart p).isOpen_image_of_subset_source hU hUp)
    ((chart q).isOpen_image_of_subset_source hV hVq) hε
  refine ⟨a,ha,?_⟩
  intro x hx y hy hxy
  have he₁ : surfaceTranslation f χ a =ᶠ[𝓝 x] (fun z => F z+a) ∘ chart p := by
    filter_upwards [hU.mem_nhds hx] with z hz
    simp only [surfaceTranslation,hχU hz,Pi.one_apply,one_smul,Function.comp_apply,heF hz]
  have he₂ : surfaceTranslation f χ a =ᶠ[𝓝 y] G ∘ chart q := by
    filter_upwards [hV.mem_nhds hy] with z hz
    simp only [surfaceTranslation,hχV hz,Pi.zero_apply,zero_smul,add_zero,heG hz]
  apply (surface_pair_coordinate_regular_iff p q (hUp hx) (hVq hy)
    (hF.add contDiff_const) hG he₁ he₂).mpr
  have hval : F (chart p x)+a = G (chart q y) := by
    exact he₁.self_of_nhds.symm.trans (hxy.trans he₂.self_of_nhds)
  have ht := hreg (chart p x) ⟨x,hx,rfl⟩ (chart q y) ⟨y,hy,rfl⟩ hval
  have heq : (fun z : Base × Base => (F z.1+a)-G z.2) =
      (fun z : Base × Base => (F z.1-G z.2)+a) := by
    funext z
    abel
  change Function.Surjective (fderiv ℝ (fun z : Base × Base => (F z.1+a)-G z.2) _)
  rw [heq,fderiv_add_const]
  exact ht
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
public structure SurfacePairTranslationPatch (p q : M) where
  χ : M → ℝ
  smooth : ContMDiff planeModel 𝓘(ℝ) ∞ χ
  bounds : ∀ x, χ x ∈ Icc 0 1
  U : Set M
  V : Set M
  openU : IsOpen U
  openV : IsOpen V
  memU : p ∈ U
  memV : q ∈ V
  sourceU : closure U ⊆ (chart p).source
  sourceV : closure V ⊆ (chart q).source
  oneOn : EqOn χ 1 U
  zeroOn : EqOn χ 0 V
theorem exists_fixed_surface_pair_patch {ι : Type*} [Fintype ι]
    (A : ι → Set M) (hA : ∀ i, IsClosed (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p q : M) (hpq : p ≠ q) (hpair : ∀ i, ¬ (p ∈ A i ∧ q ∈ A i)) :
    ∃ P : SurfacePairTranslationPatch p q, ∀ i,
      (P.χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨ (P.χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1)) := by
  obtain ⟨χ,hχ,hχbounds,hpχ,hqχ,hAχ⟩ := closed_family_separator A hA hdis p q hpq hpair
  obtain ⟨Wp,hχWp,hWp,hpWp⟩ := _root_.mem_nhds_iff.mp hpχ
  obtain ⟨Wq,hχWq,hWq,hqWq⟩ := _root_.mem_nhds_iff.mp hqχ
  have hpS : p ∈ (chart p).source := by simpa only [chart_source] using mem_chart_source Plane p
  have hqS : q ∈ (chart q).source := by simpa only [chart_source] using mem_chart_source Plane q
  have hpO : ({p} : Set M) ⊆ Wp ∩ (chart p).source := singleton_subset_iff.mpr ⟨hpWp,hpS⟩
  have hqO : ({q} : Set M) ⊆ Wq ∩ (chart q).source := singleton_subset_iff.mpr ⟨hqWq,hqS⟩
  obtain ⟨U,hU,hpU,hclU⟩ := (isCompact_singleton (x := p)).exists_isOpen_closure_subset
    ((hWp.inter (chart p).open_source).mem_nhdsSet.mpr hpO)
  obtain ⟨V,hV,hqV,hclV⟩ := (isCompact_singleton (x := q)).exists_isOpen_closure_subset
    ((hWq.inter (chart q).open_source).mem_nhdsSet.mpr hqO)
  refine ⟨{
    χ := χ
    smooth := hχ
    bounds := hχbounds
    U := U
    V := V
    openU := hU
    openV := hV
    memU := hpU (mem_singleton p)
    memV := hqV (mem_singleton q)
    sourceU := fun x hx => (hclU hx).2
    sourceV := fun x hx => (hclV hx).2
    oneOn := fun x hx => hχWp ((hclU (subset_closure hx)).1)
    zeroOn := fun x hx => hχWq ((hclV (subset_closure hx)).1)
  },hAχ⟩
namespace SurfacePairTranslationPatch
omit [T2Space M] in
theorem regularize {p q : M} (P : SurfacePairTranslationPatch p q)
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧ ∀ x ∈ P.U, ∀ y ∈ P.V,
      surfaceTranslation f P.χ a x = surfaceTranslation f P.χ a y →
      Function.Surjective (surfacePairDerivative (surfaceTranslation f P.χ a) x y) := by
  obtain ⟨F,hF,heF⟩ := surface_compact_representative hf p isClosed_closure.isCompact P.sourceU
  obtain ⟨G,hG,heG⟩ := surface_compact_representative hf q isClosed_closure.isCompact P.sourceV
  exact surface_pair_patch_translation p q hF hG P.openU P.openV
    (fun x hx => P.sourceU (subset_closure hx)) (fun y hy => P.sourceV (subset_closure hy))
    (heF.mono subset_closure) (heG.mono subset_closure) P.oneOn P.zeroOn hε
end SurfacePairTranslationPatch
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M]
public def FrozenTranslationGerms (A : ι → Set M) (f g : M → ProjectionTarget 3) : Prop :=
  ∀ i, ∃ c : ProjectionTarget 3, g =ᶠ[𝓝ˢ (A i)] (fun x => f x+c)
lemma frozenTranslationGerms_refl (A : ι → Set M) (f : M → ProjectionTarget 3) :
    FrozenTranslationGerms A f f := by
  intro i
  exact ⟨0,Filter.Eventually.of_forall fun _ => (add_zero _).symm⟩
lemma FrozenTranslationGerms.trans {A : ι → Set M} {f g h : M → ProjectionTarget 3}
    (hfg : FrozenTranslationGerms A f g) (hgh : FrozenTranslationGerms A g h) :
    FrozenTranslationGerms A f h := by
  intro i
  obtain ⟨a,ha⟩ := hfg i
  obtain ⟨b,hb⟩ := hgh i
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with x hax hbx
  rw [hbx,hax,add_assoc]
lemma frozenTranslationGerms_translate {A : ι → Set M} {χ : M → ℝ}
    (hχ : ∀ i, (χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨ (χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1)))
    (f : M → ProjectionTarget 3) (a : ProjectionTarget 3) :
    FrozenTranslationGerms A f (surfaceTranslation f χ a) := by
  intro i
  rcases hχ i with h0 | h1
  · refine ⟨0,?_⟩
    filter_upwards [h0] with x hx
    simp only [surfaceTranslation,hx,zero_smul]
  · refine ⟨a,?_⟩
    filter_upwards [h1] with x hx
    simp only [surfaceTranslation,hx,one_smul]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma mfderiv_eq_of_translation_germ {f g : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {x : M} {a : ProjectionTarget 3} (he : g =ᶠ[𝓝 x] (fun y => f y+a)) :
    mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x =
      mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x := by
  rw [he.mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (f + fun _ => a) x) v = _
  rw [mfderiv_add ((hf x).mdifferentiableAt (by simp)) mdifferentiableAt_const,mfderiv_const]
  change (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x) v+0 = _
  exact add_zero _
lemma FrozenTranslationGerms.mfderiv_eq {A : ι → Set M} {f g : M → ProjectionTarget 3}
    (h : FrozenTranslationGerms A f g)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (i : ι) {x : M} (hx : x ∈ A i) :
    mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x =
      mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x := by
  obtain ⟨a,ha⟩ := h i
  exact mfderiv_eq_of_translation_germ hf (ha.filter_mono (nhds_le_nhdsSet hx))
theorem frozen_immersion_equivalence {A : ι → Set M} {B : Set M}
    (hcover : B ∪ ⋃ i, A i = univ) {f g : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (h : FrozenTranslationGerms A f g)
    (hIf : ∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x))
    (hIg : ∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x)) :
    ∀ x, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x) ↔
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x) := by
  intro x
  have hx : x ∈ B ∪ ⋃ i, A i := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact iff_of_true (hIg x hx) (hIf x hx)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [h.mfderiv_eq hf i hi]
    exact Iff.rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem surface_pair_local_regularization
    {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (S : Finset M) (p q : M) (hpq : p ≠ q) :
    ∃ (χ : M → ℝ) (U V : Set M),
      ContMDiff planeModel 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ S, (χ =ᶠ[𝓝 x] (fun _ => 0)) ∨ (χ =ᶠ[𝓝 x] (fun _ => 1))) ∧
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ q ∈ V ∧
      ∀ ε > 0, ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧
        ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ (surfaceTranslation f χ a) ∧
        (∀ x, ‖surfaceTranslation f χ a x-f x‖ < ε) ∧
        (∀ x ∈ S, mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (surfaceTranslation f χ a) x =
          mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x) ∧
        ∀ x ∈ U, ∀ y ∈ V, surfaceTranslation f χ a x = surfaceTranslation f χ a y →
          Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) x y) := by
  obtain ⟨χ,hχ,hχbound,hχp,hχq,hχS⟩ := finite_germ_separator S p q hpq
  obtain ⟨Up,F,hUp,hpUp,hUps,hF,heF⟩ := surface_chart_representative hf p
  obtain ⟨Vq,G,hVq,hqVq,hVqs,hG,heG⟩ := surface_chart_representative hf q
  obtain ⟨Wp,hχWp,hWp,hpWp⟩ := _root_.mem_nhds_iff.mp hχp
  obtain ⟨Wq,hχWq,hWq,hqWq⟩ := _root_.mem_nhds_iff.mp hχq
  let U := Up ∩ Wp
  let V := Vq ∩ Wq
  have hU : IsOpen U := hUp.inter hWp
  have hV : IsOpen V := hVq.inter hWq
  refine ⟨χ,U,V,hχ,hχbound,hχS,hU,⟨hpUp,hpWp⟩,hV,⟨hqVq,hqWq⟩,?_⟩
  intro ε hε
  obtain ⟨a,ha,hreg⟩ := surface_pair_patch_translation p q hF hG hU hV
    (fun x hx => hUps hx.1) (fun x hx => hVqs hx.1)
    (heF.mono inter_subset_left) (heG.mono inter_subset_left)
    (fun x hx => hχWp hx.2) (fun x hx => hχWq hx.2) hε
  refine ⟨a,ha,surfaceTranslation_smooth hf hχ a,?_,?_,hreg⟩
  · intro x
    change ‖f x+χ x • a-f x‖ < ε
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχbound x).1]
    exact (mul_le_mul_of_nonneg_right (hχbound x).2 (norm_nonneg a)).trans_lt (by simpa using ha)
  · intro x hx
    rcases hχS x hx with h0 | h1
    · exact surfaceTranslation_mfderiv hf h0 a
    · exact surfaceTranslation_mfderiv hf h1 a
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def regularSurfacePairs (f : M → ProjectionTarget 3) : Set (M × M) :=
  {z | f z.1 ≠ f z.2 ∨ Function.Surjective (surfacePairDerivative f z.1 z.2)}
theorem regularSurfacePairs_open {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    IsOpen (regularSurfacePairs f) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with hz | hz
  · have ho : IsOpen {w : M × M | f w.1 ≠ f w.2} :=
      (isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)).isOpen_compl
    exact mem_of_superset (ho.mem_nhds hz) fun w hw => Or.inl hw
  · obtain ⟨U,F,hU,hzU,hUs,hF,heF⟩ := surface_chart_representative hf z.1
    obtain ⟨V,G,hV,hzV,hVs,hG,heG⟩ := surface_chart_representative hf z.2
    let H : Base × Base → ProjectionTarget 3 := fun w => F w.1-G w.2
    have hH : ContDiff ℝ ∞ H := (hF.comp contDiff_fst).sub (hG.comp contDiff_snd)
    have hsurj : Function.Surjective (fderiv ℝ H (chart z.1 z.1,chart z.2 z.2)) :=
      (surface_pair_coordinate_regular_iff z.1 z.2 (hUs hzU) (hVs hzV) hF hG
        (heF.eventuallyEq_of_mem (hU.mem_nhds hzU))
        (heG.eventuallyEq_of_mem (hV.mem_nhds hzV))).mp hz
    have hc : ContinuousAt (fun w : M × M => (chart z.1 w.1,chart z.2 w.2)) z :=
      ((chart z.1).continuousAt (hUs hzU)).comp continuousAt_fst |>.prodMk
        (((chart z.2).continuousAt (hVs hzV)).comp continuousAt_snd)
    have hn : ∀ᶠ w : M × M in 𝓝 z,
        Function.Surjective (fderiv ℝ H (chart z.1 w.1,chart z.2 w.2)) :=
      hc.eventually (((surjective_clm_open).preimage
        (hH.continuous_fderiv (by simp))).mem_nhds hsurj)
    filter_upwards [(hU.prod hV).mem_nhds ⟨hzU,hzV⟩,hn] with w hw hs
    right
    exact (surface_pair_coordinate_regular_iff z.1 z.2 (hUs hw.1) (hVs hw.2) hF hG
      (heF.eventuallyEq_of_mem (hU.mem_nhds hw.1))
      (heG.eventuallyEq_of_mem (hV.mem_nhds hw.2))).mpr hs
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] [ChartedSpace Plane M] in
lemma FrozenTranslationGerms.coincidence_iff {A : ι → Set M} {f g : M → ProjectionTarget 3}
    (h : FrozenTranslationGerms A f g) (i : ι) {x y : M} (hx : x ∈ A i) (hy : y ∈ A i) :
    g x = g y ↔ f x = f y := by
  obtain ⟨a,ha⟩ := h i
  have hxg := (ha.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hyg := (ha.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
  change g x = f x+a at hxg
  change g y = f y+a at hyg
  rw [hxg,hyg,add_left_inj]
omit [IsManifold planeModel ∞ M] in
lemma FrozenTranslationGerms.pairDerivative_eq {A : ι → Set M} {f g : M → ProjectionTarget 3}
    (h : FrozenTranslationGerms A f g)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (i : ι) {x y : M} (hx : x ∈ A i) (hy : y ∈ A i) :
    surfacePairDerivative g x y = surfacePairDerivative f x y := by
  unfold surfacePairDerivative
  rw [h.mfderiv_eq hf i hx,h.mfderiv_eq hf i hy]
  rfl
omit [IsManifold planeModel ∞ M] in
lemma FrozenTranslationGerms.regular_pair {A : ι → Set M} {f g : M → ProjectionTarget 3}
    (h : FrozenTranslationGerms A f g)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (i : ι) {x y : M} (hx : x ∈ A i) (hy : y ∈ A i)
    (hreg : (x,y) ∈ regularSurfacePairs f) : (x,y) ∈ regularSurfacePairs g := by
  rcases hreg with hreg | hreg
  · exact Or.inl fun hxy => hreg ((h.coincidence_iff i hx hy).mp hxy)
  · exact Or.inr (by rwa [h.pairDerivative_eq hf i hx hy])
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_chart_pair_stability (p q : M)
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    {F G : Base → ProjectionTarget 3} {ρ σ : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hρ : ContDiff ℝ ∞ ρ) (hσ : ContDiff ℝ ∞ σ)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUp : U ⊆ (chart p).source) (hVq : V ⊆ (chart q).source)
    (heF : EqOn f (F ∘ chart p) U) (heG : EqOn f (G ∘ chart q) V)
    (heρ : EqOn χ (ρ ∘ chart p) U) (heσ : EqOn χ (σ ∘ chart q) V)
    {K : Set (M × M)} (hK : IsCompact K) (hKU : K ⊆ U ×ˢ V)
    (hreg : ∀ z ∈ K, f z.1 = f z.2 → Function.Surjective (surfacePairDerivative f z.1 z.2)) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ z ∈ K,
      surfaceTranslation f χ a z.1 = surfaceTranslation f χ a z.2 →
      Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) z.1 z.2) := by
  let κ : M × M → Base × Base := fun z => (chart p z.1,chart q z.2)
  let D : Base × Base → ProjectionTarget 3 := fun z => F z.1-G z.2
  let c : Base × Base → ℝ := fun z => ρ z.1-σ z.2
  have hDc : ContDiff ℝ ∞ D := (hF.comp contDiff_fst).sub (hG.comp contDiff_snd)
  have hcc : ContDiff ℝ ∞ c := (hρ.comp contDiff_fst).sub (hσ.comp contDiff_snd)
  have hκ : ContinuousOn κ K := by
    intro z hz
    exact (((chart p).continuousAt (hUp (hKU hz).1)).comp continuous_fst.continuousAt).prodMk
      (((chart q).continuousAt (hVq (hKU hz).2)).comp continuous_snd.continuousAt) |>.continuousWithinAt
  have hKc : IsCompact (κ '' K) := hK.image_of_continuousOn hκ
  have hregc : ∀ w ∈ κ '' K, D w = 0 → Function.Surjective (fderiv ℝ D w) := by
    rintro w ⟨z,hz,rfl⟩ hw
    have hzU := (hKU hz).1
    have hzV := (hKU hz).2
    have hv : f z.1 = f z.2 := by
      rw [heF hzU,heG hzV]
      exact sub_eq_zero.mp hw
    exact (surface_pair_coordinate_regular_iff p q (hUp hzU) (hVq hzV) hF hG
      (heF.eventuallyEq_of_mem (hU.mem_nhds hzU))
      (heG.eventuallyEq_of_mem (hV.mem_nhds hzV))).mp (hreg z hz hv)
  obtain ⟨δ,hδ,hstable⟩ := compact_translation_stability hDc hcc hKc hregc
  refine ⟨δ,hδ,?_⟩
  intro a ha z hz hval
  have hzU := (hKU hz).1
  have hzV := (hKU hz).2
  apply (surface_pair_translation_coordinate_iff p q (hUp hzU) (hVq hzV) hF hG hρ hσ
    (heF.eventuallyEq_of_mem (hU.mem_nhds hzU))
    (heG.eventuallyEq_of_mem (hV.mem_nhds hzV))
    (heρ.eventuallyEq_of_mem (hU.mem_nhds hzU))
    (heσ.eventuallyEq_of_mem (hV.mem_nhds hzV)) a).mpr
  apply hstable a ha (κ z) ⟨z,hz,rfl⟩
  change (F (chart p z.1)-G (chart q z.2))+(ρ (chart p z.1)-σ (chart q z.2)) • a = 0
  have hf1 := heF hzU
  have hf2 := heG hzV
  have hχ1 := heρ hzU
  have hχ2 := heσ hzV
  change f z.1+χ z.1 • a = f z.2+χ z.2 • a at hval
  rw [hf1,hf2,hχ1,hχ2] at hval
  rw [sub_smul]
  calc
    _ = (F (chart p z.1)+ρ (chart p z.1) • a)-
      (G (chart q z.2)+σ (chart q z.2) • a) := by abel
    _ = 0 := sub_eq_zero.mpr hval
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem compact_surface_pair_stability
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    {K : Set (M × M)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, f z.1 = f z.2 → Function.Surjective (surfacePairDerivative f z.1 z.2)) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ z ∈ K,
      surfaceTranslation f χ a z.1 = surfaceTranslation f χ a z.2 →
      Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) z.1 z.2) := by
  classical
  have hlocal (z : K) : ∃ (W : Set (M × M)) (δ : ℝ), IsOpen W ∧ (z : M × M) ∈ W ∧
      0 < δ ∧ ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ w ∈ K ∩ W,
      surfaceTranslation f χ a w.1 = surfaceTranslation f χ a w.2 →
      Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) w.1 w.2) := by
    obtain ⟨U₁,F,hU₁,hxU₁,hU₁s,hF,heF⟩ := surface_chart_representative hf z.val.1
    obtain ⟨U₂,ρ,hU₂,hxU₂,hU₂s,hρ,heρ⟩ := scalar_surface_chart_representative hχ z.val.1
    obtain ⟨V₁,G,hV₁,hyV₁,hV₁s,hG,heG⟩ := surface_chart_representative hf z.val.2
    obtain ⟨V₂,σ,hV₂,hyV₂,hV₂s,hσ,heσ⟩ := scalar_surface_chart_representative hχ z.val.2
    let U := U₁ ∩ U₂
    let V := V₁ ∩ V₂
    have hU : IsOpen U := hU₁.inter hU₂
    have hV : IsOpen V := hV₁.inter hV₂
    obtain ⟨T,hT,hzT,hTUV⟩ := exists_compact_subset (hU.prod hV) ⟨⟨hxU₁,hxU₂⟩,hyV₁,hyV₂⟩
    have hKT : IsCompact (K ∩ T) := hK.inter hT
    obtain ⟨δ,hδ,hδreg⟩ := surface_chart_pair_stability z.val.1 z.val.2 hF hG hρ hσ hU hV
      (fun x hx => hU₁s hx.1) (fun x hx => hV₁s hx.1)
      (heF.mono inter_subset_left) (heG.mono inter_subset_left)
      (heρ.mono inter_subset_right) (heσ.mono inter_subset_right)
      hKT (fun _ hx => hTUV hx.2) (fun w hw => hreg w hw.1)
    refine ⟨interior T,δ,isOpen_interior,hzT,hδ,?_⟩
    intro a ha w hw
    exact hδreg a ha w ⟨hw.1,interior_subset hw.2⟩
  choose W δ hW hzW hδ hδreg using hlocal
  have hcover : K ⊆ ⋃ z : K, W z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hzW ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover W hW hcover
  have hsmall : ∃ ε > 0, ∀ i ∈ s, ε ≤ δ i := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε,hε,hεs⟩ := ih
      refine ⟨min ε (δ i),lt_min hε (hδ i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hj)
  obtain ⟨ε,hε,hεs⟩ := hsmall
  refine ⟨ε,hε,?_⟩
  intro a ha z hz
  obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs hz)
  exact hδreg i a (ha.trans_le (hεs i hi)) z ⟨hz,hzi⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def cleanSurfacePairs (f : M → ProjectionTarget 3) (S : Set M) : Set (M × M) :=
  regularSurfacePairs f ∩ {z | f z.1 ≠ f z.2 ∨ (z.1 ∉ S ∧ z.2 ∉ S)}
lemma mem_cleanSurfacePairs {f : M → ProjectionTarget 3} {S : Set M} {z : M × M} :
    z ∈ cleanSurfacePairs f S ↔
      (f z.1 = f z.2 → z.1 ∉ S ∧ z.2 ∉ S ∧ Function.Surjective (surfacePairDerivative f z.1 z.2)) := by
  constructor
  · rintro ⟨hr,ha⟩ he
    exact ⟨(ha.resolve_left (not_not.mpr he)).1,(ha.resolve_left (not_not.mpr he)).2,
      hr.resolve_left (not_not.mpr he)⟩
  · intro h
    by_cases he : f z.1 = f z.2
    · have hh := h he
      exact ⟨Or.inr hh.2.2,Or.inr ⟨hh.1,hh.2.1⟩⟩
    · exact ⟨Or.inl he,Or.inl he⟩
variable [IsManifold planeModel ∞ M] [T2Space M]
theorem cleanSurfacePairs_open {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) {S : Set M} (hS : S.Finite) :
    IsOpen (cleanSurfacePairs f S) := by
  have he : IsOpen {z : M × M | f z.1 ≠ f z.2} :=
    (isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)).isOpen_compl
  have hs : IsOpen {z : M × M | z.1 ∉ S ∧ z.2 ∉ S} :=
    (hS.isClosed.isOpen_compl.preimage continuous_fst).inter
      (hS.isClosed.isOpen_compl.preimage continuous_snd)
  exact (regularSurfacePairs_open hf).inter (he.union hs)
variable [CompactSpace M]
theorem compact_clean_pair_stability {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {χ : M → ℝ} (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ) (hb : ∀ x, χ x ∈ Icc 0 1)
    {K : Set (M × M)} (hK : IsCompact K) {S : Set M} (hS : S.Finite)
    (hclean : K ⊆ cleanSurfacePairs f S) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → K ⊆ cleanSurfacePairs (surfaceTranslation f χ a) S := by
  have hr : ∀ z ∈ K, f z.1 = f z.2 → Function.Surjective (surfacePairDerivative f z.1 z.2) :=
    fun z hz he => ((mem_cleanSurfacePairs.mp (hclean hz)) he).2.2
  have ha : ∀ z ∈ K, z.1 ∈ S ∨ z.2 ∈ S → f z.1 ≠ f z.2 := by
    intro z hz hS he
    have hh := (mem_cleanSurfacePairs.mp (hclean hz)) he
    rcases hS with h | h
    · exact hh.1 h
    · exact hh.2.1 h
  obtain ⟨δ,hδ,hδr⟩ := compact_surface_pair_stability hf hχ hK hr
  obtain ⟨η,hη,hηa⟩ := compact_finite_pair_avoidance_stability hf.continuous χ hb hK hS ha
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro a ha z hz
  apply mem_cleanSurfacePairs.mpr
  intro he
  have hn : ¬ (z.1 ∈ S ∨ z.2 ∈ S) :=
    fun h => hηa a (ha.trans_le (min_le_right _ _)) z hz h he
  exact ⟨(not_or.mp hn).1,(not_or.mp hn).2,hδr a (ha.trans_le (min_le_left _ _)) z hz he⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma FrozenTranslationGerms.clean_pair {A : ι → Set M} {f g : M → ProjectionTarget 3}
    (h : FrozenTranslationGerms A f g)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (S : Set M) (i : ι) {x y : M} (hx : x ∈ A i) (hy : y ∈ A i)
    (hclean : (x,y) ∈ cleanSurfacePairs f S) : (x,y) ∈ cleanSurfacePairs g S := by
  apply mem_cleanSurfacePairs.mpr
  intro heq
  have hh := (mem_cleanSurfacePairs.mp hclean) ((h.coincidence_iff i hx hy).mp heq)
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [h.pairDerivative_eq hf i hx hy]
  exact hh.2.2
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem finite_pair_patch_cover {ι : Type*} [Fintype ι]
    (A : ι → Set M) (hA : ∀ i, IsClosed (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {K : Set (M × M)} (hK : IsCompact K)
    (hne : ∀ z ∈ K, z.1 ≠ z.2)
    (hout : ∀ z ∈ K, ∀ i, ¬ (z.1 ∈ A i ∧ z.2 ∈ A i)) :
    ∃ (P : ∀ z : K, SurfacePairTranslationPatch z.val.1 z.val.2)
      (T : K → Set (M × M)) (s : Finset K),
      (∀ z, IsCompact (T z) ∧ T z ⊆ K ∩ ((P z).U ×ˢ (P z).V)) ∧
      (K ⊆ ⋃ z ∈ s, T z) ∧ ∀ z i,
        ((P z).χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨ ((P z).χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1)) := by
  classical
  have hex (z : K) : ∃ (P : SurfacePairTranslationPatch z.val.1 z.val.2)
      (T : Set (M × M)), IsCompact T ∧ z.val ∈ interior T ∧
      T ⊆ P.U ×ˢ P.V ∧ ∀ i,
      (P.χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨ (P.χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1)) := by
    obtain ⟨P,hP⟩ := exists_fixed_surface_pair_patch A hA hdis z.val.1 z.val.2
      (hne z z.property) (hout z z.property)
    obtain ⟨T,hT,hzT,hTP⟩ := exists_compact_subset (P.openU.prod P.openV) ⟨P.memU,P.memV⟩
    exact ⟨P,T,hT,hzT,hTP,hP⟩
  choose P T hT hzT hTP hP using hex
  have hcover : K ⊆ ⋃ z : K, interior (T z) :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hzT ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun z => interior (T z)) (fun _ => isOpen_interior) hcover
  refine ⟨P,fun z => K ∩ T z,s,?_,?_,hP⟩
  · intro z
    exact ⟨hK.inter (hT z),fun w hw => ⟨hw.1,hTP z hw.2⟩⟩
  · intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion₂.mpr ⟨i,hi,hz,interior_subset hzi⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] [Fintype ι]
theorem unclean_pair_patch_cover
    (A : ι → Set M) (hA : ∀ i, IsClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {K : Set (M × M)} (hK : IsCompact K) (hne : ∀ z ∈ K, z.1 ≠ z.2)
    (S : Set M) (hS : S.Finite)
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hAreg : ∀ z ∈ K, (∃ i, z.1 ∈ A i ∧ z.2 ∈ A i) → z ∈ cleanSurfacePairs f S) :
    let D := K \ cleanSurfacePairs f S
    ∃ (P : ∀ z : D, SurfacePairTranslationPatch z.val.1 z.val.2)
      (T : D → Set (M × M)) (s : Finset D) (J : Set (M × M)),
      (∀ z, IsCompact (T z) ∧ T z ⊆ (P z).U ×ˢ (P z).V) ∧
      (∀ z i, ((P z).χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨
        ((P z).χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1))) ∧
      IsCompact J ∧ J ⊆ cleanSurfacePairs f S ∧ K ⊆ J ∪ ⋃ z ∈ s, T z := by
  classical
  dsimp only
  let D := K \ cleanSurfacePairs f S
  have hD : IsCompact D := hK.diff (cleanSurfacePairs_open hf hS)
  have hex (z : D) : ∃ (P : SurfacePairTranslationPatch z.val.1 z.val.2)
      (T : Set (M × M)), IsCompact T ∧ z.val ∈ interior T ∧
      T ⊆ P.U ×ˢ P.V ∧ ∀ i,
      (P.χ =ᶠ[𝓝ˢ (A i)] (fun _ => 0)) ∨ (P.χ =ᶠ[𝓝ˢ (A i)] (fun _ => 1)) := by
    have hout : ∀ i, ¬ (z.val.1 ∈ A i ∧ z.val.2 ∈ A i) := by
      intro i hi
      exact z.property.2 (hAreg z z.property.1 ⟨i,hi⟩)
    obtain ⟨P,hP⟩ := exists_fixed_surface_pair_patch A hA hdis z.val.1 z.val.2
      (hne z z.property.1) hout
    obtain ⟨T,hT,hzT,hTP⟩ := exists_compact_subset (P.openU.prod P.openV) ⟨P.memU,P.memV⟩
    exact ⟨P,T,hT,hzT,hTP,hP⟩
  choose P T hT hzT hTP hP using hex
  have hcover : D ⊆ ⋃ z : D, interior (T z) :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hzT ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover (fun z => interior (T z)) (fun _ => isOpen_interior) hcover
  let J := K \ ⋃ z ∈ s, interior (T z)
  have hJ : IsCompact J := hK.diff (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)
  have hJgood : J ⊆ cleanSurfacePairs f S := by
    intro z hz
    by_contra hbad
    exact hz.2 (hs ⟨hz.1,hbad⟩)
  refine ⟨P,T,s,J,fun z => ⟨hT z,hTP z⟩,hP,hJ,hJgood,?_⟩
  intro z hz
  by_cases hu : z ∈ ⋃ i ∈ s, interior (T i)
  · obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hu
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,interior_subset hzi⟩)
  · exact Or.inl ⟨hz,hu⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [Fintype ι]
public def ChartDerivativeClose (p : ι → M) (S : ι → Set Base)
    (f g : M → ProjectionTarget 3) (ε : ℝ) : Prop :=
  ∀ i x, x ∈ S i → ‖fderiv ℝ (g ∘ (chart (p i)).symm) x-
    fderiv ℝ (f ∘ (chart (p i)).symm) x‖ < ε
theorem finite_chart_translation_bound
    (p : ι → M) (S : ι → Set Base) (hS : ∀ i, IsCompact (S i))
    (hST : ∀ i, S i ⊆ (chart (p i)).target) {χ : M → ℝ}
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {f : M → ProjectionTarget 3},
      ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f →
      ∀ a : ProjectionTarget 3, ‖a‖ < δ →
      ChartDerivativeClose p S f (surfaceTranslation f χ a) ε := by
  classical
  choose δ hδ hb using fun i => compact_chart_translation_bound (p i) hχ (hS i) (hST i) hε
  have hsmall (s : Finset ι) : ∃ η > 0, ∀ i ∈ s, η ≤ δ i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨η,hη,he⟩ := ih
      refine ⟨min η (δ i),lt_min hη (hδ i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (he j hj)
  obtain ⟨η,hη,he⟩ := hsmall Finset.univ
  exact ⟨η,hη,fun hf a ha i x hx => hb i hf a (ha.trans_le (he i (Finset.mem_univ i))) x hx⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem compact_surface_immersion_stability
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K)
    (hI : ∀ x ∈ K, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)) :
    ∃ δ > 0, ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ x ∈ K,
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (surfaceTranslation f χ a) x) := by
  classical
  have hlocal (z : K) : ∃ (V : Set M) (δ : ℝ), IsOpen V ∧ (z : M) ∈ V ∧
      0 < δ ∧ ∀ a : ProjectionTarget 3, ‖a‖ < δ → ∀ x ∈ K ∩ V,
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (surfaceTranslation f χ a) x) := by
    obtain ⟨U₁,F,hU₁,hzU₁,hU₁s,hF,heF⟩ := surface_chart_representative hf z.val
    obtain ⟨U₂,ρ,hU₂,hzU₂,hU₂s,hρ,heρ⟩ := scalar_surface_chart_representative hχ z.val
    let U := U₁ ∩ U₂
    have hU : IsOpen U := hU₁.inter hU₂
    obtain ⟨T,hT,hzT,hTU⟩ := exists_compact_subset hU ⟨hzU₁,hzU₂⟩
    have hKT : IsCompact (K ∩ T) := hK.inter hT
    have hs : K ∩ T ⊆ (chart z.val).source := fun x hx => hU₁s (hTU hx.2).1
    have hKc : IsCompact ((chart z.val) '' (K ∩ T)) :=
      hKT.image_of_continuousOn ((chart z.val).continuousOn.mono hs)
    have hIc : ∀ y ∈ (chart z.val) '' (K ∩ T), Function.Injective (fderiv ℝ F y) := by
      rintro y ⟨x,hx,rfl⟩
      exact (chart_germ_immersion_iff z.val (hs hx) hF
        (heF.eventuallyEq_of_mem (hU₁.mem_nhds (hTU hx.2).1))).mp (hI x hx.1)
    obtain ⟨δ,hδ,hstable⟩ := compact_translation_immersion hF hρ hKc hIc
    refine ⟨interior T,δ,isOpen_interior,hzT,hδ,?_⟩
    intro a ha x hx
    have hxT := interior_subset hx.2
    have hxU := hTU hxT
    apply (chart_germ_immersion_iff z.val (hU₁s hxU.1) (hF.add (hρ.smul contDiff_const))
      (surface_translation_chart_germ z.val
        (heF.eventuallyEq_of_mem (hU₁.mem_nhds hxU.1))
        (heρ.eventuallyEq_of_mem (hU₂.mem_nhds hxU.2)) a)).mpr
    exact hstable a ha (chart z.val x) ⟨x,⟨hx.1,hxT⟩,rfl⟩
  choose V δ hV hzV hδ hδI using hlocal
  have hcover : K ⊆ ⋃ z : K, V z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hzV ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hV hcover
  have hsmall : ∃ ε > 0, ∀ i ∈ s, ε ≤ δ i := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε,hε,hεs⟩ := ih
      refine ⟨min ε (δ i),lt_min hε (hδ i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hj)
  obtain ⟨ε,hε,hεs⟩ := hsmall
  refine ⟨ε,hε,?_⟩
  intro a ha x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hx)
  exact hδI i a (ha.trans_le (hεs i hi)) x ⟨hx,hxi⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem exists_regular_pair_translation_avoiding_null {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (U V : Set Base) (hU : IsOpen U) (hV : IsOpen V)
    (A : Set (ProjectionTarget 3)) (hA : IsOpen A) (hAn : A.Nonempty)
    (N : Set (ProjectionTarget 3)) (hN : volume N = 0) :
    ∃ a ∈ A, a ∉ N ∧ ∀ x ∈ U, ∀ y ∈ V, f x-g y = a →
      Function.Surjective (fderiv ℝ (fun z : Base × Base => f z.1-g z.2) (x,y)) := by
  let h : Base × Base → ProjectionTarget 3 := fun z => f z.1-g z.2
  let B := h '' {z | z ∈ U ×ˢ V ∧ ¬ Function.Surjective (fderiv ℝ h z)}
  have hh : ContDiff ℝ ∞ h := (hf.comp contDiff_fst).sub (hg.comp contDiff_snd)
  have hB : volume B = 0 := pair_chart_local_critical_values_null (hU.prod hV) hh.contDiffOn
  have hnull : volume (B ∪ N) = 0 := measure_union_null hB hN
  have hae : ∀ᵐ a ∂volume, a ∉ B ∪ N := by
    simp only [ae_iff,not_not]
    exact hnull
  obtain ⟨a,haA,ha⟩ := (Measure.dense_of_ae hae).inter_open_nonempty A hA hAn
  refine ⟨a,haA,(fun h => ha (Or.inr h)),?_⟩
  intro x hx y hy he
  by_contra hn
  exact ha (Or.inl ⟨(x,y),⟨⟨hx,hy⟩,hn⟩,he⟩)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem exists_small_transverse_translation_avoiding_points {f g : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (U V : Set Base) (hU : IsOpen U) (hV : IsOpen V)
    (S T : Set Base) (hS : S.Finite) (hT : T.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧
      ∀ x ∈ U, ∀ y ∈ V, f x+a = g y → x ∉ S ∧ y ∉ T ∧
        Function.Surjective (fderiv ℝ (fun z : Base × Base => f z.1-g z.2) (x,y)) := by
  let N₁ : Set (ProjectionTarget 3) := ⋃ s ∈ S, range (fun y => f s-g y)
  let N₂ : Set (ProjectionTarget 3) := ⋃ t ∈ T, range (fun x => f x-g t)
  have hN₁ : volume N₁ = 0 := (measure_biUnion_null_iff hS.countable).mpr
    (fun s _ => euclidean_surface_image_null _ (contDiff_const.sub hg))
  have hN₂ : volume N₂ = 0 := (measure_biUnion_null_iff hT.countable).mpr
    (fun t _ => euclidean_surface_image_null _ (hf.sub contDiff_const))
  obtain ⟨α,hα,havoid,hreg⟩ := exists_regular_pair_translation_avoiding_null hf hg U V hU hV
    (Metric.ball 0 ε) Metric.isOpen_ball ⟨0,Metric.mem_ball_self hε⟩
    (N₁ ∪ N₂) (measure_union_null hN₁ hN₂)
  refine ⟨-α,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hα
  · intro x hx y hy heq
    have hval : f x-g y = α := by
      apply sub_eq_iff_eq_add.mpr
      calc
        f x = (f x + -α) + α := by abel
        _ = g y + α := by rw [heq]
        _ = α + g y := add_comm _ _
    refine ⟨?_,?_,hreg x hx y hy hval⟩
    · intro hxS
      exact havoid (Or.inl (mem_iUnion₂.mpr ⟨x,hxS,y,hval⟩))
    · intro hyT
      exact havoid (Or.inr (mem_iUnion₂.mpr ⟨y,hyT,x,hval⟩))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_pair_patch_translation_avoiding_points (p q : M)
    {f : M → ProjectionTarget 3} {χ : M → ℝ}
    {F G : Base → ProjectionTarget 3} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUp : U ⊆ (chart p).source) (hVq : V ⊆ (chart q).source)
    (heF : EqOn f (F ∘ chart p) U) (heG : EqOn f (G ∘ chart q) V)
    (hχU : EqOn χ 1 U) (hχV : EqOn χ 0 V)
    (S T : Set M) (hS : S.Finite) (hT : T.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧ ∀ x ∈ U, ∀ y ∈ V,
      surfaceTranslation f χ a x = surfaceTranslation f χ a y →
      x ∉ S ∧ y ∉ T ∧ Function.Surjective (surfacePairDerivative (surfaceTranslation f χ a) x y) := by
  obtain ⟨a,ha,hreg⟩ := exists_small_transverse_translation_avoiding_points hF hG
    ((chart p) '' U) ((chart q) '' V)
    ((chart p).isOpen_image_of_subset_source hU hUp)
    ((chart q).isOpen_image_of_subset_source hV hVq)
    ((chart p) '' S) ((chart q) '' T) (hS.image _) (hT.image _) hε
  refine ⟨a,ha,?_⟩
  intro x hx y hy hxy
  have he₁ : surfaceTranslation f χ a =ᶠ[𝓝 x] (fun z => F z+a) ∘ chart p := by
    filter_upwards [hU.mem_nhds hx] with z hz
    simp only [surfaceTranslation,hχU hz,Pi.one_apply,one_smul,Function.comp_apply,heF hz]
  have he₂ : surfaceTranslation f χ a =ᶠ[𝓝 y] G ∘ chart q := by
    filter_upwards [hV.mem_nhds hy] with z hz
    simp only [surfaceTranslation,hχV hz,Pi.zero_apply,zero_smul,add_zero,heG hz]
  have hval : F (chart p x)+a = G (chart q y) := by
    exact he₁.self_of_nhds.symm.trans (hxy.trans he₂.self_of_nhds)
  obtain ⟨hxS,hyT,ht⟩ := hreg (chart p x) ⟨x,hx,rfl⟩ (chart q y) ⟨y,hy,rfl⟩ hval
  refine ⟨(fun h => hxS ⟨x,h,rfl⟩),(fun h => hyT ⟨y,h,rfl⟩),?_⟩
  apply (surface_pair_coordinate_regular_iff p q (hUp hx) (hVq hy)
    (hF.add contDiff_const) hG he₁ he₂).mpr
  have heq : (fun z : Base × Base => (F z.1+a)-G z.2) =
      (fun z : Base × Base => (F z.1-G z.2)+a) := by
    funext z
    abel
  change Function.Surjective (fderiv ℝ (fun z : Base × Base => (F z.1+a)-G z.2) _)
  rw [heq,fderiv_add_const]
  exact ht
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SurfacePairTranslationPatch
theorem regularize_avoiding_points {p q : M} (P : SurfacePairTranslationPatch p q)
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (S T : Set M) (hS : S.Finite) (hT : T.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ProjectionTarget 3, ‖a‖ < ε ∧ ∀ x ∈ P.U, ∀ y ∈ P.V,
      surfaceTranslation f P.χ a x = surfaceTranslation f P.χ a y →
      x ∉ S ∧ y ∉ T ∧ Function.Surjective (surfacePairDerivative (surfaceTranslation f P.χ a) x y) := by
  obtain ⟨F,hF,heF⟩ := surface_compact_representative hf p isClosed_closure.isCompact P.sourceU
  obtain ⟨G,hG,heG⟩ := surface_compact_representative hf q isClosed_closure.isCompact P.sourceV
  exact surface_pair_patch_translation_avoiding_points p q hF hG P.openU P.openV
    (fun x hx => P.sourceU (subset_closure hx)) (fun y hy => P.sourceV (subset_closure hy))
    (heF.mono subset_closure) (heG.mono subset_closure) P.oneOn P.zeroOn S T hS hT hε
end SurfacePairTranslationPatch
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι κ ν : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
theorem finite_surface_pair_clean_relative
    (p q : ι → M) (P : ∀ i, SurfacePairTranslationPatch (p i) (q i))
    (T : ι → Set (M × M)) (hT : ∀ i, IsCompact (T i))
    (hTP : ∀ i, T i ⊆ (P i).U ×ˢ (P i).V)
    (A : κ → Set M)
    (hPA : ∀ i j, ((P i).χ =ᶠ[𝓝ˢ (A j)] (fun _ => 0)) ∨
      ((P i).χ =ᶠ[𝓝ˢ (A j)] (fun _ => 1)))
    (S : Set M) (hS : S.Finite) (J : Set (M × M)) (hJ : IsCompact J)
    [Fintype ν] (c : ν → M) (Q : ν → Set JetPolynomial.Base)
    (hQ : ∀ j, IsCompact (Q j)) (hQT : ∀ j, Q j ⊆ (chart (c j)).target)
    (s : Finset ι) (B : Set M) (hB : IsCompact B) {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hIf : ∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x))
    (hJreg : J ⊆ cleanSurfacePairs f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      FrozenTranslationGerms A f g ∧ (∀ x, ‖g x-f x‖ < ε) ∧
      ChartDerivativeClose c Q f g ε ∧
      (∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x)) ∧
      (J ⊆ cleanSurfacePairs g S) ∧
      ∀ i ∈ s, T i ⊆ cleanSurfacePairs g S := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    exact ⟨f,hf,frozenTranslationGerms_refl A f,by simpa using fun _ : M => hε,by intro j x hx; simpa using hε,hIf,hJreg,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hfg,hclose,hDc,hIg,hJg,hgood⟩ := ih (half_pos hε)
    let K := J ∪ ⋃ j ∈ s, T j
    have hK : IsCompact K := hJ.union (s.isCompact_biUnion (fun j _ => hT j))
    have hKreg : K ⊆ cleanSurfacePairs g S := by
      intro z hz
      rcases hz with hz | hz
      · exact hJg hz
      · obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hz
        exact hgood j hj hzj
    obtain ⟨δ,hδ,hstable⟩ := compact_clean_pair_stability hg (P i).smooth (P i).bounds hK hS hKreg
    obtain ⟨η,hη,hηI⟩ := compact_surface_immersion_stability hg (P i).smooth hB hIg
    obtain ⟨ζ,hζ,hζD⟩ := finite_chart_translation_bound c Q hQ hQT (P i).smooth (half_pos hε)
    obtain ⟨a,ha,hnew⟩ := (P i).regularize_avoiding_points hg S S hS hS (lt_min hδ (lt_min hη (lt_min hζ (half_pos hε))))
    let G := surfaceTranslation g (P i).χ a
    have haδ : ‖a‖ < δ := ha.trans_le (min_le_left _ _)
    have haη : ‖a‖ < η := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have haζ : ‖a‖ < ζ := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have haε : ‖a‖ < ε/2 := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨G,surfaceTranslation_smooth hg (P i).smooth a,
      hfg.trans (frozenTranslationGerms_translate (hPA i) g a),?_,?_,hηI a haη,?_,?_⟩
    · intro x
      have hx : ‖G x-g x‖ < ε/2 := by
        change ‖g x+(P i).χ x • a-g x‖ < ε/2
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ((P i).bounds x).1]
        exact (mul_le_mul_of_nonneg_right ((P i).bounds x).2 (norm_nonneg a)).trans_lt (by simpa using haε)
      calc
        ‖G x-f x‖ ≤ ‖G x-g x‖+‖g x-f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε/2+ε/2 := add_lt_add hx (hclose x)
        _ = ε := by ring
    · intro j x hx
      have hd := hζD hg a haζ j x hx
      calc
        _ ≤ ‖fderiv ℝ (G ∘ (chart (c j)).symm) x-fderiv ℝ (g ∘ (chart (c j)).symm) x‖+
            ‖fderiv ℝ (g ∘ (chart (c j)).symm) x-fderiv ℝ (f ∘ (chart (c j)).symm) x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε/2+ε/2 := add_lt_add hd (hDc j x hx)
        _ = ε := by ring
    · intro z hz
      exact hstable a haδ (Or.inl hz)
    · intro j hj z hz
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact mem_cleanSurfacePairs.mpr (hnew z.1 (hTP j hz).1 z.2 (hTP j hz).2)
      · exact hstable a haδ (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hz⟩))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M ι ν : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] [Fintype ι] [Fintype ν]
theorem compact_relative_clean_pair_regularization
    (A : ι → Set M) (hA : ∀ i, IsClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {K : Set (M × M)} (hK : IsCompact K) (hne : ∀ z ∈ K, z.1 ≠ z.2)
    (S : Set M) (hS : S.Finite)
    (c : ν → M) (Q : ν → Set Base) (hQ : ∀ j, IsCompact (Q j))
    (hQT : ∀ j, Q j ⊆ (chart (c j)).target)
    (B : Set M) (hB : IsCompact B)
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hIf : ∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x))
    (hAreg : ∀ z ∈ K, (∃ i, z.1 ∈ A i ∧ z.2 ∈ A i) → z ∈ cleanSurfacePairs f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      FrozenTranslationGerms A f g ∧ (∀ x, ‖g x-f x‖ < ε) ∧
      ChartDerivativeClose c Q f g ε ∧
      (∀ x ∈ B, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x)) ∧
      K ⊆ cleanSurfacePairs g S := by
  obtain ⟨P,T,s,J,hT,hPA,hJ,hJreg,hcover⟩ := unclean_pair_patch_cover A hA hdis hK hne S hS hf hAreg
  obtain ⟨g,hg,hfg,hclose,hD,hI,hJg,hgood⟩ := finite_surface_pair_clean_relative
    (fun z : {z : M × M // z ∈ K ∧ z ∉ cleanSurfacePairs f S} => z.val.1)
    (fun z : {z : M × M // z ∈ K ∧ z ∉ cleanSurfacePairs f S} => z.val.2) P T
    (fun z => (hT z).1) (fun z => (hT z).2) A hPA S hS J hJ c Q hQ hQT s B hB hf hIf
    hJreg hε
  refine ⟨g,hg,hfg,hclose,hD,hI,?_⟩
  intro z hz
  rcases hcover hz with hz | hz
  · exact hJg hz
  · obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    exact hgood i hi hzi
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M ι ν : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] [Fintype ι] [Fintype ν]
theorem global_clean_pair_regularization_with_cover
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (A U : ι → Set M) (hA : ∀ i, IsClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hU : ∀ i, IsOpen (U i)) (hUA : ∀ i, U i ⊆ A i)
    (hIf : ∀ x, x ∉ ⋃ i, U i → Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x))
    (S : Set M) (hS : S.Finite)
    (hAclean : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → (x,y) ∈ cleanSurfacePairs f S)
    (c : ν → M) (P : ∀ j, SurfaceInjectivityPatch f (c j))
    (hcover : (⋃ i, U i) ∪ (⋃ j, (P j).region) = univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      FrozenTranslationGerms A f g ∧ (∀ x, ‖g x-f x‖ < ε) ∧
      (∀ x, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x) ↔
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)) ∧
      ∀ x y, x ≠ y → (x,y) ∈ cleanSurfacePairs g S := by
  classical
  let B : Set M := (⋃ i, U i)ᶜ
  have hB : IsCompact B := (isOpen_iUnion hU).isClosed_compl.isCompact
  let W : Set (M × M) := (⋃ i, U i ×ˢ U i) ∪ (⋃ j, (P j).region ×ˢ (P j).region)
  let K : Set (M × M) := Wᶜ
  have hW : IsOpen W := (isOpen_iUnion fun i => (hU i).prod (hU i)).union
    (isOpen_iUnion fun j => (P j).region_open.prod (P j).region_open)
  have hK : IsCompact K := hW.isClosed_compl.isCompact
  have hne : ∀ z ∈ K, z.1 ≠ z.2 := by
    rintro ⟨x,y⟩ hz hxy
    have hx : x ∈ (⋃ i, U i) ∪ ⋃ j, (P j).region := by rw [hcover]; trivial
    apply hz
    rcases hx with hx | hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨i,hi,hxy ▸ hi⟩)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨j,hj,hxy ▸ hj⟩)
  let Q : ν → Set Base := fun j => Metric.closedBall (chart (c j) (c j)) (P j).radius
  have hsmall (s : Finset ν) : ∃ η > 0, η ≤ ε ∧ ∀ j ∈ s, η ≤ 1/(4*((P j).K:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ε,hε,le_rfl,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨η,hη,hηε,hηs⟩ := ih
      have hp : 0 < 1/(4*((P j).K:ℝ)) := by have := (P j).K_pos; positivity
      refine ⟨min η (1/(4*((P j).K:ℝ))),lt_min hη hp,(min_le_left _ _).trans hηε,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hηs k hk)
  obtain ⟨η,hη,hηε,hηP⟩ := hsmall Finset.univ
  obtain ⟨g,hg,hfg,hclose,hD,hIg,hgood⟩ := compact_relative_clean_pair_regularization A hA hdis hK hne S hS
    c Q (fun j => isCompact_closedBall _ _) (fun j => (P j).target)
    B hB hf hIf
    (by rintro z hz ⟨i,hix,hiy⟩; exact hAclean i z.1 hix z.2 hiy (hne z hz)) hη
  have hIpatch (j : ν) : InjOn g (P j).region := (P j).injective_of_close hg
    (fun y hy => (hD j y hy).trans_le (hηP j (Finset.mem_univ j)))
  have hBA : B ∪ ⋃ i, A i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i,hUA i hi⟩)
    · exact Or.inl hx
  refine ⟨g,hg,hfg,fun x => (hclose x).trans_le hηε,
    frozen_immersion_equivalence hBA hf hfg hIf hIg,?_⟩
  intro x y hxy
  by_cases hxyK : (x,y) ∈ K
  · exact hgood hxyK
  have hxyW : (x,y) ∈ W := by simpa only [K,mem_compl_iff,not_not] using hxyK
  rcases hxyW with hu | hp
  · obtain ⟨i,hxi,hyi⟩ := mem_iUnion.mp hu
    exact hfg.clean_pair hf S i (hUA i hxi) (hUA i hyi)
      (hAclean i x (hUA i hxi) y (hUA i hyi) hxy)
  · obtain ⟨j,hxj,hyj⟩ := mem_iUnion.mp hp
    apply mem_cleanSurfacePairs.mpr
    intro hgeq
    exact False.elim (hxy (hIpatch j hxj hyj hgeq))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] [Fintype ι]
theorem relative_global_clean_pairs
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (A U : ι → Set M) (hA : ∀ i, IsClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hU : ∀ i, IsOpen (U i)) (hUA : ∀ i, U i ⊆ A i)
    (hIf : ∀ x, x ∉ ⋃ i, U i → Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x))
    (S : Set M) (hS : S.Finite)
    (hAclean : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → (x,y) ∈ cleanSurfacePairs f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      FrozenTranslationGerms A f g ∧ (∀ x, ‖g x-f x‖ < ε) ∧
      (∀ x, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x) ↔
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)) ∧
      ∀ x y, x ≠ y → (x,y) ∈ cleanSurfacePairs g S := by
  classical
  let B : Set M := (⋃ i, U i)ᶜ
  have hB : IsCompact B := (isOpen_iUnion hU).isClosed_compl.isCompact
  obtain ⟨P,s,hs⟩ := finite_injectivity_cover hf hB hIf
  let c : s → M := fun j => j.val.val
  let Q : ∀ j : s, SurfaceInjectivityPatch f (c j) := fun j => P j.val
  have hcover : (⋃ i, U i) ∪ (⋃ j : s, (Q j).region) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, U i
    · exact Or.inl hx
    · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hs hx)
      exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hxj⟩)
  exact global_clean_pair_regularization_with_cover hf A U hA hdis hU hUA hIf S hS hAclean c Q hcover hε
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma surfaceTaylorTwo_add_const (f : Base → ProjectionTarget 3) (c : ProjectionTarget 3) :
    surfaceTaylorTwo (fun x => f x+c) = fun x => surfaceTaylorTwo f x+c := by
  have hd : fderiv ℝ (fun x => f x+c) = fderiv ℝ f := funext fun x => fderiv_add_const c
  funext x
  simp only [surfaceTaylorTwo,hd]
  abel
lemma centeredSurfaceTaylor_add_const (f : Base → ProjectionTarget 3) (a : Base)
    (c : ProjectionTarget 3) :
    centeredSurfaceTaylor (fun x => f x+c) a = fun x => centeredSurfaceTaylor f a x+c := by
  have ht : translatedSurface (fun x => f x+c) a = fun x => translatedSurface f a x+c := rfl
  funext x
  simp only [centeredSurfaceTaylor,ht,surfaceTaylorTwo_add_const]
lemma surfaceDirection_add_const (f : Base → ProjectionTarget 3) (b : Bool)
    (c : ProjectionTarget 3) : surfaceDirection (fun x => f x+c) b = surfaceDirection f b := by
  funext z
  simp only [surfaceDirection,fderiv_add_const]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology Metric
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem quadratic_crosscap_isolated_fiber {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (a : Base) (b : Bool) (t : ℝ)
    (hz : surfaceDirection φ b (a,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ b) (a,t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball a r,
      centeredSurfaceTaylor φ a x = centeredSurfaceTaylor φ a a → x = a := by
  obtain ⟨r,hr,hiso⟩ := centeredSurfaceTaylor_isolated_crosscap hφ a b t hz hreg
  refine ⟨r,hr,?_⟩
  intro x hx heq
  by_contra hne
  have he := centeredSurfaceTaylor_double_reflection hφ a
    (fun z hz h => (hiso z hz).mp h) hx (mem_ball_self hr) hne heq
  apply hne
  calc
    x = (2 : ℝ) • a-((2 : ℝ) • a-x) := by module
    _ = (2 : ℝ) • a-a := by rw [← he]
    _ = a := by module
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
theorem chart_isolated_fiber {f : M → ProjectionTarget 3} (p q : M)
    (hq : p ∈ (chart q).source) {F : Base → ProjectionTarget 3}
    (he : f =ᶠ[𝓝 p] F ∘ chart q)
    {r : ℝ} (hr : 0 < r)
    (hiso : ∀ x ∈ ball (chart q p) r, F x = F (chart q p) → x = chart q p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, f x = f p → x = p := by
  have hbase : f p = F (chart q p) := he.self_of_nhds
  have hball := ((chart q).continuousAt hq).preimage_mem_nhds
    (ball_mem_nhds (chart q p) hr)
  have hlocal : {x | f x = f p → x = p} ∈ 𝓝 p := by
    filter_upwards [he,hball,(chart q).open_source.mem_nhds hq] with x hx hxball hxsrc
    intro hfx
    apply (chart q).injOn hxsrc hq
    apply hiso _ hxball
    exact hx.symm.trans (hfx.trans hbase)
  obtain ⟨U,hU,hopen,hp⟩ := _root_.mem_nhds_iff.mp hlocal
  exact ⟨U,hopen,hp,fun x hx => hU hx⟩
theorem prepared_crosscap_isolated_fiber {f : M → ProjectionTarget 3} (p q : M)
    (hq : p ∈ (chart q).source) {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ)
    (he : f =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q)
    (b : Bool) (t : ℝ) (hz : surfaceDirection φ b (chart q p,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, f x = f p → x = p := by
  obtain ⟨r,hr,hiso⟩ := quadratic_crosscap_isolated_fiber hφ (chart q p) b t hz hreg
  exact chart_isolated_fiber p q hq he hr hiso
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
theorem finite_disjoint_surface_replacement {ι : Type*} [Fintype ι]
    (f : M → ProjectionTarget 3)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (g : ι → M → ProjectionTarget 3)
    (hg : ∀ i, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ (g i))
    (K : ι → Set M) (hs : ∀ i, tsupport (g i-f) ⊆ K i)
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ F : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ F ∧
      (∀ i p, p ∈ K i → F =ᶠ[𝓝 p] g i) ∧
      (∀ p, (∀ i, p ∉ K i) → F =ᶠ[𝓝 p] f) := by
  classical
  let F : M → ProjectionTarget 3 := fun x => f x + ∑ i, (g i x-f x)
  have hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ F :=
    hf.add (ContMDiff.sum fun i _ => (hg i).sub hf)
  refine ⟨F,hF,?_,?_⟩
  · intro i p hp
    have he := SphericalJets.finite_sum_germ_of_disjoint_supports Finset.univ
      (fun i => g i-f) K (fun j _ => hs j)
      (fun j _ k _ hjk => hd hjk) (Finset.mem_univ i) hp
    filter_upwards [he] with x hx
    change f x + ∑ j, (g j x-f x) = g i x
    change (∑ j, (g j x-f x)) = g i x-f x at hx
    rw [hx]
    abel
  · intro p hp
    have he : ∀ᶠ x in 𝓝 p, ∀ i ∈ (Finset.univ : Finset ι), (g i-f) x = 0 := by
      apply (eventually_all_finset Finset.univ).mpr
      intro i _
      exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hp i (hs i h))
    filter_upwards [he] with x hx
    change f x + ∑ i, (g i x-f x) = f x
    have hz : ∑ i, (g i x-f x) = 0 := Finset.sum_eq_zero fun i hi => hx i hi
    rw [hz,add_zero]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem singular_projection_direction {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) F p))
    (a : ProjectionTarget 3) (p : M)
    (hp : ¬ Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (graphProjection a ∘ F) p)) :
    ∃ (i : A.centers) (b : Bool) (t : ℝ), p ∈ A.weightCore i ∧ t ∈ Icc (-1 : ℝ) 1 ∧
      (chart (i : M) p,t) ∈ tangentSlopeDomain (A.projectionJet F i) b ∧
      tangentSlope (A.projectionJet F i) b (chart (i : M) p,t) = a := by
  classical
  have hg : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ (graphProjection a ∘ F) :=
    (graphProjection a).contDiff.contMDiff.comp hF
  obtain ⟨i,hi⟩ := A.mem_some_weightCore p
  let x := chart (i : M) p
  have hx : x ∈ A.coordinateCore i := mem_image_of_mem _ hi
  have hbad : ¬ Function.Injective ((graphProjection a).comp (A.projectionJet F i x)) := by
    intro hinj
    have hnew : Function.Injective (weightedJet (localizedWeight (i : M) (A.weight i))
        (localize (i : M) (A.weight i) (graphProjection a ∘ F)) x) := by
      rw [localize_clm,weightedJet_comp _ _
        ((localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).differentiable
          (by simp) x)]
      exact hinj
    have hImm := (localized_weightedJet_injective_iff (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M)
      (A.weight_smooth i) (A.weight_support i) (A.coordinateCore_target i hx)
      (A.coordinateCore_weight_nonzero i hx)).mp hnew
    apply hp
    change Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3)
      (graphProjection a ∘ F) ((chart (i : M)).symm (chart (i : M) p))) at hImm
    rwa [(chart (i : M)).left_inv (A.weightCore_source i hi)] at hImm
  have hjet : Function.Injective (A.projectionJet F i x) :=
    (localized_weightedJet_injective_iff (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M)
      (A.weight_smooth i) (A.weight_support i) (A.coordinateCore_target i hx)
      (A.coordinateCore_weight_nonzero i hx)).mpr (hI _)
  obtain ⟨b,t,ht,hker⟩ := exists_bounded_tangentRay_in_kernel _ hbad
  have hfst : (A.projectionJet F i x (tangentRay b t)).1 =
      (A.projectionJet F i x (tangentRay b t)).2 • a := sub_eq_zero.mp hker
  have hlast : (A.projectionJet F i x (tangentRay b t)).2 ≠ 0 := by
    intro hz
    have he0 : A.projectionJet F i x (tangentRay b t) = A.projectionJet F i x 0 := by
      rw [map_zero]
      apply Prod.ext
      · change (A.projectionJet F i x (tangentRay b t)).1 = 0
        simpa only [hz,zero_smul] using hfst
      · exact hz
    exact tangentRay_ne_zero b t (hjet he0)
  refine ⟨i,b,t,hi,ht,hlast,?_⟩
  change (A.projectionJet F i x (tangentRay b t)).2⁻¹ •
    (A.projectionJet F i x (tangentRay b t)).1 = a
  rw [hfst,smul_smul,inv_mul_cancel₀ hlast,one_smul]
theorem singular_projection_crosscap_jet {F : M → ProjectionTarget 3 × ℝ}
    (hF : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3 × ℝ) F p))
    (a : ProjectionTarget 3)
    (hreg : ∀ i b z, z ∈ tangentSlopeDomain (A.projectionJet F i) b →
      tangentSlope (A.projectionJet F i) b z = a →
      Function.Surjective (fderiv ℝ (tangentSlope (A.projectionJet F i) b) z))
    (p : M) (hp : ¬ Function.Injective
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (graphProjection a ∘ F) p)) :
    ∃ (i : A.centers) (b : Bool) (t : ℝ) (Φ : Base → ProjectionTarget 3 × ℝ),
      p ∈ A.weightCore i ∧ t ∈ Icc (-1 : ℝ) 1 ∧ ContDiff ℝ ∞ Φ ∧
      Φ =ᶠ[𝓝 (chart (i : M) p)] F ∘ (chart (i : M)).symm ∧
      graphProjection a (fderiv ℝ Φ (chart (i : M) p) (tangentRay b t)) = 0 ∧
      Function.Bijective (projectedCrosscapJet Φ a b (chart (i : M) p) t) := by
  obtain ⟨i,b,t,hi,ht,hdom,hval⟩ := A.singular_projection_direction hF hI a p hp
  obtain ⟨Φ,hΦ,hgerm⟩ := A.exists_projection_representatives hF
  have hx : chart (i : M) p ∈ A.coordinateCore i := mem_image_of_mem _ hi
  have hres := A.regular_projection_crosscap_jet hF i (hΦ i) hx (hgerm i _ hx)
    a b t hdom hval (hreg i b _ hdom hval)
  exact ⟨i,b,t,Φ i,hi,ht,hΦ i,hgerm i _ hx,hres⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem exists_regular_crosscap_map :
    ∃ f : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f ∧
      {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite ∧
      ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
        ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
          p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
          φ =ᶠ[𝓝 (chart q p)] f ∘ (chart q).symm ∧
          surfaceDirection φ b (chart q p,t) = 0 ∧
          Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t)) := by
  obtain ⟨A⟩ := exists_smoothingAtlas (M := M)
  obtain ⟨F,hF,hI⟩ := exists_smooth_euclidean_four_immersion (M := M)
  let e : ProjectionTarget 4 ≃L[ℝ] ProjectionTarget 3 × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨he,heI⟩ := smooth_immersion_postcompose e.toContinuousLinearMap e.injective hF hI
  obtain ⟨a,hreg,hg,hfin⟩ := A.exists_finite_singular_projection he heI
  refine ⟨graphProjection a ∘ (e ∘ F),hg,hfin,?_⟩
  intro p hp
  obtain ⟨i,b,t,Φ,hi,_ht,hΦ,heq,hzero,hbij⟩ :=
    A.singular_projection_crosscap_jet he heI a hreg p hp
  refine ⟨(i : M),graphProjection a ∘ Φ,b,t,A.weightCore_source i hi,
    (graphProjection a).contDiff.comp hΦ,?_,?_,?_⟩
  · filter_upwards [heq] with x hx
    exact congrArg (graphProjection a) hx
  · rw [surfaceDirection_projected hΦ]
    exact hzero
  · rw [surfaceDirection_projected_fderiv hΦ]
    exact hbij
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem exists_finite_quadratic_crosscap_map :
    ∃ F : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ F ∧
      {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) F p)}.Finite ∧
      ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) F p) →
        ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
          p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
          F =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q ∧
          surfaceDirection φ b (chart q p,t) = 0 ∧
          Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t)) := by
  classical
  obtain ⟨f,hf,hfin,hrep⟩ := exists_regular_crosscap_map (M := M)
  let S : Set M := {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}
  let : Fintype S := hfin.fintype
  choose q φ b t hp hφ he hz hr using (fun p : S => hrep p p.property)
  obtain ⟨V,hV,hd⟩ := hfin.t2_separation
  have hprep (p : S) := prepare_surface_crosscap hf p (q p) (hp p) p.property
    (hφ p) (he p) (b p) (t p) (hz p) (hr p) (hV p).2 (hV p).1
  choose g hg hs hsub hbad hlocal using hprep
  have hd' : Pairwise fun p r : S => Disjoint (V p) (V r) := by
    intro p r hpr
    exact hd p.property r.property (fun h => hpr (Subtype.ext h))
  obtain ⟨F,hF,hFi,hFe⟩ := finite_disjoint_surface_replacement f hf g hg
    (fun p : S => V p) hs hd'
  have hsing (x : M) :
      (¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) F x)) ↔ x ∈ S := by
    constructor
    · intro hx
      by_cases h : ∃ p : S, x ∈ V p
      · obtain ⟨p,hpV⟩ := h
        apply hsub p
        change ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) (g p) x)
        intro hgood
        exact hx (by rw [(hFi p x hpV).mfderiv_eq]; exact hgood)
      · have hh : ∀ p : S, x ∉ V p := by simpa only [not_exists] using h
        change ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)
        intro hgood
        exact hx (by rw [(hFe x hh).mfderiv_eq]; exact hgood)
    · intro hx
      let p : S := ⟨x,hx⟩
      rw [(hFi p x (hV p).1).mfderiv_eq]
      exact hbad p
  refine ⟨F,hF,?_,?_⟩
  · have heq : {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) F p)} = S :=
      Set.ext hsing
    rw [heq]
    exact hfin
  · intro x hx
    let p : S := ⟨x,(hsing x).mp hx⟩
    refine ⟨q p,φ p,b p,t p,hp p,hφ p,?_,hz p,hr p⟩
    exact (hFi p x (hV p).1).trans (hlocal p)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_quadratic_crosscap_chart (F : M → ProjectionTarget 3) (p q : M)
    (hp : p ∈ (chart q).source) {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ)
    (he : F =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q)
    (b : Bool) (t : ℝ) (hz : surfaceDirection φ b (chart q p,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t))) :
    ∃ r : ℝ, 0 < r ∧ closedBall (chart q p) r ⊆ (chart q).target ∧
      (∀ y ∈ ball (chart q p) r,
        F ((chart q).symm y) = centeredSurfaceTaylor φ (chart q p) y) ∧
      (∀ y ∈ ball (chart q p) r,
        (¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) F ((chart q).symm y))
          ↔ y = chart q p)) ∧
      (∀ x ∈ ball (chart q p) r, ∀ y ∈ ball (chart q p) r, x ≠ y →
        (F ((chart q).symm x) = F ((chart q).symm y) ↔
          ∃ s : ℝ, s ≠ 0 ∧ x = chart q p+s • tangentRay b t ∧
            y = chart q p-s • tangentRay b t)) := by
  let a := chart q p
  let Q := centeredSurfaceTaylor φ a
  have haT : a ∈ (chart q).target := (chart q).map_source hp
  have ht : Tendsto (chart q).symm (𝓝 a) (𝓝 p) := by
    have hc := (chart q).symm.continuousAt haT
    simpa only [a,(chart q).left_inv hp] using hc.tendsto
  have hfml : ∀ᶠ y in 𝓝 a, y ∈ (chart q).target ∧ F ((chart q).symm y) = Q y := by
    filter_upwards [he.comp_tendsto ht,(chart q).open_target.mem_nhds haT] with y hy hyT
    exact ⟨hyT,by simpa only [Function.comp_apply,(chart q).right_inv hyT] using hy⟩
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hfml
  obtain ⟨r₀,hr₀,hiso⟩ := centeredSurfaceTaylor_isolated_crosscap hφ a b t hz hreg
  obtain ⟨r₁,hr₁,hdouble⟩ := quadratic_crosscap_double_points hφ a b t hz hreg
  let r := min s (min r₀ r₁)
  have hr : 0 < r := lt_min hs (lt_min hr₀ hr₁)
  have hrs : r ≤ s := min_le_left _ _
  have hrr₀ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hformula (y : Base) (hy : y ∈ ball a r) : F ((chart q).symm y) = Q y :=
    (hsub (closedBall_subset_closedBall hrs (ball_subset_closedBall hy))).2
  refine ⟨r,hr,fun y hy => (hsub (closedBall_subset_closedBall hrs hy)).1,hformula,?_,?_⟩
  · intro y hy
    have hyT := (hsub (closedBall_subset_closedBall hrs (ball_subset_closedBall hy))).1
    have hsource := (chart q).map_target hyT
    have hmodel : F =ᶠ[𝓝 ((chart q).symm y)] Q ∘ chart q := by
      have ho := (chart q).isOpen_inter_preimage (isOpen_ball : IsOpen (ball a r))
      have hm : (chart q).symm y ∈ (chart q).source ∩ (chart q) ⁻¹' ball a r := by
        exact ⟨hsource,by simpa only [mem_preimage,(chart q).right_inv hyT] using hy⟩
      filter_upwards [ho.mem_nhds hm] with z hz'
      have hh := hformula (chart q z) hz'.2
      simpa only [Function.comp_apply,(chart q).left_inv hz'.1] using hh
    have hi := chart_germ_immersion_iff q hsource (centeredSurfaceTaylor_smooth φ a) hmodel
    rw [(chart q).right_inv hyT] at hi
    exact hi.not.trans (hiso y (ball_subset_ball hrr₀ hy))
  · intro x hx y hy hne
    rw [hformula x hx,hformula y hy]
    exact hdouble x (ball_subset_ball hrr₁ hx) y (ball_subset_ball hrr₁ hy) hne
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem crosscap_transverse_neighborhood (F : M → ProjectionTarget 3) (p q : M)
    (hp : p ∈ (chart q).source) {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ)
    (he : F =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q)
    (b : Bool) (t : ℝ) (hz : surfaceDirection φ b (chart q p,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (x,y) ∈ regularSurfacePairs F := by
  obtain ⟨r,hr,hrT,hform,_,hdouble⟩ := surface_quadratic_crosscap_chart F p q hp hφ he b t hz hreg
  let U := (chart q).source ∩ (chart q) ⁻¹' ball (chart q p) r
  have hU : IsOpen U := (chart q).isOpen_inter_preimage isOpen_ball
  have hformula : EqOn F ((centeredSurfaceTaylor φ (chart q p)) ∘ chart q) U := by
    intro x hx
    have h := hform (chart q x) hx.2
    simpa only [Function.comp_apply,(chart q).left_inv hx.1] using h
  refine ⟨U,hU,⟨hp,mem_ball_self hr⟩,?_⟩
  intro x hx y hy hxy
  by_cases hne : F x ≠ F y
  · exact Or.inl hne
  right
  have heq : F x = F y := not_not.mp hne
  have hcne : chart q x ≠ chart q y := fun h => hxy ((chart q).injOn hx.1 hy.1 h)
  have hc : F ((chart q).symm (chart q x)) = F ((chart q).symm (chart q y)) := by
    simpa only [(chart q).left_inv hx.1,(chart q).left_inv hy.1] using heq
  obtain ⟨s,hs,hxs,hys⟩ := (hdouble (chart q x) hx.2 (chart q y) hy.2 hcne).mp hc
  apply (surface_pair_coordinate_regular_iff q q hx.1 hy.1
    (centeredSurfaceTaylor_smooth φ (chart q p)) (centeredSurfaceTaylor_smooth φ (chart q p))
    (hformula.eventuallyEq_of_mem (hU.mem_nhds hx))
    (hformula.eventuallyEq_of_mem (hU.mem_nhds hy))).mpr
  change Function.Surjective (fderiv ℝ (quadraticDoubleDifference φ (chart q p)) _)
  rw [hxs,hys]
  exact quadratic_crosscap_double_transverse hφ (chart q p) b t hreg.surjective hs
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem prepared_crosscap_neighborhoods
    {f : M → ProjectionTarget 3}
    (hfin : {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite)
    (hrep : ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
      ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
        p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
        f =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q ∧
        surfaceDirection φ b (chart q p,t) = 0 ∧
        Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t))) :
    let S := {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}
    ∃ A : S → Set M, (∀ i, IsCompact (A i) ∧ i.val ∈ interior (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → (x,y) ∈ regularSurfacePairs f := by
  classical
  dsimp only
  let S := {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}
  obtain ⟨V,hV,hd⟩ := hfin.t2_separation
  have hex (p : S) : ∃ A : Set M, IsCompact A ∧ p.val ∈ interior A ∧ A ⊆ V p.val ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x,y) ∈ regularSurfacePairs f := by
    obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hreg⟩ := hrep p p.property
    obtain ⟨W,hW,hpW,hgood⟩ := crosscap_transverse_neighborhood f p q hpq hφ he b t hz hreg
    obtain ⟨A,hA,hpA,hsub⟩ := exists_compact_subset ((hV p.val).2.inter hW) ⟨(hV p.val).1,hpW⟩
    exact ⟨A,hA,hpA,fun _ hx => (hsub hx).1,
      fun x hx y hy hxy => hgood x (hsub hx).2 y (hsub hy).2 hxy⟩
  choose A hA hpA hAV hgood using hex
  refine ⟨A,fun p => ⟨hA p,hpA p⟩,?_,hgood⟩
  intro p q hpq
  exact (hd p.property q.property (fun h => hpq (Subtype.ext h))).mono (hAV p) (hAV q)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem prepared_clean_crosscap_neighborhoods
    {f : M → ProjectionTarget 3}
    (hfin : {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite)
    (hrep : ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
      ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
        p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
        f =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q ∧
        surfaceDirection φ b (chart q p,t) = 0 ∧
        Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t))) :
    let S := {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}
    ∃ A : S → Set M, (∀ i, IsCompact (A i) ∧ i.val ∈ interior (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → (x,y) ∈ cleanSurfacePairs f S := by
  classical
  dsimp only
  let S := {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}
  obtain ⟨A,hA,hdis,hreg⟩ := prepared_crosscap_neighborhoods hfin hrep
  have hex (i : S) : ∃ B : Set M, IsCompact B ∧ i.val ∈ interior B ∧ B ⊆ A i ∧
      ∀ x ∈ B, f x = f i.val → x = i.val := by
    obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hR⟩ := hrep i.val i.property
    obtain ⟨U,hU,hiU,hiso⟩ := prepared_crosscap_isolated_fiber i.val q hpq hφ he b t hz hR
    obtain ⟨B,hB,hiB,hBU⟩ := exists_compact_subset (isOpen_interior.inter hU) ⟨(hA i).2,hiU⟩
    exact ⟨B,hB,hiB,fun x hx => interior_subset (hBU hx).1,
      fun x hx => hiso x (hBU hx).2⟩
  choose B hB hiB hBA hIso using hex
  have honly (i : S) (x : M) (hx : x ∈ B i) (hxS : x ∈ S) : x = i.val := by
    by_contra hne
    let j : S := ⟨x,hxS⟩
    have hij : i ≠ j := fun h => hne (congrArg Subtype.val h).symm
    exact (Set.disjoint_left.mp (hdis hij)) (hBA i hx) (interior_subset (hA j).2)
  refine ⟨B,fun i => ⟨hB i,hiB i⟩,?_,?_⟩
  · intro i j hij
    exact (hdis hij).mono (hBA i) (hBA j)
  · intro i x hx y hy hxy
    apply mem_cleanSurfacePairs.mpr
    intro heq
    refine ⟨?_,?_,(hreg i x (hBA i hx) y (hBA i hy) hxy).resolve_left (not_not.mpr heq)⟩
    · intro hxS
      have hxi := honly i x hx hxS
      have hyi : y = i.val := hIso i y hy (heq.symm.trans (congrArg f hxi))
      exact hxy (hxi.trans hyi.symm)
    · intro hyS
      have hyi := honly i y hy hyS
      have hxi : x = i.val := hIso i x hx (heq.trans (congrArg f hyi))
      exact hxy (hxi.trans hyi.symm)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem exists_simple_prepared_crosscap_map :
    ∃ f : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f ∧
      {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite ∧
      (∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y)) ∧
      (∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
        ∀ q, f q = f p → q = p) ∧
      ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
        ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
          p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
          f =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q ∧
          surfaceDirection φ b (chart q p,t) = 0 ∧
          Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t)) := by
  classical
  obtain ⟨f,hf,hfin,hrep⟩ := exists_finite_quadratic_crosscap_map (M := M)
  let S := {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}
  let : Fintype S := hfin.fintype
  obtain ⟨A,hA,hdis,hAreg⟩ := prepared_clean_crosscap_neighborhoods hfin hrep
  let U : S → Set M := fun i => interior (A i)
  have hIf : ∀ x, x ∉ ⋃ i : S, U i →
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x) := by
    intro x hx
    by_contra hbad
    exact hx (mem_iUnion.mpr ⟨⟨x,hbad⟩,(hA ⟨x,hbad⟩).2⟩)
  obtain ⟨g,hg,hfg,_,hI,hreg⟩ := relative_global_clean_pairs hf A U
    (fun i => (hA i).1.isClosed) hdis (fun _ => isOpen_interior)
    (fun _ => interior_subset) hIf S hfin hAreg zero_lt_one
  have hsing : {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g p)} = S := by
    ext p
    exact (hI p).not
  refine ⟨g,hg,by simpa only [hsing] using hfin,?_,?_,?_⟩
  · intro x y hxy heq
    exact ((mem_cleanSurfacePairs.mp (hreg x y hxy)) heq).2.2
  · intro p hp q heq
    by_contra hqp
    have hpf : p ∈ S := (hI p).not.mp hp
    exact ((mem_cleanSurfacePairs.mp (hreg q p hqp)) heq).2.1 hpf
  · intro p hp
    have hpf : p ∈ S := by exact (hI p).not.mp hp
    obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hr⟩ := hrep p hpf
    obtain ⟨a,ha⟩ := hfg ⟨p,hpf⟩
    have hpa : p ∈ A ⟨p,hpf⟩ := interior_subset (hA ⟨p,hpf⟩).2
    have htrans : g =ᶠ[𝓝 p] (fun x => f x+a) := ha.filter_mono (nhds_le_nhdsSet hpa)
    refine ⟨q,(fun x => φ x+a),b,t,hpq,hφ.add contDiff_const,?_,?_,?_⟩
    · rw [centeredSurfaceTaylor_add_const]
      filter_upwards [htrans,he] with x hx hex
      change g x = centeredSurfaceTaylor φ (chart q p) (chart q x)+a
      rw [hx,hex]
      rfl
    · rwa [surfaceDirection_add_const]
    · rwa [surfaceDirection_add_const]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
local instance normalSourceNormed : NormedAddCommGroup (Base × ℝ) := inferInstance
local instance normalSourceSpace : NormedSpace ℝ (Base × ℝ) := inferInstance
theorem quadratic_crosscap_normal_form {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (a : Base) (b : Bool) (t : ℝ)
    (hz : surfaceDirection f b (a,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection f b) (a,t))) :
    ∃ (S : Base ≃L[ℝ] Base) (e : OpenPartialHomeomorph (Base × ℝ) (ProjectionTarget 3)),
      0 ∈ e.source ∧ e 0 = f a ∧ ContDiff ℝ ∞ e ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x, centeredSurfaceTaylor f a (a+S x) = e (standardCrosscap x) := by
  obtain ⟨R,β,hfactor⟩ := quadratic_crosscap_factorization hf a b t hz hreg
  let g : Base × ℝ → ProjectionTarget 3 := fun z => f a + R (crosscapTargetShear β z)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (R.contDiff.comp (crosscapTargetShear_smooth β))
  have hd : HasFDerivAt g R.toContinuousLinearMap 0 := by
    have hs := ((crosscapTargetShear_smooth β).differentiable (by simp) 0).hasFDerivAt
    rw [crosscapTargetShear_fderiv] at hs
    exact ((R.hasFDerivAt.comp 0 hs).const_add (f a)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W : Set (Base × ℝ) := {z | IsUnit (R.symm.toContinuousLinearMap.comp (fderiv ℝ g z))}
  have hcont : Continuous (fun z => R.symm.toContinuousLinearMap.comp (fderiv ℝ g z)) :=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW : IsOpen W := Units.isOpen.preimage hcont
  have h0W : (0 : Base × ℝ) ∈ W := by
    change IsUnit (R.symm.toContinuousLinearMap.comp (fderiv ℝ g 0))
    rw [hd.fderiv]
    have heq : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Base × ℝ) := by
      apply ContinuousLinearMap.ext
      intro z
      exact R.symm_apply_apply z
    rw [heq]
    exact isUnit_one
  let e := e₀.restrOpen W hW
  have he : (e : Base × ℝ → ProjectionTarget 3) = g := rfl
  refine ⟨crosscapSourceEquiv b t,e,
    ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),h0W⟩,?_,?_,?_,?_⟩
  · change f a+R (crosscapTargetShear β 0) = f a
    simp [crosscapTargetShear]
  · simpa only [he] using hg
  · intro y hy
    obtain ⟨u,hu⟩ := (e.map_target hy).2
    let D := (ContinuousLinearEquiv.ofUnit u).trans R
    have hD : D.toContinuousLinearMap = fderiv ℝ g (e.symm y) := by
      apply ContinuousLinearMap.ext
      intro z
      change R ((u : (Base × ℝ) →L[ℝ] (Base × ℝ)) z) = _
      rw [hu]
      exact R.apply_symm_apply _
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he,hD]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
  · exact hfactor
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_crosscap_normal_form (F : M → ProjectionTarget 3) (p q : M)
    (hp : p ∈ (chart q).source) {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ)
    (he : F =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q)
    (b : Bool) (t : ℝ) (hz : surfaceDirection φ b (chart q p,t) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t))) :
    ∃ (c : OpenPartialHomeomorph M Base)
      (e : OpenPartialHomeomorph (Base × ℝ) (ProjectionTarget 3)),
      p ∈ c.source ∧ c p = 0 ∧ 0 ∈ e.source ∧ e 0 = F p ∧
      ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ c.source, standardCrosscap (c x) ∈ e.source ∧ F x = e (standardCrosscap (c x))) := by
  let a := chart q p
  obtain ⟨S,e,h0e,he0,heS,heI,hfactor⟩ := quadratic_crosscap_normal_form hφ a b t hz hreg
  let h : Base ≃ₜ Base := (Homeomorph.addRight (-a)).trans S.symm.toHomeomorph
  let c₀ := (chart q).transHomeomorph h
  have hc₀ : (c₀ : M → Base) = fun x => S.symm (chart q x-a) := rfl
  have hc₀i : (c₀.symm : Base → M) = fun x => (chart q).symm (S x+a) := by
    funext x
    change (chart q).symm (S x - -a) = _
    rw [sub_neg_eq_add]
  have hpc : p ∈ c₀.source := hp
  have hcp : c₀ p = 0 := by rw [hc₀]; simp [a]
  have hcS : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c₀ c₀.source := by
    rw [hc₀]
    exact S.symm.contDiff.contMDiff.comp_contMDiffOn ((chart_smooth q).sub contMDiffOn_const)
  have hcI : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c₀.symm c₀.target := by
    rw [hc₀i]
    apply (chart_symm_smooth q).comp
      (S.contDiff.contMDiff.add contMDiff_const).contMDiffOn
    intro x hx
    change S x - -a ∈ (chart q).target at hx
    change S x+a ∈ (chart q).target
    simpa only [sub_neg_eq_add] using hx
  have hpval : F p = φ a := by
    have hh := he.eq_of_nhds
    change F p = centeredSurfaceTaylor φ a a at hh
    have ha := centeredSurfaceTaylor_value (f := φ) a 0
    have ha' : centeredSurfaceTaylor φ a a = φ a := by
      simpa only [add_zero,map_zero,smul_zero] using ha
    exact hh.trans ha'
  obtain ⟨U,hEq,hU,hpU⟩ := eventually_nhds_iff.mp he
  let W := U ∩ (c₀.source ∩ c₀ ⁻¹' (standardCrosscap ⁻¹' e.source))
  have hW : IsOpen W := hU.inter (c₀.isOpen_inter_preimage
    (e.open_source.preimage standardCrosscap_smooth.continuous))
  have hstd : standardCrosscap (0 : Base) = 0 := by
    apply Prod.ext
    · ext i
      fin_cases i <;> norm_num [standardCrosscap]
    · rfl
  have hpW : p ∈ W := ⟨hpU,hpc,by simpa only [mem_preimage,hcp,hstd] using h0e⟩
  let c := c₀.restrOpen W hW
  refine ⟨c,e,⟨hpc,hpW⟩,hcp,h0e,he0.trans hpval.symm,
    hcS.mono (fun _ hx => hx.1),?_,heS,heI,?_⟩
  · exact hcI.mono (fun x hx => hx.1)
  · intro x hx
    refine ⟨hx.2.2.2,?_⟩
    have hEqx := hEq x hx.2.1
    change F x = centeredSurfaceTaylor φ a (chart q x) at hEqx
    rw [hEqx]
    have hfac := hfactor (c₀ x)
    have hcoord : a+S (c₀ x) = chart q x := by
      rw [hc₀,S.apply_symm_apply]
      abel
    rw [hcoord] at hfac
    exact hfac
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public structure SurfaceCrosscapCoordinates (f : M → ProjectionTarget 3) (p : M) where
  source : OpenPartialHomeomorph M Base
  target : OpenPartialHomeomorph (Base × ℝ) (ProjectionTarget 3)
  source_mem : p ∈ source.source
  source_center : source p = 0
  target_mem : 0 ∈ target.source
  target_center : target 0 = f p
  source_smooth : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ source source.source
  source_inverse_smooth : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ source.symm source.target
  target_smooth : ContDiff ℝ ∞ target
  target_inverse_smooth : ContDiffOn ℝ ∞ target.symm target.target
  model_mem : ∀ x ∈ source.source, standardCrosscap (source x) ∈ target.source
  model_eq : ∀ x ∈ source.source, f x = target (standardCrosscap (source x))
theorem exists_standard_prepared_crosscap_map [CompactSpace M] [T2Space M] :
    ∃ f : M → ProjectionTarget 3,
      ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f ∧
      {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite ∧
      (∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y)) ∧
      (∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
        ∀ q, f q = f p → q = p) ∧
      ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
        Nonempty (SurfaceCrosscapCoordinates f p) := by
  obtain ⟨f,hf,hfin,hreg,hsimple,hrep⟩ := exists_simple_prepared_crosscap_map (M := M)
  refine ⟨f,hf,hfin,hreg,hsimple,?_⟩
  intro p hp
  obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hR⟩ := hrep p hp
  obtain ⟨c,e,hpc,hcp,h0e,he0,hcS,hcI,heS,heI,heq⟩ :=
    surface_crosscap_normal_form f p q hpq hφ he b t hz hR
  exact ⟨⟨c,e,hpc,hcp,h0e,he0,hcS,hcI,heS,heI,
    fun x hx => (heq x hx).1,fun x hx => (heq x hx).2⟩⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p : M}
namespace SurfaceCrosscapCoordinates
theorem double_pair (c : SurfaceCrosscapCoordinates f p) {x y : M}
    (hx : x ∈ c.source.source) (hy : y ∈ c.source.source)
    (hne : x ≠ y) (heq : f x = f y) :
    c.source x 0 = 0 ∧ c.source y 0 = 0 ∧
      c.source x 1 = -c.source y 1 ∧ c.source x 1 ≠ 0 := by
  have hcne : c.source x ≠ c.source y := fun h => hne (c.source.injOn hx hy h)
  apply (standardCrosscap_double_iff hcne).mp
  apply c.target.injOn (c.model_mem x hx) (c.model_mem y hy)
  rw [← c.model_eq x hx,← c.model_eq y hy]
  exact heq
end SurfaceCrosscapCoordinates
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def crosscapAxis : ℝ →L[ℝ] Base :=
  ContinuousLinearMap.pi ![0,ContinuousLinearMap.id ℝ ℝ]
lemma crosscapAxis_apply (t : ℝ) : crosscapAxis t = ![0,t] := by
  ext i
  fin_cases i <;> rfl
lemma crosscapAxis_injective : Function.Injective crosscapAxis := by
  intro x y he
  simpa only [crosscapAxis_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using congrFun he 1
lemma crosscapAxis_regular (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) crosscapAxis t) := by
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,Base) crosscapAxis t crosscapAxis :=
    crosscapAxis.hasFDerivAt.hasMFDerivAt
  exact hd.mfderiv.symm ▸ crosscapAxis_injective
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p : M}
namespace SurfaceCrosscapCoordinates
public def axisCurve (c : SurfaceCrosscapCoordinates f p) : ℝ → M := c.source.symm ∘ crosscapAxis
theorem axis_curve (c : SurfaceCrosscapCoordinates f p) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      ContMDiffOn 𝓘(ℝ) planeModel ∞ c.axisCurve U ∧
      (∀ t ∈ U, Function.Injective (mfderiv 𝓘(ℝ) planeModel c.axisCurve t)) ∧
      c.axisCurve 0 = p ∧
      (∀ t ∈ U, c.axisCurve t ∈ c.source.source ∧ c.source (c.axisCurve t) = ![0,t]) := by
  let U := crosscapAxis ⁻¹' c.source.target
  have hU : IsOpen U := c.source.open_target.preimage crosscapAxis.continuous
  have h0 : (0:ℝ) ∈ U := by
    change crosscapAxis 0 ∈ c.source.target
    rw [map_zero,← c.source_center]
    exact c.source.map_source c.source_mem
  have hk : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Base) ∞ crosscapAxis := crosscapAxis.contDiff.contMDiff
  have hs : ContMDiffOn 𝓘(ℝ) planeModel ∞ c.axisCurve U :=
    c.source_inverse_smooth.comp hk.contMDiffOn (fun _ ht => ht)
  have hdif : c.source.symm.MDifferentiable 𝓘(ℝ,Base) planeModel :=
    ⟨c.source_inverse_smooth.mdifferentiableOn (by simp),c.source_smooth.mdifferentiableOn (by simp)⟩
  refine ⟨U,hU,h0,hs,?_,?_,?_⟩
  · intro t ht
    change Function.Injective (mfderiv 𝓘(ℝ) planeModel (c.source.symm ∘ crosscapAxis) t)
    rw [mfderiv_comp t
      ((c.source_inverse_smooth.contMDiffAt (c.source.open_target.mem_nhds ht)).mdifferentiableAt (by simp))
      (hk.mdifferentiable (by simp) t)]
    exact (hdif.mfderiv_injective ht).comp (crosscapAxis_regular t)
  · change c.source.symm (crosscapAxis 0) = p
    rw [map_zero,← c.source_center,c.source.left_inv c.source_mem]
  · intro t ht
    exact ⟨c.source.map_target ht,(c.source.right_inv ht).trans (crosscapAxis_apply t)⟩
end SurfaceCrosscapCoordinates
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def timeCoordinateMap (φ : Base → ℝ) (x : Base) : Base := ![x 0,φ x]
lemma timeCoordinateMap_smooth {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (timeCoordinateMap φ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [timeCoordinateMap] using contDiff_apply ℝ ℝ (0:Fin 2)
  · simpa [timeCoordinateMap] using hφ
lemma timeCoordinateMap_regular {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : Base) (hvertical : fderiv ℝ φ p (crosscapAxis 1) = 1) :
    Function.Bijective (fderiv ℝ (timeCoordinateMap φ) p) := by
  let D : Base →L[ℝ] Base := ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0:Fin 2),fderiv ℝ φ p]
  have hD : HasFDerivAt (timeCoordinateMap φ) D p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasFDerivAt_apply (𝕜 := ℝ) 0 p
    · exact (hφ.differentiable (by simp) p).hasFDerivAt
  rw [hD.fderiv]
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro v hv
      have hv0 : v 0 = 0 := congrFun hv 0
      have hvφ : fderiv ℝ φ p v = 0 := congrFun hv 1
      have he : v = (v 1) • crosscapAxis 1 := by
        ext i
        fin_cases i <;> simp [crosscapAxis_apply,hv0]
      have hv1 : v 1 = 0 := by
        rw [he,map_smul,hvertical] at hvφ
        simpa only [smul_eq_mul,mul_one] using hvφ
      show v = 0
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    · exact bot_le
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp hi⟩
theorem triangular_time_coordinates {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : Base) (hvertical : fderiv ℝ φ p (crosscapAxis 1) = 1) :
    ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
      (e : Base → Base) = timeCoordinateMap φ ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  regular_plane_chart (timeCoordinateMap_smooth hφ) p (timeCoordinateMap_regular hφ p hvertical)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
theorem smooth_arc_time_derivative (P : SmoothCompactArc planeModel M)
    {F : M → ℝ} (hF : ContMDiff planeModel 𝓘(ℝ) ∞ F)
    (hFP : ∀ t ∈ Icc P.start P.finish, F (P.curve t) = t)
    {t : ℝ} (ht : t ∈ Icc P.start P.finish) :
    deriv (F ∘ P.curve) t = 1 ∧
      mfderiv planeModel 𝓘(ℝ) F (P.curve t)
        (mfderiv 𝓘(ℝ) planeModel P.curve t 1) = 1 ∧
      Function.Surjective (mfderiv planeModel 𝓘(ℝ) F (P.curve t)) := by
  have hPt := P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht))
  have hcomp : DifferentiableAt ℝ (F ∘ P.curve) t :=
    ((hF.contMDiffAt.comp t hPt).contDiffAt).differentiableAt (by simp)
  have hwithin : HasDerivWithinAt (F ∘ P.curve) 1 (Icc P.start P.finish) t :=
    (hasDerivWithinAt_id t (Icc P.start P.finish)).congr_of_mem hFP ht
  have hderiv : deriv (F ∘ P.curve) t = 1 :=
    ((uniqueDiffOn_Icc P.start_lt_finish) t ht).eq_deriv (Icc P.start P.finish)
      hcomp.hasDerivAt.hasDerivWithinAt hwithin
  have heval : mfderiv planeModel 𝓘(ℝ) F (P.curve t)
      (mfderiv 𝓘(ℝ) planeModel P.curve t 1) = 1 := by
    rw [← ContinuousLinearMap.comp_apply,← mfderiv_comp t
      (hF.mdifferentiable (by simp) (P.curve t)) (hPt.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    change fderiv ℝ (F ∘ P.curve) t 1 = 1
    rw [fderiv_apply_one_eq_deriv,hderiv]
  refine ⟨hderiv,heval,?_⟩
  intro y
  change ℝ at y
  refine ⟨y • mfderiv 𝓘(ℝ) planeModel P.curve t 1,?_⟩
  rw [map_smul,heval]
  change y * (1:ℝ) = y
  exact mul_one y
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m18 : Prop := ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F], IsOpen {K : E →L[ℝ] F | Function.Surjective ⇑K}
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m18
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → OAI.SM.m14 → OAI.SM.m15 → OAI.SM.m16 → OAI.SM.m17 → OAI.SM.m18 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
