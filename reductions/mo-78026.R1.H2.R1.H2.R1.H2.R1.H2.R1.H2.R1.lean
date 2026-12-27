import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
public lemma oai_inv_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E →L[ℝ] E} (hf : f.IsInvertible) :
    ∀ᶠ g : E →L[ℝ] E in nhds f, g.IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  have hu : IsUnit (e : E →L[ℝ] E) := ⟨ContinuousLinearEquiv.toUnit e, rfl⟩
  filter_upwards [Units.isOpen.mem_nhds hu] with g hg
  obtain ⟨u, rfl⟩ := hg
  exact ⟨ContinuousLinearEquiv.ofUnit u, rfl⟩
section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance inputFreeQuadraticFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputFreeQuadraticFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputFreeQuadraticDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputFreeQuadraticDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputFreeQuadraticSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputFreeQuadraticSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem input_atlas_free_quadratic_correction_fixed_phase
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : A.centers × Fin 3 → M → ℝ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          φ k l)) x))
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ {n : A.centers → ℕ}
        {P : (k : A.centers) → Fin 3 → Fin (n k) → JetPolynomial.Expression}
        (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ),
      ∀ (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
      (D : ℕ → ℝ) (_hD : ∀ m, 0 ≤ D m)
    (C : ℕ → ℝ) (_hC : ∀ m, 0 ≤ C m) (q : ℕ),
    ∃ Cv Ct : ℕ → ℝ,
      (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ B : ℝ,
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
      ∀ {τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → (∀ a : A.centers × Fin 3, A.freeGlobalPhase d a.1 a.2 = φ a) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, A.ShiftedBound 2 m s (D m) G) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ m, A.TensorWeightedBound s m (C m) u) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2 * Cv m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (δ^2 * (τ/s)^(q+1) * Ct m)
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) + A.atlasFreeQuadraticOscillation d hρ δ q u)) := by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_global_quadratic_cancellation_all_profiles F hF φ hφ
    (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
    (fun a => isClosed_tsupport (A.weight a.1)) hImm hgood
  refine ⟨ρ₀,hρ₀,?_⟩
  intro n P p ρ R hρ r reference D hD C hC q
  let N := fun m => Finset.univ.sup
    (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q (m+1))
  choose a ha hamp using fun m =>
    A.uniform_atlas_amplitude_reads p hρ r reference q (m+1) (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩ := hall D a hD
    (fun m => zero_le_one.trans (ha m)) q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ s d hfit hphase hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  let Z := fun a : A.centers × Fin 3 => A.freeGlobalAmplitude d hρ δ q u a.1 a.2
  have hZ (a) : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a) :=
    A.freeGlobalAmplitude_smooth d hρ δ q u a.1 a.2
  have hsp (a) : tsupport (Z a) ⊆ tsupport (A.weight a.1) :=
    A.freeGlobalAmplitude_tsupport d hρ δ q u hK a.1 a.2
  have hreads (k a₀ m) : WeightedEstimates.WeightedBound univ s (m+1)
      (a m*(δ*τ)) (A.vectorPlaneRead k (Z a₀)) :=
    hamp m d hfit hτ hs hτs hs1 δ hδ u hu hball (hbu (N m)) k a₀.1 a₀.2
  obtain ⟨W,hW,hsize,hres⟩ := hcorr G hG B hB hBρ hb τ δ s hτ hs hτs hs1 hδ hd Z hZ hsp hreads
  have hph (a : A.centers × Fin 3) : A.freeGlobalPhase d a.1 a.2 = φ a := hphase a
  refine ⟨W,hW,hsize,?_⟩
  intro m
  rw [A.atlas_quadratic_oscillation_eq_global d hρ δ q u hK]
  simpa only [atlasGlobalNonzero,hph] using hres m
theorem input_atlas_free_quadratic_correction
    {n : A.centers → ℕ} {P : (k : A.centers) → Fin 3 → Fin (n k) → JetPolynomial.Expression}
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r r₀ : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (d₀ : ∀ i, ChartedMeanFamilyData (P i) 0 1 1 (r₀ i) ρ R (reference i))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) k l)) x))
    (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (q : ℕ) :
    ∃ (ρ₀ : ℝ) (Cv Ct : ℕ → ℝ), 0 < ρ₀ ∧
      (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ B : ℝ,
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
      ∀ {τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → (∀ i, (d i).phase = (d₀ i).phase) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, A.ShiftedBound 2 m s (D m) G) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ m, A.TensorWeightedBound s m (C m) u) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2 * Cv m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (δ^2 * (τ/s)^(q+1) * Ct m)
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) + A.atlasFreeQuadraticOscillation d hρ δ q u)) := by
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_atlas_free_quadratic_correction_fixed_phase F hF
    (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2)
    (fun a => A.freeGlobalPhase_smooth d₀ a.1 a.2) hImm hgood
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩ := hall p hρ r reference D hD C hC q
  refine ⟨ρ₀,Cv,Ct,hρ₀,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ s d hfit hphase hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  apply hcorr G hG B hB hBρ hb d hfit ?_ hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  intro a
  unfold freeGlobalPhase
  rw [hphase a.1]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance inputSmallAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputSmallAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputSmallAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputSmallAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputSmallAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputSmallAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem input_atlas_small_increment_fixed_phase
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : A.centers × Fin 3 → M → ℝ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          φ k l)) x))
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ {n : A.centers → ℕ}
        {P : (k : A.centers) → Fin 3 → Fin (n k) → JetPolynomial.Expression}
        (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ),
      ∀ (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
      (D : ℕ → ℝ) (_hD : ∀ m, 0 ≤ D m)
    (C E : ℕ → ℝ) (_hC : ∀ m, 0 ≤ C m) (_hE : ∀ m, 0 ≤ E m) (q : ℕ),
    ∃ B T : ℕ → ℝ,
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ {τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → (∀ a : A.centers × Fin 3, A.freeGlobalPhase d a.1 a.2 = φ a) →
      (∀ i, (d i).G = A.jetChartMap i G) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, A.ShiftedBound 2 m s (D m) G) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ → ∀ u H : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ m, A.TensorWeightedBound s m (C m) u) →
      (∀ m, A.TensorWeightedBound τ m (E m*δ^2*(τ/s)^(q+1))
        (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H)) →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_atlas_free_quadratic_correction_fixed_phase F hF φ hφ hImm hgood
  refine ⟨ρ₀,hρ₀,?_⟩
  intro n P p ρ R hρ r reference D hD C E hC hE q
  let N := fun m => Finset.univ.sup
    (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
  choose Af hAf hfree using fun m => A.uniform_atlas_free_size p hρ r reference q m (C (N m)) (hC (N m))
  choose Ef hEf hfreeRes using fun m => A.uniform_atlas_free_residual p hρ r reference q m (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩ := hall p hρ r reference D hD C hC q
  let L : ℝ := ‖spaceCoordinates.symm.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  choose D hD hincrement using fun m => A.atlas_free_forced_increment_bound m
    (L*Af (m+1)) (L*Cv (m+1))
    (mul_nonneg hL (zero_le_one.trans (hAf (m+1)))) (mul_nonneg hL (hCv (m+1)))
  let B := fun m => L*(Af m+Cv m)
  let T := fun m => Ef m+Ct m+E m+D m
  have hB (m) : 0 ≤ B m := mul_nonneg hL (add_nonneg (zero_le_one.trans (hAf m)) (hCv m))
  have hT (m) : 0 ≤ T m := by
    dsimp [T]
    exact add_nonneg (add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)) (hD m)
  refine ⟨B,T,hB,hT,?_⟩
  intro G hG b hb hbρ hclose τ s d hfit hphase hdG hτ hs hτs hs1 hd hK δ hδ hδτ u H hu hH hball hbu hmean
  have hτ1 : τ ≤ 1 := hτs.trans hs1
  have hη : τ/s ≤ 1 := (div_le_one₀ hs).mpr hτs
  obtain ⟨W,hW,hwsize,hwres⟩ := hcorr G hG b hb hbρ hclose d hfit hphase hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  let U := spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u
  let V := spaceCoordinates.symm ∘ W
  have hUr := A.atlasFreeOscillation_smooth d hρ δ q u
  have hU : ContMDiff planeModel spaceModel ∞ U := spaceCoordinates.symm.contDiff.contMDiff.comp hUr
  have hV : ContMDiff planeModel spaceModel ∞ V := spaceCoordinates.symm.contDiff.contMDiff.comp hW
  have hbU (m) : A.WeightedBound τ m ((L*Af m)*(δ*τ)) U := by
    have hh := A.weightedBound_clm spaceCoordinates.symm.toContinuousLinearMap hUr hτ.le
      (hfree m d hfit hτ hs hτs hs1 (le_refl 0)
        (by simpa only [zero_div,add_zero] using hη) δ hδ u hu hball (hbu (N m)))
    convert hh using 1 <;> dsimp [U,L]
    all_goals ring
  have hbV (m) : A.WeightedBound τ m ((L*Cv m)*δ^2) V := by
    have hh := A.weightedBound_clm spaceCoordinates.symm.toContinuousLinearMap hW hτ.le (hwsize m)
    convert hh using 1 <;> dsimp [V,L]
    all_goals ring
  have hlin (m) : A.TensorWeightedBound τ m (Ef m*(δ*τ)*(τ/s)^(q+1)) (linearMetricTensor G U) :=
    hfreeRes m G hG d hdG hfit hτ hs hτs hs1 hK δ hδ u hu hball (hbu (N m))
  refine ⟨U+V,hU.add hV,?_,?_⟩
  · intro m k
    apply ((A.weightedBound_add hU hV hτ.le (hbU m) (hbV m)) k).mono_const
    have hsmall : δ^2 ≤ δ*τ := by nlinarith
    calc
      (L*Af m)*(δ*τ)+(L*Cv m)*δ^2 ≤ (L*Af m)*(δ*τ)+(L*Cv m)*(δ*τ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (mul_nonneg hL (hCv m)))
      _ = B m*(δ*τ) := by dsimp [B]; ring
  · intro m k
    have hforced : A.TensorWeightedBound τ m (Ct m*δ^2*(τ/s)^(q+1))
        (linearMetricTensor G V + A.atlasFreeQuadraticOscillation d hρ δ q u) := by
      convert hwres m using 1
      ring
    have hh := hincrement m d hρ δ q u hK G V hG hV H hH hτ hτ1 hδ hδτ
      (Ef m*(δ*τ)*(τ/s)^(q+1)) (Ct m*δ^2*(τ/s)^(q+1)) (E m*δ^2*(τ/s)^(q+1))
      (hbU (m+1)) (hbV (m+1)) (hlin m) hforced (hmean m)
    apply (hh k).mono_const
    have hd1 : δ ≤ 1 := hδτ.trans hτ1
    have hdt : δ*τ ≤ δ := mul_le_of_le_one_right hδ hτ1
    have hd2 : δ^2 ≤ δ := by nlinarith
    have hp : 0 ≤ (τ/s)^(q+1) := pow_nonneg (div_nonneg hτ.le hs.le) _
    have hx : 0 ≤ δ^3/τ := by positivity
    calc
      Ef m*(δ*τ)*(τ/s)^(q+1) + Ct m*δ^2*(τ/s)^(q+1) + E m*δ^2*(τ/s)^(q+1) + D m*(δ^3/τ)
          ≤ (Ef m+Ct m+E m)*(δ*(τ/s)^(q+1))+D m*(δ^3/τ) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt (zero_le_one.trans (hEf m))) hp
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (hCt m)) hp
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (hE m)) hp
        nlinarith only [h1,h2,h3]
      _ ≤ T m*(δ*(τ/s)^(q+1)+δ^3/τ) := by
        dsimp [T]
        have hmain : 0 ≤ δ*(τ/s)^(q+1) := mul_nonneg hδ hp
        have hsum : 0 ≤ Ef m+Ct m+E m := add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)
        nlinarith [mul_nonneg (hD m) hmain,mul_nonneg hsum hx]
theorem input_atlas_small_increment
    {n : A.centers → ℕ} {P : (k : A.centers) → Fin 3 → Fin (n k) → JetPolynomial.Expression}
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r r₀ : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (d₀ : ∀ i, ChartedMeanFamilyData (P i) 0 1 1 (r₀ i) ρ R (reference i))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) k l)) x))
    (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (C E : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (hE : ∀ m, 0 ≤ E m) (q : ℕ) :
    ∃ (ρ₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ {τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → (∀ i, (d i).phase = (d₀ i).phase) →
      (∀ i, (d i).G = A.jetChartMap i G) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, A.ShiftedBound 2 m s (D m) G) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ → ∀ u H : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ m, A.TensorWeightedBound s m (C m) u) →
      (∀ m, A.TensorWeightedBound τ m (E m*δ^2*(τ/s)^(q+1))
        (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H)) →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_atlas_small_increment_fixed_phase F hF
    (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2)
    (fun a => A.freeGlobalPhase_smooth d₀ a.1 a.2) hImm hgood
  obtain ⟨B,T,hB,hT,hstep⟩ := hall p hρ r reference D hD C E hC hE q
  refine ⟨ρ₀,B,T,hρ₀,hB,hT,?_⟩
  intro G hG b hb hbρ hclose τ s d hfit hphase hdG hτ hs hτs hs1 hd hK δ hδ hδτ u H
    hu hH hball hbu hmean
  apply hstep G hG b hb hbρ hclose d hfit ?_ hdG hτ hs hτs hs1 hd hK δ hδ hδτ u H
    hu hH hball hbu hmean
  intro a
  unfold freeGlobalPhase
  rw [hphase a.1]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes RootMean WeightedEstimates FiniteMean
lemma chartLeadingTensor_apply (b : SmallModes.Base → ℝ) (e : SmallModes.Base → SmallModes.Base)
    (x : SmallModes.Base) (k : Fin 3) :
    chartLeadingTensor b e x k = b (e x) ^ 2 *
      (fderiv ℝ e x (firstDirection k)).1 * (fderiv ℝ e x (secondDirection k)).1 := by
  change evaluate (fun i => b (e x) ^ 2 * (firstDirection i).1 * (secondDirection i).1)
    (fderiv ℝ e x (firstDirection k)) (fderiv ℝ e x (secondDirection k)) = _
  simp [evaluate, firstDirection, secondDirection, SmallModes.dx, SmallModes.dy]
namespace PolynomialSolveData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P ε G hG φ K τ s)
lemma phase_derivative {x : SmallModes.Base} (hx : x ∈ c.e.source) (v : SmallModes.Base) :
    (fderiv ℝ c.e x v).1 = fderiv ℝ (coordinatePhase φ) x v := by
  have he : (fun y => (c.e y).1) =ᶠ[nhds x] coordinatePhase φ := by
    filter_upwards [c.e.open_source.mem_nhds hx] with y hy using c.phase y hy
  have hd := (c.smoothForward.contDiffAt (c.e.open_source.mem_nhds hx)).differentiableAt (by simp)
  rw [← he.fderiv_eq, fderiv.fst hd]
  rfl
lemma leadingField_apply (b : SupportedField (F := ℝ) c.chartCompact) (x : SmallModes.Base) :
    c.leadingField b x = c.e.source.indicator (fun y k => b (c.e y) ^ 2 *
      fderiv ℝ (coordinatePhase φ) y (firstDirection k) *
      fderiv ℝ (coordinatePhase φ) y (secondDirection k)) x := by
  by_cases hx : x ∈ c.e.source
  · simp only [leadingField, realTensorChartPull_apply, Set.indicator_of_mem hx]
    change chartLeadingTensor b c.e x = _
    ext k
    rw [chartLeadingTensor_apply, c.phase_derivative hx, c.phase_derivative hx]
  · simp only [leadingField, realTensorChartPull_apply, Set.indicator_of_notMem hx]
end PolynomialSolveData
namespace ChartedMeanData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} {c : PolynomialSolveData P ε G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ChartedMeanData c r ρ R reference)
lemma leading_apply (hρ : 0 < ρ) {A : SmallModes.Base → Tensor}
    (hA : ContDiff ℝ ∞ A) (hball : InTrialBall Set.univ reference r A) (x : SmallModes.Base) :
    d.leading hρ A x = c.e.source.indicator (fun y k => d.cutoff (c.e y) ^ 2 *
      d.form (c.e y) (A y) * fderiv ℝ (coordinatePhase φ) y (firstDirection k) *
      fderiv ℝ (coordinatePhase φ) y (secondDirection k)) x := by
  change c.leadingField (d.amplitude hρ A) x = _
  rw [c.leadingField_apply]
  by_cases hx : x ∈ c.e.source
  · simp only [Set.indicator_of_mem hx]
    have ha := c.trialAmplitude_apply d.cutoff d.form d.localBounds hρ hA.contDiffOn
      (fun y _ => hball y (Set.mem_univ y)) (c.e x)
    have hpos := coefficient_trial_range d.localBounds.invInto d.localBounds.margin
      (fun y _ => hball y (Set.mem_univ y)) (c.e.map_source hx)
    have hn : 0 ≤ coefficient d.form c.e.symm A (c.e x) := hρ.le.trans hpos.1
    have hn' : 0 ≤ d.form (c.e x) (A x) := by
      simpa only [coefficient, c.e.left_inv hx] using hn
    ext k
    change c.trialAmplitude d.cutoff d.form d.localBounds hρ A (c.e x) ^ 2 * _ * _ = _
    rw [ha]
    simp only [phaseAmplitude, mul_pow, coefficient, c.e.left_inv hx, Real.sq_sqrt hn']
  · simp only [Set.indicator_of_notMem hx]
end ChartedMeanData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes RootMean WeightedEstimates FiniteMean PhaseGeometry
lemma covectorSquare_directions (ξ : SmallModes.Base) (k : Fin 3) :
    covectorSquare ξ k = phaseLinear ξ (firstDirection k) * phaseLinear ξ (secondDirection k) := by
  fin_cases k <;> simp [covectorSquare, firstDirection, secondDirection, phaseLinear_apply,
    SmallModes.dx, SmallModes.dy] <;> ring
theorem charted_cutoff_leading {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {ε τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} {c : PolynomialSolveData P ε G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ChartedMeanData c r ρ R reference) (hρ : 0 < ρ)
    (χ : SmallModes.Base → ℝ) (Q : Tensor →L[ℝ] ℝ) (ξ : SmallModes.Base) (w : ℝ)
    (hw : w ≠ 0) (hphase : coordinatePhase φ = phaseLinear (w • ξ))
    (hcutoff : ∀ x ∈ c.e.source, d.cutoff (c.e x) = χ x / w)
    (hform : ∀ x ∈ c.e.source, d.form (c.e x) = Q)
    (hsupport : tsupport χ ⊆ c.e.source) {A : SmallModes.Base → Tensor}
    (hA : ContDiff ℝ ∞ A) (hball : InTrialBall Set.univ reference r A) (x : SmallModes.Base) :
    d.leading hρ A x = (χ x)^2 • (Q (A x) • covectorSquare ξ) := by
  rw [d.leading_apply hρ hA hball]
  by_cases hx : x ∈ c.e.source
  · rw [Set.indicator_of_mem hx]
    have hd (v : SmallModes.Base) : fderiv ℝ (coordinatePhase φ) x v = w * phaseLinear ξ v := by
      rw [hphase, (phaseLinear (w • ξ)).fderiv]
      simp only [phaseLinear_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    ext k
    simp only [hcutoff x hx, hform x hx, hd, Pi.smul_apply, smul_eq_mul,
      covectorSquare_directions]
    field_simp [hw]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h))
    simp only [Set.indicator_of_notMem hx, hz, zero_pow (by decide : 2 ≠ 0), zero_smul]
theorem charted_partition_leading {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {ε τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Fin 3 → Base → ℝ}
    {K : Fin 3 → Compacts Base} {s : ℝ≥0}
    {c : ∀ j, PolynomialSolveData P ε G hG (φ j) (K j) τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ∀ j, ChartedMeanData (c j) r ρ R reference) (hρ : 0 < ρ)
    (χ : SmallModes.Base → ℝ) (Q : PhaseBasis) (w : Fin 3 → ℝ)
    (hw : ∀ j, w j ≠ 0) (hphase : ∀ j, coordinatePhase (φ j) = phaseLinear (w j • Q.ξ j))
    (hcutoff : ∀ j x, x ∈ (c j).e.source → (d j).cutoff ((c j).e x) = χ x / w j)
    (hform : ∀ j x, x ∈ (c j).e.source → (d j).form ((c j).e x) = Q.Q j)
    (hsupport : ∀ j, tsupport χ ⊆ (c j).e.source) {A : SmallModes.Base → Tensor}
    (hA : ContDiff ℝ ∞ A) (hball : InTrialBall Set.univ reference r A) :
    chartedFamilyLeading d hρ A = fun x => (χ x)^2 • A x := by
  funext x
  change (∑ j : Fin 3, (d j).leading hρ A x) = _
  simp_rw [charted_cutoff_leading _ hρ χ _ _ _ (hw _) (hphase _) (hcutoff _) (hform _)
    (hsupport _) hA hball]
  rw [← Finset.smul_sum, Q.decomposition]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance iterationModelNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance iterationModelSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance iterationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance iterationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance iterationSectionTensorNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance iterationSectionTensorSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorEncodeLM : (∀ x : M, CovariantTwoTensor x) →ₗ[ℝ] (Base → A.centers → TensorFiber) where
  toFun := A.tensorEncode
  map_add' := A.tensorEncode_add
  map_smul' := A.tensorEncode_smul
public def tensorDecodeLM : (Base → A.centers → TensorFiber) →ₗ[ℝ] (∀ x : M, CovariantTwoTensor x) where
  toFun := A.tensorDecode
  map_add' := A.tensorDecode_add
  map_smul' := A.tensorDecode_smul
public def tensorProjectLM : (Base → A.centers → TensorFiber) →ₗ[ℝ] (Base → A.centers → TensorFiber) :=
  A.tensorEncodeLM.comp A.tensorDecodeLM
public def tensorMeanOperator
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x)
    (f : Base → A.centers → TensorFiber) : Base → A.centers → TensorFiber :=
  A.tensorEncode (T (A.tensorDecode f))
lemma tensorMeanOperator_project
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x)
    (f : Base → A.centers → TensorFiber) :
    A.tensorProjectLM (A.tensorMeanOperator T f) = A.tensorMeanOperator T f :=
  A.tensorProject_encode _
lemma tensorMean_trial_project (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x) (j : ℕ) :
    A.tensorProjectLM (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j) =
      fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j := by
  induction j with
  | zero => exact A.tensorProject_encode H
  | succ j _ =>
    change A.tensorProjectLM (A.tensorEncode H - A.tensorMeanOperator T
      (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j)) = _
    rw [(A.tensorProjectLM).map_sub,show A.tensorProjectLM (A.tensorEncode H) = A.tensorEncode H from
      A.tensorProject_encode H,A.tensorMeanOperator_project]
    rfl
public def tensorMeanTrial (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x) (j : ℕ) :
    ∀ x : M, CovariantTwoTensor x :=
  A.tensorDecode (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j)
lemma tensorEncode_meanTrial (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x) (j : ℕ) :
    A.tensorEncode (A.tensorMeanTrial H T j) =
      fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j :=
  A.tensorMean_trial_project H T j
lemma tensorMeanTrial_zero (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x) :
    A.tensorMeanTrial H T 0 = H := A.tensorDecode_encode H
lemma tensorMeanTrial_succ (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x) (j : ℕ) :
    A.tensorMeanTrial H T (j + 1) = H - T (A.tensorMeanTrial H T j) := by
  change A.tensorDecode (A.tensorEncode H - A.tensorMeanOperator T
    (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j)) = _
  rw [A.tensorDecode_sub, A.tensorDecode_encode]
  change H - A.tensorDecode (A.tensorEncode (T (A.tensorMeanTrial H T j))) = _
  rw [A.tensorDecode_encode]
lemma tensorEncode_meanResidual (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x) (j : ℕ) :
    A.tensorEncode (A.tensorMeanTrial H T j + T (A.tensorMeanTrial H T j) - H) =
      fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j +
        A.tensorMeanOperator T (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j) -
        A.tensorEncode H := by
  rw [A.tensorEncode_sub, A.tensorEncode_add, A.tensorEncode_meanTrial]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance decodedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance decodedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance decodedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance decodedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance decodedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance decodedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensorPlaneRead_decode_sub (i : A.centers) (f g : Base → A.centers → TensorFiber) :
    A.tensorPlaneRead i (A.tensorDecode (f-g)) =
      A.tensorPlaneRead i (A.tensorDecode f) - A.tensorPlaneRead i (A.tensorDecode g) := by
  rw [A.tensorDecode_sub, A.tensorPlaneRead_sub]
theorem tensorPlaneRead_decode_bound (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (i : A.centers) (f : Base → A.centers → TensorFiber) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (D*C) (A.tensorPlaneRead i (A.tensorDecode f)) := by
  classical
  obtain ⟨E,hE,he⟩ := A.tensorDecode_bound m
  choose D hD hd using fun i : A.centers => A.tensorPlaneRead_bound i m
  let B : ℝ := (∑ i : A.centers, D i) * E
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro i f s C hs hs1 hC hf hb
  have hh := hd i (A.tensorDecode f) s (E*C) hs hs1 (mul_nonneg hE hC)
    (A.tensorDecode_smooth hf) (he f s C hs hs1 hC hf hb)
  apply hh.mono_const
  have hi : D i ≤ ∑ j : A.centers, D j :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  calc
    D i * (E*C) = (D i * E)*C := by ring
    _ ≤ B*C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hE) hC
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hC
theorem tensorPlaneRead_decode_ball : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (reference : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (reference x)) →
    ∀ (f : Base → A.centers → TensorFiber) (r : ℝ), 0 ≤ r → ContDiff ℝ ∞ f →
      InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
      InTrialBall univ (A.tensorPlaneRead i reference) (D*r) (A.tensorPlaneRead i (A.tensorDecode f)) := by
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRead_decode_bound 0
  refine ⟨D+1,by linarith,?_⟩
  intro reference href f r hr hf hb i x _
  have hdiff : ContDiff ℝ ∞ (f-A.tensorEncode reference) := hf.sub (A.tensorEncode_smooth href)
  have hbound : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 0 r (f-A.tensorEncode reference) := by
    intro j hj y hy
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero, Pi.sub_apply] using (hb y hy).le
  have hh := (hd i (f-A.tensorEncode reference) 1 r zero_lt_one le_rfl hr hdiff hbound).norm_le
    (mem_univ x)
  rw [A.tensorPlaneRead_decode_sub, A.tensorDecode_encode] at hh
  have hrpos : 0 < r := (norm_nonneg (f 0 - A.tensorEncode reference 0)).trans_lt (hb 0 (mem_univ 0))
  exact hh.trans_lt (by nlinarith)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance atlasMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def atlasMean (μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor)
    (u : ∀ x : M, CovariantTwoTensor x) : ∀ x : M, CovariantTwoTensor x :=
  A.tensorPlaneRestore (fun i => μ i (A.tensorPlaneRead i u))
omit [CompactSpace M] in
lemma atlasMean_symmetric
    (μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor)
    (u : ∀ x : M, CovariantTwoTensor x) : ∀ p v w, A.atlasMean μ u p v w = A.atlasMean μ u p w v :=
  A.tensorPlaneRestore_symmetric _
omit [CompactSpace M] in
lemma atlasMean_sub
    (μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor)
    (u v : ∀ x : M, CovariantTwoTensor x) :
    A.atlasMean μ u - A.atlasMean μ v = A.tensorPlaneRestore
      (fun i => μ i (A.tensorPlaneRead i u) - μ i (A.tensorPlaneRead i v)) :=
  (A.tensorPlaneRestore_sub _ _).symm
public def tensorReadBallConstant : ℝ := Classical.choose A.tensorPlaneRead_decode_ball
lemma one_le_tensorReadBallConstant : 1 ≤ A.tensorReadBallConstant :=
  (Classical.choose_spec A.tensorPlaneRead_decode_ball).1
lemma tensorReadBallConstant_ball
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (f : Base → A.centers → TensorFiber) (r : ℝ) (hr : 0 ≤ r)
    (hf : ContDiff ℝ ∞ f) (hb : InTrialBall univ (A.tensorEncode reference) r f)
    (i : A.centers) :
    InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r)
      (A.tensorPlaneRead i (A.tensorDecode f)) :=
  (Classical.choose_spec A.tensorPlaneRead_decode_ball).2 reference href f r hr hf hb i
public def tensorTrialRadius (r₁ : ℝ) : ℝ := r₁/(2*A.tensorReadBallConstant)
lemma tensorTrialRadius_pos {r₁ : ℝ} (hr₁ : 0 < r₁) : 0 < A.tensorTrialRadius r₁ :=
  div_pos hr₁ (mul_pos (by norm_num)
    (zero_lt_one.trans_le A.one_le_tensorReadBallConstant))
lemma tensorReadBallConstant_mul_trialRadius (r₁ : ℝ) :
    A.tensorReadBallConstant*A.tensorTrialRadius r₁ = r₁/2 := by
  have hD : A.tensorReadBallConstant ≠ 0 :=
    (zero_lt_one.trans_le A.one_le_tensorReadBallConstant).ne'
  unfold tensorTrialRadius
  field_simp [hD]
lemma tensorTrialRadius_margin {r₁ : ℝ} (hr₁ : 0 ≤ r₁) :
    A.tensorReadBallConstant*A.tensorTrialRadius r₁ ≤ r₁ := by
  rw [A.tensorReadBallConstant_mul_trialRadius]
  linarith
theorem atlasMean_majorants_fixed_ball
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (L : ℕ) (B K : ℕ → ℝ → ℝ)
    (hB : ∀ m C, 1 ≤ C → 1 ≤ B m C) (hK : ∀ m C, 1 ≤ C → 1 ≤ K m C) :
    ∀ r : ℝ, 0 ≤ r →
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ η : ℝ, 0 < η →
      ∀ μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor,
      (∀ i f, ContDiff ℝ ∞ f → InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        ContDiff ℝ ∞ (μ i f)) →
      (∀ i m C f, 1 ≤ C → ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (η * B m C) (μ i f)) →
      (∀ i m C D f g, 1 ≤ C → 0 ≤ D → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) D (f-g) →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (K m C * η * D) (μ i f - μ i g)) →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator (A.atlasMean μ))) β κ := by
  classical
  have hball := A.tensorReadBallConstant_ball
  intro r hr
  choose D hD hd using A.tensorPlaneRead_decode_bound
  choose E hE he using A.tensorPlaneRestore_bound
  let β : ℕ → ℝ → ℝ := fun m C => max 1 (E m * B m (D (m+L)*C))
  let κ : ℕ → ℝ → ℝ := fun m C => max 1 (E m * K m (D (m+L)*C) * D (m+L))
  refine ⟨(fun f hf hb i => hball reference href f r hr hf hb i),β,κ,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  have hb0 (f : Base → A.centers → TensorFiber) (hf : ContDiff ℝ ∞ f)
      (hb : InTrialBall univ (A.tensorEncode reference) r f) (i : A.centers) :=
    hball reference href f r hr hf hb i
  have hf0 (f : Base → A.centers → TensorFiber) (hf : ContDiff ℝ ∞ f) (i : A.centers) :=
    A.tensorPlaneRead_smooth i (A.tensorDecode_smooth hf)
  have hms (f : Base → A.centers → TensorFiber) (hf : ContDiff ℝ ∞ f)
      (hb : InTrialBall univ (A.tensorEncode reference) r f) :
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (A.atlasMean μ (A.tensorDecode f) x)) :=
    A.tensorPlaneRestore_smooth (fun i => hsm i _ (hf0 f hf i) (hb0 f hf hb i))
  apply rescaledMean_bounds uniqueDiffOn_univ hη
  · exact fun m C _ => le_max_left _ _
  · exact fun m C _ => le_max_left _ _
  · intro f hf hb
    exact (A.tensorEncode_smooth (hms f (contDiffOn_univ.mp hf) hb)).contDiffOn
  · intro m C f hC hf hb hbf
    have hfs := contDiffOn_univ.mp hf
    have hDC : 1 ≤ D (m+L)*C := one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i : A.centers) := hv i m (D (m+L)*C) _ hDC (hf0 f hfs i) (hb0 f hfs hb i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf)
    have hg := he m (fun i => μ i (A.tensorPlaneRead i (A.tensorDecode f))) s
      (η * B m (D (m+L)*C)) hs hs1 (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))
      (fun i => hsm i _ (hf0 f hfs i) (hb0 f hfs hb i)) hl
    have henc := A.tensorEncode_bound (hms f hfs hb) hs
      (mul_nonneg (hE m) (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))) hg
    apply henc.mono_const
    calc
      _ = η * (E m * B m (D (m+L)*C)) := by ring
      _ ≤ η * β m C := mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
  · intro m C D' f g hC hD' hf hg hbf hbg hbf' hbg' hfg
    have hfs := contDiffOn_univ.mp hf
    have hgs := contDiffOn_univ.mp hg
    have hDC : 1 ≤ D (m+L)*C := one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i : A.centers) := hdiff i m (D (m+L)*C) (D (m+L)*D') _ _ hDC
      (mul_nonneg (zero_le_one.trans (hD _)) hD') (hf0 f hfs i) (hf0 g hgs i)
      (hb0 f hfs hbf i) (hb0 g hgs hbg i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf')
      (hd (m+L) i g s C hs hs1 (zero_le_one.trans hC) hgs hbg')
      (by rw [← A.tensorPlaneRead_decode_sub]; exact
        hd (m+L) i (f-g) s D' hs hs1 hD' (hfs.sub hgs) hfg)
    have hnon : 0 ≤ K m (D (m+L)*C) * η * (D (m+L)*D') :=
      mul_nonneg (mul_nonneg (zero_le_one.trans (hK _ _ hDC)) hη.le)
        (mul_nonneg (zero_le_one.trans (hD _)) hD')
    have hb := he m (fun i => μ i (A.tensorPlaneRead i (A.tensorDecode f)) -
      μ i (A.tensorPlaneRead i (A.tensorDecode g))) s _ hs hs1 hnon
      (fun i => (hsm i _ (hf0 f hfs i) (hb0 f hfs hbf i)).sub
        (hsm i _ (hf0 g hgs i) (hb0 g hgs hbg i))) hl
    rw [← A.atlasMean_sub μ] at hb
    have hsec := (hms f hfs hbf).sub_section (hms g hgs hbg)
    have henc := A.tensorEncode_bound hsec hs (mul_nonneg (hE m) hnon) hb
    rw [A.tensorEncode_sub] at henc
    apply henc.mono_const
    calc
      _ = (E m * K m (D (m+L)*C) * D (m+L)) * η * D' := by ring
      _ ≤ κ m C * η * D' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le) hD'
theorem atlasMean_majorants_all_radii
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (L : ℕ) (B K : ℕ → ℝ → ℝ)
    (hB : ∀ m C, 1 ≤ C → 1 ≤ B m C) (hK : ∀ m C, 1 ≤ C → 1 ≤ K m C) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ r : ℝ, 0 ≤ r →
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ η : ℝ, 0 < η →
      ∀ μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor,
      (∀ i f, ContDiff ℝ ∞ f → InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) f →
        ContDiff ℝ ∞ (μ i f)) →
      (∀ i m C f, 1 ≤ C → ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) f →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (η * B m C) (μ i f)) →
      (∀ i m C D f g, 1 ≤ C → 0 ≤ D → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) f →
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) D (f-g) →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (K m C * η * D) (μ i f - μ i g)) →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator (A.atlasMean μ))) β κ := by
  exact ⟨A.tensorReadBallConstant,A.one_le_tensorReadBallConstant,
    A.atlasMean_majorants_fixed_ball reference href L B K hB hK⟩
theorem atlasMean_majorants {r : ℝ} (hr : 0 ≤ r)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (L : ℕ) (B K : ℕ → ℝ → ℝ)
    (hB : ∀ m C, 1 ≤ C → 1 ≤ B m C) (hK : ∀ m C, 1 ≤ C → 1 ≤ K m C) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ η : ℝ, 0 < η →
      ∀ μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor,
      (∀ i f, ContDiff ℝ ∞ f → InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) f →
        ContDiff ℝ ∞ (μ i f)) →
      (∀ i m C f, 1 ≤ C → ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) f →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (η * B m C) (μ i f)) →
      (∀ i m C D f g, 1 ≤ C → 0 ≤ D → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) f →
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) D (f-g) →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (K m C * η * D) (μ i f - μ i g)) →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator (A.atlasMean μ))) β κ := by
  obtain ⟨D₀,hD₀,h⟩ := A.atlasMean_majorants_all_radii reference href L B K hB hK
  obtain ⟨hball,β,κ,hm⟩ := h r hr
  exact ⟨D₀,hD₀,hball,β,κ,hm⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean PhaseGeometry
open JetPolynomial (Base)
open JetPolynomial.Perturbation
local instance chartedAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance chartedAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance chartedAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance chartedAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance chartedAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance chartedAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem charted_atlas_mean_identity
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    {ε τ : ℝ} {s : ℝ≥0} {G : A.centers → Base → JetPolynomial.Space}
    {hG : ∀ i, ContDiff ℝ ∞ (G i)} {φ : A.centers → Fin 3 → Base → ℝ}
    {K : A.centers → Fin 3 → TopologicalSpace.Compacts Base}
    {c : ∀ i j, PolynomialSolveData (P i) ε (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)) (hρ : 0 < ρ)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hphase : ∀ i j, coordinatePhase (φ i j) = phaseLinear (w i j • (Q i).ξ j))
    (hcutoff : ∀ i j x, x ∈ (c i j).e.source →
      (d i j).cutoff ((c i j).e x) = A.planeWeight i x / w i j)
    (hform : ∀ i j x, x ∈ (c i j).e.source → (d i j).form ((c i j).e x) = (Q i).Q j)
    (hsupport : ∀ i j, tsupport (A.planeWeight i) ⊆ (c i j).e.source)
    (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hsym : ∀ p v v', u p v v' = u p v' v)
    (hball : ∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u))
    {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) :
    A.tensorPlaneRestore (fun i => combinedQuadraticMean (P i) ε (G i) (φ i)
      (fun j => (d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)) τ 0) =
        δ^2 • (u + A.atlasMean (fun i => chartedFamilyMean (n := n i) (ι := Fin 3) (P := P i) (ε := ε) (τ := τ) (s := s) (G := G i) (hG := hG i) (φ := φ i) (K := K i) (c := c i) (r := r i) (ρ := ρ) (R := R) (reference := reference i) (d i) hρ δ q) u) := by
  have hleading (i : A.centers) :
      chartedFamilyLeading (n := n i) (ι := Fin 3) (P := P i) (ε := ε) (τ := τ) (s := s) (G := G i) (hG := hG i) (φ := φ i) (K := K i) (c := c i) (r := r i) (ρ := ρ) (R := R) (reference := reference i) (d i) hρ (A.tensorPlaneRead i u) = A.tensorPlaneEncode u i := by
    rw [charted_partition_leading (d i) hρ (A.planeWeight i) (Q i) (w i)
      (hw i) (hphase i) (hcutoff i) (hform i) (hsupport i)
      (A.tensorPlaneRead_smooth i hu) (hball i)]
    funext x
    exact (A.tensorPlaneEncode_weight i u x).symm
  have he : (fun i => combinedQuadraticMean (P i) ε (G i) (φ i)
      (fun j => (d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)) τ 0) =
      δ^2 • (A.tensorPlaneEncode u +
        (fun i => chartedFamilyMean (n := n i) (ι := Fin 3) (P := P i) (ε := ε) (τ := τ) (s := s) (G := G i) (hG := hG i) (φ := φ i) (K := K i) (c := c i) (r := r i) (ρ := ρ) (R := R) (reference := reference i) (d i) hρ δ q (A.tensorPlaneRead i u))) := by
    funext i
    rw [charted_family_zero_phase_identity (d i) hρ hδ hτ q, hleading i]
    rfl
  rw [he, A.tensorPlaneRestore_smul, A.tensorPlaneRestore_add, A.tensorPlaneRestore_encode u hsym]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean PhaseGeometry WeightedEstimates FiniteMean
open JetPolynomial (Base)
open JetPolynomial.Perturbation
local instance quadraticAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance quadraticAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance quadraticAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance quadraticAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance quadraticAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance quadraticAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorWeightedBound_const_smul
    {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    {s C : ℝ} {m : ℕ}
    (hb : A.TensorWeightedBound s m C u) (a : ℝ) :
    A.TensorWeightedBound s m (|a| * C) (a • u) := by
  intro i
  have hb' := (hb i).const_smul uniqueDiffOn_univ
    (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hu).contDiffOn a
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (|a| * C) (A.bundleLocalize A.tensorTriv i (a • u))
  rw [A.bundleLocalize_smul]
  exact hb'
theorem charted_family_atlas_mean_identity
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i)) (hρ : 0 < ρ)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hphase : ∀ i j, coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j))
    (hcutoff : ∀ i j x, x ∈ ((d i).solver j).e.source →
      ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j)
    (hform : ∀ i j x, x ∈ ((d i).solver j).e.source →
      ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j)
    (hsupport : ∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source)
    (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hsym : ∀ x v v', u x v v' = u x v' v)
    (hball : ∀ i, InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u))
    {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) :
    A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) =
      δ^2 • (u + A.atlasMean (fun i => (d i).mean hρ δ q) u) :=
  A.charted_atlas_mean_identity (fun i => (d i).data) hρ Q w hw hphase hcutoff hform hsupport
    u hu hsym hball hδ hτ q
theorem charted_family_atlas_quadratic_residual
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i)) (hρ : 0 < ρ)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hphase : ∀ i j, coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j))
    (hcutoff : ∀ i j x, x ∈ ((d i).solver j).e.source →
      ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j)
    (hform : ∀ i j x, x ∈ ((d i).solver j).e.source →
      ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j)
    (hsupport : ∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source)
    (u H : ∀ x : M, CovariantTwoTensor x)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hH : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (H x)))
    (hsym : ∀ x v v', u x v v' = u x v' v)
    (hball : ∀ i, InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u))
    {δ C : ℝ} {m : ℕ} (hδ : δ ≠ 0) (hτ : τ ≠ 0)
    (q : ℕ)
    (hb : A.TensorWeightedBound s m C
      (u + A.atlasMean (fun i => (d i).mean hρ δ q) u - H)) :
    A.TensorWeightedBound s m (δ^2*C)
      (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H) := by
  have hm : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.atlasMean (fun i => (d i).mean hρ δ q) u x)) :=
    A.tensorPlaneRestore_smooth (fun i => (d i).mean_smooth hρ δ q _)
  have hr := (hu.add_section hm).sub_section hH
  rw [A.charted_family_atlas_mean_identity d hρ Q w hw hphase hcutoff hform hsupport
    u hu hsym hball hδ hτ q, ← smul_sub]
  have hh := A.tensorWeightedBound_const_smul hr hb (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance finiteMeanModelNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance finiteMeanModelSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance finiteMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance finiteMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance finiteMeanSectionTensorNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance finiteMeanSectionTensorSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem tensor_finite_mean_substitution_uniform {r₀ r : ℝ} (hgap : r₀ < r)
    {L : ℕ} {B K : ℕ → ℝ → ℝ} {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m)
    (steps : ℕ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ s : ℝ, 0 < s →
      ∀ reference H : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r₀) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x,
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator T)) B K →
      ∀ j ≤ steps,
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (A.tensorMeanTrial H T j x)) ∧
        InTrialBall univ (A.tensorEncode reference) r (A.tensorEncode (A.tensorMeanTrial H T j)) ∧
        (∀ m, A.TensorWeightedBound s m (sizeBound L C B j m) (A.tensorMeanTrial H T j)) ∧
        (∀ m, A.TensorWeightedBound s m (differenceBound L C B K j m * η ^ (j + 1))
          (A.tensorMeanTrial H T j + T (A.tensorMeanTrial H T j) - H)) := by
  obtain ⟨η₀,hη₀,hη₁,ht⟩ := finite_substitution_uniform_inputs
    (E := Base) (F := A.centers → TensorFiber) (B := B) (K := K) hgap hC steps
  refine ⟨η₀,hη₀,hη₁,?_⟩
  intro s hs reference H hH hH0 hbH η hη hsmall T hm j hj
  have henc := A.tensorEncode_smooth hH
  obtain ⟨ha,hb,hc,hd⟩ := ht univ uniqueDiffOn_univ s hs.le
    (A.tensorEncode reference) (A.tensorEncode H) henc.contDiffOn (fun x _ => hH0 x)
    (fun m => A.tensorEncode_bound hH hs (zero_le_one.trans (hC m)) (hbH m))
    _ hm η hη hsmall j hj
  rw [trial_rescaledMean hη.ne'] at ha hb hc hd
  rw [rescaledMean_self hη.ne'] at hd
  have htrial : ContDiff ℝ ∞ (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j) :=
    contDiffOn_univ.mp ha
  have hmean : ContDiff ℝ ∞ (A.tensorMeanOperator T
      (fixedTrial (A.tensorEncode H) (A.tensorMeanOperator T) j)) := by
    have hh := hm.smooth η hη (hsmall.trans hη₁) _ ha hb
    rw [rescaledMean_self hη.ne'] at hh
    exact contDiffOn_univ.mp hh
  have hres : ContDiff ℝ ∞ (A.tensorEncode
      (A.tensorMeanTrial H T j + T (A.tensorMeanTrial H T j) - H)) := by
    rw [A.tensorEncode_meanResidual]
    exact (htrial.add hmean).sub henc
  refine ⟨A.tensorDecode_smooth htrial,?_,?_,?_⟩
  · rw [A.tensorEncode_meanTrial]
    exact hb
  · intro m
    apply A.tensorBound_of_encode (by rw [A.tensorEncode_meanTrial]; exact htrial) hs.le
      (zero_le_one.trans (sizeBound_ge_one hC hm.B_pos j m))
    rw [A.tensorEncode_meanTrial]
    exact hc m
  · intro m
    apply A.tensorBound_of_encode hres hs.le
      (mul_nonneg (differenceBound_nonneg hC hm.B_pos hm.K_pos j m) (pow_nonneg hη.le _))
    rw [A.tensorEncode_meanResidual]
    exact hd m
theorem tensor_finite_mean_substitution {s : ℝ} (hs : 0 < s)
    {reference H : ∀ x : M, CovariantTwoTensor x} {r₀ r : ℝ} (hgap : r₀ < r)
    {L : ℕ} {B K : ℕ → ℝ → ℝ} {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m)
    (hH : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (H x)))
    (hH0 : ∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r₀)
    (hbH : ∀ m, A.TensorWeightedBound s m (C m) H) (steps : ℕ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x,
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator T)) B K →
      ∀ j ≤ steps,
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (A.tensorMeanTrial H T j x)) ∧
        InTrialBall univ (A.tensorEncode reference) r (A.tensorEncode (A.tensorMeanTrial H T j)) ∧
        (∀ m, A.TensorWeightedBound s m (sizeBound L C B j m) (A.tensorMeanTrial H T j)) ∧
        (∀ m, A.TensorWeightedBound s m (differenceBound L C B K j m * η ^ (j + 1))
          (A.tensorMeanTrial H T j + T (A.tensorMeanTrial H T j) - H)) := by
  obtain ⟨η₀,hη₀,hη₁,ht⟩ := A.tensor_finite_mean_substitution_uniform
    (B := B) (K := K) hgap hC steps
  exact ⟨η₀,hη₀,hη₁,ht s hs reference H hH hH0 hbH⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
local instance symmetricMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance symmetricMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance symmetricMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance symmetricMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance symmetricMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance symmetricMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorMeanTrial_symmetric (H : ∀ x : M, CovariantTwoTensor x)
    (T : (∀ x : M, CovariantTwoTensor x) → ∀ x : M, CovariantTwoTensor x)
    (hH : ∀ p v w, H p v w = H p w v)
    (hT : ∀ u, (∀ p v w, u p v w = u p w v) → ∀ p v w, T u p v w = T u p w v)
    (j : ℕ) : ∀ p v w, A.tensorMeanTrial H T j p v w = A.tensorMeanTrial H T j p w v := by
  induction j with
  | zero => simpa only [A.tensorMeanTrial_zero] using hH
  | succ j ih =>
    rw [A.tensorMeanTrial_succ]
    intro p v w
    change H p v w - T (A.tensorMeanTrial H T j) p v w =
      H p w v - T (A.tensorMeanTrial H T j) p w v
    rw [hH p v w, hT _ ih p v w]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates FiniteMean
open JetPolynomial (Base)
open JetPolynomial.Perturbation
local instance uniformAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_atlas_mean_majorants_fixed_ball
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x))) (q : ℕ) :
    let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
    let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
    ∀ r : ℝ, 0 ≤ r →
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      ∀ {ε τ : ℝ} {s : ℝ≥0}
        (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (A.tensorReadBallConstant*r) ρ R (A.tensorPlaneRead i reference)),
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → τ / s + ε / τ ^ loss ≤ 1 → ∀ δ : ℝ, 0 < δ →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean (τ / s + ε / τ ^ loss)
          (A.tensorMeanOperator (A.atlasMean (fun i => (d i).mean hρ δ q)))) β κ := by
  classical
  dsimp only
  let Ls := fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1)
  let L := Finset.univ.sup Ls
  let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
  choose B K hlocal using fun i : A.centers => uniform_chartedFamilyData_majorants (R := R) (p i) hρ q
  let B' := fun m C => 1 + ∑ i : A.centers, max 1 (B i m C)
  let K' := fun m C => 1 + ∑ i : A.centers, max 1 (K i m C)
  have hB (m : ℕ) (C : ℝ) (_ : 1 ≤ C) : 1 ≤ B' m C := by
    have hn : 0 ≤ ∑ i : A.centers, max 1 (B i m C) :=
      Finset.sum_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _))
    change 1 ≤ 1 + ∑ i : A.centers, max 1 (B i m C)
    linarith
  have hK (m : ℕ) (C : ℝ) (_ : 1 ≤ C) : 1 ≤ K' m C := by
    have hn : 0 ≤ ∑ i : A.centers, max 1 (K i m C) :=
      Finset.sum_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _))
    change 1 ≤ 1 + ∑ i : A.centers, max 1 (K i m C)
    linarith
  have hBle (i : A.centers) (m : ℕ) (C : ℝ) : B i m C ≤ B' m C := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset A.centers))
      (f := fun j => max 1 (B j m C)) (fun _ _ => zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
    change B i m C ≤ 1 + ∑ j : A.centers, max 1 (B j m C)
    linarith [le_max_right 1 (B i m C)]
  have hKle (i : A.centers) (m : ℕ) (C : ℝ) : K i m C ≤ K' m C := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset A.centers))
      (f := fun j => max 1 (K j m C)) (fun _ _ => zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
    change K i m C ≤ 1 + ∑ j : A.centers, max 1 (K j m C)
    linarith [le_max_right 1 (K i m C)]
  have hall := A.atlasMean_majorants_fixed_ball reference href L B' K' hB hK
  intro r hr
  obtain ⟨hball,β,κ,hm⟩ := hall r hr
  refine ⟨hball,β,κ,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  let η := τ / s + ε / τ ^ loss
  have hη : 0 < η := add_pos_of_pos_of_nonneg (div_pos hτ hs)
    (div_nonneg hε (pow_nonneg hτ.le _))
  have hηle (i : A.centers) : τ / s + ε / τ ^ tensorLoss (P i) ≤ η := by
    change τ / s + ε / τ ^ tensorLoss (P i) ≤ τ / s + ε / τ ^ loss
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    apply pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
    exact Finset.le_sup (f := fun i : A.centers => tensorLoss (P i)) (Finset.mem_univ i)
  have hηi (i : A.centers) : 0 < τ / s + ε / τ ^ tensorLoss (P i) :=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  have hL (i : A.centers) : Ls i ≤ L := Finset.le_sup (Finset.mem_univ i)
  have hmi (i : A.centers) := hlocal i (d i) (hd i) hτ hs hτs hs1 hε hε1
    ((hηle i).trans hsmall) δ hδ
  apply hm hs hs1 η hη (fun i => (d i).mean hρ δ q)
  · intro i f _ _
    exact (d i).mean_smooth hρ δ q f
  · intro i m C f hC hf hb hbf
    have hh := (hmi i).value _ (hηi i) ((hηle i).trans hsmall) m C f hC hf.contDiffOn hb
      (hbf.mono_order (Nat.add_le_add_left (hL i) m))
    rw [rescaledMean_self (hηi i).ne'] at hh
    apply hh.mono_const
    calc
      _ ≤ η * B i m C := mul_le_mul_of_nonneg_right (hηle i)
        (zero_le_one.trans ((hmi i).B_pos m C hC))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBle i m C) hη.le
  · intro i m C D f g hC hD hf hg hbf hbg hbf' hbg' hdiff
    have hh := (hmi i).difference _ (hηi i) ((hηle i).trans hsmall) m C D f g hC hD
      hf.contDiffOn hg.contDiffOn hbf hbg
      (hbf'.mono_order (Nat.add_le_add_left (hL i) m))
      (hbg'.mono_order (Nat.add_le_add_left (hL i) m))
      (hdiff.mono_order (Nat.add_le_add_left (hL i) m))
    rw [rescaledMean_self (hηi i).ne'] at hh
    apply hh.mono_const
    apply mul_le_mul_of_nonneg_right _ hD
    exact mul_le_mul (hKle i m C) (hηle i)
      (hηi i).le (zero_le_one.trans (hK m C hC))
theorem uniform_atlas_mean_majorants_all_radii
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x))) (q : ℕ) :
    let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
    let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ r : ℝ, 0 ≤ r →
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      ∀ {ε τ : ℝ} {s : ℝ≥0}
        (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (D₀*r) ρ R (A.tensorPlaneRead i reference)),
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → τ / s + ε / τ ^ loss ≤ 1 → ∀ δ : ℝ, 0 < δ →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean (τ / s + ε / τ ^ loss)
          (A.tensorMeanOperator (A.atlasMean (fun i => (d i).mean hρ δ q)))) β κ := by
  exact ⟨A.tensorReadBallConstant,A.one_le_tensorReadBallConstant,
    A.uniform_atlas_mean_majorants_fixed_ball (R := R) p hρ reference href q⟩
theorem uniform_atlas_mean_majorants
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x))) (q : ℕ) :
    let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
    let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      ∀ {ε τ : ℝ} {s : ℝ≥0}
        (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (D₀*r) ρ R (A.tensorPlaneRead i reference)),
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → τ / s + ε / τ ^ loss ≤ 1 → ∀ δ : ℝ, 0 < δ →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean (τ / s + ε / τ ^ loss)
          (A.tensorMeanOperator (A.atlasMean (fun i => (d i).mean hρ δ q)))) β κ := by
  obtain ⟨D₀,hD₀,h⟩ := A.uniform_atlas_mean_majorants_all_radii (R := R) p hρ reference href q
  obtain ⟨hball,β,κ,hm⟩ := h r hr
  exact ⟨D₀,hD₀,hball,β,κ,hm⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean PhaseGeometry WeightedEstimates FiniteMean
open JetPolynomial (Base)
open JetPolynomial.Perturbation
local instance profiledMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance profiledMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance profiledMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance profiledMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance profiledMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance profiledMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem profiled_atlas_adjusted_mean
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i))
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0) (q : ℕ) :
    let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
    let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
    ∃ r D₀ : ℝ, 0 < r ∧ 1 ≤ D₀ ∧ D₀*r ≤ r₁ ∧
      ∃ β κ : ℕ → ℝ → ℝ,
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) → ∀ steps : ℕ,
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ (ε τ : ℝ), 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 → τ/s + ε/τ^loss ≤ η₀ →
      ∀ d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (D₀*r) ρ R (A.tensorPlaneRead i reference),
        (∀ i, (d i).Fits (p i)) →
        (∀ i j, coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j)) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j) →
        (∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source) →
      ∀ δ : ℝ, 0 < δ → ∀ j ≤ steps, ∃ u : ∀ x : M, CovariantTwoTensor x,
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (u x)) ∧
        (∀ x v v', u x v v' = u x v' v) ∧
        InTrialBall univ (A.tensorEncode reference) r (A.tensorEncode u) ∧
        (∀ i, InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) (A.tensorPlaneRead i u)) ∧
        (∀ m, A.TensorWeightedBound s m (sizeBound L C β j m) u) ∧
        (∀ m, A.TensorWeightedBound s m
          (δ^2 * (differenceBound L C β κ j m * (τ/s + ε/τ^loss)^(j+1)))
          (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H)) := by
  obtain ⟨D₀,hD₀,hall⟩ := A.uniform_atlas_mean_majorants_all_radii (R := R) p hρ reference href q
  have hDpos : 0 < D₀ := zero_lt_one.trans_le hD₀
  let r := r₁/(2*D₀)
  have hr : 0 < r := div_pos hr₁ (mul_pos (by norm_num) hDpos)
  have hDr : D₀*r = r₁/2 := by dsimp [r]; field_simp
  obtain ⟨hball,β,κ,hm⟩ := hall r hr.le
  refine ⟨r,D₀,hr,hD₀,?_,β,κ,?_⟩
  · rw [hDr]
    linarith
  · intro C hC steps
    obtain ⟨η₀,hη₀,hη₁,htall⟩ := A.tensor_finite_mean_substitution_uniform
      (by linarith : r/2 < r) hC steps (B := β) (K := κ)
    refine ⟨η₀,hη₀,hη₁,?_⟩
    intro s hs hs1 H hH hsym hH0 hHC ε τ hτ hτs hε hε1 hsmall d hfit hphase hcut hform hsup δ hδ j hj
    have hη : 0 < τ/s + ε/τ^(Finset.univ.sup (fun i : A.centers => tensorLoss (P i))) :=
      add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
    obtain ⟨hu,hb,hsize,herror⟩ := htall s hs reference H hH hH0 hHC _ hη hsmall _
      (hm d hfit hτ hs hτs hs1 hε hε1 (hsmall.trans hη₁) δ hδ) j hj
    have hsymu := A.tensorMeanTrial_symmetric H (A.atlasMean (fun i => (d i).mean hρ δ q)) hsym
      (fun u _ => A.atlasMean_symmetric _ u) j
    have hlocal (i : A.centers) := hball _ (A.tensorEncode_smooth hu) hb i
    simp only [A.tensorDecode_encode] at hlocal
    refine ⟨_,hu,hsymu,hb,hlocal,hsize,?_⟩
    intro m
    exact A.charted_family_atlas_quadratic_residual d hρ Q w hw hphase hcut hform hsup
      _ H hu hH hsymu hlocal hδ.ne' hτ.ne' q (herror m)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance profiledSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance profiledSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance profiledSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance profiledSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance profiledSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance profiledSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem profiled_nearby_atlas_small_increment
    {n : A.centers → ℕ} {P : (k : A.centers) → Fin 3 → Fin (n k) → JetPolynomial.Expression}
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i))
    (d₀ : ∀ i, ChartedMeanFamilyData (P i) 0 1 1 r₁ ρ R (A.tensorPlaneRead i reference))
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hphase₀ : ∀ i j, coordinatePhase ((d₀ i).phase j) = phaseLinear (w i j • (Q i).ξ j))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) k l)) x))
    (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (q : ℕ) :
    ∃ r D₀ : ℝ, 0 < r ∧ 1 ≤ D₀ ∧ D₀*r ≤ r₁ ∧
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (D m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∀ d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (D₀*r) ρ R (A.tensorPlaneRead i reference),
        (∀ i, (d i).Fits (p i)) →
        (∀ i, (d i).phase = (d₀ i).phase) →
        (∀ i, (d i).G = A.jetChartMap i G) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j) →
        (∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source) →
        (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
          (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  obtain ⟨r,D₀,hr,hD₀,hDr,β,κ,hmean⟩ := A.profiled_atlas_adjusted_mean
    p hr₁ hρ reference href Q w hw q
  refine ⟨r,D₀,hr,hD₀,hDr,?_⟩
  intro C hC
  let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
  let Cu := fun m => max 1 (sizeBound L C β q m)
  let E := fun m => max 1 (differenceBound L C β κ q m)
  have hCu (m) : 0 ≤ Cu m := zero_le_one.trans (le_max_left _ _)
  have hE (m) : 0 ≤ E m := zero_le_one.trans (le_max_left _ _)
  obtain ⟨ρ₀,B,T,hρ₀,hB,hT,hsmall⟩ := A.input_atlas_small_increment F hF p hρ
    (fun _ => D₀*r) (fun _ => r₁) (fun i => A.tensorPlaneRead i reference)
    d₀ hImm hgood D hD Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩ := hmean C hC q
  refine ⟨ρ₀,η₀,B,T,hρ₀,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hd H hH hsym hnear hbC τ δ hτ hτs hη hδ hδτ d hfit hphase hmap hcut hform hsup hK
  have hbuild := hmeanUniform s hs hs1 H hH hsym hnear hbC
  have hphase' (i j) : coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j) := by
    rw [hphase i]
    exact hphase₀ i j
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩ := hbuild 0 τ hτ hτs (le_refl 0) (by norm_num)
    (by simpa only [zero_div,add_zero] using hη) d hfit hphase' hcut hform hsup δ hδ q le_rfl
  have hbu (m) : A.TensorWeightedBound s m (Cu m) u :=
    fun k => (hsize m k).mono_const (le_max_right _ _)
  have hmu (m) : A.TensorWeightedBound τ m (E m*δ^2*(τ/s)^(q+1))
      (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H) := by
    intro k
    have hh := (herror m k).shrink_scale hτ.le hτs
    simp only [zero_div,add_zero] at hh
    apply hh.mono_const
    calc
      δ^2*(differenceBound L C β κ q m*(τ/s)^(q+1)) ≤
          δ^2*(E m*(τ/s)^(q+1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (div_nonneg hτ.le hs.le) _)) (sq_nonneg δ)
      _ = _ := by ring
  exact hsmall G hG b hb hbρ hclose d hfit hphase hmap hτ hs hτs hs1 hd hK
    δ hδ.le hδτ u H hu hH hball hbu hmu
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformNearbySmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformNearbySmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformNearbySmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformNearbySmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformNearbySmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformNearbySmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def linearAtlasPhase (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (a : A.centers × Fin 3) : M → ℝ :=
  restore (a.1 : M) (A.outer a.1)
    (phaseLinear (w a.1 a.2 • (Q a.1).ξ a.2) ∘ planeCoordinateIsometry)
theorem uniform_nearby_atlas_small_increment
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (Ω U K : A.centers → Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ i j, IsOpen (Ω i j)) (hU : ∀ i j, IsOpen (U i j))
    (hK : ∀ i j, IsCompact (K i j))
    (hUK : ∀ i j, U i j ⊆ K i j) (hKΩ : ∀ i j, K i j ⊆ Ω i j)
    (hImm : ∀ i j x, x ∈ Ω i j → Function.Injective
      (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ Ω i j →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (hsupport : ∀ i j, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ U i j)
    (U₀ : A.centers → Set JetPolynomial.Base) (hU₀ : ∀ i, IsOpen (U₀ i))
    (K₀ : A.centers → TopologicalSpace.Compacts JetPolynomial.Base)
    (hU₀K : ∀ i, U₀ i ⊆ K₀ i)
    (hSU₀ : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U₀ i)
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (hmargin : ∀ i j x, x ∈ U i j →
      ρ + ‖(Q i).Q j‖*r₁ ≤ (Q i).Q j (A.tensorPlaneRead i reference x) ∧
      (Q i).Q j (A.tensorPlaneRead i reference x) ≤ R - ‖(Q i).Q j‖*r₁)
    (hImmQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgoodQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x))
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m)
    (hPF : ∀ m, A.ShiftedBound 2 m 1 (P m) F) (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  classical
  obtain ⟨ρd,p,hρd,hdata⟩ := A.uniform_atlas_phase_mean_data F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i => A.tensorPlaneRead i reference) hmargin P hP
  have hzero : A.WeightedBound 1 2 0 (F-F) := by
    simp only [sub_self]
    intro i
    have he : localize (i : M) (A.weight i) (0 : M → Space) =
        (fun _ : JetPolynomial.Base => (0 : Space)) := by
      funext x
      simp [localize]
    rw [he]
    exact weightedBound_zero (univ : Set JetPolynomial.Base) 1 2
  obtain ⟨d₀,_,_,hphase₀,_,hlinear₀,_,_,_⟩ := hdata F hF 0 le_rfl hρd hzero
    1 zero_lt_one le_rfl hPF 1 r₁ le_rfl
  have hφ₀ : (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) =
      A.linearAtlasPhase Q w := by
    funext a
    unfold freeGlobalPhase linearAtlasPhase
    rw [hphase₀ a.1]
  have hgoodQ' : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) k l)) x) := by
    simpa only [hφ₀] using hgoodQ
  obtain ⟨r,D₀,hr,hD₀,hDr,hsmall⟩ := A.profiled_nearby_atlas_small_increment
    F hF hr₁ hρ reference href p d₀ Q w hw hlinear₀ hImmQ hgoodQ' P hP q
  refine ⟨r,hr,?_⟩
  intro C hC
  obtain ⟨ρs,η₀,B,T,hρs,hη₀,hη₁,hB,hT,hstep⟩ := hsmall C hC
  refine ⟨min ρd ρs,η₀,B,T,lt_min hρd hρs,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbr hclose s hs hs1 hp H hH hsym hnear hHC τ δ hτ hτs hη hδ hδτ
  have hrealize := hstep G hG b hb (hbr.trans_le (min_le_right _ _)) hclose
    s hs hs1 hp H hH hsym hnear hHC
  obtain ⟨d,hfit,hmap,hphase,hsupport',_,hcut,hform,hsup⟩ :=
    hdata G hG b hb (hbr.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ (D₀*r) hDr
  have hph (i) : (d i).phase = (d₀ i).phase := (hphase i).trans (hphase₀ i).symm
  have hK' (i j) : (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    rw [hsupport' i]
  exact hrealize τ δ hτ hτs hη hδ hδτ d hfit hph hmap hcut hform hsup hK'
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
open JetPolynomial (planeCoordinateIsometry)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma linearAtlasPhase_eventually (Q : A.centers → PhaseBasis)
    (w : A.centers → Fin 3 → ℝ) (a : A.centers × Fin 3)
    (houter : ∀ x ∈ tsupport (A.weight a.1), A.outer a.1 =ᶠ[𝓝 x] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight a.1)) :
    A.linearAtlasPhase Q w a =ᶠ[𝓝 p]
      atlasPhase (a.1 : M) (w a.1 a.2 • (Q a.1).ξ a.2) := by
  filter_upwards [houter p hp,
    (chart (a.1 : M)).open_source.mem_nhds (A.weight_support a.1 hp)] with x ho hx
  rw [linearAtlasPhase, restore, indicator_of_mem hx, ho, one_smul]
  rfl
lemma vectorPlaneRead_eventually_comp_coordinateInverse
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : M → V) (k : A.centers)
    (houter : ∀ x ∈ tsupport (A.weight k), A.outer k =ᶠ[𝓝 x] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight k)) :
    A.vectorPlaneRead k F =ᶠ[𝓝 (coordinateChart (k : M) p)]
      F ∘ (coordinateChart (k : M)).symm := by
  let x := planeCoordinateIsometry (chart (k : M) p)
  let inv : SmallModes.Base → M := fun z => (chart (k : M)).symm (planeCoordinateIsometry.symm z)
  have hpS := A.weight_support k hp
  have hinv : inv x = p := by
    dsimp [inv,x]
    rw [LinearIsometryEquiv.symm_apply_apply,(chart (k : M)).left_inv hpS]
  have hc : ContinuousAt inv x := by
    apply ContinuousAt.comp
    · apply (chart (k : M)).continuousAt_symm
      simpa only [x,LinearIsometryEquiv.symm_apply_apply] using (chart (k : M)).map_source hpS
    · exact planeCoordinateIsometry.symm.continuous.continuousAt
  have ht : Tendsto inv (𝓝 x) (𝓝 p) := by simpa only [ContinuousAt,hinv] using hc
  have ho : ∀ᶠ z in 𝓝 x, A.outer k (inv z) = 1 := (houter p hp).comp_tendsto ht
  have htarget : ∀ᶠ z in 𝓝 x,
      planeCoordinateIsometry.symm z ∈ (chart (k : M)).target :=
    ((chart (k : M)).open_target.preimage planeCoordinateIsometry.symm.continuous).mem_nhds
      (by simpa only [Set.mem_preimage,x,LinearIsometryEquiv.symm_apply_apply] using
        (chart (k : M)).map_source hpS)
  change ∀ᶠ z in 𝓝 x, A.vectorPlaneRead k F z = F ((coordinateChart (k : M)).symm z)
  filter_upwards [ho,htarget] with z hz htgt
  change localize (k : M) (A.outer k) F (planeCoordinateIsometry.symm z) = _
  rw [localize,indicator_of_mem htgt]
  change A.outer k (inv z)^2 • F (inv z) = _
  rw [hz,one_pow,one_smul]
  rfl
lemma linearAtlasPhase_read_eventually (Q : A.centers → PhaseBasis)
    (w : A.centers → Fin 3 → ℝ) (a : A.centers × Fin 3) (k : A.centers)
    (houter : ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    {p : M} (hpa : p ∈ tsupport (A.weight a.1)) (hpk : p ∈ tsupport (A.weight k)) :
    A.vectorPlaneRead k (A.linearAtlasPhase Q w a) =ᶠ[𝓝 (coordinateChart (k : M) p)]
      atlasPhase (a.1 : M) (w a.1 a.2 • (Q a.1).ξ a.2) ∘ (coordinateChart (k : M)).symm := by
  have hpK : p ∈ (coordinateChart (k : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support k hpk
  have hc := (coordinateChart (k : M)).continuousAt_symm
    ((coordinateChart (k : M)).map_source hpK)
  have ht : Tendsto (coordinateChart (k : M)).symm
      (𝓝 (coordinateChart (k : M) p)) (𝓝 p) := by
    simpa only [ContinuousAt,(coordinateChart (k : M)).left_inv hpK] using hc
  exact (A.vectorPlaneRead_eventually_comp_coordinateInverse
    (A.linearAtlasPhase Q w a) k (houter k) hpk).trans
    ((A.linearAtlasPhase_eventually Q w a (houter a.1) hpa).comp_tendsto ht)
lemma linearAtlasPhase_read_phaseDerivative (Q : A.centers → PhaseBasis)
    (w : A.centers → Fin 3 → ℝ) (a : A.centers × Fin 3) (k : A.centers)
    (houter : ∀ i x, x ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 x] (fun _ => 1))
    {p : M} (hpa : p ∈ tsupport (A.weight a.1)) (hpk : p ∈ tsupport (A.weight k)) :
    phaseDerivative (A.vectorPlaneRead k (A.linearAtlasPhase Q w a)) (coordinateChart (k : M) p) =
      w a.1 a.2 • atlasPhaseCovector (a.1 : M) (k : M) ((Q a.1).ξ a.2) p := by
  have he := A.linearAtlasPhase_read_eventually Q w a k houter hpa hpk
  have hd : phaseDerivative (A.vectorPlaneRead k (A.linearAtlasPhase Q w a))
      (coordinateChart (k : M) p) =
      phaseDerivative (atlasPhase (a.1 : M) (w a.1 a.2 • (Q a.1).ξ a.2) ∘
        (coordinateChart (k : M)).symm) (coordinateChart (k : M) p) := by
    unfold phaseDerivative
    rw [he.fderiv_eq (𝕜 := ℝ)]
  rw [hd]
  have hpK : p ∈ (coordinateChart (k : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support k hpk
  have hpA : p ∈ (coordinateChart (a.1 : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support a.1 hpa
  have hscale : atlasPhase (a.1 : M) (w a.1 a.2 • (Q a.1).ξ a.2) =
      w a.1 a.2 • atlasPhase (a.1 : M) ((Q a.1).ξ a.2) := by
    funext x
    simp only [atlasPhase,Function.comp_apply,phaseLinear_apply,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Pi.smul_apply]
    ring
  rw [hscale]
  change phaseDerivative (w a.1 a.2 •
    (atlasPhase (a.1 : M) ((Q a.1).ξ a.2) ∘ (coordinateChart (k : M)).symm))
      (coordinateChart (k : M) p) = _
  exact phaseDerivative_const_smul
    (atlasPhase_in_chart_differentiable (a.1 : M) (k : M) ((Q a.1).ξ a.2) hpK hpA) _
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
open Filter
open scoped Topology ContDiff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
public def partialMap (F : E → V) (U : ℕ → E → V) (N : ℕ) (x : E) : V :=
  F x + ∑ n ∈ Finset.range N, U n x
public def limitMap (F : E → V) (U : ℕ → E → V) (x : E) : V :=
  F x + ∑' n, U n x
theorem smooth_limitMap {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n) :
    ContDiff ℝ ∞ (limitMap F U) := by
  apply hF.add
  apply contDiff_tsum_of_eventually (N := ⊤) hU (fun _ _ => hρ)
  intro m _
  simpa only [Nat.cofinite_eq_atTop] using hbound m
theorem hasFDerivAt_limitMap {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n) (x : E) :
    HasFDerivAt (limitMap F U)
      (fderiv ℝ F x + ∑' n, fderiv ℝ (U n) x) x := by
  have hb0 : ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set E), ‖U n y‖ ≤ ρ n := by
    filter_upwards [hbound 0] with n hn y _
    simpa only [norm_iteratedFDeriv_zero] using hn y
  have hb1 : ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ n := by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hval := tendstoUniformlyOn_tsum_nat_eventually hρ hb0
  have hder := tendstoUniformlyOn_tsum_nat_eventually hρ hb1
  have hs : HasFDerivAt (fun y => ∑' n, U n y)
      (∑' n, fderiv ℝ (U n) x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_univ hder
    · intro N y _
      exact HasFDerivAt.fun_sum fun n _ =>
        ((hU n).differentiable (by simp) y).hasFDerivAt
    · intro y hy
      exact hval.tendsto_at hy
    · exact Set.mem_univ x
  exact ((hF.differentiable (by simp) x).hasFDerivAt.add hs)
theorem tendsto_fderiv_partialMap {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n) (x : E) :
    Tendsto (fun N => fderiv ℝ (partialMap F U N) x) atTop
      (𝓝 (fderiv ℝ (limitMap F U) x)) := by
  have hb1 : ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ n := by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hder := (tendstoUniformlyOn_tsum_nat_eventually hρ hb1).tendsto_at (Set.mem_univ x)
  have hfinite (N : ℕ) : fderiv ℝ (partialMap F U N) x =
      fderiv ℝ F x + ∑ n ∈ Finset.range N, fderiv ℝ (U n) x := by
    exact ((hF.differentiable (by simp) x).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun n _ =>
        ((hU n).differentiable (by simp) x).hasFDerivAt)).fderiv
  simp_rw [hfinite]
  rw [(hasFDerivAt_limitMap hF hU hρ hbound x).fderiv]
  exact tendsto_const_nhds.add hder
theorem limitMap_metric {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n)
    (g : E → E → E → ℝ)
    (hmetric : ∀ x v w, Tendsto
      (fun N => inner ℝ (fderiv ℝ (partialMap F U N) x v)
        (fderiv ℝ (partialMap F U N) x w)) atTop (𝓝 (g x v w))) :
    ∀ x v w, inner ℝ (fderiv ℝ (limitMap F U) x v)
      (fderiv ℝ (limitMap F U) x w) = g x v w := by
  intro x v w
  have hd := tendsto_fderiv_partialMap hF hU hρ hbound x
  have hv := ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp hd
  have hw := ((ContinuousLinearMap.apply ℝ V w).continuous.tendsto _).comp hd
  exact tendsto_nhds_unique (hv.inner hw) (hmetric x v w)
theorem limitMap_metric_of_error_bound
    {F : E → V} {U : ℕ → E → V} {ρ ε : ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n)
    (g : E → E → E → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (herror : ∀ n x v w,
      |inner ℝ (fderiv ℝ (partialMap F U n) x v)
        (fderiv ℝ (partialMap F U n) x w) - g x v w| ≤ ε n * ‖v‖ * ‖w‖) :
    ∀ x v w, inner ℝ (fderiv ℝ (limitMap F U) x v)
      (fderiv ℝ (limitMap F U) x w) = g x v w := by
  apply limitMap_metric hF hU hρ hbound g
  intro x v w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => ε n * ‖v‖ * ‖w‖) atTop (𝓝 0) from by
      simpa only [zero_mul] using (hε.mul_const ‖v‖).mul_const ‖w‖)
  simpa only [Real.norm_eq_abs] using herror n x v w
theorem limitMap_immersion {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n)
    (g : E → E → E → ℝ)
    (hmetric : ∀ x v w, Tendsto
      (fun N => inner ℝ (fderiv ℝ (partialMap F U N) x v)
        (fderiv ℝ (partialMap F U N) x w)) atTop (𝓝 (g x v w)))
    (hpos : ∀ x v, v ≠ 0 → 0 < g x v v) :
    ContDiff ℝ ∞ (limitMap F U) ∧
      ∀ x, Function.Injective (fderiv ℝ (limitMap F U) x) := by
  refine ⟨smooth_limitMap hF hU hρ hbound, ?_⟩
  have hm := limitMap_metric hF hU hρ hbound g hmetric
  intro x v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hz : fderiv ℝ (limitMap F U) x (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hp := hm x (v - w) (v - w)
  rw [hz, inner_zero_left] at hp
  exact (ne_of_gt (hpos x (v - w) hne)) hp.symm
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
open Filter Manifold
open scoped Topology ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def manifoldPartialMap (F : M → Space) (U : ℕ → M → Space) (N : ℕ) (x : M) : Space :=
  F x + ∑ n ∈ Finset.range N, U n x
public def manifoldLimitMap (F : M → Space) (U : ℕ → M → Space) (x : M) : Space :=
  F x + ∑' n, U n x
lemma local_representative_derivative {F : M → Space} {K : Plane → Space} (p : M)
    (hK : ContDiff ℝ ∞ K)
    (heq : F =ᶠ[𝓝 p] K ∘ extChartAt planeModel p) :
    ContMDiffAt planeModel spaceModel ∞ F p ∧
      mfderiv planeModel spaceModel F p =
        fderiv ℝ K (extChartAt planeModel p p) := by
  have hs : ContMDiffAt planeModel spaceModel ∞
      (K ∘ extChartAt planeModel p) p :=
    hK.contMDiff.contMDiffAt.comp p contMDiffAt_extChartAt
  refine ⟨hs.congr_of_eventuallyEq heq, ?_⟩
  have hd := heq.mfderiv_eq (I := planeModel) (I' := spaceModel)
  rw [mfderiv_comp p (hK.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    ((contMDiffAt_extChartAt (I := planeModel) (x := p) (n := ∞)).mdifferentiableAt
      (by simp)), mfderiv_eq_fderiv, mfderiv_extChartAt_self] at hd
  change (mfderiv planeModel spaceModel F p : Plane →L[ℝ] Space) =
    (ContinuousLinearMap.id ℝ Space).comp
      ((fderiv ℝ K (extChartAt planeModel p p)).comp
        (ContinuousLinearMap.id ℝ Plane)) at hd
  simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hd
theorem manifold_correction_limit
    {F : M → Space} {U : ℕ → M → Space}
    (K : M → Plane → Space) (A : M → ℕ → Plane → Space)
    (ρ : M → ℕ → ℝ)
    (hK : ∀ p, ContDiff ℝ ∞ (K p))
    (hA : ∀ p n, ContDiff ℝ ∞ (A p n))
    (hρ : ∀ p, Summable (ρ p))
    (hbound : ∀ p m, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (A p n) x‖ ≤ ρ p n)
    (heq : ∀ p, ∀ᶠ x in 𝓝 p,
      F x = K p (extChartAt planeModel p x) ∧
      ∀ n, U n x = A p n (extChartAt planeModel p x)) :
    ContMDiff planeModel spaceModel ∞ (manifoldLimitMap F U) ∧
      ∀ p, Tendsto (fun N => mfderiv planeModel spaceModel
        (manifoldPartialMap F U N) p) atTop
        (𝓝 (mfderiv planeModel spaceModel (manifoldLimitMap F U) p)) := by
  have hl (p : M) : manifoldLimitMap F U =ᶠ[𝓝 p]
      limitMap (K p) (A p) ∘ extChartAt planeModel p := by
    filter_upwards [heq p] with x hx
    simp only [manifoldLimitMap, limitMap, Function.comp_apply, hx.1, hx.2]
  have hs (p : M) := local_representative_derivative p
    (smooth_limitMap (hK p) (hA p) (hρ p) (hbound p)) (hl p)
  refine ⟨fun p => (hs p).1, ?_⟩
  intro p
  have hf (N : ℕ) : mfderiv planeModel spaceModel
      (manifoldPartialMap F U N) p =
      fderiv ℝ (partialMap (K p) (A p) N) (extChartAt planeModel p p) := by
    apply (local_representative_derivative p
      ((hK p).add (ContDiff.sum (fun n _ => hA p n))) ?_).2
    filter_upwards [heq p] with x hx
    simp only [manifoldPartialMap, Function.comp_apply, hx.1, hx.2]
  simp_rw [hf, (hs p).2]
  exact tendsto_fderiv_partialMap (hK p) (hA p) (hρ p) (hbound p) _
variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem manifold_limit_isometric
    {F : M → Space} {U : ℕ → M → Space}
    (K : M → Plane → Space) (A : M → ℕ → Plane → Space)
    (ρ : M → ℕ → ℝ)
    (hK : ∀ p, ContDiff ℝ ∞ (K p))
    (hA : ∀ p n, ContDiff ℝ ∞ (A p n))
    (hρ : ∀ p, Summable (ρ p))
    (hbound : ∀ p m, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (A p n) x‖ ≤ ρ p n)
    (heq : ∀ p, ∀ᶠ x in 𝓝 p,
      F x = K p (extChartAt planeModel p x) ∧
      ∀ n, U n x = A p n (extChartAt planeModel p x))
    (g : SmoothMetric M)
    (hmetric : ∀ p (v w : TangentSpace planeModel p), Tendsto
      (fun N => @inner ℝ Space _
        (mfderiv planeModel spaceModel (manifoldPartialMap F U N) p v : Space)
        (mfderiv planeModel spaceModel (manifoldPartialMap F U N) p w : Space))
      atTop (𝓝 (g.inner p v w))) :
    IsSmoothIsometricImmersion M g (manifoldLimitMap F U) := by
  obtain ⟨hs, hd⟩ := manifold_correction_limit K A ρ hK hA hρ hbound heq
  refine ⟨hs, ?_⟩
  intro p v w
  have hd' : Tendsto (fun N => (mfderiv planeModel spaceModel
      (manifoldPartialMap F U N) p : Plane →L[ℝ] Space)) atTop
      (𝓝 (mfderiv planeModel spaceModel (manifoldLimitMap F U) p : Plane →L[ℝ] Space)) := hd p
  have hv := ((ContinuousLinearMap.apply ℝ Space (show Plane from v)).continuous.tendsto _).comp hd'
  have hw := ((ContinuousLinearMap.apply ℝ Space (show Plane from w)).continuous.tendsto _).comp hd'
  exact tendsto_nhds_unique (hv.inner hw) (hmetric p v w)
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Filter Manifold
open scoped Topology ContDiff
namespace ClosedSurfaceR4.ExactCorrection
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
theorem smooth_limitMap_orderwise {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hρ : ∀ m, Summable (ρ m))
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ m n) :
    ContDiff ℝ ∞ (limitMap F U) := by
  apply hF.add
  apply contDiff_tsum_of_eventually (N := ⊤) hU (fun m _ => hρ m)
  intro m _
  simpa only [Nat.cofinite_eq_atTop] using hbound m
theorem hasFDerivAt_limitMap_orderwise
    {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hρ : ∀ m, Summable (ρ m))
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ m n) (x : E) :
    HasFDerivAt (limitMap F U)
      (fderiv ℝ F x + ∑' n, fderiv ℝ (U n) x) x := by
  have hb0 : ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set E), ‖U n y‖ ≤ ρ 0 n := by
    filter_upwards [hbound 0] with n hn y _
    simpa only [norm_iteratedFDeriv_zero] using hn y
  have hb1 : ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ 1 n := by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hval := tendstoUniformlyOn_tsum_nat_eventually (hρ 0) hb0
  have hder := tendstoUniformlyOn_tsum_nat_eventually (hρ 1) hb1
  have hs : HasFDerivAt (fun y => ∑' n, U n y)
      (∑' n, fderiv ℝ (U n) x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_univ hder
    · intro N y _
      exact HasFDerivAt.fun_sum fun n _ =>
        ((hU n).differentiable (by simp) y).hasFDerivAt
    · intro y hy
      exact hval.tendsto_at hy
    · exact Set.mem_univ x
  exact ((hF.differentiable (by simp) x).hasFDerivAt.add hs)
theorem tendsto_fderiv_partialMap_orderwise
    {F : E → V} {U : ℕ → E → V} {ρ : ℕ → ℕ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hρ : ∀ m, Summable (ρ m))
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ m n) (x : E) :
    Tendsto (fun N => fderiv ℝ (partialMap F U N) x) atTop
      (𝓝 (fderiv ℝ (limitMap F U) x)) := by
  have hb1 : ∀ᶠ n in atTop, ∀ y ∈ (Set.univ : Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ 1 n := by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hder := (tendstoUniformlyOn_tsum_nat_eventually (hρ 1) hb1).tendsto_at (Set.mem_univ x)
  have hfinite (N : ℕ) : fderiv ℝ (partialMap F U N) x =
      fderiv ℝ F x + ∑ n ∈ Finset.range N, fderiv ℝ (U n) x := by
    exact ((hF.differentiable (by simp) x).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun n _ =>
        ((hU n).differentiable (by simp) x).hasFDerivAt)).fderiv
  simp_rw [hfinite]
  rw [(hasFDerivAt_limitMap_orderwise hF hU hρ hbound x).fderiv]
  exact tendsto_const_nhds.add hder
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma local_coordinate_representative_derivative
    {c : M → E} {G : M → Space} {K : E → Space} (p : M)
    (hc : ContMDiffAt planeModel 𝓘(ℝ,E) ∞ c p) (hK : ContDiff ℝ ∞ K)
    (heq : G =ᶠ[𝓝 p] K ∘ c) :
    ContMDiffAt planeModel spaceModel ∞ G p ∧
      mfderiv planeModel spaceModel G p =
        (fderiv ℝ K (c p)).comp (mfderiv planeModel 𝓘(ℝ,E) c p) := by
  have hs : ContMDiffAt planeModel spaceModel ∞ (K ∘ c) p :=
    hK.contMDiff.contMDiffAt.comp p hc
  refine ⟨hs.congr_of_eventuallyEq heq,?_⟩
  have hd := heq.mfderiv_eq (I := planeModel) (I' := spaceModel)
  rw [mfderiv_comp p (hK.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  change (mfderiv planeModel spaceModel G p : Plane →L[ℝ] Space) =
    (ContinuousLinearMap.id ℝ Space).comp
      ((fderiv ℝ K (c p)).comp (mfderiv planeModel 𝓘(ℝ,E) c p)) at hd
  simpa only [ContinuousLinearMap.id_comp] using hd
omit [IsManifold planeModel ∞ M] in
theorem local_coordinate_correction_limit
    {F : M → Space} {U : ℕ → M → Space} {c : M → E}
    {K : E → Space} {A : ℕ → E → Space} {ρ : ℕ → ℕ → ℝ} (p : M)
    (hc : ContMDiffAt planeModel 𝓘(ℝ,E) ∞ c p)
    (hK : ContDiff ℝ ∞ K) (hA : ∀ n, ContDiff ℝ ∞ (A n))
    (hρ : ∀ m, Summable (ρ m))
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ x, ‖iteratedFDeriv ℝ m (A n) x‖ ≤ ρ m n)
    (heq : ∀ᶠ x in 𝓝 p, F x = K (c x) ∧ ∀ n, U n x = A n (c x)) :
    ContMDiffAt planeModel spaceModel ∞ (manifoldLimitMap F U) p ∧
      Tendsto (fun N => mfderiv planeModel spaceModel (manifoldPartialMap F U N) p) atTop
        (𝓝 (mfderiv planeModel spaceModel (manifoldLimitMap F U) p)) := by
  have hl : manifoldLimitMap F U =ᶠ[𝓝 p] limitMap K A ∘ c := by
    filter_upwards [heq] with x hx
    simp only [manifoldLimitMap,limitMap,Function.comp_apply,hx.1,hx.2]
  have hs := local_coordinate_representative_derivative p hc
    (smooth_limitMap_orderwise hK hA hρ hbound) hl
  refine ⟨hs.1,?_⟩
  have hf (N : ℕ) : mfderiv planeModel spaceModel (manifoldPartialMap F U N) p =
      (fderiv ℝ (partialMap K A N) (c p)).comp (mfderiv planeModel 𝓘(ℝ,E) c p) := by
    apply (local_coordinate_representative_derivative p hc
      (hK.add (ContDiff.sum (fun n _ => hA n))) ?_).2
    filter_upwards [heq] with x hx
    simp only [manifoldPartialMap,Function.comp_apply,hx.1,hx.2]
  simp_rw [hf,hs.2]
  let compose : (E →L[ℝ] Space) →L[ℝ] (Plane →L[ℝ] Space) :=
    (ContinuousLinearMap.compL ℝ Plane E Space).flip
      (mfderiv planeModel 𝓘(ℝ,E) c p)
  exact (compose.continuous.tendsto _).comp
    (tendsto_fderiv_partialMap_orderwise hK hA hρ hbound (c p))
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates
open ExactCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma exists_weight_ne_zero (p : M) : ∃ i : A.centers, A.weight i p ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hp := A.partition p
  simp only [h,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hp
  norm_num at hp
omit [CompactSpace M] in
lemma vectorPlaneRead_coordinateChart_of_outer_one (i : A.centers) (V : M → Space)
    {x : M} (hx : x ∈ (chart (i : M)).source) (ho : A.outer i x = 1) :
    V x = A.vectorPlaneRead i V (coordinateChart (i : M) x) := by
  change V x = localize (i : M) (A.outer i) V
    (planeCoordinateIsometry.symm (planeCoordinateIsometry (chart (i : M) x)))
  rw [LinearIsometryEquiv.symm_apply_apply,localize_chart _ _ _ hx,ho,one_pow,one_smul]
theorem correction_limit
    {F : M → Space} {U : ℕ → M → Space} {ρ : ℕ → ℝ}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hU : ∀ n, ContMDiff planeModel spaceModel ∞ (U n))
    (hρ : Summable ρ)
    (hbound : ∀ m : ℕ, ∀ᶠ n in atTop, A.WeightedBound 1 m (ρ n) (U n))
    (houter : ∀ i x, x ∈ tsupport (A.weight i) →
      A.outer i =ᶠ[𝓝 x] (fun _ => 1)) :
    ContMDiff planeModel spaceModel ∞ (manifoldLimitMap F U) ∧
      ∀ p, Tendsto (fun N => mfderiv planeModel spaceModel (manifoldPartialMap F U N) p)
        atTop (𝓝 (mfderiv planeModel spaceModel (manifoldLimitMap F U) p)) := by
  have hpoint (p : M) : ContMDiffAt planeModel spaceModel ∞ (manifoldLimitMap F U) p ∧
      Tendsto (fun N => mfderiv planeModel spaceModel (manifoldPartialMap F U N) p)
        atTop (𝓝 (mfderiv planeModel spaceModel (manifoldLimitMap F U) p)) := by
    obtain ⟨i,hi⟩ := A.exists_weight_ne_zero p
    have hp : p ∈ tsupport (A.weight i) := subset_tsupport _ hi
    have hpS := A.weight_support i hp
    have hpC : p ∈ (coordinateChart (i : M)).source := by
      simpa only [coordinateChart_source,chart_source] using hpS
    have hc := ((coordinateChart_smoothOn (i : M)) p hpC).contMDiffAt
      ((coordinateChart (i : M)).open_source.mem_nhds hpC)
    choose C hC hread using fun m => A.vectorPlaneRead_bound (V := Space) i m
    have hlocal (m : ℕ) : ∀ᶠ n in atTop, ∀ x,
        ‖iteratedFDeriv ℝ m (A.vectorPlaneRead i (U n)) x‖ ≤ C m*ρ n := by
      filter_upwards [hbound m] with n hn x
      have hρn : 0 ≤ ρ n :=
        (norm_nonneg _).trans ((hn i).norm_le (mem_univ (0 : JetPolynomial.Base)))
      have hb := hread m (U n) 1 (ρ n) zero_lt_one le_rfl hρn (hU n) hn
      simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using
        hb m le_rfl x (mem_univ x)
    have heq : ∀ᶠ x in 𝓝 p,
        F x = A.vectorPlaneRead i F (coordinateChart (i : M) x) ∧
        ∀ n, U n x = A.vectorPlaneRead i (U n) (coordinateChart (i : M) x) := by
      filter_upwards [houter i p hp,(chart (i : M)).open_source.mem_nhds hpS] with x ho hx
      exact ⟨A.vectorPlaneRead_coordinateChart_of_outer_one i F hx ho,
        fun n => A.vectorPlaneRead_coordinateChart_of_outer_one i (U n) hx ho⟩
    exact local_coordinate_correction_limit
      (A := fun n => A.vectorPlaneRead i (U n)) (ρ := fun m n => C m*ρ n) p hc
      (A.vectorPlaneRead_smooth i hF) (fun n => A.vectorPlaneRead_smooth i (hU n))
      (fun m => hρ.mul_left (C m)) hlocal heq
  exact ⟨fun p => (hpoint p).1,fun p => (hpoint p).2⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance inverseTensorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inverseTensorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance inverseTensorFiberComplete : CompleteSpace TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance inverseTensorDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inverseTensorDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inverseTensorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inverseTensorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
private def tensorEndomorphismCoordinates
    (A : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (p x : M) :
    TensorFiber →L[ℝ] TensorFiber :=
  ContinuousLinearMap.inCoordinates TensorFiber (CovariantTwoTensor (M := M))
    TensorFiber (CovariantTwoTensor (M := M)) p x p x (A x)
private lemma tensorEndomorphismCoordinates_smoothAt
    (A : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (p : M)
    (hA : ContMDiffAt planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun x => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) x (A x)) p) :
    ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber) ∞
      (tensorEndomorphismCoordinates A p) p :=
  (contMDiffAt_hom_bundle
    (fun x => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) x (A x))).mp hA |>.2
private lemma tensorEndomorphismCoordinates_invertible
    (A : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (p : M)
    (hinv : (A p).IsInvertible) : (tensorEndomorphismCoordinates A p p).IsInvertible := by
  unfold tensorEndomorphismCoordinates
  rw [ContinuousLinearMap.inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' p)
    (FiberBundle.mem_baseSet_trivializationAt' p)]
  exact ContinuousLinearMap.isInvertible_equiv.comp
    (hinv.comp ContinuousLinearMap.isInvertible_equiv)
private lemma tensorEndomorphismCoordinates_inverse
    (A : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (p : M) :
    (fun x => (tensorEndomorphismCoordinates A p x).inverse) =ᶠ[𝓝 p]
      tensorEndomorphismCoordinates (fun x => (A x).inverse) p := by
  filter_upwards [(trivializationAt TensorFiber (CovariantTwoTensor (M := M)) p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p)] with x hx
  unfold tensorEndomorphismCoordinates
  rw [ContinuousLinearMap.inCoordinates_eq hx hx,ContinuousLinearMap.inCoordinates_eq hx hx]
  simp only [ContinuousLinearMap.inverse_equiv_comp,ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm]
  rfl
private lemma tensorEndomorphismCoordinates_inverse_smoothAt
    (A : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (p : M)
    (hA : ContMDiffAt planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun x => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) x (A x)) p)
    (hinv : (A p).IsInvertible) :
    ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber) ∞
      (tensorEndomorphismCoordinates (fun x => (A x).inverse) p) p := by
  have hc := tensorEndomorphismCoordinates_smoothAt A p hA
  have hi := tensorEndomorphismCoordinates_invertible A p hinv
  exact (hi.contDiffAt_map_inverse.contMDiffAt.comp p hc).congr_of_eventuallyEq
    (tensorEndomorphismCoordinates_inverse A p).symm
theorem tensorBundle_inverse_apply_smooth
    (A : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p)
    (hA : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun p => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) p (A p)))
    (hinv : ∀ p, (A p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p ((A p).inverse (u p))) := by
  intro p
  have hc := tensorEndomorphismCoordinates_inverse_smoothAt A p (hA p) (hinv p)
  exact ContMDiffAt.clm_apply_of_inCoordinates (b₁ := id) (b₂ := id)
    (ϕ := fun x => (A x).inverse) (v := u) hc (hu p) contMDiffAt_id
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def perturbedPhaseOperator (P : PhaseBasis) (xi : Fin 3 → Base) :
    PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor :=
  ∑ i, (P.Q i).smulRight (covectorSquare (xi i))
lemma perturbedPhaseOperator_apply (P : PhaseBasis) (xi : Fin 3 → Base)
    (H : PhaseMean.Tensor) :
    perturbedPhaseOperator P xi H = ∑ i, P.Q i H • covectorSquare (xi i) := by
  simp only [perturbedPhaseOperator, sum_apply, ContinuousLinearMap.smulRight_apply]
lemma perturbedPhaseOperator_self (P : PhaseBasis) :
    perturbedPhaseOperator P P.ξ = ContinuousLinearMap.id ℝ PhaseMean.Tensor := by
  apply ContinuousLinearMap.ext
  intro H
  exact (perturbedPhaseOperator_apply P P.ξ H).trans (P.decomposition H)
lemma perturbedPhaseOperator_smooth (P : PhaseBasis) :
    ContDiff ℝ ∞ (perturbedPhaseOperator P) := by
  apply ContDiff.sum
  intro i _
  apply contDiff_const.smulRight
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp only [covectorSquare, Matrix.cons_val_zero',
    Matrix.cons_val_succ'] <;> fun_prop
public def perturbedPhaseCoefficient (P : PhaseBasis) (xi : Fin 3 → Base) (i : Fin 3) :
    PhaseMean.Tensor →L[ℝ] ℝ :=
  (P.Q i).comp (perturbedPhaseOperator P xi).inverse
lemma perturbedPhaseCoefficient_self (P : PhaseBasis) (i : Fin 3) :
    perturbedPhaseCoefficient P P.ξ i = P.Q i := by
  simp only [perturbedPhaseCoefficient, perturbedPhaseOperator_self,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]
lemma perturbedPhase_decomposition (P : PhaseBasis) {xi : Fin 3 → Base}
    (hxi : (perturbedPhaseOperator P xi).IsInvertible) (H : PhaseMean.Tensor) :
    ∑ i, perturbedPhaseCoefficient P xi i H • covectorSquare (xi i) = H := by
  calc
    _ = perturbedPhaseOperator P xi ((perturbedPhaseOperator P xi).inverse H) :=
      (perturbedPhaseOperator_apply P xi _).symm
    _ = H := hxi.self_apply_inverse H
lemma perturbedPhaseCoefficient_smoothAt (P : PhaseBasis) {xi : Fin 3 → Base}
    (hxi : (perturbedPhaseOperator P xi).IsInvertible) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => perturbedPhaseCoefficient P z i) xi :=
  contDiffAt_const.clm_comp
    (hxi.contDiffAt_map_inverse.comp xi (perturbedPhaseOperator_smooth P).contDiffAt)
public def positivePhaseParameters (P : PhaseBasis) : Set ((Fin 3 → Base) × PhaseMean.Tensor) :=
  {z | (perturbedPhaseOperator P z.1).IsInvertible ∧
    (∀ i, z.1 i ≠ 0) ∧ ∀ i, 0 < perturbedPhaseCoefficient P z.1 i z.2}
lemma positivePhaseParameters_open (P : PhaseBasis) : IsOpen (positivePhaseParameters P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hA : ∀ᶠ w in 𝓝 z, (perturbedPhaseOperator P w.1).IsInvertible :=
    ((perturbedPhaseOperator_smooth P).continuous.comp continuous_fst).continuousAt.eventually
      (oai_inv_nhds hz.1)
  have hxi : ∀ᶠ w in 𝓝 z, ∀ i, w.1 i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).comp continuous_fst).continuousAt.eventually_ne (hz.2.1 i)
  have hQ : ∀ᶠ w in 𝓝 z, ∀ i, 0 < perturbedPhaseCoefficient P w.1 i w.2 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun w : (Fin 3 → Base) × PhaseMean.Tensor =>
        perturbedPhaseCoefficient P w.1 i w.2) z :=
      (((perturbedPhaseCoefficient_smoothAt P hz.1 i).comp z contDiffAt_fst).clm_apply
        contDiffAt_snd).continuousAt
    exact hc.eventually (lt_mem_nhds (hz.2.2 i))
  exact hA.and (hxi.and hQ)
theorem compact_positive_phase_perturbation (P : PhaseBasis) {K : Set PhaseMean.Tensor}
    (hK : IsCompact K) (hpos : ∀ H ∈ K, ∀ i, 0 < P.Q i H) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ xi : Fin 3 → Base, ‖xi-P.ξ‖ < eps →
      (perturbedPhaseOperator P xi).IsInvertible ∧ (∀ i, xi i ≠ 0) ∧
        ∀ H ∈ K, ∀ i, 0 < perturbedPhaseCoefficient P xi i H := by
  have hA0 : (perturbedPhaseOperator P P.ξ).IsInvertible := by
    rw [perturbedPhaseOperator_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ PhaseMean.Tensor,rfl⟩
  have hbase : ∀ᶠ xi in 𝓝 P.ξ,
      (perturbedPhaseOperator P xi).IsInvertible ∧ ∀ i, xi i ≠ 0 := by
    apply Filter.Eventually.and
    · exact (perturbedPhaseOperator_smooth P).continuous.continuousAt.eventually (oai_inv_nhds hA0)
    · rw [Filter.eventually_all]
      intro i
      exact (continuous_apply i).continuousAt.eventually_ne (P.nonzero i)
  have hpositive : ∀ᶠ xi in 𝓝 P.ξ, ∀ H ∈ K, ∀ i,
      0 < perturbedPhaseCoefficient P xi i H := by
    apply hK.eventually_forall_of_forall_eventually
    intro H hH
    have hmem : (P.ξ,H) ∈ positivePhaseParameters P := by
      refine ⟨hA0,P.nonzero,?_⟩
      intro i
      simpa only [perturbedPhaseCoefficient_self] using hpos H hH i
    exact ((positivePhaseParameters_open P).eventually_mem hmem).mono
      (fun z hz => hz.2.2)
  obtain ⟨eps,heps,hsmall⟩ := Metric.eventually_nhds_iff.mp (hbase.and hpositive)
  refine ⟨eps,heps,fun xi hnear => ?_⟩
  have hxi := hsmall (y := xi) (by simpa only [dist_eq_norm] using hnear)
  exact ⟨hxi.1.1,hxi.1.2,hxi.2⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def convexPhaseCovectors (P : PhaseBasis) (L : ℝ) (p : Base) : Fin 3 → Base :=
  fun i => P.ξ i + L • p
lemma convexPhaseCovectors_smooth (P : PhaseBasis) (L : ℝ) :
    ContDiff ℝ ∞ (convexPhaseCovectors P L) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.add (contDiff_id.const_smul L)
lemma convexPhaseCovectors_eq_phaseDerivative (P : PhaseBasis) (L : ℝ) (p : Base) :
    convexPhaseCovectors P L p =
      fun i => phaseDerivative (convexQuadraticPhase (P.ξ i) L) p := by
  funext i
  exact (convexQuadraticPhase_phaseDerivative (P.ξ i) L p).symm
lemma convexPhaseCovectors_dist (P : PhaseBasis) {L : ℝ} (hL : 0 ≤ L) (p : Base) :
    ‖convexPhaseCovectors P L p - P.ξ‖ ≤ L * ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg p))).mpr
  intro i
  simp only [convexPhaseCovectors, Pi.sub_apply, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hL, le_refl]
public def convexPhaseCoefficient (P : PhaseBasis) (L : ℝ) (p : Base) (i : Fin 3) :
    PhaseMean.Tensor →L[ℝ] ℝ :=
  perturbedPhaseCoefficient P (convexPhaseCovectors P L p) i
lemma convexPhaseCoefficient_smoothAt (P : PhaseBasis) (L : ℝ) {p : Base}
    (hp : (perturbedPhaseOperator P (convexPhaseCovectors P L p)).IsInvertible)
    (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => convexPhaseCoefficient P L x i) p :=
  (perturbedPhaseCoefficient_smoothAt P hp i).comp p
    (convexPhaseCovectors_smooth P L).contDiffAt
lemma convexPhaseCoefficient_decomposition (P : PhaseBasis) (L : ℝ) {p : Base}
    (hp : (perturbedPhaseOperator P (convexPhaseCovectors P L p)).IsInvertible)
    (H : PhaseMean.Tensor) :
    ∑ i, convexPhaseCoefficient P L p i H •
      covectorSquare (phaseDerivative (convexQuadraticPhase (P.ξ i) L) p) = H := by
  simpa only [convexPhaseCoefficient, convexQuadraticPhase_phaseDerivative,
    convexPhaseCovectors] using perturbedPhase_decomposition P hp H
theorem compact_positive_convex_phase_charts (P : PhaseBasis)
    {T : Set PhaseMean.Tensor} (hT : IsCompact T)
    (hTpos : ∀ H ∈ T, ∀ i, 0 < P.Q i H)
    {J : Set MetricFirstJet} (hJ : IsCompact J)
    (hdet : ∀ j ∈ J, metricJetDet j ≠ 0) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      (∀ p : Base, ‖p‖ ≤ r →
        (perturbedPhaseOperator P (convexPhaseCovectors P L p)).IsInvertible ∧
        (∀ H ∈ T, ∀ i, 0 < convexPhaseCoefficient P L p i H) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun x => convexPhaseCoefficient P L x i) p)) ∧
      ∀ (h : Base → PhaseMean.Tensor) (p : Base), ‖p‖ ≤ r →
        (h p,fderiv ℝ h p) ∈ J → ∀ i,
          (∀ v : Base, v ≠ 0 →
            0 < coordinateMetricHessian h (convexQuadraticPhase (P.ξ i) L) p v v) ∧
          ∃ e : OpenPartialHomeomorph Base Base, p ∈ e.source ∧
            (∀ x, (e x).1 = convexQuadraticPhase (P.ξ i) L x) ∧
            ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨eps,heps,hpert⟩ := compact_positive_phase_perturbation P hT hTpos
  obtain ⟨L,r,hL,hr,hchart⟩ := finite_uniform_convex_phase_charts hJ hdet P.ξ P.nonzero
  let r' := min r (eps / (2 * L))
  have hr' : 0 < r' := lt_min hr (div_pos heps (mul_pos (by norm_num) hL))
  refine ⟨L,r',hL,hr',?_,?_⟩
  · intro p hp
    have hnorm : ‖convexPhaseCovectors P L p - P.ξ‖ < eps := by
      calc
        _ ≤ L * ‖p‖ := convexPhaseCovectors_dist P hL.le p
        _ ≤ L * (eps / (2 * L)) :=
          mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _ = eps / 2 := by field_simp [hL.ne']
        _ < eps := by linarith
    obtain ⟨hinv,_,hpos⟩ := hpert _ hnorm
    exact ⟨hinv,hpos,fun i => convexPhaseCoefficient_smoothAt P L hinv i⟩
  · intro h p hp hj i
    exact hchart h p (hp.trans (min_le_left _ _)) hj i
theorem convex_phase_charts_on_disk (P : PhaseBasis) {L r₀ : ℝ}
    (hL : 0 ≤ L) (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧
      ∃ e : Fin 3 → OpenPartialHomeomorph Base Base,
        (∀ i x, (e i x).1 = convexQuadraticPhase (P.ξ i) L x) ∧
        (∀ i, ContDiff ℝ ∞ (e i) ∧ ContDiffOn ℝ ∞ (e i).symm (e i).target) ∧
        ∀ i p, ‖p‖ ≤ r → p ∈ (e i).source := by
  have hcharts (i : Fin 3) :
      ∃ e : OpenPartialHomeomorph Base Base, (0 : Base) ∈ e.source ∧
        (∀ x, (e x).1 = convexQuadraticPhase (P.ξ i) L x) ∧
        ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
    apply convexQuadraticPhase_chart hL
    simpa only [norm_zero, mul_zero] using norm_pos_iff.mpr (P.nonzero i)
  choose e he0 hephase hesmooth heinverse using hcharts
  let U : Set Base := ⋂ i, (e i).source
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => (e i).open_source)
  have h0 : (0 : Base) ∈ U := mem_iInter.mpr he0
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨min r₀ (eps / 2),lt_min hr₀ (half_pos heps),min_le_left _ _,
    e,hephase,fun i => ⟨hesmooth i,heinverse i⟩,?_⟩
  intro i p hp
  have hpball : p ∈ Metric.ball (0 : Base) eps := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  exact mem_iInter.mp (hball hpball) i
theorem compact_perturbed_convex_phase_margin (P : PhaseBasis)
    {T : Set PhaseMean.Tensor} (hT : IsCompact T)
    (hTpos : ∀ H ∈ T, ∀ i, 0 < P.Q i H)
    {J : Set MetricFirstJet} (hJ : IsCompact J)
    (hdet : ∀ j ∈ J, metricJetDet j ≠ 0) :
    ∃ L r eps : ℝ, 0 < L ∧ 0 < r ∧ 0 < eps ∧
      ∀ ell : Fin 3 → Base, ‖ell-P.ξ‖ < eps → ∀ p : Base, ‖p‖ ≤ r →
        let xi := fun i => phaseDerivative (convexQuadraticPhase (ell i) L) p
        (perturbedPhaseOperator P xi).IsInvertible ∧ (∀ i, xi i ≠ 0) ∧
        (∀ H ∈ T, ∀ i, 0 < perturbedPhaseCoefficient P xi i H) ∧
        ∀ h : Base → PhaseMean.Tensor, (h p,fderiv ℝ h p) ∈ J → ∀ i v,
          (L/2)*(v.1^2+v.2^2) ≤
            coordinateMetricHessian h (convexQuadraticPhase (ell i) L) p v v := by
  obtain ⟨eta,heta,hpert⟩ := compact_positive_phase_perturbation P hT hTpos
  obtain ⟨L,r,hL,hr,hess⟩ := compact_uniform_convex_quadratic_phases hJ hdet
    (show 0 ≤ ‖P.ξ‖+1 by positivity)
  let r' := min r (eta/(4*L))
  let eps := min (eta/4) 1
  have hr' : 0 < r' := lt_min hr (div_pos heta (mul_pos (by norm_num) hL))
  have heps : 0 < eps := lt_min (by positivity) zero_lt_one
  refine ⟨L,r',eps,hL,hr',heps,fun ell hell p hp => ?_⟩
  dsimp only
  have hnorm : ‖(fun i => phaseDerivative (convexQuadraticPhase (ell i) L) p)-P.ξ‖ < eta := by
    have hbound : ‖(fun i => phaseDerivative (convexQuadraticPhase (ell i) L) p)-P.ξ‖ ≤
        ‖ell-P.ξ‖+L*‖p‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simp only [Pi.sub_apply,convexQuadraticPhase_phaseDerivative]
      calc
        ‖ell i + L • p - P.ξ i‖ = ‖(ell i-P.ξ i)+L • p‖ := by congr 1; abel
        _ ≤ ‖ell i-P.ξ i‖+‖L • p‖ := norm_add_le _ _
        _ ≤ ‖ell-P.ξ‖+L*‖p‖ := by
          simpa only [Pi.sub_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.le] using
            add_le_add (norm_le_pi_norm (ell-P.ξ) i) (le_refl ‖L • p‖)
    have hpbound : L*‖p‖ ≤ eta/4 := by
      calc
        _ ≤ L*(eta/(4*L)) :=
          mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _ = eta/4 := by field_simp [hL.ne']
    have hellbound : ‖ell-P.ξ‖ < eta/4 := hell.trans_le (min_le_left _ _)
    linarith
  obtain ⟨hinv,hnz,hpos⟩ := hpert _ hnorm
  refine ⟨hinv,hnz,hpos,fun h hj i v => ?_⟩
  apply hess h (ell i) p _ (hp.trans (min_le_left _ _)) hj v
  calc
    ‖ell i‖ ≤ ‖ell i-P.ξ i‖+‖P.ξ i‖ := by simpa using norm_add_le (ell i-P.ξ i) (P.ξ i)
    _ ≤ ‖ell-P.ξ‖+‖P.ξ‖ := add_le_add (norm_le_pi_norm (ell-P.ξ) i) (norm_le_pi_norm P.ξ i)
    _ ≤ ‖P.ξ‖+1 := by
      have : ‖ell-P.ξ‖ < 1 := hell.trans_le (min_le_right _ _)
      linarith
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def admissiblePhaseCovectors (P : PhaseBasis) (xi : Fin 3 → Base) : Prop :=
  (perturbedPhaseOperator P xi).IsInvertible ∧ ∀ i, xi i ≠ 0
lemma admissiblePhaseCovectors_eventually {P : PhaseBasis} {xi : Fin 3 → Base}
    (hxi : admissiblePhaseCovectors P xi) :
    ∀ᶠ z in 𝓝 xi, admissiblePhaseCovectors P z := by
  have hA : ∀ᶠ z in 𝓝 xi, (perturbedPhaseOperator P z).IsInvertible :=
    (perturbedPhaseOperator_smooth P).continuous.continuousAt.eventually (oai_inv_nhds hxi.1)
  have hn : ∀ᶠ z in 𝓝 xi, ∀ i, z i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually_ne (hxi.2 i)
  exact hA.and hn
public def resolvedPhaseBasis (P : PhaseBasis) (xi : Fin 3 → Base) : PhaseBasis := by
  classical
  exact if h : admissiblePhaseCovectors P xi then
    ⟨xi,perturbedPhaseCoefficient P xi,perturbedPhase_decomposition P h.1,h.2⟩
  else P
lemma resolvedPhaseBasis_covectors (P : PhaseBasis) {xi : Fin 3 → Base}
    (hxi : admissiblePhaseCovectors P xi) : (resolvedPhaseBasis P xi).ξ = xi := by
  simp only [resolvedPhaseBasis,dif_pos hxi]
lemma resolvedPhaseBasis_coefficients (P : PhaseBasis) {xi : Fin 3 → Base}
    (hxi : admissiblePhaseCovectors P xi) (i : Fin 3) :
    (resolvedPhaseBasis P xi).Q i = perturbedPhaseCoefficient P xi i := by
  simp only [resolvedPhaseBasis,dif_pos hxi]
lemma resolvedPhaseBasis_coefficient_smoothAt (P : PhaseBasis)
    {xi : Base → Fin 3 → Base} {p : Base} (hxi : ContDiffAt ℝ ∞ xi p)
    (hp : admissiblePhaseCovectors P (xi p)) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => (resolvedPhaseBasis P (xi x)).Q i) p := by
  have he : (fun x => (resolvedPhaseBasis P (xi x)).Q i) =ᶠ[𝓝 p]
      (fun x => perturbedPhaseCoefficient P (xi x) i) := by
    have hnear : ∀ᶠ x in 𝓝 p, admissiblePhaseCovectors P (xi x) :=
      hxi.continuousAt.eventually (admissiblePhaseCovectors_eventually hp)
    filter_upwards [hnear] with x hx
    exact resolvedPhaseBasis_coefficients P hx i
  exact ((perturbedPhaseCoefficient_smoothAt P hp.1 i).comp p hxi).congr_of_eventuallyEq he
public def convexSpatialBasis (P : PhaseBasis) (ell : Fin 3 → Base) (L : ℝ) (p : Base) : PhaseBasis :=
  resolvedPhaseBasis P (fun i => phaseDerivative (convexQuadraticPhase (ell i) L) p)
lemma convexSpatialBasis_coefficient_smoothAt (P : PhaseBasis) (ell : Fin 3 → Base) (L : ℝ)
    {p : Base}
    (hp : admissiblePhaseCovectors P (fun i => phaseDerivative (convexQuadraticPhase (ell i) L) p))
    (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => (convexSpatialBasis P ell L x).Q i) p := by
  have hs : ContDiffAt ℝ ∞
      (fun x : Base => fun j : Fin 3 => phaseDerivative (convexQuadraticPhase (ell j) L) x) p := by
    apply contDiffAt_pi.mpr
    intro j
    simp only [convexQuadraticPhase_phaseDerivative]
    exact contDiffAt_const.add (contDiffAt_id.const_smul L)
  exact resolvedPhaseBasis_coefficient_smoothAt P hs hp i
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def positiveWeightNormalizer (p : M) : ℝ :=
  ∑ i : A.centers, ((A.weight i p)^2)^2
lemma positiveWeightNormalizer_pos (p : M) : 0 < A.positiveWeightNormalizer p := by
  have hn : 0 ≤ A.positiveWeightNormalizer p :=
    Finset.sum_nonneg (fun i _ => sq_nonneg ((A.weight i p)^2))
  by_contra hp
  have hz : A.positiveWeightNormalizer p = 0 := le_antisymm (not_lt.mp hp) hn
  have hi : ∀ i : A.centers, A.weight i p = 0 := by
    intro i
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg ((A.weight j p)^2))).mp hz
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))
  have hpart := A.partition p
  simp only [hi,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hpart
  norm_num at hpart
lemma positiveWeightNormalizer_smooth :
    ContMDiff planeModel 𝓘(ℝ) ∞ A.positiveWeightNormalizer :=
  contMDiff_finsetSum (fun i _ => ((A.weight_smooth i).pow 2).pow 2)
public def positiveWeight (i : A.centers) (p : M) : ℝ :=
  (A.weight i p)^2 / Real.sqrt (A.positiveWeightNormalizer p)
lemma positiveWeight_smooth (i : A.centers) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.positiveWeight i) := by
  have hsqrt : ContMDiff planeModel 𝓘(ℝ) ∞
      (fun p => Real.sqrt (A.positiveWeightNormalizer p)) := by
    intro p
    exact (Real.contDiffAt_sqrt (A.positiveWeightNormalizer_pos p).ne').contMDiffAt.comp p
      (A.positiveWeightNormalizer_smooth p)
  exact ((A.weight_smooth i).pow 2).div₀ hsqrt
    (fun p => (Real.sqrt_pos.mpr (A.positiveWeightNormalizer_pos p)).ne')
lemma positiveWeight_nonneg (i : A.centers) (p : M) : 0 ≤ A.positiveWeight i p :=
  div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
lemma positiveWeight_pos_iff (i : A.centers) (p : M) :
    0 < A.positiveWeight i p ↔ A.weight i p ≠ 0 := by
  change 0 < (A.weight i p)^2 / Real.sqrt (A.positiveWeightNormalizer p) ↔ _
  rw [div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (A.positiveWeightNormalizer_pos p))]
  exact sq_pos_iff
lemma positiveWeight_ne_zero_iff (i : A.centers) (p : M) :
    A.positiveWeight i p ≠ 0 ↔ A.weight i p ≠ 0 := by
  constructor
  · intro hp hw
    exact hp (by simp only [positiveWeight,hw,zero_pow (by decide : 2 ≠ 0),zero_div])
  · intro hw
    exact (A.positiveWeight_pos_iff i p).mpr hw |>.ne'
lemma positiveWeight_tsupport (i : A.centers) :
    tsupport (A.positiveWeight i) = tsupport (A.weight i) := by
  change closure (Function.support (A.positiveWeight i)) = closure (Function.support (A.weight i))
  congr 1
  ext p
  exact A.positiveWeight_ne_zero_iff i p
lemma positiveWeight_partition (p : M) :
    (∑ i : A.centers, (A.positiveWeight i p)^2) = 1 := by
  calc
    _ = (∑ i : A.centers, ((A.weight i p)^2)^2) /
        (Real.sqrt (A.positiveWeightNormalizer p))^2 := by
      simp only [positiveWeight,div_pow,Finset.sum_div]
    _ = A.positiveWeightNormalizer p / A.positiveWeightNormalizer p := by
      rw [Real.sq_sqrt (A.positiveWeightNormalizer_pos p).le]
      rfl
    _ = 1 := div_self (A.positiveWeightNormalizer_pos p).ne'
public def positiveAtlas : SmoothingAtlas M where
  centers := A.centers
  weight := A.positiveWeight
  outer := A.outer
  weight_smooth := A.positiveWeight_smooth
  weight_support := fun i => by
    rw [A.positiveWeight_tsupport i]
    exact A.weight_support i
  outer_smooth := A.outer_smooth
  outer_support := A.outer_support
  outer_one := fun i p hp => A.outer_one i p ((A.positiveWeight_tsupport i) ▸ hp)
  partition := A.positiveWeight_partition
lemma positiveAtlas_weight_nonneg (i : A.centers) (p : M) :
    0 ≤ A.positiveAtlas.weight i p := A.positiveWeight_nonneg i p
lemma positiveAtlas_weight_tsupport (i : A.centers) :
    tsupport (A.positiveAtlas.weight i) = tsupport (A.weight i) :=
  A.positiveWeight_tsupport i
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean PhaseGeometry
local instance positivePrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance positivePrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance positivePrimitiveDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance positivePrimitiveDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance positivePrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance positivePrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) (P : A.centers → PhaseBasis)
  (u : ∀ p : M, CovariantTwoTensor p)
public def positivePrimitiveAmplitude (a : A.centers × Fin 3) : M → ℝ :=
  A.positiveAtlas.rootPhaseAmplitude a.1 ((P a.1).Q a.2) 1 u
public def positivePrimitiveTensor (a : A.centers × Fin 3) (p : M) : CovariantTwoTensor p :=
  (A.positivePrimitiveAmplitude P u a p)^2 •
    A.bundleRestore A.tensorTriv a.1
      (fun _ => fiberFromThree (covectorSquare ((P a.1).ξ a.2))) p
lemma positivePrimitiveAmplitude_nonneg (a : A.centers × Fin 3) (p : M) :
    0 ≤ A.positivePrimitiveAmplitude P u a p := by
  exact mul_nonneg (A.positiveWeight_nonneg a.1 p)
    (div_nonneg (Real.sqrt_nonneg _) zero_le_one)
lemma positivePrimitiveAmplitude_support (a : A.centers × Fin 3) :
    tsupport (A.positivePrimitiveAmplitude P u a) ⊆ tsupport (A.weight a.1) := by
  simpa only [positivePrimitiveAmplitude, A.positiveAtlas_weight_tsupport] using
    A.positiveAtlas.rootPhaseAmplitude_support a.1 ((P a.1).Q a.2) 1 u
lemma positivePrimitiveAmplitude_pos_iff
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (P i).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (a : A.centers × Fin 3) (p : M) :
    0 < A.positivePrimitiveAmplitude P u a p ↔ A.weight a.1 p ≠ 0 := by
  constructor
  · intro hp hw
    have hz : A.positivePrimitiveAmplitude P u a p = 0 := by
      simp only [positivePrimitiveAmplitude, rootPhaseAmplitude, positiveAtlas,
        positiveWeight, hw, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul]
    exact (ne_of_gt hp) hz
  · intro hp
    have hq := hpos a.1 a.2 p (subset_tsupport _ hp)
    exact mul_pos ((A.positiveWeight_pos_iff a.1 p).mpr hp)
      (div_pos (Real.sqrt_pos.mpr hq) zero_lt_one)
lemma positivePrimitiveAmplitude_tsupport
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (P i).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (a : A.centers × Fin 3) :
    tsupport (A.positivePrimitiveAmplitude P u a) = tsupport (A.weight a.1) := by
  change closure (Function.support _) = closure (Function.support _)
  congr 1
  ext p
  change A.positivePrimitiveAmplitude P u a p ≠ 0 ↔ A.weight a.1 p ≠ 0
  constructor
  · intro ha
    exact (A.positivePrimitiveAmplitude_pos_iff P u hpos a p).mp
      (lt_of_le_of_ne (A.positivePrimitiveAmplitude_nonneg P u a p) (Ne.symm ha))
  · intro hw
    exact ne_of_gt ((A.positivePrimitiveAmplitude_pos_iff P u hpos a p).mpr hw)
lemma positivePrimitiveTensor_apply (a : A.centers × Fin 3) (p : M)
    (v w : TangentSpace planeModel p) :
    A.positivePrimitiveTensor P u a p v w =
      (A.positivePrimitiveAmplitude P u a p)^2 *
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (atlasPhase (a.1 : M) ((P a.1).ξ a.2)) p v) *
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (atlasPhase (a.1 : M) ((P a.1).ξ a.2)) p w) := by
  by_cases ha : A.positivePrimitiveAmplitude P u a p = 0
  · simp only [positivePrimitiveTensor, ha, zero_pow (by decide : 2 ≠ 0),
      zero_smul, zero_apply]
    let dv : ℝ := mfderiv planeModel 𝓘(ℝ) (atlasPhase (a.1 : M) ((P a.1).ξ a.2)) p v
    let dw : ℝ := mfderiv planeModel 𝓘(ℝ) (atlasPhase (a.1 : M) ((P a.1).ξ a.2)) p w
    change (0 : ℝ) = (0 : ℝ) * dv * dw
    exact ((congrArg (fun x : ℝ => x * dw) (zero_mul dv)).trans (zero_mul dw)).symm
  · have hp := A.positivePrimitiveAmplitude_support P u a (subset_tsupport _ ha)
    change (A.positivePrimitiveAmplitude P u a p)^2 *
      A.bundleRestore A.tensorTriv a.1
        (fun _ => fiberFromThree (covectorSquare ((P a.1).ξ a.2))) p v w = _
    rw [A.tensorRestore_covectorSquare a.1 _ (A.weight_support a.1 hp), A.outer_one a.1 p hp]
    ring
lemma positivePrimitiveTensor_symmetric (a : A.centers × Fin 3) (p : M)
    (v w : TangentSpace planeModel p) :
    A.positivePrimitiveTensor P u a p v w = A.positivePrimitiveTensor P u a p w v := by
  rw [A.positivePrimitiveTensor_apply, A.positivePrimitiveTensor_apply]
  ring
lemma positivePrimitiveTensor_nonneg (a : A.centers × Fin 3) (p : M)
    (v : TangentSpace planeModel p) : 0 ≤ A.positivePrimitiveTensor P u a p v v := by
  rw [A.positivePrimitiveTensor_apply]
  nlinarith [sq_nonneg (A.positivePrimitiveAmplitude P u a p *
    (show ℝ from mfderiv planeModel 𝓘(ℝ) (atlasPhase (a.1 : M) ((P a.1).ξ a.2)) p v))]
theorem sum_positivePrimitiveTensor
    (hu : ∀ p v w, u p v w = u p w v)
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 ≤ (P i).Q j (A.tensorChartRead i u (chart (i : M) p))) (p : M) :
    (∑ a : A.centers × Fin 3, A.positivePrimitiveTensor P u a p) = u p := by
  have hp : ∀ i j p, p ∈ tsupport (A.positiveAtlas.weight i) →
      0 ≤ (P i).Q j (A.positiveAtlas.tensorChartRead i u (chart (i : M) p)) := by
    intro i j p hp
    exact hpos i j p ((A.positiveAtlas_weight_tsupport i) ▸ hp)
  rw [← Finset.univ_product_univ, Finset.sum_product]
  have hd := A.positiveAtlas.global_rootPhase_decomposition P (fun _ _ => 1) u hu
    (fun _ _ => one_ne_zero) hp p
  simp only [one_pow, mul_one] at hd
  convert hd using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl
variable [CompactSpace M]
lemma positivePrimitiveAmplitude_hasCompactSupport (a : A.centers × Fin 3) :
    HasCompactSupport (A.positivePrimitiveAmplitude P u a) :=
  (isClosed_tsupport _).isCompact
lemma positivePrimitiveAmplitude_smooth
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (P i).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.positivePrimitiveAmplitude P u a) := by
  apply A.positiveAtlas.rootPhaseAmplitude_smooth a.1 ((P a.1).Q a.2) 1 hu
  intro p hp
  exact hpos a.1 a.2 p ((A.positiveAtlas_weight_tsupport a.1) ▸ hp)
lemma positivePrimitiveTensor_smooth
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (P i).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (a : A.centers × Fin 3) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.positivePrimitiveTensor P u a p)) := by
  exact ((A.positivePrimitiveAmplitude_smooth P u hu hpos a).pow 2).smul_section
    (A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain a.1 contDiff_const)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean PhaseGeometry
local instance curvedPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance curvedPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance curvedPrimitiveDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance curvedPrimitiveDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance curvedPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance curvedPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) (P : A.centers → JetPolynomial.Base → PhaseBasis)
  (u : ∀ p : M, CovariantTwoTensor p)
public def curvedPhaseCoefficient (i : A.centers) (j : Fin 3) (y : JetPolynomial.Base) : ℝ :=
  (P i y).Q j (fiberToThree (A.tensorEncode u y i))
public def curvedPhaseTensor (i : A.centers) (j : Fin 3) : JetPolynomial.Base → TensorFiber :=
  fun y => A.curvedPhaseCoefficient P u i j y • fiberFromThree (covectorSquare ((P i y).ξ j))
public def curvedPrimitiveAmplitude (a : A.centers × Fin 3) (p : M) : ℝ :=
  A.weight a.1 p * Real.sqrt
    ((P a.1 (chart (a.1 : M) p)).Q a.2 (A.tensorChartRead a.1 u (chart (a.1 : M) p)))
public def curvedPrimitiveTensor (a : A.centers × Fin 3) (p : M) : CovariantTwoTensor p :=
  (A.curvedPrimitiveAmplitude P u a p)^2 •
    A.bundleRestore A.tensorTriv a.1
      (fun y => fiberFromThree (covectorSquare ((P a.1 y).ξ a.2))) p
lemma curvedPrimitiveAmplitude_support (a : A.centers × Fin 3) :
    tsupport (A.curvedPrimitiveAmplitude P u a) ⊆ tsupport (A.weight a.1) :=
  tsupport_mul_subset_left
lemma curvedPrimitiveAmplitude_nonneg
    (hw : ∀ i p, 0 ≤ A.weight i p) (a : A.centers × Fin 3) (p : M) :
    0 ≤ A.curvedPrimitiveAmplitude P u a p :=
  mul_nonneg (hw a.1 p) (Real.sqrt_nonneg _)
lemma curvedPrimitiveAmplitude_pos_iff
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (P i (chart (i : M) p)).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (a : A.centers × Fin 3) (p : M) :
    0 < A.curvedPrimitiveAmplitude P u a p ↔ 0 < A.weight a.1 p := by
  constructor
  · intro h
    exact (mul_pos_iff.mp h).resolve_right (fun hh => (Real.sqrt_nonneg _).not_gt hh.2) |>.1
  · intro h
    exact mul_pos h (Real.sqrt_pos.mpr (hpos a.1 a.2 p (subset_tsupport _ h.ne')))
lemma curvedPrimitiveAmplitude_square (i : A.centers) (j : Fin 3)
    (hpos : ∀ p ∈ tsupport (A.weight i),
      0 ≤ (P i (chart (i : M) p)).Q j (A.tensorChartRead i u (chart (i : M) p)))
    {p : M} (hp : p ∈ (chart (i : M)).source) :
    (A.curvedPrimitiveAmplitude P u (i,j) p)^2 =
      A.curvedPhaseCoefficient P u i j (chart (i : M) p) := by
  unfold curvedPhaseCoefficient
  rw [A.tensorEncode_read i u hp,map_smul]
  by_cases hz : A.weight i p = 0
  · simp only [curvedPrimitiveAmplitude,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_smul]
  · dsimp only [curvedPrimitiveAmplitude]
    rw [mul_pow,Real.sq_sqrt (hpos p (subset_tsupport _ hz))]
    rfl
lemma sum_curvedPhaseTensor (hu : ∀ p v w, u p v w = u p w v)
    (y : JetPolynomial.Base) (i : A.centers) :
    ∑ j : Fin 3, A.curvedPhaseTensor P u i j y = A.tensorEncode u y i := by
  change (∑ j : Fin 3, (P i y).Q j (fiberToThree (A.tensorEncode u y i)) •
    fiberFromThree (covectorSquare ((P i y).ξ j))) = _
  calc
    _ = fiberFromThree (∑ j : Fin 3,
        (P i y).Q j (fiberToThree (A.tensorEncode u y i)) • covectorSquare ((P i y).ξ j)) := by
      simp only [map_sum,map_smul]
    _ = _ := by
      rw [(P i y).decomposition,fiberFromThree_toThree _ (A.tensorEncode_symmetric hu y i)]
lemma restored_curvedPrimitiveTensor (i : A.centers) (j : Fin 3)
    (hpos : ∀ p ∈ tsupport (A.weight i),
      0 ≤ (P i (chart (i : M) p)).Q j (A.tensorChartRead i u (chart (i : M) p))) (p : M) :
    A.curvedPrimitiveTensor P u (i,j) p =
      A.bundleRestore A.tensorTriv i (A.curvedPhaseTensor P u i j) p := by
  by_cases hp : p ∈ (chart (i : M)).source
  · unfold curvedPrimitiveTensor
    rw [A.curvedPrimitiveAmplitude_square P u i j hpos hp]
    simp only [bundleRestore,curvedPhaseTensor,map_smul,smul_smul]
    rw [mul_comm]
  · have ho : A.outer i p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (A.outer_support i h))
    simp only [curvedPrimitiveTensor,bundleRestore,ho,zero_smul,smul_zero]
theorem sum_curvedPrimitiveTensor (hu : ∀ p v w, u p v w = u p w v)
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 ≤ (P i (chart (i : M) p)).Q j (A.tensorChartRead i u (chart (i : M) p))) (p : M) :
    ∑ a : A.centers × Fin 3, A.curvedPrimitiveTensor P u a p = u p := by
  rw [← Finset.univ_product_univ,Finset.sum_product]
  simp_rw [A.restored_curvedPrimitiveTensor P u _ _ (hpos _ _) p]
  have hi (i : A.centers) :
      (∑ j : Fin 3, A.bundleRestore A.tensorTriv i (A.curvedPhaseTensor P u i j) p) =
        A.bundleRestore A.tensorTriv i (fun y => A.tensorEncode u y i) p := by
    simp only [bundleRestore,← Finset.smul_sum,← map_sum]
    rw [A.sum_curvedPhaseTensor P u hu]
  simp_rw [hi]
  exact congrFun (A.tensorDecode_encode u) p
public def curvedAtlasPhase (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (a : A.centers × Fin 3) : M → ℝ :=
  restore (a.1 : M) (A.outer a.1) (phi a.1 a.2 ∘ JetPolynomial.planeCoordinateIsometry)
lemma curvedAtlasPhase_smooth (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (hphi : ∀ i j, ContDiff ℝ ∞ (phi i j)) (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.curvedAtlasPhase phi a) :=
  restore_smooth (a.1 : M) (A.outer_smooth a.1) (A.outer_support a.1)
    ((hphi a.1 a.2).comp JetPolynomial.planeCoordinateIsometry.contDiff)
lemma curvedAtlasPhase_eventually (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (a : A.centers × Fin 3)
    (houter : ∀ p ∈ tsupport (A.weight a.1), A.outer a.1 =ᶠ[𝓝 p] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight a.1)) :
    A.curvedAtlasPhase phi a =ᶠ[𝓝 p] (phi a.1 a.2 ∘ coordinateChart (a.1 : M)) := by
  filter_upwards [houter p hp,
    (chart (a.1 : M)).open_source.mem_nhds (A.weight_support a.1 hp)] with x hx hxs
  rw [curvedAtlasPhase,restore,indicator_of_mem hxs,hx,one_smul]
  rfl
lemma curvedAtlasPhase_mfderiv (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (hphi : ∀ i j, ContDiff ℝ ∞ (phi i j)) (a : A.centers × Fin 3)
    (houter : ∀ p ∈ tsupport (A.weight a.1), A.outer a.1 =ᶠ[𝓝 p] (fun _ => 1))
    {p : M} (hp : p ∈ tsupport (A.weight a.1)) :
    mfderiv planeModel 𝓘(ℝ) (A.curvedAtlasPhase phi a) p =
      (fderiv ℝ (phi a.1 a.2) (coordinateChart (a.1 : M) p)).comp
        (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart (a.1 : M)) p) := by
  have he := A.curvedAtlasPhase_eventually phi a houter hp
  have hd := he.mfderiv_eq (I := planeModel) (I' := 𝓘(ℝ))
  have hpS : p ∈ (coordinateChart (a.1 : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support a.1 hp
  have hc := ((coordinateChart_smoothOn (a.1 : M)) p hpS).contMDiffAt
    ((coordinateChart (a.1 : M)).open_source.mem_nhds hpS)
  rw [mfderiv_comp p
    ((hphi a.1 a.2).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  change (mfderiv planeModel 𝓘(ℝ) (A.curvedAtlasPhase phi a) p : Plane →L[ℝ] ℝ) =
    (ContinuousLinearMap.id ℝ ℝ).comp
      ((fderiv ℝ (phi a.1 a.2) (coordinateChart (a.1 : M) p)).comp
        (mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart (a.1 : M)) p)) at hd
  simpa only [ContinuousLinearMap.id_comp] using hd
lemma curvedPrimitiveTensor_apply
    (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (hphi : ∀ i j, ContDiff ℝ ∞ (phi i j))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hfit : ∀ i j p, p ∈ tsupport (A.weight i) →
      (P i (chart (i : M) p)).ξ j = phaseDerivative (phi i j) (coordinateChart (i : M) p))
    (a : A.centers × Fin 3) (p : M) (v w : TangentSpace planeModel p) :
    A.curvedPrimitiveTensor P u a p v w =
      (A.curvedPrimitiveAmplitude P u a p)^2 *
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (A.curvedAtlasPhase phi a) p v) *
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (A.curvedAtlasPhase phi a) p w) := by
  by_cases ha : A.curvedPrimitiveAmplitude P u a p = 0
  · simp only [curvedPrimitiveTensor,ha,zero_pow (by decide : 2 ≠ 0),zero_smul,zero_apply]
    let dv : ℝ := mfderiv planeModel 𝓘(ℝ) (A.curvedAtlasPhase phi a) p v
    let dw : ℝ := mfderiv planeModel 𝓘(ℝ) (A.curvedAtlasPhase phi a) p w
    change (0 : ℝ) = (0 : ℝ) * dv * dw
    exact ((congrArg (fun x : ℝ => x * dw) (zero_mul dv)).trans (zero_mul dw)).symm
  · have hp := A.curvedPrimitiveAmplitude_support P u a (subset_tsupport _ ha)
    have hpS := A.weight_support a.1 hp
    change (A.curvedPrimitiveAmplitude P u a p)^2 *
      A.bundleRestore A.tensorTriv a.1
        (fun y => fiberFromThree (covectorSquare ((P a.1 y).ξ a.2))) p v w = _
    rw [A.tensorRestore_apply a.1 _ hpS, A.outer_one a.1 p hp,one_mul,
      fiberFromThree_apply,covectorSquare_evaluate,hfit a.1 a.2 p hp,
      phaseLinear_phaseDerivative,
      A.curvedAtlasPhase_mfderiv phi hphi a (houter a.1) hp,
      A.coordinateChart_tangentCoordinates a.1 hpS]
    let dv : ℝ := (fderiv ℝ (phi a.1 a.2) (coordinateChart (a.1 : M) p))
      (planeCoordinates ((trivializationAt Plane (TangentSpace planeModel) (a.1 : M)).continuousLinearMapAt ℝ p v))
    let dw : ℝ := (fderiv ℝ (phi a.1 a.2) (coordinateChart (a.1 : M) p))
      (planeCoordinates ((trivializationAt Plane (TangentSpace planeModel) (a.1 : M)).continuousLinearMapAt ℝ p w))
    change (A.curvedPrimitiveAmplitude P u a p)^2 * (dv * dw) =
      (A.curvedPrimitiveAmplitude P u a p)^2 * dv * dw
    ring
variable [CompactSpace M]
lemma curvedPrimitiveAmplitude_smooth
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hQ : ∀ i j p, p ∈ tsupport (A.weight i) →
      ContDiffAt ℝ ∞ (fun y => (P i y).Q j) (chart (i : M) p))
    (hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (P i (chart (i : M) p)).Q j (A.tensorChartRead i u (chart (i : M) p)))
    (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.curvedPrimitiveAmplitude P u a) := by
  apply contMDiff_of_tsupport
  intro p hp
  have hpw := A.curvedPrimitiveAmplitude_support P u a hp
  have hc := ((chart_smooth (a.1 : M)) p (A.weight_support a.1 hpw)).contMDiffAt
    ((chart (a.1 : M)).open_source.mem_nhds (A.weight_support a.1 hpw))
  have hr := (A.tensorChartRead_smooth a.1 hu).contMDiff.contMDiffAt.comp p hc
  have hq := (hQ a.1 a.2 p hpw).contMDiffAt.comp p hc
  have he := hq.clm_apply hr
  have hroot := (Real.contDiffAt_sqrt (hpos a.1 a.2 p hpw).ne').contMDiffAt.comp p he
  exact (A.weight_smooth a.1 p).mul hroot
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance primitiveInverseFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveInverseFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance primitiveInverseFiberComplete : CompleteSpace TensorFiber := inferInstance
local instance primitiveInverseDualAdd : ContinuousAdd (Plane →L[ℝ] ℝ) := inferInstance
local instance primitiveInverseDualSmul : ContinuousSMul ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance primitiveInverseFiberGroup : AddCommGroup TensorFiber :=
  primitiveInverseFiberNormed.toAddCommGroup
public def tensorSymmetrizer : TensorFiber →L[ℝ] TensorFiber :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ TensorFiber +
    (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap)
lemma tensorSymmetrizer_apply (B : TensorFiber) (v w : Plane) :
    tensorSymmetrizer B v w = (B v w+B w v)/2 := by
  change (1/2 : ℝ)*(B v w+B w v) = (B v w+B w v)/2
  ring
lemma tensorSymmetrizer_symmetric (B : TensorFiber) (v w : Plane) :
    tensorSymmetrizer B v w = tensorSymmetrizer B w v := by
  rw [tensorSymmetrizer_apply,tensorSymmetrizer_apply,add_comm]
lemma tensorSymmetrizer_eq_self {B : TensorFiber} (hB : ∀ v w, B v w = B w v) :
    tensorSymmetrizer B = B := by
  ext v w
  rw [tensorSymmetrizer_apply,hB v w]
  ring
lemma tensorSymmetrizer_idempotent (B : TensorFiber) :
    tensorSymmetrizer (tensorSymmetrizer B) = tensorSymmetrizer B :=
  tensorSymmetrizer_eq_self (tensorSymmetrizer_symmetric B)
variable {ι : Type*} [Fintype ι]
public def finitePrimitiveOperator (q : ι → TensorFiber →L[ℝ] ℝ)
    (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ) : TensorFiber →L[ℝ] TensorFiber :=
  ∑ i, (psi i)^2 • ((q i).comp tensorSymmetrizer).smulRight ((xi i).smulRight (xi i))
lemma finitePrimitiveOperator_apply (q : ι → TensorFiber →L[ℝ] ℝ)
    (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ) (B : TensorFiber) :
    finitePrimitiveOperator q psi xi B =
      ∑ i, ((psi i)^2*q i (tensorSymmetrizer B)) • ((xi i).smulRight (xi i)) := by
  simp only [finitePrimitiveOperator,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,smul_smul]
lemma finitePrimitiveOperator_symmetric (q : ι → TensorFiber →L[ℝ] ℝ)
    (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ) (B : TensorFiber) (v w : Plane) :
    finitePrimitiveOperator q psi xi B v w = finitePrimitiveOperator q psi xi B w v := by
  simp only [finitePrimitiveOperator_apply,sum_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma finitePrimitiveOperator_symmetrizer (q : ι → TensorFiber →L[ℝ] ℝ)
    (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ) (B : TensorFiber) :
    finitePrimitiveOperator q psi xi (tensorSymmetrizer B) = finitePrimitiveOperator q psi xi B := by
  simp only [finitePrimitiveOperator_apply,tensorSymmetrizer_idempotent]
public def completedPrimitiveOperator (q : ι → TensorFiber →L[ℝ] ℝ)
    (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ) : TensorFiber →L[ℝ] TensorFiber :=
  finitePrimitiveOperator q psi xi + ContinuousLinearMap.id ℝ TensorFiber - tensorSymmetrizer
lemma completedPrimitiveOperator_apply (q : ι → TensorFiber →L[ℝ] ℝ)
    (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ) (B : TensorFiber) :
    completedPrimitiveOperator q psi xi B =
      finitePrimitiveOperator q psi xi B+B-tensorSymmetrizer B := rfl
lemma completedPrimitiveOperator_eq_id
    (q : ι → TensorFiber →L[ℝ] ℝ) (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ)
    (hbase : ∀ B : TensorFiber, (∀ v w, B v w = B w v) →
      finitePrimitiveOperator q psi xi B = B) :
    completedPrimitiveOperator q psi xi = ContinuousLinearMap.id ℝ TensorFiber := by
  ext B v w
  have hb := hbase (tensorSymmetrizer B) (tensorSymmetrizer_symmetric B)
  rw [finitePrimitiveOperator_symmetrizer] at hb
  rw [completedPrimitiveOperator_apply,hb]
  simp only [add_apply,sub_apply,ContinuousLinearMap.id_apply]
  ring
theorem completedPrimitiveOperator_inverse_symmetric
    (q : ι → TensorFiber →L[ℝ] ℝ) (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ)
    (hinv : (completedPrimitiveOperator q psi xi).IsInvertible)
    {H : TensorFiber} (hH : ∀ v w, H v w = H w v) :
    let B := (completedPrimitiveOperator q psi xi).inverse H
    (∀ v w, B v w = B w v) ∧ finitePrimitiveOperator q psi xi B = H := by
  dsimp only
  let B := (completedPrimitiveOperator q psi xi).inverse H
  have hsolve : completedPrimitiveOperator q psi xi B = H := hinv.self_apply_inverse H
  have hsym : ∀ v w, B v w = B w v := by
    intro v w
    have hvw := congrArg (fun C : TensorFiber => C v w) hsolve
    have hwv := congrArg (fun C : TensorFiber => C w v) hsolve
    have hfin := finitePrimitiveOperator_symmetric q psi xi B v w
    rw [completedPrimitiveOperator_apply] at hvw hwv
    simp only [add_apply,sub_apply] at hvw hwv
    have hs := tensorSymmetrizer_symmetric B v w
    have ht := hH v w
    linarith
  refine ⟨hsym,?_⟩
  rw [completedPrimitiveOperator_apply,tensorSymmetrizer_eq_self hsym,add_sub_cancel_right] at hsolve
  exact hsolve
public abbrev PrimitiveFiberParameters (ι : Type*) := (ι → ℝ) × (ι → Plane →L[ℝ] ℝ)
lemma completedPrimitiveOperator_smooth (q : ι → TensorFiber →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun z : PrimitiveFiberParameters ι => completedPrimitiveOperator q z.1 z.2) := by
  have hs : ContDiff ℝ ∞
      (fun z : PrimitiveFiberParameters ι => finitePrimitiveOperator q z.1 z.2) := by
    apply ContDiff.sum
    intro i _
    have hp : ContDiff ℝ ∞ (fun z : PrimitiveFiberParameters ι => z.1 i) :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have hv : ContDiff ℝ ∞ (fun z : PrimitiveFiberParameters ι => z.2 i) :=
      (contDiff_apply ℝ (Plane →L[ℝ] ℝ) i).comp contDiff_snd
    have hq : ContDiff ℝ ∞ (fun _ : PrimitiveFiberParameters ι => (q i).comp tensorSymmetrizer) :=
      contDiff_const
    exact (hp.pow 2).smul (hq.smulRight (hv.smulRight hv))
  exact (hs.add contDiff_const).sub contDiff_const
theorem compact_positive_primitive_inverse
    (q : ι → TensorFiber →L[ℝ] ℝ) (psi₀ : ι → ℝ) (xi₀ : ι → Plane →L[ℝ] ℝ)
    (hbase : ∀ B : TensorFiber, (∀ v w, B v w = B w v) →
      finitePrimitiveOperator q psi₀ xi₀ B = B)
    {K : Set TensorFiber} (hK : IsCompact K)
    (hpos : ∀ H ∈ K, ∀ i, 0 < q i H) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ z : PrimitiveFiberParameters ι,
      ‖z-(psi₀,xi₀)‖ < eps →
      (completedPrimitiveOperator q z.1 z.2).IsInvertible ∧
        ∀ H ∈ K, ∀ i, 0 < q i ((completedPrimitiveOperator q z.1 z.2).inverse H) := by
  let z₀ : PrimitiveFiberParameters ι := (psi₀,xi₀)
  have heq := completedPrimitiveOperator_eq_id q psi₀ xi₀ hbase
  have hi : (completedPrimitiveOperator q psi₀ xi₀).IsInvertible := by
    rw [heq]
    exact ⟨ContinuousLinearEquiv.refl ℝ TensorFiber,rfl⟩
  have hs := completedPrimitiveOperator_smooth q
  have hiNear : ∀ᶠ z in 𝓝 z₀, (completedPrimitiveOperator q z.1 z.2).IsInvertible :=
    hs.continuous.continuousAt.eventually (oai_inv_nhds hi)
  have hpNear : ∀ᶠ z in 𝓝 z₀, ∀ H ∈ K, ∀ i,
      0 < q i ((completedPrimitiveOperator q z.1 z.2).inverse H) := by
    apply hK.eventually_forall_of_forall_eventually
    intro H hH
    rw [Filter.eventually_all]
    intro i
    have hmaps : ContDiffAt ℝ ∞
        (fun z : PrimitiveFiberParameters ι × TensorFiber =>
          completedPrimitiveOperator q z.1.1 z.1.2) (z₀,H) :=
      hs.contDiffAt.comp (z₀,H) contDiffAt_fst
    have hv := (hi.contDiffAt_map_inverse.comp (z₀,H) hmaps).clm_apply contDiffAt_snd
    have hq := ((q i).contDiff.contDiffAt.comp (z₀,H) hv).continuousAt
    have hp : 0 < q i ((completedPrimitiveOperator q z₀.1 z₀.2).inverse H) := by
      simpa only [z₀,heq,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply] using hpos H hH i
    exact hq.eventually (lt_mem_nhds hp)
  obtain ⟨eps,heps,hsmall⟩ := Metric.eventually_nhds_iff.mp (hiNear.and hpNear)
  refine ⟨eps,heps,fun z hz => hsmall (y := z) ?_⟩
  simpa only [dist_eq_norm,z₀] using hz
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean PhaseGeometry
local instance atlasOperatorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasOperatorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance atlasOperatorFiberComplete : CompleteSpace TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance atlasOperatorDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasOperatorDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasOperatorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasOperatorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
local instance atlasOperatorSectionGroup (p : M) : AddCommGroup (CovariantTwoTensor p) :=
  (atlasOperatorSectionNormed p).toAddCommGroup
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def primitiveCoefficientField (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (a : A.centers × Fin 3) (p : M) : TensorFiber →L[ℝ] ℝ :=
  ((P a.1 (chart (a.1 : M) p)).Q a.2).comp
    (fiberToThree.comp (show TensorFiber →L[ℝ] TensorFiber from
      (A.tensorTriv a.1).continuousLinearMapAt ℝ p))
public def primitivePhaseCovector (phi : (A.centers × Fin 3) → M → ℝ)
    (a : A.centers × Fin 3) (p : M) : Plane →L[ℝ] ℝ :=
  mfderiv planeModel 𝓘(ℝ) (phi a) p
public def primitiveFullOperator (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (p : M) : CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p :=
  completedPrimitiveOperator (fun a => A.primitiveCoefficientField P a p)
    (fun a => psi a p) (fun a => A.primitivePhaseCovector phi a p)
lemma local_primitive_operator_decomposition
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (hphi : ∀ i j, ContDiff ℝ ∞ (phi i j))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hfit : ∀ i j p, p ∈ tsupport (A.weight i) →
      (P i (chart (i : M) p)).ξ j = phaseDerivative (phi i j) (coordinateChart (i : M) p))
    (i : A.centers) {p : M} (hp : p ∈ tsupport (A.weight i))
    (B : CovariantTwoTensor p) (hB : ∀ v w, B v w = B w v) :
    ∑ j : Fin 3, A.primitiveCoefficientField P (i,j) p B •
      (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p).smulRight
        (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p) = B := by
  let C : TensorFiber := (A.tensorTriv i).continuousLinearMapAt ℝ p B
  let T := (trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p
  let u : ∀ x : M, CovariantTwoTensor x := fun _ => (show TensorFiber from B)
  have hpS := A.weight_support i hp
  have hC : ∀ v w, C v w = C w v := by
    intro v w
    change A.bundleComponent A.tensorTriv i u p v w = A.bundleComponent A.tensorTriv i u p w v
    rw [A.tensorComponent_apply i u hpS,A.tensorComponent_apply i u hpS]
    exact hB _ _
  have hd := congrArg fiberFromThree ((P i (chart (i : M) p)).decomposition (fiberToThree C))
  simp only [map_sum,map_smul] at hd
  rw [fiberFromThree_toThree C hC] at hd
  have hval (j : Fin 3) (v : Plane) :
      A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p v =
        phaseLinear ((P i (chart (i : M) p)).ξ j) (planeCoordinates (T v)) := by
    rw [primitivePhaseCovector,A.curvedAtlasPhase_mfderiv phi hphi (i,j) (houter i) hp,
      A.coordinateChart_tangentCoordinates i hpS]
    change fderiv ℝ (phi i j) (coordinateChart (i : M) p) (planeCoordinates (T v)) = _
    rw [hfit i j p hp,phaseLinear_phaseDerivative]
  ext v w
  have he := congrArg (fun D : TensorFiber => D (T v) (T w)) hd
  simp only [sum_apply,smul_apply,smul_eq_mul,fiberFromThree_apply,covectorSquare_evaluate] at he
  have heB : C (T v) (T w) = B v w := A.tensorComponent_tangentCoordinates i u hpS v w
  simp only [sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,hval]
  change (∑ j : Fin 3, (P i (chart (i : M) p)).Q j (fiberToThree C) *
    (phaseLinear ((P i (chart (i : M) p)).ξ j) (planeCoordinates (T v)) *
      phaseLinear ((P i (chart (i : M) p)).ξ j) (planeCoordinates (T w)))) = _
  exact he.trans heB
theorem primitiveFullOperator_reference
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (phi : A.centers → Fin 3 → SmallModes.Base → ℝ)
    (hphi : ∀ i j, ContDiff ℝ ∞ (phi i j))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hfit : ∀ i j p, p ∈ tsupport (A.weight i) →
      (P i (chart (i : M) p)).ξ j = phaseDerivative (phi i j) (coordinateChart (i : M) p))
    (p : M) :
    A.primitiveFullOperator P (fun a => A.weight a.1) (A.curvedAtlasPhase phi) p =
      ContinuousLinearMap.id ℝ (CovariantTwoTensor p) := by
  apply completedPrimitiveOperator_eq_id
  intro B hB
  rw [finitePrimitiveOperator_apply,tensorSymmetrizer_eq_self hB,
    ← Finset.univ_product_univ,Finset.sum_product]
  have hi (i : A.centers) :
      (∑ j : Fin 3, ((A.weight i p)^2*A.primitiveCoefficientField P (i,j) p B) •
        (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p).smulRight
          (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p)) = (A.weight i p)^2 • B := by
    by_cases hw : A.weight i p = 0
    · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_smul,Finset.sum_const_zero]
    · rw [show (∑ j : Fin 3, ((A.weight i p)^2*A.primitiveCoefficientField P (i,j) p B) •
          (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p).smulRight
            (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p)) =
          (A.weight i p)^2 • (∑ j : Fin 3, A.primitiveCoefficientField P (i,j) p B •
            (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p).smulRight
              (A.primitivePhaseCovector (A.curvedAtlasPhase phi) (i,j) p)) by
            simp only [Finset.smul_sum,smul_smul]]
      rw [A.local_primitive_operator_decomposition P phi hphi houter hfit i
        (subset_tsupport _ hw) B hB]
  simp_rw [hi]
  rw [← Finset.sum_smul,A.partition p,one_smul]
public def correctedPrimitiveTensor (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (u : ∀ p : M, CovariantTwoTensor p) (p : M) : CovariantTwoTensor p :=
  (A.primitiveFullOperator P psi phi p).inverse (u p)
theorem correctedPrimitiveTensor_reconstruct
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (hinv : ∀ p, (A.primitiveFullOperator P psi phi p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p) (hsymm : ∀ p v w, u p v w = u p w v) (p : M) :
    (∀ v w, A.correctedPrimitiveTensor P psi phi u p v w =
      A.correctedPrimitiveTensor P psi phi u p w v) ∧
    (∑ a : A.centers × Fin 3, ((psi a p)^2 * A.primitiveCoefficientField P a p
      (A.correctedPrimitiveTensor P psi phi u p)) •
      (A.primitivePhaseCovector phi a p).smulRight (A.primitivePhaseCovector phi a p)) = u p := by
  obtain ⟨hs,he⟩ := completedPrimitiveOperator_inverse_symmetric
    (fun a => A.primitiveCoefficientField P a p) (fun a => psi a p)
    (fun a => A.primitivePhaseCovector phi a p) (hinv p) (hsymm p)
  refine ⟨hs,?_⟩
  rw [finitePrimitiveOperator_apply] at he
  simpa only [correctedPrimitiveTensor,primitiveFullOperator,tensorSymmetrizer_eq_self hs] using! he
theorem correctedPrimitiveTensor_smooth
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (hoperator : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun p => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) p (A.primitiveFullOperator P psi phi p)))
    (hinv : ∀ p, (A.primitiveFullOperator P psi phi p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.correctedPrimitiveTensor P psi phi u p)) :=
  tensorBundle_inverse_apply_smooth _ hoperator hinv u hu
public def correctedPrimitiveAmplitude (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (u : ∀ p : M, CovariantTwoTensor p) (a : A.centers × Fin 3) (p : M) : ℝ :=
  psi a p * Real.sqrt (A.primitiveCoefficientField P a p
    (A.correctedPrimitiveTensor P psi phi u p))
lemma correctedPrimitiveAmplitude_square
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hpos : ∀ a p, p ∈ tsupport (psi a) →
      0 ≤ A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p))
    (a : A.centers × Fin 3) (p : M) :
    (A.correctedPrimitiveAmplitude P psi phi u a p)^2 =
      (psi a p)^2*A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p) := by
  by_cases hp : psi a p = 0
  · simp only [correctedPrimitiveAmplitude,hp,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  · rw [correctedPrimitiveAmplitude,mul_pow,Real.sq_sqrt (hpos a p (subset_tsupport _ hp))]
theorem correctedPrimitiveAmplitude_reconstruct
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (hinv : ∀ p, (A.primitiveFullOperator P psi phi p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p) (hsymm : ∀ p v w, u p v w = u p w v)
    (hpos : ∀ a p, p ∈ tsupport (psi a) →
      0 ≤ A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p))
    (p : M) :
    (∑ a : A.centers × Fin 3, (A.correctedPrimitiveAmplitude P psi phi u a p)^2 •
      (A.primitivePhaseCovector phi a p).smulRight (A.primitivePhaseCovector phi a p)) = u p := by
  simp_rw [A.correctedPrimitiveAmplitude_square P psi phi u hpos]
  exact (A.correctedPrimitiveTensor_reconstruct P psi phi hinv u hsymm p).2
lemma correctedPrimitiveAmplitude_pos_iff
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hpos : ∀ a p, p ∈ tsupport (psi a) →
      0 < A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p))
    (a : A.centers × Fin 3) (p : M) :
    0 < A.correctedPrimitiveAmplitude P psi phi u a p ↔ 0 < psi a p := by
  constructor
  · intro h
    exact (mul_pos_iff.mp h).resolve_right
      (fun hh => (Real.sqrt_nonneg _).not_gt hh.2) |>.1
  · intro h
    exact mul_pos h (Real.sqrt_pos.mpr (hpos a p (subset_tsupport _ h.ne')))
lemma correctedPrimitiveAmplitude_smooth
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ) (phi : (A.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hsupport : ∀ a, tsupport (psi a) ⊆ (chart (a.1 : M)).source)
    (hQ : ∀ a p, p ∈ tsupport (psi a) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (hoperator : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun p => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) p (A.primitiveFullOperator P psi phi p)))
    (hinv : ∀ p, (A.primitiveFullOperator P psi phi p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hpos : ∀ a p, p ∈ tsupport (psi a) →
      0 < A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p))
    (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.correctedPrimitiveAmplitude P psi phi u a) := by
  have hu' := A.correctedPrimitiveTensor_smooth P psi phi hoperator hinv u hu
  apply contMDiff_of_tsupport
  intro p hp
  have hps : p ∈ tsupport (psi a) := tsupport_mul_subset_left hp
  have hpchart := hsupport a hps
  have hc := ((chart_smooth (a.1 : M)) p hpchart).contMDiffAt
    ((chart (a.1 : M)).open_source.mem_nhds hpchart)
  have hq := (hQ a p hps).contMDiffAt.comp p hc
  have hb := ((A.bundleComponent_smooth_on A.tensorTriv A.tensorTriv_domain a.1 hu') p hpchart).contMDiffAt
    ((chart (a.1 : M)).open_source.mem_nhds hpchart)
  have hf := (fiberToThree.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp p hb
  have he := hq.clm_apply hf
  have hr := (Real.contDiffAt_sqrt (hpos a p hps).ne').contMDiffAt.comp p he
  exact (hpsi a p).mul hr
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean PhaseGeometry
local instance operatorSmoothFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance operatorSmoothFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance operatorSmoothFiberComplete : CompleteSpace TensorFiber := inferInstance
private lemma completedPrimitiveOperator_rankOne {ι : Type*} [Fintype ι]
    (q : ι → TensorFiber →L[ℝ] ℝ) (psi : ι → ℝ) (xi : ι → Plane →L[ℝ] ℝ)
    (B : TensorFiber) :
    completedPrimitiveOperator q psi xi B =
      (∑ a, ((psi a)^2 * q a (tensorSymmetrizer B)) • (xi a).smulRight (xi a)) +
        (B - tensorSymmetrizer B) := by
  rw [completedPrimitiveOperator_apply,finitePrimitiveOperator_apply]
  abel
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance operatorSmoothDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance operatorSmoothDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance operatorSmoothSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance operatorSmoothSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
local instance operatorSmoothSectionGroup (p : M) : AddCommGroup (CovariantTwoTensor p) :=
  (operatorSmoothSectionNormed p).toAddCommGroup
omit [CompactSpace M] [IsManifold planeModel ∞ M] in
private lemma smooth_clm_of_evaluation {F : M → TensorFiber →L[ℝ] TensorFiber} {p : M}
    (h : ∀ v, ContMDiffAt planeModel 𝓘(ℝ,TensorFiber) ∞ (fun x => F x v) p) :
    ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber) ∞ F p := by
  let d := Module.finrank ℝ TensorFiber
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : TensorFiber ≃L[ℝ] TensorFiber)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp F, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.contMDiffAt.comp p
    (contMDiffAt_pi_space.mpr fun i => h _)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
theorem tensorOperator_smooth_of_apply
    (L : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hL : ∀ u : ∀ p : M, CovariantTwoTensor p,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (u p)) →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (L p (u p)))) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun p => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) p (L p)) := by
  intro p
  obtain ⟨i,hi⟩ := A.exists_weight_ne_zero p
  have hp := subset_tsupport _ hi
  have hpS := A.weight_support i hp
  let e := A.tensorTriv i
  let eL := e.continuousLinearMap (RingHom.id ℝ) e
  have he : p ∈ e.baseSet := A.tensorTriv_domain i hpS
  apply (eL.contMDiffAt_section_iff (show p ∈ eL.baseSet from ⟨he,he⟩)).mpr
  apply smooth_clm_of_evaluation
  intro v
  let u := A.bundleRestore A.tensorTriv i (fun _ => v)
  have hu := A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i
    (contDiff_const : ContDiff ℝ ∞ (fun _ : JetPolynomial.Base => v))
  have hLu := (A.bundleComponent_smooth_on A.tensorTriv A.tensorTriv_domain i (hL u hu)
    p hpS).contMDiffAt ((chart (i : M)).open_source.mem_nhds hpS)
  apply hLu.congr_of_eventuallyEq
  filter_upwards [houter i p hp, (chart (i : M)).open_source.mem_nhds hpS] with x hx hxS
  simp only [eL, Trivialization.continuousLinearMap_apply]
  change e.continuousLinearMapAt ℝ x (L x (e.symmL ℝ x v)) =
    e.continuousLinearMapAt ℝ x (L x (u x))
  congr 2
  change e.symmL ℝ x v = A.outer i x • e.symmL ℝ x v
  rw [hx,one_smul]
include A in
lemma tensorSymmetrizer_smooth (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (show CovariantTwoTensor p from tensorSymmetrizer (u p))) := by
  have ht : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (tensorTranspose (u p))) := by
    have henc := A.tensorEncode_smooth hu
    have hflip : ContDiff ℝ ∞ (fun y => A.tensorEncode (fun p => tensorTranspose (u p)) y) := by
      apply contDiff_pi.mpr
      intro i
      have h := (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap.contDiff.comp
        (contDiff_pi.mp henc i)
      simpa only [tensorEncode,A.tensorLocalize_flip,Function.comp_def] using! h
    simpa only [A.tensorDecode_encode] using A.tensorDecode_smooth hflip
  change ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
    (fun p => TotalSpace.mk' TensorFiber p ((1 / 2 : ℝ) • (u p + tensorTranspose (u p))))
  exact (hu.add_section ht).const_smul_section (a := (1 / 2 : ℝ))
public def phaseDifferentialSquare (phi : M → ℝ) (p : M) : CovariantTwoTensor p :=
  (show Plane →L[ℝ] ℝ from mfderiv planeModel 𝓘(ℝ) phi p).smulRight
    (show Plane →L[ℝ] ℝ from mfderiv planeModel 𝓘(ℝ) phi p)
include A in
lemma phaseDifferentialSquare_smooth (phi : M → ℝ)
    (hphi : ContMDiff planeModel 𝓘(ℝ) ∞ phi) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (phaseDifferentialSquare phi p)) := by
  let v : Space := EuclideanSpace.single 0 1
  let e : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have he : ContMDiff 𝓘(ℝ) spaceModel ∞ e := e.contDiff.contMDiff
  have hF := he.comp hphi
  have hEq : inducedTensor (e ∘ phi) =
      fun p => phaseDifferentialSquare phi p := by
    funext p
    ext a b
    change inner ℝ (mfderiv planeModel spaceModel (e ∘ phi) p a)
      (mfderiv planeModel spaceModel (e ∘ phi) p b) = _
    rw [mfderiv_comp p (he.mdifferentiable (by simp)).mdifferentiableAt
      (hphi.mdifferentiable (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv,e.fderiv]
    change inner ℝ ((show ℝ from mfderiv planeModel 𝓘(ℝ) phi p a) • v)
      ((show ℝ from mfderiv planeModel 𝓘(ℝ) phi p b) • v) =
        (show ℝ from mfderiv planeModel 𝓘(ℝ) phi p a) *
          (show ℝ from mfderiv planeModel 𝓘(ℝ) phi p b)
    have hv : inner ℝ v v = 1 := by
      simp [v]
    have hinner (s t : ℝ) : inner ℝ (s • v) (t • v) = s*t := by
      rw [real_inner_smul_left,real_inner_smul_right,hv,mul_one]
    exact hinner _ _
  simpa only [hEq] using A.inducedTensor_smooth hF
omit [CompactSpace M] in
lemma supportedPrimitiveCoefficient_smooth
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi : (A.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hsupport : ∀ a, tsupport (psi a) ⊆ (chart (a.1 : M)).source)
    (hQ : ∀ a p, p ∈ tsupport (psi a) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞
      (fun p => (psi a p)^2 * A.primitiveCoefficientField P a p (u p)) := by
  apply contMDiff_of_tsupport
  intro p hp
  have hp2 : p ∈ tsupport (fun x => (psi a x)^2) := tsupport_mul_subset_left hp
  have hps : p ∈ tsupport (psi a) := by
    apply (closure_mono (show Function.support (fun x => (psi a x)^2) ⊆
      Function.support (psi a) from ?_)) hp2
    intro x hx
    exact fun hz => hx (by simp [hz])
  have hpchart := hsupport a hps
  have hc := ((chart_smooth (a.1 : M)) p hpchart).contMDiffAt
    ((chart (a.1 : M)).open_source.mem_nhds hpchart)
  have hq := (hQ a p hps).contMDiffAt.comp p hc
  have hb := ((A.bundleComponent_smooth_on A.tensorTriv A.tensorTriv_domain a.1 hu) p hpchart).contMDiffAt
    ((chart (a.1 : M)).open_source.mem_nhds hpchart)
  have hf := (fiberToThree.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp p hb
  exact ((hpsi a p).pow 2).mul (hq.clm_apply hf)
theorem primitiveFullOperator_smooth
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi phi : (A.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hsupport : ∀ a, tsupport (psi a) ⊆ (chart (a.1 : M)).source)
    (hQ : ∀ a p, p ∈ tsupport (psi a) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber →L[ℝ] TensorFiber)) ∞
      (fun p => TotalSpace.mk' (TensorFiber →L[ℝ] TensorFiber) p (A.primitiveFullOperator P psi phi p)) := by
  apply A.tensorOperator_smooth_of_apply _ houter
  intro u hu
  have hs := A.tensorSymmetrizer_smooth u hu
  have hfinite : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p
        (show CovariantTwoTensor p from
          ∑ a : A.centers × Fin 3, ((psi a p)^2 * A.primitiveCoefficientField P a p
            (tensorSymmetrizer (u p))) • (A.primitivePhaseCovector phi a p).smulRight
              (A.primitivePhaseCovector phi a p))) := by
    apply ContMDiff.sum_section
    intro a _
    exact (A.supportedPrimitiveCoefficient_smooth P psi hpsi hsupport hQ _ hs a).smul_section
      (A.phaseDifferentialSquare_smooth (phi a) (hphi a))
  have h := hfinite.add_section (hu.sub_section hs)
  have he (p : M) : A.primitiveFullOperator P psi phi p (u p) =
      (show CovariantTwoTensor p from ∑ a : A.centers × Fin 3,
        ((psi a p)^2 * A.primitiveCoefficientField P a p (tensorSymmetrizer (u p))) •
          (A.primitivePhaseCovector phi a p).smulRight (A.primitivePhaseCovector phi a p)) +
            (u p - (show CovariantTwoTensor p from tensorSymmetrizer (u p))) := by
    exact completedPrimitiveOperator_rankOne (fun a => A.primitiveCoefficientField P a p)
      (fun a => psi a p) (fun a => A.primitivePhaseCovector phi a p) (u p)
  simpa only [he,Pi.add_apply,Pi.sub_apply] using! h
theorem correctedPrimitiveAmplitude_smooth_of_data
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi phi : (A.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hsupport : ∀ a, tsupport (psi a) ⊆ (chart (a.1 : M)).source)
    (hQ : ∀ a p, p ∈ tsupport (psi a) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hinv : ∀ p, (A.primitiveFullOperator P psi phi p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hpos : ∀ a p, p ∈ tsupport (psi a) →
      0 < A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p))
    (a : A.centers × Fin 3) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.correctedPrimitiveAmplitude P psi phi u a) :=
  A.correctedPrimitiveAmplitude_smooth P psi phi hpsi hsupport hQ
    (A.primitiveFullOperator_smooth P psi phi hpsi hphi hsupport hQ houter) hinv u hu hpos a
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric Manifold Bundle Bornology
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
lemma positive_bilinear_unitBall_bounded (B : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hB : ∀ v : Plane, v ≠ 0 → 0 < B v v) :
    IsVonNBounded ℝ {v : Plane | B v v < 1} := by
  have hcpt : IsCompact (sphere (0 : Plane) 1) := isCompact_sphere _ _
  have hf : Continuous (fun v : Plane => B v v) := by fun_prop
  have hp : ∀ v ∈ sphere (0 : Plane) 1, 0 < B v v := by
    intro v hv
    apply hB
    intro hz
    rw [hz] at hv
    norm_num [mem_sphere] at hv
  obtain ⟨c,hc,hbound⟩ := hcpt.exists_forall_le' hf.continuousOn hp
  have hlower (v : Plane) : c*‖v‖^2 ≤ B v v := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      exact inv_mul_cancel₀ hn.ne'
    have hh := hbound (‖v‖⁻¹ • v) (by simpa only [mem_sphere,dist_zero_right] using hu)
    have he : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)*‖v‖^2 = B v v := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq he
  apply (NormedSpace.isVonNBounded_ball ℝ Plane (2+c⁻¹)).subset
  intro v hv
  rw [mem_ball,dist_zero_right]
  have hcv : c*‖v‖^2 < 1 := (hlower v).trans_lt hv
  have hinv : 0 < c⁻¹ := inv_pos.mpr hc
  by_cases hn : ‖v‖ ≤ 1
  · linarith
  · have hn1 : 1 < ‖v‖ := lt_of_not_ge hn
    have hsq : ‖v‖ ≤ ‖v‖^2 := by nlinarith
    have hcn : c*‖v‖ < 1 := (mul_le_mul_of_nonneg_left hsq hc.le).trans_lt hcv
    have hnorm : ‖v‖ < c⁻¹ := by
      rw [← one_div]
      exact (lt_div_iff₀ hc).mpr (by simpa [mul_comm] using hcn)
    linarith
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance ptFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance ptFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance ptDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance ptDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance ptSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance ptSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public def positiveTensorMetric (T : ∀ p : M, CovariantTwoTensor p)
    (hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (T p)))
    (hsymm : ∀ p v w, T p v w = T p w v)
    (hpos : ∀ p v, v ≠ 0 → 0 < T p v v) : SmoothMetric M where
  inner := T
  symm := hsymm
  pos := hpos
  isVonNBounded p := positive_bilinear_unitBall_bounded (T p) (hpos p)
  contMDiff := hT
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def immersionMetric {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) : SmoothMetric M :=
  positiveTensorMetric (inducedTensor F) (A.inducedTensor_smooth hF)
    (by
      intro p v w
      change inner ℝ (show Space from mfderiv planeModel spaceModel F p v)
        (show Space from mfderiv planeModel spaceModel F p w) = _
      exact real_inner_comm _ _)
    (by
      intro p v hv
      change 0 < inner ℝ (show Space from mfderiv planeModel spaceModel F p v)
        (show Space from mfderiv planeModel spaceModel F p v)
      apply real_inner_self_pos.mpr
      intro hz
      apply hv
      apply hI p
      rw [map_zero]
      exact hz)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance pathFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance pathFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance pathDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance pathDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance pathSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance pathSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) (g : SmoothMetric M) {F : M → Space}
  (hF : ContMDiff planeModel spaceModel ∞ F)
  (hshort : ∀ p v, inducedForm F p v v ≤ (1/2 : ℝ)*g.inner p v v)
public def shortRemainderMetric : SmoothMetric M :=
  positiveTensorMetric (g.inner-inducedTensor F)
    (g.contMDiff.sub_section (A.inducedTensor_smooth hF))
    (by
      intro p v w
      change g.inner p v w-inducedTensor F p v w = g.inner p w v-inducedTensor F p w v
      rw [g.symm,inducedTensor_symmetric])
    (by
      intro p v hv
      change 0 < g.inner p v v-inducedForm F p v v
      have hp := g.pos p v hv
      have hs := hshort p v
      linarith)
lemma shortRemainderMetric_lower (p : M) (v : TangentSpace planeModel p) :
    (1/2 : ℝ)*g.inner p v v ≤ (A.shortRemainderMetric g hF hshort).inner p v v := by
  change (1/2 : ℝ)*g.inner p v v ≤ g.inner p v v-inducedForm F p v v
  linarith [hshort p v]
public def shortPathMetric (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (s : ℝ) (hs : 0 ≤ s) : SmoothMetric M :=
  positiveTensorMetric ((A.immersionMetric hF hI).inner+s • (A.shortRemainderMetric g hF hshort).inner)
    ((A.immersionMetric hF hI).contMDiff.add_section
      (A.shortRemainderMetric g hF hshort).contMDiff.const_smul_section)
    (by
      intro p v w
      change (A.immersionMetric hF hI).inner p v w+s*(A.shortRemainderMetric g hF hshort).inner p v w =
        (A.immersionMetric hF hI).inner p w v+s*(A.shortRemainderMetric g hF hshort).inner p w v
      rw [(A.immersionMetric hF hI).symm,(A.shortRemainderMetric g hF hshort).symm])
    (by
      intro p v hv
      have h₀ := (A.immersionMetric hF hI).pos p v hv
      have h₁ := (A.shortRemainderMetric g hF hshort).pos p v hv
      change 0 < (A.immersionMetric hF hI).inner p v v+s*(A.shortRemainderMetric g hF hshort).inner p v v
      exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg hs h₁.le))
lemma shortPathMetric_apply (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (s : ℝ) (hs : 0 ≤ s) (p : M) (v w : TangentSpace planeModel p) :
    (A.shortPathMetric g hF hshort hI s hs).inner p v w =
      (1-s)*inducedForm F p v w+s*g.inner p v w := by
  change inducedForm F p v w+s*(g.inner p v w-inducedForm F p v w) = _
  ring
lemma shortPathMetric_start (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    (A.shortPathMetric g hF hshort hI 0 le_rfl).inner = inducedTensor F := by
  funext p
  ext v w
  rw [A.shortPathMetric_apply]
  simp only [sub_zero,one_mul,zero_mul,add_zero,inducedTensor_apply]
lemma shortPathMetric_finish (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    (A.shortPathMetric g hF hshort hI 1 zero_le_one).inner = g.inner := by
  funext p
  ext v w
  rw [A.shortPathMetric_apply]
  simp
lemma shortPathMetric_lower (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
    (s : ℝ) (hs : 0 ≤ s) {c : ℝ}
    (hlower : ∀ p v, c*g.inner p v v ≤ inducedForm F p v v)
    (p : M) (v : TangentSpace planeModel p) :
    c*g.inner p v v ≤ (A.shortPathMetric g hF hshort hI s hs).inner p v v := by
  have hm : 0 ≤ (A.shortRemainderMetric g hF hshort).inner p v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((A.shortRemainderMetric g hF hshort).pos p v hv).le
  change c*g.inner p v v ≤ inducedForm F p v v+s*(A.shortRemainderMetric g hF hshort).inner p v v
  exact (hlower p v).trans (le_add_of_nonneg_right (mul_nonneg hs hm))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance familyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance familyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance familyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance familyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance familySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance familySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public structure SmoothPrimitiveFamily (ι : Type*) [Fintype ι]
    (u : ∀ p : M, CovariantTwoTensor p) where
  amplitude : ι → M → ℝ
  phase : ι → M → ℝ
  smoothAmplitude : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (amplitude a)
  smoothPhase : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phase a)
  sum_eq : ∀ p, (∑ a, (amplitude a p)^2 •
    SmoothingAtlas.phaseDifferentialSquare (phase a) p) = u p
namespace SmoothPrimitiveFamily
variable {ι : Type*} [Fintype ι] {u : ∀ p : M, CovariantTwoTensor p}
  (d : SmoothPrimitiveFamily ι u)
public def term (a : ι) (p : M) : CovariantTwoTensor p :=
  (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma term_apply (a : ι) (p : M) (v w : TangentSpace planeModel p) :
    d.term a p v w = (d.amplitude a p)^2 *
      (show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p v) *
      (show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p w) := by
  change (d.amplitude a p)^2 *
    ((show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p v) *
      (show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p w)) = _
  ring
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma term_symmetric (a : ι) (p : M) (v w : TangentSpace planeModel p) :
    d.term a p v w = d.term a p w v := by
  rw [d.term_apply,d.term_apply]
  ring
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma term_nonneg (a : ι) (p : M) (v : TangentSpace planeModel p) :
    0 ≤ d.term a p v v := by
  rw [d.term_apply]
  nlinarith [sq_nonneg (d.amplitude a p),
    sq_nonneg (show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p v)]
lemma term_smooth (A : SmoothingAtlas M) (a : ι) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (d.term a p)) :=
  ((d.smoothAmplitude a).pow 2).smul_section (A.phaseDifferentialSquare_smooth _ (d.smoothPhase a))
include d in
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma tensor_nonneg (p : M) (v : TangentSpace planeModel p) : 0 ≤ u p v v := by
  rw [← d.sum_eq p]
  simp only [sum_apply]
  exact Finset.sum_nonneg (fun a _ => d.term_nonneg a p v)
include d in
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma tensor_symmetric (p : M) (v w : TangentSpace planeModel p) : u p v w = u p w v := by
  rw [← d.sum_eq p]
  simp only [sum_apply]
  exact Finset.sum_congr rfl (fun a _ => d.term_symmetric a p v w)
include d in
lemma tensor_smooth (A : SmoothingAtlas M) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)) := by
  have he : u = fun p => ∑ a, d.term a p := funext (fun p => (d.sum_eq p).symm)
  rw [he]
  exact ContMDiff.sum_section (fun a _ => d.term_smooth A a)
public def cycleTensor (N c : ℕ) (s : Finset ι) (p : M) : CovariantTwoTensor p :=
  ((c : ℝ)/(N : ℝ)) • u p+(N : ℝ)⁻¹ • ∑ a ∈ s, d.term a p
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleTensor_empty (N c : ℕ) (p : M) :
    d.cycleTensor N c ∅ p = ((c : ℝ)/(N : ℝ)) • u p := by
  simp only [cycleTensor,Finset.sum_empty,smul_zero,add_zero]
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleTensor_complete (N c : ℕ) (p : M) :
    d.cycleTensor N c Finset.univ p = (((c+1 : ℕ) : ℝ)/(N : ℝ)) • u p := by
  change ((c : ℝ)/(N : ℝ)) • u p+(N : ℝ)⁻¹ • (∑ a, d.term a p) = _
  rw [show (∑ a, d.term a p) = u p from d.sum_eq p,← add_smul]
  congr 1
  simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,add_mul,one_mul]
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleTensor_insert [DecidableEq ι] (N c : ℕ) (s : Finset ι) (a : ι) (ha : a ∉ s) (p : M) :
    d.cycleTensor N c (insert a s) p = d.cycleTensor N c s p+(N : ℝ)⁻¹ • d.term a p := by
  simp only [cycleTensor,Finset.sum_insert ha,smul_add]
  abel
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleTensor_nonneg (N c : ℕ) (s : Finset ι) (p : M) (v : TangentSpace planeModel p) :
    0 ≤ d.cycleTensor N c s p v v := by
  change 0 ≤ (c : ℝ)/(N : ℝ)*u p v v+(N : ℝ)⁻¹*(∑ a ∈ s, d.term a p) v v
  apply add_nonneg
  · exact mul_nonneg (by positivity) (d.tensor_nonneg p v)
  · apply mul_nonneg (by positivity)
    simp only [sum_apply]
    exact Finset.sum_nonneg (fun a _ => d.term_nonneg a p v)
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleTensor_symmetric (N c : ℕ) (s : Finset ι) (p : M) (v w : TangentSpace planeModel p) :
    d.cycleTensor N c s p v w = d.cycleTensor N c s p w v := by
  change (c : ℝ)/(N : ℝ)*u p v w+(N : ℝ)⁻¹*(∑ a ∈ s, d.term a p) v w =
    (c : ℝ)/(N : ℝ)*u p w v+(N : ℝ)⁻¹*(∑ a ∈ s, d.term a p) w v
  simp only [sum_apply]
  rw [d.tensor_symmetric p v w]
  congr 2
  exact Finset.sum_congr rfl (fun a _ => d.term_symmetric a p v w)
lemma cycleTensor_smooth (A : SmoothingAtlas M) (N c : ℕ) (s : Finset ι) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (d.cycleTensor N c s p)) :=
  (d.tensor_smooth A).const_smul_section.add_section
    ((ContMDiff.sum_section (fun a _ => d.term_smooth A a)).const_smul_section)
public def cycleMetric (A : SmoothingAtlas M) (g : SmoothMetric M) (N c : ℕ) (s : Finset ι) : SmoothMetric M :=
  positiveTensorMetric (g.inner+d.cycleTensor N c s)
    (g.contMDiff.add_section (d.cycleTensor_smooth A N c s))
    (by
      intro p v w
      change g.inner p v w+d.cycleTensor N c s p v w =
        g.inner p w v+d.cycleTensor N c s p w v
      rw [g.symm,d.cycleTensor_symmetric])
    (by
      intro p v hv
      exact add_pos_of_pos_of_nonneg (g.pos p v hv) (d.cycleTensor_nonneg N c s p v))
lemma cycleMetric_lower (A : SmoothingAtlas M) (g : SmoothMetric M)
    (N c : ℕ) (s : Finset ι) (p : M) (v : TangentSpace planeModel p) :
    g.inner p v v ≤ (d.cycleMetric A g N c s).inner p v v :=
  le_add_of_nonneg_right (d.cycleTensor_nonneg N c s p v)
end SmoothPrimitiveFamily
namespace SmoothingAtlas
open PhaseGeometry
variable (A : SmoothingAtlas M)
public def correctedSmoothPrimitiveFamily
    (P : A.centers → JetPolynomial.Base → PhaseBasis)
    (psi phi : (A.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hsupport : ∀ a, tsupport (psi a) ⊆ (chart (a.1 : M)).source)
    (hQ : ∀ a p, p ∈ tsupport (psi a) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (hinv : ∀ p, (A.primitiveFullOperator P psi phi p).IsInvertible)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hsymm : ∀ p v w, u p v w = u p w v)
    (hpos : ∀ a p, p ∈ tsupport (psi a) →
      0 < A.primitiveCoefficientField P a p (A.correctedPrimitiveTensor P psi phi u p)) :
    SmoothPrimitiveFamily (A.centers × Fin 3) u where
  amplitude := A.correctedPrimitiveAmplitude P psi phi u
  phase := phi
  smoothAmplitude := A.correctedPrimitiveAmplitude_smooth_of_data P psi phi
    hpsi hphi hsupport hQ houter hinv u hu hpos
  smoothPhase := hphi
  sum_eq := A.correctedPrimitiveAmplitude_reconstruct P psi phi hinv u hsymm
    (fun a p hp => (hpos a p hp).le)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance dataFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance dataFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance dataFiberComplete : CompleteSpace TensorFiber := inferInstance
local instance dataDualAdd : ContinuousAdd (Plane →L[ℝ] ℝ) := inferInstance
local instance dataDualSmul : ContinuousSMul ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance dataFiberGroup : AddCommGroup TensorFiber := dataFiberNormed.toAddCommGroup
variable {ι : Type*} [Fintype ι]
public abbrev PrimitiveOperatorData (ι : Type*) :=
  ((ι → TensorFiber →L[ℝ] ℝ) × (ι → ℝ)) × (ι → Plane →L[ℝ] ℝ)
public def primitiveDataOperator (z : PrimitiveOperatorData ι) : TensorFiber →L[ℝ] TensorFiber :=
  completedPrimitiveOperator z.1.1 z.1.2 z.2
lemma primitiveDataOperator_smooth :
    ContDiff ℝ ∞ (primitiveDataOperator (ι := ι)) := by
  have hs : ContDiff ℝ ∞ (fun z : PrimitiveOperatorData ι =>
      finitePrimitiveOperator z.1.1 z.1.2 z.2) := by
    apply ContDiff.sum
    intro i _
    have hp : ContDiff ℝ ∞ (fun z : PrimitiveOperatorData ι => z.1.2 i) :=
      (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst)
    have hv : ContDiff ℝ ∞ (fun z : PrimitiveOperatorData ι => z.2 i) :=
      (contDiff_apply ℝ (Plane →L[ℝ] ℝ) i).comp contDiff_snd
    have hq : ContDiff ℝ ∞ (fun z : PrimitiveOperatorData ι =>
        (z.1.1 i).comp tensorSymmetrizer) :=
      ((contDiff_apply ℝ (TensorFiber →L[ℝ] ℝ) i).comp
        (contDiff_fst.comp contDiff_fst)).clm_comp contDiff_const
    exact (hp.pow 2).smul (hq.smulRight (hv.smulRight hv))
  exact (hs.add contDiff_const).sub contDiff_const
lemma primitiveDataInverse_smoothAt {z : PrimitiveOperatorData ι}
    (hz : (primitiveDataOperator z).IsInvertible) (H : TensorFiber) :
    ContDiffAt ℝ ∞ (fun w : PrimitiveOperatorData ι × TensorFiber =>
      (primitiveDataOperator w.1).inverse w.2) (z, H) := by
  exact (hz.contDiffAt_map_inverse.comp (z,H)
    (primitiveDataOperator_smooth.contDiffAt.comp (z,H) contDiffAt_fst)).clm_apply contDiffAt_snd
lemma isOpen_primitiveDataPositive (i : ι) :
    IsOpen {w : PrimitiveOperatorData ι × TensorFiber |
      (primitiveDataOperator w.1).IsInvertible ∧
      0 < w.1.1.1 i ((primitiveDataOperator w.1).inverse w.2)} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hop : ContinuousAt (fun z : PrimitiveOperatorData ι × TensorFiber =>
      primitiveDataOperator z.1) w :=
    (primitiveDataOperator_smooth.continuous.comp continuous_fst).continuousAt
  have hi := hop.eventually (oai_inv_nhds hw.1)
  have hinv := (hw.1.contDiffAt_map_inverse (n := ∞)).continuousAt.comp (x := w) hop
  have hval := hinv.clm_apply continuous_snd.continuousAt
  have hcoeff : Continuous (fun z : PrimitiveOperatorData ι × TensorFiber => z.1.1.1 i) := by
    fun_prop
  exact hi.and ((hcoeff.continuousAt.clm_apply hval).eventually (lt_mem_nhds hw.2))
theorem compact_primitiveData_stability (i : ι)
    {K : Set (PrimitiveOperatorData ι × TensorFiber)} (hK : IsCompact K)
    (hid : ∀ w ∈ K, primitiveDataOperator w.1 = ContinuousLinearMap.id ℝ TensorFiber)
    (hpos : ∀ w ∈ K, 0 < w.1.1.1 i w.2) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ w ∈ K, ∀ w' : PrimitiveOperatorData ι × TensorFiber,
      ‖w'-w‖ < eps → (primitiveDataOperator w'.1).IsInvertible ∧
        0 < w'.1.1.1 i ((primitiveDataOperator w'.1).inverse w'.2) := by
  have hsub : K ⊆ {w : PrimitiveOperatorData ι × TensorFiber |
      (primitiveDataOperator w.1).IsInvertible ∧
      0 < w.1.1.1 i ((primitiveDataOperator w.1).inverse w.2)} := by
    intro w hw
    change (primitiveDataOperator w.1).IsInvertible ∧
      0 < w.1.1.1 i ((primitiveDataOperator w.1).inverse w.2)
    rw [hid w hw,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ TensorFiber,rfl⟩,hpos w hw⟩
  obtain ⟨eps,heps,hnear⟩ := hK.exists_thickening_subset_open
    (isOpen_primitiveDataPositive i) hsub
  refine ⟨eps,heps,fun w hw w' hdist => hnear ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨w,hw,by simpa only [dist_eq_norm] using hdist⟩
theorem compact_inverse_coefficient_stability
    {K : Set (((TensorFiber →L[ℝ] TensorFiber) × (TensorFiber →L[ℝ] ℝ)) × TensorFiber)}
    (hK : IsCompact K)
    (hid : ∀ w ∈ K, w.1.1 = ContinuousLinearMap.id ℝ TensorFiber)
    (hpos : ∀ w ∈ K, 0 < w.1.2 w.2) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ w ∈ K,
      ∀ w' : ((TensorFiber →L[ℝ] TensorFiber) × (TensorFiber →L[ℝ] ℝ)) × TensorFiber,
      ‖w'-w‖ < eps → w'.1.1.IsInvertible ∧ 0 < w'.1.2 (w'.1.1.inverse w'.2) := by
  let O : Set (((TensorFiber →L[ℝ] TensorFiber) × (TensorFiber →L[ℝ] ℝ)) × TensorFiber) :=
    {w | w.1.1.IsInvertible ∧ 0 < w.1.2 (w.1.1.inverse w.2)}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hop : ContinuousAt (fun z : ((TensorFiber →L[ℝ] TensorFiber) ×
        (TensorFiber →L[ℝ] ℝ)) × TensorFiber => z.1.1) w :=
      continuous_fst.fst.continuousAt
    have hi := hop.eventually (oai_inv_nhds hw.1)
    have hinv := (hw.1.contDiffAt_map_inverse (n := ∞)).continuousAt.comp (x := w) hop
    have hval := hinv.clm_apply continuous_snd.continuousAt
    have hcoeff : Continuous (fun z : ((TensorFiber →L[ℝ] TensorFiber) ×
        (TensorFiber →L[ℝ] ℝ)) × TensorFiber => z.1.2) := continuous_fst.snd
    exact hi.and ((hcoeff.continuousAt.clm_apply hval).eventually (lt_mem_nhds hw.2))
  have hKO : K ⊆ O := by
    intro w hw
    change w.1.1.IsInvertible ∧ 0 < w.1.2 (w.1.1.inverse w.2)
    rw [hid w hw,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ TensorFiber,rfl⟩,hpos w hw⟩
  obtain ⟨eps,heps,hnear⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨eps,heps,fun w hw w' hdist => hnear ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨w,hw,by simpa only [dist_eq_norm] using hdist⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance operatorToleranceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance operatorToleranceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {ι : Type*} [Fintype ι]
theorem finite_primitive_operator_tolerance (D : ℝ) {eta : ℝ} (heta : 0 < eta) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ z z' : PrimitiveOperatorData ι, ‖z‖ ≤ D → ‖z'-z‖ < eps →
        ‖primitiveDataOperator z'-primitiveDataOperator z‖ < eta := by
  have hc := (isCompact_closedBall (0 : PrimitiveOperatorData ι) (D+1)).uniformContinuousOn_of_continuous
    primitiveDataOperator_smooth.continuous.continuousOn
  obtain ⟨eps,heps,hnear⟩ := Metric.uniformContinuousOn_iff.mp hc eta heta
  refine ⟨min eps 1,lt_min heps zero_lt_one,min_le_right _ _,?_⟩
  intro z z' hz hdist
  have hzK : z ∈ Metric.closedBall 0 (D+1) := by
    simp only [Metric.mem_closedBall,dist_zero_right]
    linarith
  have hzK' : z' ∈ Metric.closedBall 0 (D+1) := by
    simp only [Metric.mem_closedBall,dist_zero_right]
    have hh : ‖z'-z‖ < 1 := hdist.trans_le (min_le_right _ _)
    calc
      ‖z'‖ ≤ ‖z'-z‖+‖z‖ := norm_le_norm_sub_add _ _
      _ ≤ D+1 := by linarith
  simpa only [dist_eq_norm] using hnear z' hzK' z hzK
    (by simpa only [dist_eq_norm] using hdist.trans_le (min_le_left _ _))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes
lemma real_partial_dot {n : ℕ} {F G : RField n} {p : Base}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (v : Base) :
    coordDeriv v (fun q => F q ⬝ᵥ G q) p =
      coordDeriv v F p ⬝ᵥ G p+F p ⬝ᵥ coordDeriv v G p := by
  have hf (i : Fin n) := ((ContinuousLinearMap.proj i : RVec n →L[ℝ] ℝ).hasFDerivAt.comp p
    hF.hasFDerivAt)
  have hg (i : Fin n) := ((ContinuousLinearMap.proj i : RVec n →L[ℝ] ℝ).hasFDerivAt.comp p
    hG.hasFDerivAt)
  have hs := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hf i).fun_mul (hg i)).fderiv
  simp only [Function.comp_def,ContinuousLinearMap.proj_apply] at hs
  unfold coordDeriv dotProduct
  rw [hs]
  simp only [sum_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma real_dot_smooth {n : ℕ} {F G : RField n}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun q => F q ⬝ᵥ G q) :=
  ContDiff.sum (fun i _ => (contDiff_pi.mp hF i).mul (contDiff_pi.mp hG i))
lemma realMetric_partial {F : RField 4} (hF : ContDiff ℝ ∞ F) (p d v w : Base) :
    coordDeriv d (realMetric F v w) p =
      coordDeriv d (coordDeriv v F) p ⬝ᵥ coordDeriv w F p+
      coordDeriv v F p ⬝ᵥ coordDeriv d (coordDeriv w F) p :=
  real_partial_dot ((contDiff_real_coordDeriv hF v).differentiable (by simp) p)
    ((contDiff_real_coordDeriv hF w).differentiable (by simp) p) d
lemma realMetric_second_partial {F : RField 4} (hF : ContDiff ℝ ∞ F) (p d e v w : Base) :
    coordDeriv d (coordDeriv e (realMetric F v w)) p =
      coordDeriv d (coordDeriv e (coordDeriv v F)) p ⬝ᵥ coordDeriv w F p+
      coordDeriv e (coordDeriv v F) p ⬝ᵥ coordDeriv d (coordDeriv w F) p+
      (coordDeriv d (coordDeriv v F) p ⬝ᵥ coordDeriv e (coordDeriv w F) p+
      coordDeriv v F p ⬝ᵥ coordDeriv d (coordDeriv e (coordDeriv w F)) p) := by
  have hv := contDiff_real_coordDeriv hF v
  have hw := contDiff_real_coordDeriv hF w
  have hev := contDiff_real_coordDeriv hv e
  have hew := contDiff_real_coordDeriv hw e
  have he : coordDeriv e (realMetric F v w) = fun q =>
      coordDeriv e (coordDeriv v F) q ⬝ᵥ coordDeriv w F q+
      coordDeriv v F q ⬝ᵥ coordDeriv e (coordDeriv w F) q :=
    funext fun q => realMetric_partial hF q e v w
  rw [he,partial_add ((real_dot_smooth hev hw).differentiable (by simp) p)
    ((real_dot_smooth hv hew).differentiable (by simp) p),
    real_partial_dot (hev.differentiable (by simp) p) (hw.differentiable (by simp) p),
    real_partial_dot (hv.differentiable (by simp) p) (hew.differentiable (by simp) p)]
theorem raw_gauss_metric_identity {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base) :
    coordDeriv dx (coordDeriv dx F) p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p-
      coordDeriv dx (coordDeriv dy F) p ⬝ᵥ coordDeriv dx (coordDeriv dy F) p =
    (2*coordDeriv dx (coordDeriv dy (realMetric F dx dy)) p-
      coordDeriv dy (coordDeriv dy (realMetric F dx dx)) p-
      coordDeriv dx (coordDeriv dx (realMetric F dy dy)) p)/2 := by
  have hcomm : coordDeriv dy (coordDeriv dx F) = coordDeriv dx (coordDeriv dy F) :=
    funext fun q => real_second_coordDeriv_comm hF q dy dx
  have hthird : coordDeriv dy (coordDeriv dx (coordDeriv dy F)) =
      coordDeriv dx (coordDeriv dy (coordDeriv dy F)) :=
    funext fun q => real_second_coordDeriv_comm (contDiff_real_coordDeriv hF dy) q dy dx
  simp only [realMetric_second_partial hF,hcomm,hthird]
  rw [dotProduct_comm (coordDeriv dx (coordDeriv dx (coordDeriv dy F)) p),
    dotProduct_comm (coordDeriv dx (coordDeriv dy (coordDeriv dy F)) p)]
  ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame
public def inverseMetricPair (E F G a b c d : ℝ) : ℝ :=
  (G*a*c-F*(a*d+b*c)+E*b*d)/(E*G-F^2)
lemma normalPart_dot_normalPart (X Y U V : RVec 4) (hD : gramDet X Y ≠ 0) :
    realNormalPart X Y U ⬝ᵥ realNormalPart X Y V = U ⬝ᵥ V-
      inverseMetricPair (X ⬝ᵥ X) (X ⬝ᵥ Y) (Y ⬝ᵥ Y)
        (X ⬝ᵥ U) (Y ⬝ᵥ U) (X ⬝ᵥ V) (Y ⬝ᵥ V) := by
  have hperp := realNormalPart_perp X Y U hD
  have hX : realNormalPart X Y U ⬝ᵥ X = 0 := (dotProduct_comm _ _).trans hperp.1
  have hY : realNormalPart X Y U ⬝ᵥ Y = 0 := (dotProduct_comm _ _).trans hperp.2
  have hcut : realNormalPart X Y U ⬝ᵥ realNormalPart X Y V =
      realNormalPart X Y U ⬝ᵥ V := by
    conv_lhs => arg 2; unfold realNormalPart
    simp only [dotProduct_sub,dotProduct_smul,hX,hY,smul_eq_mul,mul_zero,sub_zero]
  rw [hcut]
  simp only [realNormalPart,inverseMetricPair,NormalFrame.gramDet,sub_dotProduct,smul_dotProduct,
    smul_eq_mul]
  ring
public def coordinateGauss (E F G : Base → ℝ) (p : Base) : ℝ :=
  (2*coordDeriv dx (coordDeriv dy F) p-
    coordDeriv dy (coordDeriv dy E) p-coordDeriv dx (coordDeriv dx G) p)/2-
  inverseMetricPair (E p) (F p) (G p)
    (coordDeriv dx E p/2) (coordDeriv dx F p-coordDeriv dy E p/2)
    (coordDeriv dy F p-coordDeriv dx G p/2) (coordDeriv dy G p/2)+
  inverseMetricPair (E p) (F p) (G p)
    (coordDeriv dy E p/2) (coordDeriv dx G p/2)
    (coordDeriv dy E p/2) (coordDeriv dx G p/2)
theorem gauss_metric_identity {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    realSecondForm F dx dx p ⬝ᵥ realSecondForm F dy dy p-
      realSecondForm F dx dy p ⬝ᵥ realSecondForm F dx dy p =
    coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p := by
  have hcomm : coordDeriv dy (coordDeriv dx F) = coordDeriv dx (coordDeriv dy F) :=
    funext fun q => real_second_coordDeriv_comm hF q dy dx
  unfold realSecondForm
  rw [normalPart_dot_normalPart _ _ _ _ hD,normalPart_dot_normalPart _ _ _ _ hD]
  unfold coordinateGauss
  rw [← raw_gauss_metric_identity hF p]
  simp only [realMetric_partial hF,hcomm,realMetric,inverseMetricPair,dotProduct_comm]
  ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Filter
open scoped Topology ContDiff Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes
lemma coordDeriv_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Base → E} {p : Base} (h : f =ᶠ[𝓝 p] g) (v : Base) :
    coordDeriv v f =ᶠ[𝓝 p] coordDeriv v g :=
  h.fderiv.mono (fun _ he => congrArg (fun L : Base →L[ℝ] E => L v) he)
lemma coordinateGauss_germ {E F G E' F' G' : Base → ℝ} {p : Base}
    (hE : E =ᶠ[𝓝 p] E') (hF : F =ᶠ[𝓝 p] F') (hG : G =ᶠ[𝓝 p] G') :
    coordinateGauss E F G p = coordinateGauss E' F' G' p := by
  simp only [coordinateGauss,hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds,
    (coordDeriv_germ hE dx).eq_of_nhds,(coordDeriv_germ hE dy).eq_of_nhds,
    (coordDeriv_germ hF dx).eq_of_nhds,(coordDeriv_germ hF dy).eq_of_nhds,
    (coordDeriv_germ hG dx).eq_of_nhds,(coordDeriv_germ hG dy).eq_of_nhds,
    (coordDeriv_germ (coordDeriv_germ hF dy) dx).eq_of_nhds,
    (coordDeriv_germ (coordDeriv_germ hE dy) dy).eq_of_nhds,
    (coordDeriv_germ (coordDeriv_germ hG dx) dx).eq_of_nhds]
theorem gauss_of_metric_germ {H : RField 4} (hH : ContDiff ℝ ∞ H) (p : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx H p) (coordDeriv dy H p) ≠ 0)
    {E F G : Base → ℝ} (hE : realMetric H dx dx =ᶠ[𝓝 p] E)
    (hF : realMetric H dx dy =ᶠ[𝓝 p] F) (hG : realMetric H dy dy =ᶠ[𝓝 p] G) :
    realSecondForm H dx dx p ⬝ᵥ realSecondForm H dy dy p-
      realSecondForm H dx dy p ⬝ᵥ realSecondForm H dx dy p = coordinateGauss E F G p :=
  (gauss_metric_identity hH p hD).trans (coordinateGauss_germ hE hF hG)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.LoopDensity
public abbrev Plane := Fin 2 → ℝ
public abbrev Moments := Fin 3 → ℝ
public def augment (v : Plane) : Moments := ![1, v 0, v 1]
public def background (p : ℝ → Plane) : Moments := ∫ t in 0..1, augment (p t)
public def column (p : ℝ → Plane) (ψ : ℝ → ℝ) : Moments :=
  ∫ t in 0..1, ψ t • augment (p t)
public def momentMap (p : ℝ → Plane) (ψ : Fin 3 → ℝ → ℝ) : Moments →L[ℝ] Moments :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (column p (ψ i))
lemma momentMap_apply (p : ℝ → Plane) (ψ : Fin 3 → ℝ → ℝ) (w : Moments) :
    momentMap p ψ w = ∑ i, w i • column p (ψ i) := by
  simp [momentMap, ContinuousLinearMap.smulRight_apply]
lemma augment_continuous : Continuous augment := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [augment] <;> fun_prop
public def density (ε : ℝ) (ψ : Fin 3 → ℝ → ℝ) (w : Moments) (t : ℝ) : ℝ :=
  ε + ∑ i, w i * ψ i t
lemma density_pos {ε : ℝ} (hε : 0 < ε) {ψ : Fin 3 → ℝ → ℝ} {w : Moments}
    (hψ : ∀ i t, 0 ≤ ψ i t) (hw : ∀ i, 0 ≤ w i) (t : ℝ) : 0 < density ε ψ w t := by
  apply add_pos_of_pos_of_nonneg hε
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hψ i t))
lemma density_periodic (ε : ℝ) (ψ : Fin 3 → ℝ → ℝ) (w : Moments)
    (hp : ∀ i, Function.Periodic (ψ i) 1) : Function.Periodic (density ε ψ w) 1 := by
  intro t
  simp only [density]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hp i t]
lemma density_moments {p : ℝ → Plane} (hp : Continuous p)
    {ψ : Fin 3 → ℝ → ℝ} (hψ : ∀ i, Continuous (ψ i)) (ε : ℝ) (w : Moments) :
    (∫ t in 0..1, density ε ψ w t • augment (p t)) =
      ε • background p + momentMap p ψ w := by
  have hc : Continuous (fun t => augment (p t)) := augment_continuous.comp hp
  have he : Continuous (fun t => ε • augment (p t)) := hc.const_smul ε
  have hs : Continuous (fun t => (∑ i, w i * ψ i t) • augment (p t)) :=
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (hψ i))).smul hc
  simp_rw [density, add_smul]
  rw [intervalIntegral.integral_add
    (f := fun t => ε • augment (p t))
    (g := fun t => (∑ i, w i * ψ i t) • augment (p t))
    (he.intervalIntegrable _ _)
    (hs.intervalIntegrable _ _), intervalIntegral.integral_smul]
  congr 1
  simp_rw [Finset.sum_smul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [momentMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_smul, intervalIntegral.integral_smul, column]
  · intro i _
    exact ((continuous_const.mul (hψ i)).smul hc).intervalIntegrable _ _
public def weights (p : ℝ → Plane) (ψ : Fin 3 → ℝ → ℝ) (ε : ℝ) (c : Plane) : Moments :=
  (momentMap p ψ).inverse (augment c - ε • background p)
theorem solved_moments {p : ℝ → Plane} (hp : Continuous p)
    {ψ : Fin 3 → ℝ → ℝ} (hψ : ∀ i, Continuous (ψ i))
    (hM : (momentMap p ψ).IsInvertible) (ε : ℝ) (c : Plane) :
    (∫ t in 0..1, density ε ψ (weights p ψ ε c) t • augment (p t)) = augment c := by
  rw [density_moments hp hψ]
  unfold weights
  rw [hM.self_apply_inverse]
  abel
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
namespace ClosedSurfaceR4.LoopDensity
theorem mass_and_mean {ρ : ℝ → ℝ} {p : ℝ → Plane} {c : Plane}
    (hρ : Continuous ρ) (hp : Continuous p)
    (hm : (∫ t in 0..1, ρ t • augment (p t)) = augment c) :
    (∫ t in 0..1, ρ t) = 1 ∧ (∫ t in 0..1, ρ t • p t) = c := by
  have hi : IntervalIntegrable (fun t => ρ t • augment (p t)) MeasureTheory.volume 0 1 :=
    (hρ.smul (augment_continuous.comp hp)).intervalIntegrable 0 1
  have hpi : IntervalIntegrable (fun t => ρ t • p t) MeasureTheory.volume 0 1 :=
    (hρ.smul hp).intervalIntegrable 0 1
  have hcoord (i : Fin 3) :
      (∫ t in 0..1, (ρ t • augment (p t)) i) = (augment c) i := by
    have he := congrArg (fun x : Moments => x i) hm
    have hev : (∫ t in 0..1, ρ t • augment (p t)) i =
        ∫ t in 0..1, (ρ t • augment (p t)) i :=
      ((ContinuousLinearMap.proj i : Moments →L[ℝ] ℝ).intervalIntegral_comp_comm hi).symm
    rwa [hev] at he
  constructor
  · simpa [augment] using hcoord 0
  · ext i
    have hev : (∫ t in 0..1, ρ t • p t) i = ∫ t in 0..1, (ρ t • p t) i :=
      ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).intervalIntegral_comp_comm hpi).symm
    rw [hev]
    fin_cases i
    · simpa [augment] using hcoord 1
    · simpa [augment] using hcoord 2
end ClosedSurfaceR4.LoopDensity
end
end

section
noncomputable section
open scoped Matrix ContDiff
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
public def normalize (v : Vec) : Vec := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
lemma dot_self_pos {v : Vec} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  exact hn.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hv)
lemma normalize_unit {v : Vec} (hv : v ≠ 0) : normalize v ⬝ᵥ normalize v = 1 := by
  have hp := dot_self_pos hv
  have hs : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  simp only [normalize, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have heq := Real.sq_sqrt hp.le
  field_simp
  nlinarith [heq]
lemma dot_normalize_zero {v w : Vec} (h : w ⬝ᵥ v = 0) : w ⬝ᵥ normalize v = 0 := by
  simp [normalize, dotProduct_smul, h]
lemma normalize_nonzero {v : Vec} (hv : v ≠ 0) : normalize v ≠ 0 := by
  intro hz
  have hu := normalize_unit hv
  rw [hz] at hu
  norm_num at hu
public def blend (u v : Vec) (t : ℝ) : Vec := (1 - t) • u + t • v
lemma blend_nonzero_of_not_opposite {u v : Vec} {t : ℝ}
    (hv : v ≠ 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : t = 0 → u ≠ 0)
    (hanti : t < 1 → ∀ r : ℝ, 0 < r → u ≠ -r • v) : blend u v t ≠ 0 := by
  by_cases ht0 : t = 0
  · simpa [blend, ht0] using hu ht0
  by_cases ht1 : t = 1
  · simpa [blend, ht1] using hv
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hden : 0 < 1 - t := sub_pos.mpr htlt
  intro hz
  apply hanti htlt (t / (1 - t)) (div_pos htpos hden)
  ext i
  have hi : (1 - t) * u i + t * v i = 0 := congrFun hz i
  change u i = -(t / (1 - t)) * v i
  field_simp [hden.ne']
  linear_combination hi
lemma blend_nonzero {u v : Vec} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : -1 < u ⬝ᵥ v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : blend u v t ≠ 0 := by
  by_cases ht0 : t = 0
  · intro hz
    have huz : u = 0 := by simpa [blend, ht0] using hz
    rw [huz] at hu
    norm_num at hu
  by_cases ht1 : t = 1
  · intro hz
    have hvz : v = 0 := by simpa [blend, ht1] using hz
    rw [hvz] at hv
    norm_num at hv
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hs : blend u v t ⬝ᵥ blend u v t =
      (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + u ⬝ᵥ v) := by
    simp only [blend, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hu, hv, dotProduct_comm v u]
    ring
  have hp : 0 < (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + u ⬝ᵥ v) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
      (mul_pos (mul_pos (by norm_num) htpos) (sub_pos.mpr htlt)) (by linarith))
  intro hz
  rw [hz] at hs
  simp only [dotProduct_zero] at hs
  linarith
public def first (u v : Vec) (t : ℝ) : Vec := normalize (blend u v t)
lemma first_unit {u v : Vec} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : -1 < u ⬝ᵥ v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    first u v t ⬝ᵥ first u v t = 1 := normalize_unit (blend_nonzero hu hv huv ht)
lemma first_perp {u v w : Vec} (hu : w ⬝ᵥ u = 0) (hv : w ⬝ᵥ v = 0) (t : ℝ) :
    w ⬝ᵥ first u v t = 0 := by
  apply dot_normalize_zero
  simp [blend, dotProduct_add, dotProduct_smul, hu, hv]
lemma normalize_of_unit {v : Vec} (hv : v ⬝ᵥ v = 1) : normalize v = v := by
  simp [normalize, hv]
lemma first_zero {u v : Vec} (hu : u ⬝ᵥ u = 1) : first u v 0 = u := by
  simpa [first, blend] using normalize_of_unit hu
lemma first_one {u v : Vec} (hv : v ⬝ᵥ v = 1) : first u v 1 = v := by
  simpa [first, blend] using normalize_of_unit hv
public def second (Y C u v : Vec) (t : ℝ) : Vec := unitPerp Y C (first u v t)
theorem frame_orthonormal_of_nonzero {Y C u v : Vec} {t : ℝ}
    (hD : gramDet Y C ≠ 0) (hn : blend u v t ≠ 0)
    (hYu : Y ⬝ᵥ u = 0) (hYv : Y ⬝ᵥ v = 0)
    (hCu : C ⬝ᵥ u = 0) (hCv : C ⬝ᵥ v = 0) :
    first u v t ⬝ᵥ first u v t = 1 ∧
      second Y C u v t ⬝ᵥ second Y C u v t = 1 ∧
      first u v t ⬝ᵥ second Y C u v t = 0 ∧
      Y ⬝ᵥ first u v t = 0 ∧ C ⬝ᵥ first u v t = 0 ∧
      Y ⬝ᵥ second Y C u v t = 0 ∧ C ⬝ᵥ second Y C u v t = 0 := by
  have hfirst := normalize_unit hn
  have hnonzero := normalize_nonzero hn
  have hY := first_perp hYu hYv t
  have hC := first_perp hCu hCv t
  have hsecond := unitPerp_unit hD hnonzero hY hC
  have horth := unitPerp_orthogonal Y C (first u v t)
  exact ⟨hfirst, hsecond, horth.2.2, hY, hC, horth.1, horth.2.1⟩
theorem frame_orthonormal {Y C u v : Vec} {t : ℝ}
    (hD : gramDet Y C ≠ 0) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : -1 < u ⬝ᵥ v) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hYu : Y ⬝ᵥ u = 0) (hYv : Y ⬝ᵥ v = 0)
    (hCu : C ⬝ᵥ u = 0) (hCv : C ⬝ᵥ v = 0) :
    first u v t ⬝ᵥ first u v t = 1 ∧
      second Y C u v t ⬝ᵥ second Y C u v t = 1 ∧
      first u v t ⬝ᵥ second Y C u v t = 0 ∧
      Y ⬝ᵥ first u v t = 0 ∧ C ⬝ᵥ first u v t = 0 ∧
      Y ⬝ᵥ second Y C u v t = 0 ∧ C ⬝ᵥ second Y C u v t = 0 := by
  have hfirst := first_unit hu hv huv ht
  have hnonzero : first u v t ≠ 0 := by
    intro hz
    rw [hz] at hfirst
    norm_num at hfirst
  have hY := first_perp hYu hYv t
  have hC := first_perp hCu hCv t
  have hsecond := unitPerp_unit hD hnonzero hY hC
  have horth := unitPerp_orthogonal Y C (first u v t)
  exact ⟨hfirst, hsecond, horth.2.2, hY, hC, horth.1, horth.2.1⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma normalize_smoothAt {v : E → Vec} {x : E} (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => normalize (v z)) x := by
  have hd : ContDiffAt ℝ ∞ (fun z => v z ⬝ᵥ v z) x :=
    ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hp := dot_self_pos hn
  exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul hv
lemma first_smoothAt {u v : E → Vec} {t : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (ht : ContDiffAt ℝ ∞ t x)
    (hu1 : u x ⬝ᵥ u x = 1) (hv1 : v x ⬝ᵥ v x = 1)
    (huv : -1 < u x ⬝ᵥ v x) (ht01 : t x ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun z => first (u z) (v z) (t z)) x :=
  normalize_smoothAt (((contDiffAt_const.sub ht).smul hu).add (ht.smul hv))
    (blend_nonzero hu1 hv1 huv ht01)
lemma first_smoothAt_of_nonzero {u v : E → Vec} {t : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (ht : ContDiffAt ℝ ∞ t x)
    (hn : blend (u x) (v x) (t x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => first (u z) (v z) (t z)) x :=
  normalize_smoothAt (((contDiffAt_const.sub ht).smul hu).add (ht.smul hv)) hn
lemma second_smoothAt {Y C u v : E → Vec} {t : E → ℝ} {x : E}
    (hY : ContDiffAt ℝ ∞ Y x) (hC : ContDiffAt ℝ ∞ C x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (ht : ContDiffAt ℝ ∞ t x)
    (hD : gramDet (Y x) (C x) ≠ 0)
    (hu1 : u x ⬝ᵥ u x = 1) (hv1 : v x ⬝ᵥ v x = 1)
    (huv : -1 < u x ⬝ᵥ v x) (ht01 : t x ∈ Set.Icc (0 : ℝ) 1)
    (hYu : Y x ⬝ᵥ u x = 0) (hYv : Y x ⬝ᵥ v x = 0)
    (hCu : C x ⬝ᵥ u x = 0) (hCv : C x ⬝ᵥ v x = 0) :
    ContDiffAt ℝ ∞ (fun z => second (Y z) (C z) (u z) (v z) (t z)) x := by
  have hfirst := first_smoothAt hu hv ht hu1 hv1 huv ht01
  have hnonzero : first (u x) (v x) (t x) ≠ 0 := by
    intro hz
    have he := first_unit hu1 hv1 huv ht01
    rw [hz] at he
    norm_num at he
  exact contDiffAt_unitPerp hY hC hfirst hD hnonzero
    (first_perp hYu hYv _) (first_perp hCu hCv _)
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
lemma velocity_gram_formula {X Y B C : Vec} {a b : ℝ}
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B) :
    gramDet Y C = a ^ 2 * gramDet X Y + (Y ⬝ᵥ Y) * (B ⬝ᵥ B) := by
  rw [hC]
  simp only [gramDet, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm B X, dotProduct_comm B Y, dotProduct_comm Y X,
    hXB, hYB, mul_zero, add_zero, zero_add]
  ring
lemma velocity_gram_pos {X Y B C : Vec} {a b : ℝ}
    (hD : gramDet X Y ≠ 0) (ha : a ≠ 0)
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B) : 0 < gramDet Y C := by
  rw [velocity_gram_formula hXB hYB hC]
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) (gramDet_pos hD))
    (mul_nonneg (Finset.sum_nonneg (fun i _ => mul_self_nonneg (Y i)))
      (Finset.sum_nonneg (fun i _ => mul_self_nonneg (B i))))
lemma projected_normal_kernel {X Y B C n : Vec} {a b : ℝ}
    (hD : gramDet X Y ≠ 0) (ha : a ≠ 0)
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B)
    (hXn : X ⬝ᵥ n = 0) (hYn : Y ⬝ᵥ n = 0)
    (hp : realNormalPart Y C n = 0) : n = 0 := by
  let c := ((C ⬝ᵥ C) * (Y ⬝ᵥ n) - (Y ⬝ᵥ C) * (C ⬝ᵥ n)) / gramDet Y C
  let d := ((Y ⬝ᵥ Y) * (C ⬝ᵥ n) - (Y ⬝ᵥ C) * (Y ⬝ᵥ n)) / gramDet Y C
  have hspan : n = c • Y + d • C := by
    apply sub_eq_zero.mp
    calc
      n - (c • Y + d • C) = n - c • Y - d • C := by abel
      _ = 0 := hp
  have hx : c * (X ⬝ᵥ Y) + d * (a * (X ⬝ᵥ X) + b * (X ⬝ᵥ Y)) = 0 := by
    have he := congrArg (fun w => X ⬝ᵥ w) hspan
    rw [hXn, hC] at he
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, hXB, add_zero] using he.symm
  have hy : c * (Y ⬝ᵥ Y) + d * (a * (X ⬝ᵥ Y) + b * (Y ⬝ᵥ Y)) = 0 := by
    have he := congrArg (fun w => Y ⬝ᵥ w) hspan
    rw [hYn, hC] at he
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, hYB, add_zero,
      dotProduct_comm Y X] using he.symm
  have hd : d * a * gramDet X Y = 0 := by
    unfold gramDet
    linear_combination (Y ⬝ᵥ Y) * hx - (X ⬝ᵥ Y) * hy
  have hd0 : d = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hD)).resolve_right ha
  have hYY : Y ⬝ᵥ Y ≠ 0 := by
    intro hz
    have hY : Y = 0 := dotProduct_self_eq_zero.mp hz
    apply hD
    simp [gramDet, hY]
  have hc0 : c = 0 := by
    rw [hd0, zero_mul, add_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_right hYY
  simpa only [hc0, hd0, zero_smul, add_zero] using hspan
lemma projected_normal_ne_zero {X Y B C n : Vec} {a b : ℝ}
    (hD : gramDet X Y ≠ 0) (ha : a ≠ 0)
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B)
    (hXn : X ⬝ᵥ n = 0) (hYn : Y ⬝ᵥ n = 0) (hn : n ≠ 0) :
    realNormalPart Y C n ≠ 0 :=
  fun hp => hn (projected_normal_kernel hD ha hXB hYB hC hXn hYn hp)
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
lemma gram_ne_zero_of_projection {X Y : Vec} {P : Vec → Vec}
    (hP : IsLinearMap ℝ P) (hPY : P Y = 0) (hPX : P X ≠ 0) (hY : Y ≠ 0) :
    gramDet X Y ≠ 0 := by
  have hYY : Y ⬝ᵥ Y ≠ 0 := (dotProduct_self_eq_zero).not.mpr hY
  intro hD
  let W := (Y ⬝ᵥ Y) • X - (X ⬝ᵥ Y) • Y
  have hW : W ⬝ᵥ W = (Y ⬝ᵥ Y) * gramDet X Y := by
    simp only [W, gramDet, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm Y X]
    ring
  have hW0 : W = 0 := dotProduct_self_eq_zero.mp (by rw [hW, hD, mul_zero])
  have hpW : (Y ⬝ᵥ Y) • P X = 0 := by
    have he := congrArg P hW0
    simpa only [W, hP.map_sub, hP.map_smul, hPY, smul_zero, sub_zero, hP.map_zero] using he
  exact hPX ((smul_eq_zero.mp hpW).resolve_left hYY)
lemma normalPart_ne_zero_of_projection {X Y C : Vec} {P : Vec → Vec}
    (hP : IsLinearMap ℝ P) (hPY : P Y = 0) (hPC : P C = 0) (hPX : P X ≠ 0)
    (hD : gramDet Y C ≠ 0) : realNormalPart X Y C ≠ 0 := by
  intro hz
  let c := ((Y ⬝ᵥ Y) * (X ⬝ᵥ C) - (X ⬝ᵥ Y) * (Y ⬝ᵥ C)) / gramDet X Y
  let d := ((X ⬝ᵥ X) * (Y ⬝ᵥ C) - (X ⬝ᵥ Y) * (X ⬝ᵥ C)) / gramDet X Y
  have hspan : C = c • X + d • Y := by
    apply sub_eq_zero.mp
    calc
      C - (c • X + d • Y) = C - c • X - d • Y := by abel
      _ = 0 := hz
  have hc : c = 0 := by
    have he := congrArg P hspan
    have he' : c • P X = 0 := by
      simpa only [hPC, hP.map_add, hP.map_smul, hPY, smul_zero, add_zero] using he.symm
    exact (smul_eq_zero.mp he').resolve_right hPX
  have hC : C = d • Y := by simpa only [hc, zero_smul, zero_add] using hspan
  apply hD
  rw [hC]
  simp only [gramDet, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring
public def leadingTangent (X Y C V : Vec) : Vec := X - realNormalPart Y C X + V
lemma leadingTangent_projection {X Y C V : Vec} (hD : gramDet Y C ≠ 0)
    (hYV : Y ⬝ᵥ V = 0) (hCV : C ⬝ᵥ V = 0) :
    realNormalPart Y C (leadingTangent X Y C V) = V := by
  have hP := realNormalPart_linear Y C
  have hpX := realNormalPart_perp Y C X hD
  change realNormalPart Y C (X - realNormalPart Y C X + V) = V
  rw [hP.map_add, hP.map_sub,
    realNormalPart_of_perp Y C (realNormalPart Y C X) hpX.1 hpX.2,
    realNormalPart_of_perp Y C V hYV hCV, sub_self, zero_add]
theorem leading_normal_nondegenerate {X Y C V : Vec} (hD : gramDet Y C ≠ 0)
    (hYV : Y ⬝ᵥ V = 0) (hCV : C ⬝ᵥ V = 0) (hV : V ≠ 0) :
    gramDet (leadingTangent X Y C V) Y ≠ 0 ∧
      realNormalPart (leadingTangent X Y C V) Y C ≠ 0 := by
  have hP := realNormalPart_linear Y C
  have hPY := realNormalPart_self_left Y C hD
  have hPC := realNormalPart_self_right Y C hD
  have hPX : realNormalPart Y C (leadingTangent X Y C V) ≠ 0 := by
    rwa [leadingTangent_projection hD hYV hCV]
  have hY : Y ≠ 0 := by
    intro hz
    apply hD
    simp [gramDet, hz]
  exact ⟨gram_ne_zero_of_projection hP hPY hPX hY,
    normalPart_ne_zero_of_projection hP hPY hPC hPX hD⟩
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped Matrix ContDiff
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
public def leadingNormal (X Y C V : Vec) : Vec :=
  realNormalPart (leadingTangent X Y C V) Y C
public def normalSize (X Y C V : Vec) : ℝ :=
  Real.sqrt (leadingNormal X Y C V ⬝ᵥ leadingNormal X Y C V)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y C V : E → Vec} {U : Set E}
lemma leadingTangent_smoothOn (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hC : ContDiffOn ℝ ∞ C U) (hV : ContDiffOn ℝ ∞ V U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => leadingTangent (X x) (Y x) (C x) (V x)) U := by
  intro x hx
  have hm := hU.mem_nhds hx
  exact (((hX.contDiffAt hm).sub (contDiffAt_realNormalPart
    (hY.contDiffAt hm) (hC.contDiffAt hm) (hX.contDiffAt hm) (hD x hx))).add
      (hV.contDiffAt hm)).contDiffWithinAt
lemma leadingNormal_smoothOn (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hC : ContDiffOn ℝ ∞ C U) (hV : ContDiffOn ℝ ∞ V U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hYV : ∀ x ∈ U, Y x ⬝ᵥ V x = 0) (hCV : ∀ x ∈ U, C x ⬝ᵥ V x = 0)
    (hV0 : ∀ x ∈ U, V x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => leadingNormal (X x) (Y x) (C x) (V x)) U := by
  have hT := leadingTangent_smoothOn hU hX hY hC hV hD
  intro x hx
  have hm := hU.mem_nhds hx
  exact (contDiffAt_realNormalPart (hT.contDiffAt hm) (hY.contDiffAt hm)
    (hC.contDiffAt hm) (leading_normal_nondegenerate (hD x hx)
      (hYV x hx) (hCV x hx) (hV0 x hx)).1).contDiffWithinAt
lemma normalSize_positive {X Y C V : Vec} (hD : gramDet Y C ≠ 0)
    (hYV : Y ⬝ᵥ V = 0) (hCV : C ⬝ᵥ V = 0) (hV : V ≠ 0) :
    0 < normalSize X Y C V :=
  Real.sqrt_pos.mpr (dot_self_pos (leading_normal_nondegenerate hD hYV hCV hV).2)
theorem compact_normalSize_bounds (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hC : ContDiffOn ℝ ∞ C U) (hV : ContDiffOn ℝ ∞ V U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hYV : ∀ x ∈ U, Y x ⬝ᵥ V x = 0) (hCV : ∀ x ∈ U, C x ⬝ᵥ V x = 0)
    (hV0 : ∀ x ∈ U, V x ≠ 0) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ x ∈ K,
      c ≤ normalSize (X x) (Y x) (C x) (V x) ∧
      normalSize (X x) (Y x) (C x) (V x) ≤ D ∧
      1 / normalSize (X x) (Y x) (C x) (V x) ≤ 1 / c := by
  let S : E → ℝ := fun x => normalSize (X x) (Y x) (C x) (V x)
  have hN := (leadingNormal_smoothOn hU hX hY hC hV hD hYV hCV hV0).continuousOn
  have hS : ContinuousOn S K := by
    apply ContinuousOn.sqrt
    exact (continuousOn_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp_continuousOn (hN.mono hKU)).mul
        ((continuous_apply i).comp_continuousOn (hN.mono hKU))))
  have hpos (x : E) (hx : x ∈ K) : 0 < S x :=
    normalSize_positive (hD x (hKU hx)) (hYV x (hKU hx)) (hCV x (hKU hx)) (hV0 x (hKU hx))
  rcases K.eq_empty_or_nonempty with hzero | hne
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    simp [hzero]
  obtain ⟨xmin, hxmin, hmin⟩ := hK.exists_isMinOn hne hS
  obtain ⟨xmax, hxmax, hmax⟩ := hK.exists_isMaxOn hne hS
  refine ⟨S xmin, S xmax, hpos xmin hxmin, hpos xmax hxmax, ?_⟩
  intro x hx
  exact ⟨hmin hx, hmax hx, one_div_le_one_div_of_le (hpos xmin hxmin) (hmin hx)⟩
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
public def direction (e₁ e₂ : Vec) (α : ℝ) : Vec := Real.cos α • e₁ + Real.sin α • e₂
public def angularDirection (e₁ e₂ : Vec) (α : ℝ) : Vec := -Real.sin α • e₁ + Real.cos α • e₂
lemma direction_unit {e₁ e₂ : Vec} (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1)
    (horth : e₁ ⬝ᵥ e₂ = 0) (α : ℝ) : direction e₁ e₂ α ⬝ᵥ direction e₁ e₂ α = 1 := by
  have horth' : e₂ ⬝ᵥ e₁ = 0 := (dotProduct_comm _ _).trans horth
  simp only [direction, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h₁, h₂, horth, horth', mul_zero, mul_one, zero_add, add_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]
lemma angularDirection_unit {e₁ e₂ : Vec} (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1)
    (horth : e₁ ⬝ᵥ e₂ = 0) (α : ℝ) :
    angularDirection e₁ e₂ α ⬝ᵥ angularDirection e₁ e₂ α = 1 := by
  have horth' : e₂ ⬝ᵥ e₁ = 0 := (dotProduct_comm _ _).trans horth
  simp only [angularDirection, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h₁, h₂, horth, horth', mul_zero, mul_one, zero_add, add_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]
lemma direction_angular_perp {e₁ e₂ : Vec} (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1)
    (horth : e₁ ⬝ᵥ e₂ = 0) (α : ℝ) :
    direction e₁ e₂ α ⬝ᵥ angularDirection e₁ e₂ α = 0 := by
  have horth' : e₂ ⬝ᵥ e₁ = 0 := (dotProduct_comm _ _).trans horth
  simp only [direction, angularDirection, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h₁, h₂, horth, horth', mul_zero, mul_one, zero_add, add_zero]
  ring
lemma angularDirection_perp {e₁ e₂ w : Vec} (h₁ : w ⬝ᵥ e₁ = 0) (h₂ : w ⬝ᵥ e₂ = 0) (α : ℝ) :
    w ⬝ᵥ angularDirection e₁ e₂ α = 0 := by
  simp [angularDirection, dotProduct_add, dotProduct_smul, h₁, h₂]
lemma dot_normalPart_eq {X Y w m : Vec} (hX : m ⬝ᵥ X = 0) (hY : m ⬝ᵥ Y = 0) :
    m ⬝ᵥ realNormalPart X Y w = m ⬝ᵥ w := by
  simp [realNormalPart, dotProduct_sub, dotProduct_smul, hX, hY]
lemma dot_leadingTangent_zero {X Y C V m : Vec}
    (hY : m ⬝ᵥ Y = 0) (hC : m ⬝ᵥ C = 0) (hV : m ⬝ᵥ V = 0) :
    m ⬝ᵥ leadingTangent X Y C V = 0 := by
  simp only [leadingTangent, dotProduct_add, dotProduct_sub, dot_normalPart_eq hY hC,
    sub_self, hV, add_zero]
lemma angularDirection_normal_perp {X Y C e₁ e₂ : Vec} (R α : ℝ)
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (horth : e₁ ⬝ᵥ e₂ = 0)
    (hY₁ : Y ⬝ᵥ e₁ = 0) (hY₂ : Y ⬝ᵥ e₂ = 0)
    (hC₁ : C ⬝ᵥ e₁ = 0) (hC₂ : C ⬝ᵥ e₂ = 0) :
    angularDirection e₁ e₂ α ⬝ᵥ normalize (leadingNormal X Y C (R • direction e₁ e₂ α)) = 0 := by
  have hY : angularDirection e₁ e₂ α ⬝ᵥ Y = 0 :=
    (dotProduct_comm _ _).trans (angularDirection_perp hY₁ hY₂ α)
  have hC : angularDirection e₁ e₂ α ⬝ᵥ C = 0 :=
    (dotProduct_comm _ _).trans (angularDirection_perp hC₁ hC₂ α)
  have hV : angularDirection e₁ e₂ α ⬝ᵥ (R • direction e₁ e₂ α) = 0 := by
    rw [dotProduct_smul, dotProduct_comm (angularDirection _ _ _) (direction _ _ _),
      direction_angular_perp h₁ h₂ horth, smul_zero]
  have hT := dot_leadingTangent_zero (X := X) hY hC hV
  apply dot_normalize_zero
  change angularDirection e₁ e₂ α ⬝ᵥ realNormalPart
    (leadingTangent X Y C (R • direction e₁ e₂ α)) Y C = 0
  rw [dot_normalPart_eq hT hY, hC]
lemma first_normal_derivative_independent {W m n : Vec} (hmn : m ⬝ᵥ n = 0) (R d : ℝ) :
    (W + (R * d) • m) ⬝ᵥ n = W ⬝ᵥ n := by
  simp [add_dotProduct, smul_dotProduct, hmn]
lemma second_normal_derivative {W m : Vec} (hm : m ⬝ᵥ m = 1) (R d : ℝ) :
    (W + (R * d) • m) ⬝ᵥ m = R * d + W ⬝ᵥ m := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hm, mul_one]
  ring
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
public def planeLift (e₁ e₂ : Vec) : LoopDensity.Plane →L[ℝ] Vec :=
  (ContinuousLinearMap.proj 0).smulRight e₁ + (ContinuousLinearMap.proj 1).smulRight e₂
@[simp] lemma planeLift_apply (e₁ e₂ : Vec) (p : LoopDensity.Plane) :
    planeLift e₁ e₂ p = p 0 • e₁ + p 1 • e₂ := rfl
lemma planeLift_unit {e₁ e₂ : Vec} {p : LoopDensity.Plane}
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (horth : e₁ ⬝ᵥ e₂ = 0)
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    planeLift e₁ e₂ p ⬝ᵥ planeLift e₁ e₂ p = 1 := by
  have horth' : e₂ ⬝ᵥ e₁ = 0 := (dotProduct_comm _ _).trans horth
  simp only [planeLift_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h₁, h₂, horth, horth', mul_zero, zero_add, add_zero, mul_one]
  nlinarith
lemma planeLift_perp {e₁ e₂ w : Vec} (h₁ : w ⬝ᵥ e₁ = 0) (h₂ : w ⬝ᵥ e₂ = 0)
    (p : LoopDensity.Plane) : w ⬝ᵥ planeLift e₁ e₂ p = 0 := by
  simp [planeLift_apply, dotProduct_add, dotProduct_smul, h₁, h₂]
lemma planeLift_scaled_length {e₁ e₂ : Vec} {p : LoopDensity.Plane}
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (horth : e₁ ⬝ᵥ e₂ = 0)
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) (R : ℝ) :
    (R • planeLift e₁ e₂ p) ⬝ᵥ (R • planeLift e₁ e₂ p) = R ^ 2 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    planeLift_unit h₁ h₂ horth hp]
  ring
lemma planeLift_mean (e₁ e₂ : Vec) (R : ℝ) {p : ℝ → LoopDensity.Plane}
    (hp : Continuous p) {c : LoopDensity.Plane} (hmean : (∫ t in 0..1, p t) = c) :
    (∫ t in 0..1, R • planeLift e₁ e₂ (p t)) = R • planeLift e₁ e₂ c := by
  rw [intervalIntegral.integral_smul]
  have hi : IntervalIntegrable p MeasureTheory.volume 0 1 := hp.intervalIntegrable 0 1
  have he := (planeLift e₁ e₂).intervalIntegral_comp_comm hi
  change R • (∫ t in 0..1, (planeLift e₁ e₂) (p t)) = _
  rw [he, hmean]
theorem real_leading_metric {X Y C V : Vec} {a : ℝ}
    (hD : gramDet Y C ≠ 0) (hYV : Y ⬝ᵥ V = 0) (hCV : C ⬝ᵥ V = 0)
    (hR : V ⬝ᵥ V = realNormalPart Y C X ⬝ᵥ realNormalPart Y C X + a ^ 2) :
    leadingTangent X Y C V ⬝ᵥ leadingTangent X Y C V = X ⬝ᵥ X + a ^ 2 ∧
      leadingTangent X Y C V ⬝ᵥ Y = X ⬝ᵥ Y := by
  let P := realNormalPart Y C X
  have hP := realNormalPart_perp Y C X hD
  have hVP : V ⬝ᵥ P = V ⬝ᵥ X :=
    dot_normalPart_eq ((dotProduct_comm _ _).trans hYV) ((dotProduct_comm _ _).trans hCV)
  have hPP : P ⬝ᵥ P = P ⬝ᵥ X :=
    dot_normalPart_eq ((dotProduct_comm _ _).trans hP.1) ((dotProduct_comm _ _).trans hP.2)
  constructor
  · change (X - P + V) ⬝ᵥ (X - P + V) = _
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    have hPV := (dotProduct_comm P V).trans hVP
    have hXP := (dotProduct_comm X P).trans hPP.symm
    have hXV := dotProduct_comm X V
    change V ⬝ᵥ V = P ⬝ᵥ P + a ^ 2 at hR
    linarith
  · change (X - P + V) ⬝ᵥ Y = _
    simp only [add_dotProduct, sub_dotProduct]
    rw [(dotProduct_comm P Y).trans hP.1, (dotProduct_comm V Y).trans hYV]
    ring
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
lemma velocity_frame_independent {Y C e₁ e₂ : Vec}
    (hD : gramDet Y C ≠ 0) (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1)
    (h12 : e₁ ⬝ᵥ e₂ = 0) (hY1 : Y ⬝ᵥ e₁ = 0) (hY2 : Y ⬝ᵥ e₂ = 0)
    (hC1 : C ⬝ᵥ e₁ = 0) (hC2 : C ⬝ᵥ e₂ = 0) :
    LinearIndependent ℝ ![Y, C, e₁, e₂] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have he : a 0 • Y + (a 1 • C + (a 2 • e₁ + a 3 • e₂)) = 0 := by
    simpa [Fin.sum_univ_succ] using ha
  have hy := congrArg (fun w => Y ⬝ᵥ w) he
  have hc := congrArg (fun w => C ⬝ᵥ w) he
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hY1, hY2, hC1, hC2,
    mul_zero, add_zero, dotProduct_zero, dotProduct_comm C Y] at hy hc
  have haD : a 0 * gramDet Y C = 0 := by
    unfold gramDet
    linear_combination (C ⬝ᵥ C) * hy - (Y ⬝ᵥ C) * hc
  have hbD : a 1 * gramDet Y C = 0 := by
    unfold gramDet
    linear_combination (Y ⬝ᵥ Y) * hc - (Y ⬝ᵥ C) * hy
  have ha0 := (mul_eq_zero.mp haD).resolve_right hD
  have ha1 := (mul_eq_zero.mp hbD).resolve_right hD
  have hz : a 2 • e₁ + a 3 • e₂ = 0 := by simpa [ha0, ha1] using he
  have h2 := congrArg (fun w => e₁ ⬝ᵥ w) hz
  have h3 := congrArg (fun w => e₂ ⬝ᵥ w) hz
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h₁, h₂, h12,
    dotProduct_comm e₂ e₁, mul_one, mul_zero, add_zero, zero_add, dotProduct_zero] at h2 h3
  intro i
  fin_cases i
  · exact ha0
  · exact ha1
  · exact h2
  · exact h3
lemma orthogonal_frame_eq_zero {Y C e₁ e₂ w : Vec}
    (hlin : LinearIndependent ℝ ![Y, C, e₁, e₂])
    (hY : Y ⬝ᵥ w = 0) (hC : C ⬝ᵥ w = 0)
    (h1 : e₁ ⬝ᵥ w = 0) (h2 : e₂ ⬝ᵥ w = 0) : w = 0 := by
  have hs := hlin.span_eq_top_of_card_eq_finrank (by simp [Vec])
  have hw : w ∈ Submodule.span ℝ (Set.range ![Y, C, e₁, e₂]) := by
    rw [hs]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  apply dotProduct_self_eq_zero.mp
  calc
    w ⬝ᵥ w = (∑ i, a i • (![Y, C, e₁, e₂] i)) ⬝ᵥ w := by rw [ha]
    _ = 0 := by simp [Fin.sum_univ_succ, add_dotProduct, smul_dotProduct, hY, hC, h1, h2]
public def planeCoordinates (e₁ e₂ v : Vec) : LoopDensity.Plane := ![v ⬝ᵥ e₁, v ⬝ᵥ e₂]
theorem plane_coordinates_reconstruct {Y C e₁ e₂ v : Vec}
    (hD : gramDet Y C ≠ 0) (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1)
    (h12 : e₁ ⬝ᵥ e₂ = 0) (hY1 : Y ⬝ᵥ e₁ = 0) (hY2 : Y ⬝ᵥ e₂ = 0)
    (hC1 : C ⬝ᵥ e₁ = 0) (hC2 : C ⬝ᵥ e₂ = 0)
    (hYv : Y ⬝ᵥ v = 0) (hCv : C ⬝ᵥ v = 0) :
    planeLift e₁ e₂ (planeCoordinates e₁ e₂ v) = v := by
  apply sub_eq_zero.mp
  apply orthogonal_frame_eq_zero (velocity_frame_independent hD h₁ h₂ h12 hY1 hY2 hC1 hC2)
  all_goals simp [planeLift_apply, planeCoordinates, dotProduct_sub, dotProduct_add,
    dotProduct_smul, hY1, hY2, hC1, hC2, hYv, hCv, h₁, h₂, h12,
    dotProduct_comm e₂ e₁, dotProduct_comm e₁ v, dotProduct_comm e₂ v]
lemma plane_coordinates_length {Y C e₁ e₂ v : Vec}
    (hD : gramDet Y C ≠ 0) (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1)
    (h12 : e₁ ⬝ᵥ e₂ = 0) (hY1 : Y ⬝ᵥ e₁ = 0) (hY2 : Y ⬝ᵥ e₂ = 0)
    (hC1 : C ⬝ᵥ e₁ = 0) (hC2 : C ⬝ᵥ e₂ = 0)
    (hYv : Y ⬝ᵥ v = 0) (hCv : C ⬝ᵥ v = 0) :
    (v ⬝ᵥ e₁) ^ 2 + (v ⬝ᵥ e₂) ^ 2 = v ⬝ᵥ v := by
  have hr := plane_coordinates_reconstruct hD h₁ h₂ h12 hY1 hY2 hC1 hC2 hYv hCv
  have hd := congrArg (fun w => w ⬝ᵥ w) hr
  simpa [planeLift_apply, planeCoordinates, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, h₁, h₂, h12, dotProduct_comm e₂ e₁, pow_two] using hd
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma dot_smoothOn {f g : E → Vec} {U : Set E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => f x ⬝ᵥ g x) U :=
  ContDiffOn.sum (fun i _ => (contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i))
lemma plane_coordinates_smoothOn {v e₁ e₂ : E → Vec} {U : Set E}
    (hv : ContDiffOn ℝ ∞ v U) (h₁ : ContDiffOn ℝ ∞ e₁ U)
    (h₂ : ContDiffOn ℝ ∞ e₂ U) :
    ContDiffOn ℝ ∞ (fun x => planeCoordinates (e₁ x) (e₂ x) (v x)) U := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact dot_smoothOn hv h₁
  · exact dot_smoothOn hv h₂
lemma norm_smul_normalize {v : Vec} (hv : v ≠ 0) :
    Real.sqrt (v ⬝ᵥ v) • normalize v = v := by
  simp [normalize, smul_smul, (Real.sqrt_pos.mpr (dot_self_pos hv)).ne']
lemma dot_normalize_self {v : Vec} (hv : v ≠ 0) :
    v ⬝ᵥ normalize v = Real.sqrt (v ⬝ᵥ v) := by
  have hp := dot_self_pos hv
  have hn := (Real.sqrt_pos.mpr hp).ne'
  simp only [normalize, dotProduct_smul, smul_eq_mul]
  apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
  nlinarith [Real.sq_sqrt hp.le]
lemma collar_coordinates {v e₁ e₂ : Vec} (hv : v ≠ 0)
    (he : e₁ = normalize v) (horth : e₁ ⬝ᵥ e₂ = 0) :
    0 < v ⬝ᵥ e₁ ∧ v ⬝ᵥ e₂ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [he, dot_normalize_self hv]
    exact Real.sqrt_pos.mpr (dot_self_pos hv)
  · calc
      v ⬝ᵥ e₂ = (Real.sqrt (v ⬝ᵥ v) • e₁) ⬝ᵥ e₂ := by rw [he, norm_smul_normalize hv]
      _ = 0 := by rw [smul_dotProduct, horth, smul_zero]
public def velocityRadius (v : Vec) (a : ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v + a ^ 2)
lemma velocityRadius_sq (v : Vec) (a : ℝ) :
    velocityRadius v a ^ 2 = v ⬝ᵥ v + a ^ 2 := by
  apply Real.sq_sqrt
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (sq_nonneg a)
lemma velocityRadius_pos {v : Vec} {a : ℝ} (h : v ≠ 0 ∨ a ≠ 0) :
    0 < velocityRadius v a := by
  apply Real.sqrt_pos.mpr
  rcases h with hv | ha
  · exact add_pos_of_pos_of_nonneg (dot_self_pos hv) (sq_nonneg a)
  · exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (sq_pos_of_ne_zero ha)
lemma velocityRadius_smoothOn {v : E → Vec} {a : E → ℝ} {U : Set E}
    (hv : ContDiffOn ℝ ∞ v U) (ha : ContDiffOn ℝ ∞ a U)
    (hn : ∀ x ∈ U, v x ≠ 0 ∨ a x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => velocityRadius (v x) (a x)) U := by
  apply ((dot_smoothOn hv hv).add (ha.pow 2)).sqrt
  intro x hx
  have hp := velocityRadius_pos (hn x hx)
  exact (Real.sqrt_pos.mp hp).ne'
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public structure SecondFormFrame (F : RField 4) (p : Base) (k : ℝ) where
  n : Vec
  m : Vec
  S : ℝ
  D : ℝ
  N : ℝ
  L : ℝ
  size_pos : 0 < S
  unit_n : n ⬝ᵥ n = 1
  unit_m : m ⬝ᵥ m = 1
  orthogonal : n ⬝ᵥ m = 0
  tangent_n : coordDeriv dx F p ⬝ᵥ n = 0 ∧ coordDeriv dy F p ⬝ᵥ n = 0
  tangent_m : coordDeriv dx F p ⬝ᵥ m = 0 ∧ coordDeriv dy F p ⬝ᵥ m = 0
  xx : realSecondForm F dx dx p = ((k+D^2+N^2)/S) • n+L • m
  xy : realSecondForm F dx dy p = D • n+N • m
  yy : realSecondForm F dy dy p = S • n
theorem exists_secondFormFrame_with_coordinates {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : realSecondForm F dy dy p ≠ 0) :
    ∃ d : SecondFormFrame F p
      (coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p),
      d.n = normalize (realSecondForm F dy dy p) ∧
      d.m = unitPerp (coordDeriv dx F p) (coordDeriv dy F p) d.n ∧
      d.S = Real.sqrt (realSecondForm F dy dy p ⬝ᵥ realSecondForm F dy dy p) ∧
      d.D = realSecondForm F dx dy p ⬝ᵥ d.n ∧
      d.N = realSecondForm F dx dy p ⬝ᵥ d.m ∧
      d.L = realSecondForm F dx dx p ⬝ᵥ d.m := by
  let X := coordDeriv dx F p
  let Y := coordDeriv dy F p
  let B := realSecondForm F dy dy p
  let n := normalize B
  let m := unitPerp X Y n
  let S := Real.sqrt (B ⬝ᵥ B)
  let Bxx := realSecondForm F dx dx p
  let Bxy := realSecondForm F dx dy p
  let D := Bxy ⬝ᵥ n
  let N := Bxy ⬝ᵥ m
  let L := Bxx ⬝ᵥ m
  let k := coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p
  have hperp (v w : Base) : X ⬝ᵥ realSecondForm F v w p = 0 ∧
      Y ⬝ᵥ realSecondForm F v w p = 0 := realNormalPart_perp X Y _ hD
  have hn : n ⬝ᵥ n = 1 := normalize_unit hB
  have hnn : n ≠ 0 := normalize_nonzero hB
  have hXn : X ⬝ᵥ n = 0 := dot_normalize_zero (hperp dy dy).1
  have hYn : Y ⬝ᵥ n = 0 := dot_normalize_zero (hperp dy dy).2
  obtain ⟨hXm,hYm,hnm⟩ := unitPerp_orthogonal X Y n
  have hm : m ⬝ᵥ m = 1 := unitPerp_unit hD hnn hXn hYn
  have hS : 0 < S := Real.sqrt_pos.mpr (VelocityFrame.dot_self_pos hB)
  have hyy : B = S • n := (norm_smul_normalize hB).symm
  have hreconstruct (v w : Base) : realSecondForm F v w p =
      (realSecondForm F v w p ⬝ᵥ n) • n+(realSecondForm F v w p ⬝ᵥ m) • m := by
    have hr := plane_coordinates_reconstruct hD hn hm hnm hXn hXm hYn hYm
      (hperp v w).1 (hperp v w).2
    simpa only [planeLift_apply,VelocityFrame.planeCoordinates,Matrix.cons_val_zero,
      Matrix.cons_val_one] using hr.symm
  have hlength : D^2+N^2 = Bxy ⬝ᵥ Bxy :=
    plane_coordinates_length hD hn hm hnm hXn hXm hYn hYm (hperp dx dy).1 (hperp dx dy).2
  have hgauss : Bxx ⬝ᵥ B-Bxy ⬝ᵥ Bxy = k := gauss_metric_identity hF p hD
  rw [hyy,dotProduct_smul] at hgauss
  change S*(Bxx ⬝ᵥ n)-Bxy ⬝ᵥ Bxy = k at hgauss
  have hcoef : Bxx ⬝ᵥ n = (k+D^2+N^2)/S := by
    apply (eq_div_iff hS.ne').mpr
    nlinarith
  refine ⟨{
    n := n
    m := m
    S := S
    D := D
    N := N
    L := L
    size_pos := hS
    unit_n := hn
    unit_m := hm
    orthogonal := hnm
    tangent_n := ⟨hXn,hYn⟩
    tangent_m := ⟨hXm,hYm⟩
    xx := ?_
    xy := hreconstruct dx dy
    yy := hyy },rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [hreconstruct dx dx]
  change (Bxx ⬝ᵥ n) • n+L • m = _
  rw [hcoef]
theorem exists_secondFormFrame {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : realSecondForm F dy dy p ≠ 0) :
    Nonempty (SecondFormFrame F p
      (coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p)) := by
  obtain ⟨d,_⟩ := exists_secondFormFrame_with_coordinates hF p hD hB
  exact ⟨d⟩
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
public abbrev NormalTriple := Fin 3 → Vec
public def tripleNormal (J : NormalTriple) : Vec := realNormalPart (J 0) (J 1) (J 2)
lemma contDiffAt_tripleNormal {J : NormalTriple}
    (hJ : gramDet (J 0) (J 1) ≠ 0) : ContDiffAt ℝ ∞ tripleNormal J := by
  have hslot (i : Fin 3) : ContDiffAt ℝ ∞ (fun K : NormalTriple => K i) J :=
    (ContinuousLinearMap.proj i : NormalTriple →L[ℝ] Vec).contDiff.contDiffAt
  exact contDiffAt_realNormalPart (hslot 0) (hslot 1) (hslot 2) hJ
public def normalTripleNeighborhood (c : ℝ) : Set NormalTriple :=
  {J | gramDet (J 0) (J 1) ≠ 0 ∧ c < ‖tripleNormal J‖}
lemma isOpen_normalTripleNeighborhood (c : ℝ) : IsOpen (normalTripleNeighborhood c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd : Continuous (fun K : NormalTriple => gramDet (K 0) (K 1)) := by
    unfold gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((contDiffAt_tripleNormal hJ.1).continuousAt.norm.eventually
      (lt_mem_nhds hJ.2))
theorem compact_normal_triple_stability {K : Set NormalTriple}
    (hK : IsCompact K)
    (hD : ∀ J ∈ K, gramDet (J 0) (J 1) ≠ 0)
    (hN : ∀ J ∈ K, tripleNormal J ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ J ∈ K, ∀ H : NormalTriple,
      ‖H-J‖ < ε → gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖tripleNormal H‖ := by
  rcases K.eq_empty_or_nonempty with hzero | hne
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    simp [hzero]
  have hc : ContinuousOn (fun J => ‖tripleNormal J‖) K :=
    fun J hJ => ((contDiffAt_tripleNormal (hD J hJ)).continuousAt.norm).continuousWithinAt
  obtain ⟨J₀,hJ₀,hmin⟩ := hK.exists_isMinOn hne hc
  let c := ‖tripleNormal J₀‖/2
  have hcpos : 0 < c := half_pos (norm_pos_iff.mpr (hN J₀ hJ₀))
  have hsub : K ⊆ normalTripleNeighborhood c := by
    intro J hJ
    exact ⟨hD J hJ,lt_of_lt_of_le (by have hh := hcpos; dsimp [c] at hh ⊢; linarith) (hmin hJ)⟩
  obtain ⟨ε,hε,he⟩ := hK.exists_thickening_subset_open
    (isOpen_normalTripleNeighborhood c) hsub
  refine ⟨ε,c,hε,hcpos,?_⟩
  intro J hJ H hHJ
  apply he
  exact Metric.mem_thickening_iff.mpr ⟨J,hJ,by simpa only [dist_eq_norm] using hHJ⟩
theorem compact_leading_normal_stability {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {X Y C V : E → Vec}
    (hX : ContinuousOn X K) (hY : ContinuousOn Y K)
    (hC : ContinuousOn C K) (hV : ContinuousOn V K)
    (hD : ∀ p ∈ K, gramDet (Y p) (C p) ≠ 0)
    (hYV : ∀ p ∈ K, Y p ⬝ᵥ V p = 0)
    (hCV : ∀ p ∈ K, C p ⬝ᵥ V p = 0)
    (hV0 : ∀ p ∈ K, V p ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ p ∈ K, ∀ H : NormalTriple,
      ‖H-![leadingTangent (X p) (Y p) (C p) (V p),Y p,C p]‖ < ε →
      gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖realNormalPart (H 0) (H 1) (H 2)‖ := by
  let J : E → NormalTriple := fun p =>
    ![leadingTangent (X p) (Y p) (C p) (V p),Y p,C p]
  have hT : ContinuousOn (fun p => leadingTangent (X p) (Y p) (C p) (V p)) K := by
    intro p hp
    have hn : ContinuousAt (fun q : Vec × Vec × Vec =>
        realNormalPart q.1 q.2.1 q.2.2) (Y p,C p,X p) :=
      (contDiffAt_realNormalPart (E := Vec × Vec × Vec)
        (X := fun q => q.1) (Y := fun q => q.2.1) (W := fun q => q.2.2)
        (p := (Y p,C p,X p)) (by fun_prop) (by fun_prop) (by fun_prop) (hD p hp)).continuousAt
    exact ((hX p hp).sub
      (hn.comp_continuousWithinAt (f := fun q : E => (Y q,C q,X q))
        ((hY p hp).prodMk ((hC p hp).prodMk (hX p hp))))).add (hV p hp)
  have hJ : ContinuousOn J K := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hT
    · exact hY
    · exact hC
  obtain ⟨ε,c,hε,hc,hh⟩ := compact_normal_triple_stability (hK.image_of_continuousOn hJ)
    (by rintro _ ⟨p,hp,rfl⟩; exact (leading_normal_nondegenerate (hD p hp) (hYV p hp) (hCV p hp) (hV0 p hp)).1)
    (by rintro _ ⟨p,hp,rfl⟩; exact (leading_normal_nondegenerate (hD p hp) (hYV p hp) (hCV p hp) (hV0 p hp)).2)
  exact ⟨ε,c,hε,hc,fun p hp H hH => hh (J p) (mem_image_of_mem J hp) H hH⟩
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame RealModes VelocityFrame
public abbrev BoundaryProfile := Fin 5 → Vec
public def profileNormalPart (J : BoundaryProfile) : Vec :=
  realNormalPart (J 0) (J 1) (J 2)
public def profilePreferred (J : BoundaryProfile) : Vec :=
  VelocityFrame.normalize (profileNormalPart J)
public def profileComplement (J : BoundaryProfile) : Vec :=
  unitPerp (J 0) (J 1) (profilePreferred J)
public def regularBoundaryProfiles : Set BoundaryProfile :=
  {J | gramDet (J 0) (J 1) ≠ 0 ∧ profileNormalPart J ≠ 0}
public def profileCoefficients (J : BoundaryProfile) : Fin 4 → ℝ :=
  ![Real.sqrt (profileNormalPart J ⬝ᵥ profileNormalPart J),
    J 3 ⬝ᵥ profilePreferred J, J 3 ⬝ᵥ profileComplement J,
    J 4 ⬝ᵥ profileComplement J]
public def profileGeometry (J : BoundaryProfile) : (Vec × Vec) × (Fin 4 → ℝ) :=
  ((profilePreferred J,profileComplement J),profileCoefficients J)
lemma contDiffAt_profileNormalPart {J : BoundaryProfile}
    (hJ : gramDet (J 0) (J 1) ≠ 0) : ContDiffAt ℝ ∞ profileNormalPart J := by
  exact contDiffAt_realNormalPart
    (ContinuousLinearMap.proj 0 : BoundaryProfile →L[ℝ] Vec).contDiff.contDiffAt
    (ContinuousLinearMap.proj 1 : BoundaryProfile →L[ℝ] Vec).contDiff.contDiffAt
    (ContinuousLinearMap.proj 2 : BoundaryProfile →L[ℝ] Vec).contDiff.contDiffAt hJ
lemma contDiffAt_profilePreferred {J : BoundaryProfile}
    (hJ : J ∈ regularBoundaryProfiles) : ContDiffAt ℝ ∞ profilePreferred J :=
  normalize_smoothAt (contDiffAt_profileNormalPart hJ.1) hJ.2
lemma contDiffAt_profileComplement {J : BoundaryProfile}
    (hJ : J ∈ regularBoundaryProfiles) : ContDiffAt ℝ ∞ profileComplement J := by
  have hn := realNormalPart_perp (J 0) (J 1) (J 2) hJ.1
  exact contDiffAt_unitPerp
    (ContinuousLinearMap.proj 0 : BoundaryProfile →L[ℝ] Vec).contDiff.contDiffAt
    (ContinuousLinearMap.proj 1 : BoundaryProfile →L[ℝ] Vec).contDiff.contDiffAt
    (contDiffAt_profilePreferred hJ) hJ.1 (normalize_nonzero hJ.2)
    (dot_normalize_zero hn.1) (dot_normalize_zero hn.2)
lemma isOpen_regularBoundaryProfiles : IsOpen regularBoundaryProfiles := by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd : Continuous (fun K : BoundaryProfile => gramDet (K 0) (K 1)) := by
    unfold gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((contDiffAt_profileNormalPart hJ.1).continuousAt.eventually_ne hJ.2)
lemma contDiffAt_profileCoefficients {J : BoundaryProfile}
    (hJ : J ∈ regularBoundaryProfiles) : ContDiffAt ℝ ∞ profileCoefficients J := by
  have hslot (i : Fin 5) : ContDiffAt ℝ ∞ (fun K : BoundaryProfile => K i) J :=
    (ContinuousLinearMap.proj i : BoundaryProfile →L[ℝ] Vec).contDiff.contDiffAt
  have hdot {f g : BoundaryProfile → Vec}
      (hf : ContDiffAt ℝ ∞ f J) (hg : ContDiffAt ℝ ∞ g J) :
      ContDiffAt ℝ ∞ (fun K => f K ⬝ᵥ g K) J :=
    ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (hdot (contDiffAt_profileNormalPart hJ.1)
      (contDiffAt_profileNormalPart hJ.1)).sqrt (dot_self_pos hJ.2).ne'
  · exact hdot (hslot 3) (contDiffAt_profilePreferred hJ)
  · exact hdot (hslot 3) (contDiffAt_profileComplement hJ)
  · exact hdot (hslot 4) (contDiffAt_profileComplement hJ)
lemma contDiffAt_profileGeometry {J : BoundaryProfile}
    (hJ : J ∈ regularBoundaryProfiles) : ContDiffAt ℝ ∞ profileGeometry J :=
  ((contDiffAt_profilePreferred hJ).prodMk (contDiffAt_profileComplement hJ)).prodMk
    (contDiffAt_profileCoefficients hJ)
theorem compact_boundary_profile_stability {K : Set BoundaryProfile}
    (hK : IsCompact K) (hregular : K ⊆ regularBoundaryProfiles) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ J ∈ K, ∀ H : BoundaryProfile,
      ‖H-J‖ < δ → H ∈ regularBoundaryProfiles ∧
        ‖profileGeometry H-profileGeometry J‖ < ε := by
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open
    isOpen_regularBoundaryProfiles hregular
  have hc : ContinuousOn profileGeometry (Metric.cthickening r K) :=
    fun J hJ => (contDiffAt_profileGeometry (hsub hJ)).continuousAt.continuousWithinAt
  have hu := hK.cthickening.uniformContinuousOn_of_continuous hc
  intro ε hε
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro J hJ H hHJ
  have hH : H ∈ Metric.cthickening r K :=
    Metric.thickening_subset_cthickening r K
      (Metric.mem_thickening_iff.mpr ⟨J,hJ,by
        simpa only [dist_eq_norm] using hHJ.trans_le (min_le_left r d)⟩)
  refine ⟨hsub hH,?_⟩
  have hJ' : J ∈ Metric.cthickening r K := Metric.self_subset_cthickening K hJ
  simpa only [dist_eq_norm] using hclose H hH J hJ'
    (by simpa only [dist_eq_norm] using hHJ.trans_le (min_le_right r d))
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame RealModes VelocityFrame
lemma profilePreferred_unit {J : BoundaryProfile} (hJ : J ∈ regularBoundaryProfiles) :
    profilePreferred J ⬝ᵥ profilePreferred J = 1 := normalize_unit hJ.2
lemma profilePreferred_perp {J : BoundaryProfile} (hJ : J ∈ regularBoundaryProfiles) :
    J 0 ⬝ᵥ profilePreferred J = 0 ∧ J 1 ⬝ᵥ profilePreferred J = 0 := by
  have hh := realNormalPart_perp (J 0) (J 1) (J 2) hJ.1
  exact ⟨dot_normalize_zero hh.1,dot_normalize_zero hh.2⟩
lemma profileComplement_unit {J : BoundaryProfile} (hJ : J ∈ regularBoundaryProfiles) :
    profileComplement J ⬝ᵥ profileComplement J = 1 :=
  unitPerp_unit hJ.1 (normalize_nonzero hJ.2)
    (profilePreferred_perp hJ).1 (profilePreferred_perp hJ).2
lemma profileComplement_perp (J : BoundaryProfile) :
    J 0 ⬝ᵥ profileComplement J = 0 ∧ J 1 ⬝ᵥ profileComplement J = 0 ∧
      profilePreferred J ⬝ᵥ profileComplement J = 0 := unitPerp_orthogonal _ _ _
lemma profileComplement_abs_dot {J : BoundaryProfile} (hJ : J ∈ regularBoundaryProfiles)
    {u : Vec} (hu : u ⬝ᵥ u = 1) (hXu : J 0 ⬝ᵥ u = 0) (hYu : J 1 ⬝ᵥ u = 0)
    (hnu : profilePreferred J ⬝ᵥ u = 0) (W : Vec) :
    |W ⬝ᵥ profileComplement J| = |W ⬝ᵥ u| := by
  have hp := profilePreferred_perp hJ
  have hm := profileComplement_perp J
  have hr := plane_coordinates_reconstruct hJ.1 (profilePreferred_unit hJ)
    (profileComplement_unit hJ) hm.2.2 hp.1 hm.1 hp.2 hm.2.1 hXu hYu
  have he : (u ⬝ᵥ profileComplement J) • profileComplement J = u := by
    simpa only [planeLift_apply,VelocityFrame.planeCoordinates,Matrix.cons_val_zero,Matrix.cons_val_one,
      dotProduct_comm u (profilePreferred J),hnu,zero_smul,zero_add] using hr
  have hl := plane_coordinates_length hJ.1 (profilePreferred_unit hJ)
    (profileComplement_unit hJ) hm.2.2 hp.1 hm.1 hp.2 hm.2.1 hXu hYu
  have hs : (u ⬝ᵥ profileComplement J)^2 = 1 := by
    simpa only [dotProduct_comm u (profilePreferred J),hnu,zero_pow (by decide : 2 ≠ 0),
      zero_add,hu] using hl
  have ha : |u ⬝ᵥ profileComplement J| = 1 := by
    nlinarith [sq_abs (u ⬝ᵥ profileComplement J),abs_nonneg (u ⬝ᵥ profileComplement J)]
  calc
    |W ⬝ᵥ profileComplement J| = |u ⬝ᵥ profileComplement J| * |W ⬝ᵥ profileComplement J| := by rw [ha,one_mul]
    _ = |W ⬝ᵥ ((u ⬝ᵥ profileComplement J) • profileComplement J)| := by
      rw [dotProduct_smul,smul_eq_mul,abs_mul]
    _ = |W ⬝ᵥ u| := by rw [he]
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame RealModes VelocityFrame
public def circularBoundaryProfile (X Y C W e₁ e₂ : Vec) (R α β : ℝ) : BoundaryProfile :=
  ![leadingTangent X Y C (R • direction e₁ e₂ α),Y,C,W,
    (R*β) • angularDirection e₁ e₂ α]
lemma circularBoundaryProfile_regular {X Y C W e₁ e₂ : Vec} {R α β : ℝ}
    (hD : gramDet Y C ≠ 0) (hR : R ≠ 0)
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (horth : e₁ ⬝ᵥ e₂ = 0)
    (hY₁ : Y ⬝ᵥ e₁ = 0) (hY₂ : Y ⬝ᵥ e₂ = 0)
    (hC₁ : C ⬝ᵥ e₁ = 0) (hC₂ : C ⬝ᵥ e₂ = 0) :
    circularBoundaryProfile X Y C W e₁ e₂ R α β ∈ regularBoundaryProfiles := by
  have hYV : Y ⬝ᵥ (R • direction e₁ e₂ α) = 0 := by
    simp [direction,dotProduct_smul,dotProduct_add,hY₁,hY₂]
  have hCV : C ⬝ᵥ (R • direction e₁ e₂ α) = 0 := by
    simp [direction,dotProduct_smul,dotProduct_add,hC₁,hC₂]
  have hV : R • direction e₁ e₂ α ≠ 0 := by
    apply smul_ne_zero hR
    intro hh
    have hu := direction_unit h₁ h₂ horth α
    rw [hh] at hu
    norm_num at hu
  exact leading_normal_nondegenerate hD hYV hCV hV
theorem circularBoundaryProfile_coefficients {X Y C W e₁ e₂ : Vec} {R α β : ℝ}
    (hD : gramDet Y C ≠ 0) (hR : R ≠ 0)
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (horth : e₁ ⬝ᵥ e₂ = 0)
    (hY₁ : Y ⬝ᵥ e₁ = 0) (hY₂ : Y ⬝ᵥ e₂ = 0)
    (hC₁ : C ⬝ᵥ e₁ = 0) (hC₂ : C ⬝ᵥ e₂ = 0) :
    |profileCoefficients (circularBoundaryProfile X Y C W e₁ e₂ R α β) 2| =
      |W ⬝ᵥ angularDirection e₁ e₂ α| ∧
    |profileCoefficients (circularBoundaryProfile X Y C W e₁ e₂ R α β) 3| = |R*β| := by
  let J := circularBoundaryProfile X Y C W e₁ e₂ R α β
  have hJ : J ∈ regularBoundaryProfiles :=
    circularBoundaryProfile_regular hD hR h₁ h₂ horth hY₁ hY₂ hC₁ hC₂
  let u := angularDirection e₁ e₂ α
  have hu : u ⬝ᵥ u = 1 := angularDirection_unit h₁ h₂ horth α
  have hy : Y ⬝ᵥ u = 0 := angularDirection_perp hY₁ hY₂ α
  have hc : C ⬝ᵥ u = 0 := angularDirection_perp hC₁ hC₂ α
  have hv : u ⬝ᵥ (R • direction e₁ e₂ α) = 0 := by
    rw [dotProduct_smul,dotProduct_comm u (direction e₁ e₂ α),
      direction_angular_perp h₁ h₂ horth,smul_zero]
  have hx : J 0 ⬝ᵥ u = 0 := by
    rw [dotProduct_comm]
    exact dot_leadingTangent_zero ((dotProduct_comm _ _).trans hy)
      ((dotProduct_comm _ _).trans hc) hv
  have hn : profilePreferred J ⬝ᵥ u = 0 := by
    rw [dotProduct_comm]
    exact angularDirection_normal_perp R α h₁ h₂ horth hY₁ hY₂ hC₁ hC₂
  have hW := profileComplement_abs_dot hJ hu hx hy hn W
  have hA := profileComplement_abs_dot hJ hu hx hy hn ((R*β) • u)
  refine ⟨hW,?_⟩
  change |((R*β) • u) ⬝ᵥ profileComplement J| = |R*β|
  rw [hA,smul_dotProduct,hu,smul_eq_mul,mul_one]
lemma circularBoundaryProfile_turn_iff {X Y C W e₁ e₂ : Vec} {R α β : ℝ}
    (hD : gramDet Y C ≠ 0) (hR : R ≠ 0)
    (h₁ : e₁ ⬝ᵥ e₁ = 1) (h₂ : e₂ ⬝ᵥ e₂ = 1) (horth : e₁ ⬝ᵥ e₂ = 0)
    (hY₁ : Y ⬝ᵥ e₁ = 0) (hY₂ : Y ⬝ᵥ e₂ = 0)
    (hC₁ : C ⬝ᵥ e₁ = 0) (hC₂ : C ⬝ᵥ e₂ = 0) :
    profileCoefficients (circularBoundaryProfile X Y C W e₁ e₂ R α β) 3 = 0 ↔ β = 0 := by
  have h := (circularBoundaryProfile_coefficients (X := X) (W := W) (α := α) (β := β) hD hR h₁ h₂ horth hY₁ hY₂ hC₁ hC₂).2
  rw [← abs_eq_zero, h,abs_eq_zero,mul_eq_zero]
  simp [hR]
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped Matrix BigOperators
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
lemma unit_coordinate_abs_le {m : Vec} (hm : m ⬝ᵥ m = 1) (i : Fin 4) : |m i| ≤ 1 := by
  have hs : m i ^ 2 ≤ m ⬝ᵥ m := by
    simpa only [dotProduct, pow_two] using
      (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
        mul_self_nonneg (m j)) (Finset.mem_univ i))
  rw [hm] at hs
  exact (sq_le_one_iff_abs_le_one _).mp hs
lemma abs_dot_unit_le (W : Vec) {m : Vec} (hm : m ⬝ᵥ m = 1) :
    |W ⬝ᵥ m| ≤ 4 * ‖W‖ := by
  calc
    |W ⬝ᵥ m| ≤ ∑ i : Fin 4, |W i * m i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, |W i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (unit_coordinate_abs_le hm i)
    _ ≤ 4 * ‖W‖ := by
      simpa only [Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
        Pi.sum_norm_apply_le_norm W
theorem first_normal_bound {W m n : Vec} (hn : n ⬝ᵥ n = 1) (hmn : m ⬝ᵥ n = 0) (R d : ℝ) :
    |(W + (R * d) • m) ⬝ᵥ n| ≤ 4 * ‖W‖ := by
  rw [first_normal_derivative_independent hmn]
  exact abs_dot_unit_le W hn
theorem second_normal_error_bound {W m : Vec} (hm : m ⬝ᵥ m = 1) (R d : ℝ) :
    |(W + (R * d) • m) ⬝ᵥ m - R * d| ≤ 4 * ‖W‖ := by
  rw [second_normal_derivative hm]
  simpa only [add_sub_cancel_left] using abs_dot_unit_le W hm
theorem turn_dominates {r R B M T C d E : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hB : M + (T + C + 1) / r < B) (hd : B - M ≤ d) (hE : |E| ≤ C) :
    T + 1 < R * d + E := by
  have hdiv : (T + C + 1) / r < B - M := by linarith
  have hprod : T + C + 1 < r * (B - M) := by
    have hh := (div_lt_iff₀ hr).mp hdiv
    nlinarith
  have hBM : 0 < B - M := by nlinarith
  have hdpos : 0 < d := lt_of_lt_of_le hBM hd
  have hscale : r * d ≤ R * d := mul_le_mul_of_nonneg_right hR hdpos.le
  have hbase : r * (B - M) ≤ r * d := mul_le_mul_of_nonneg_left hd hr.le
  have hElow : -C ≤ E := (abs_le.mp hE).1
  linarith
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def spatialError (Q : E → Vec) (R : E → ℝ) (e₁ e₂ : E → Vec)
    (α : E → ℝ) (x v : E) : Vec :=
  fderiv ℝ Q x v + (fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x) +
    R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)
theorem circular_velocity_derivative {Q : E → Vec} {R : E → ℝ}
    {e₁ e₂ : E → Vec} {α : E → ℝ} {x : E}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x) (v : E) :
    fderiv ℝ (fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v =
      spatialError Q R e₁ e₂ α x v +
        (R x * fderiv ℝ α x v) • angularDirection (e₁ x) (e₂ x) (α x) := by
  have hd := hQ.hasFDerivAt.add (hR.hasFDerivAt.smul
    ((hα.hasFDerivAt.cos.smul h₁.hasFDerivAt).add
      (hα.hasFDerivAt.sin.smul h₂.hasFDerivAt)))
  change HasFDerivAt (fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)) _ x at hd
  rw [hd.fderiv]
  ext i
  simp only [spatialError, direction, angularDirection, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', smul_eq_mul,
    neg_mul]
  ring
lemma norm_direction_le (e₁ e₂ : Vec) (α : ℝ) :
    ‖direction e₁ e₂ α‖ ≤ ‖e₁‖ + ‖e₂‖ := by
  calc
    ‖direction e₁ e₂ α‖ ≤ ‖Real.cos α • e₁‖ + ‖Real.sin α • e₂‖ := norm_add_le _ _
    _ ≤ ‖e₁‖ + ‖e₂‖ := add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one α))
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one α))
theorem spatialError_bound (Q : E → Vec) (R : E → ℝ) (e₁ e₂ : E → Vec)
    (α : E → ℝ) (x v : E) :
    ‖spatialError Q R e₁ e₂ α x v‖ ≤
      ‖fderiv ℝ Q x v‖ + |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
        |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖) := by
  unfold spatialError
  calc
    ‖fderiv ℝ Q x v + (fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x) +
        R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)‖
      ≤ ‖fderiv ℝ Q x v‖ + ‖(fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x)‖ +
        ‖R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ ‖fderiv ℝ Q x v‖ + |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
        |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (norm_direction_le _ _ _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (norm_direction_le _ _ _) (abs_nonneg _))
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def frozenError (Q : E → Vec) (R : E → ℝ) (e₁ e₂ : E → Vec) (d : E)
    (z : E × ℝ) : Vec :=
  fderiv ℝ Q z.1 d + (fderiv ℝ R z.1 d) • direction (e₁ z.1) (e₂ z.1) z.2 +
    R z.1 • (Real.cos z.2 • fderiv ℝ e₁ z.1 d + Real.sin z.2 • fderiv ℝ e₂ z.1 d)
public def frozenNormal (X Y C : E → Vec) (R : E → ℝ) (e₁ e₂ : E → Vec)
    (z : E × ℝ) : Vec :=
  normalize (leadingNormal (X z.1) (Y z.1) (C z.1)
    (R z.1 • direction (e₁ z.1) (e₂ z.1) z.2))
public def frozenSize (X Y C : E → Vec) (R : E → ℝ) (e₁ e₂ : E → Vec)
    (z : E × ℝ) : ℝ :=
  normalSize (X z.1) (Y z.1) (C z.1) (R z.1 • direction (e₁ z.1) (e₂ z.1) z.2)
public def frozenFirst (Q X Y C : E → Vec) (R : E → ℝ) (e₁ e₂ : E → Vec) (d : E)
    (z : E × ℝ) : ℝ := frozenError Q R e₁ e₂ d z ⬝ᵥ frozenNormal X Y C R e₁ e₂ z
lemma frozenError_smoothOn {Q e₁ e₂ : E → Vec} {R : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hQ : ContDiffOn ℝ ∞ Q U) (hR : ContDiffOn ℝ ∞ R U)
    (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U) (d : E) :
    ContDiffOn ℝ ∞ (frozenError Q R e₁ e₂ d) (U ×ˢ univ) := by
  have hDQ : ContDiffOn ℝ ∞ (fun z : E × ℝ => fderiv ℝ Q z.1 d) (U ×ˢ univ) :=
    ((hQ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz => hz.1)
  have hDR : ContDiffOn ℝ ∞ (fun z : E × ℝ => fderiv ℝ R z.1 d) (U ×ˢ univ) :=
    ((hR.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz => hz.1)
  have hD₁ : ContDiffOn ℝ ∞ (fun z : E × ℝ => fderiv ℝ e₁ z.1 d) (U ×ˢ univ) :=
    ((h₁.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz => hz.1)
  have hD₂ : ContDiffOn ℝ ∞ (fun z : E × ℝ => fderiv ℝ e₂ z.1 d) (U ×ˢ univ) :=
    ((h₂.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz => hz.1)
  exact (hDQ.add (hDR.smul
    ((contDiffOn_snd.cos.smul (h₁.comp contDiffOn_fst (fun z hz => hz.1))).add
      (contDiffOn_snd.sin.smul (h₂.comp contDiffOn_fst (fun z hz => hz.1)))))).add
    ((hR.comp contDiffOn_fst (fun z hz => hz.1)).smul
      ((contDiffOn_snd.cos.smul hD₁).add (contDiffOn_snd.sin.smul hD₂)))
theorem frozen_normals_smoothOn {X Y C e₁ e₂ : E → Vec} {R : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hC : ContDiffOn ℝ ∞ C U) (hR : ContDiffOn ℝ ∞ R U)
    (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hframe : ∀ x ∈ U, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hR0 : ∀ x ∈ U, R x ≠ 0) :
    ContDiffOn ℝ ∞ (frozenNormal X Y C R e₁ e₂) (U ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (frozenSize X Y C R e₁ e₂) (U ×ˢ univ) := by
  let V : E × ℝ → Vec := fun z => R z.1 • direction (e₁ z.1) (e₂ z.1) z.2
  have hV : ContDiffOn ℝ ∞ V (U ×ˢ univ) :=
    (hR.comp contDiffOn_fst (fun z hz => hz.1)).smul
      ((contDiffOn_snd.cos.smul (h₁.comp contDiffOn_fst (fun z hz => hz.1))).add
        (contDiffOn_snd.sin.smul (h₂.comp contDiffOn_fst (fun z hz => hz.1))))
  have hVY (z : E × ℝ) (hz : z ∈ U ×ˢ (univ : Set ℝ)) : Y z.1 ⬝ᵥ V z = 0 := by
    have hf := hframe z.1 hz.1
    simp [V, direction, dotProduct_add, dotProduct_smul, hf.2.2.2.1, hf.2.2.2.2.2.1]
  have hVC (z : E × ℝ) (hz : z ∈ U ×ˢ (univ : Set ℝ)) : C z.1 ⬝ᵥ V z = 0 := by
    have hf := hframe z.1 hz.1
    simp [V, direction, dotProduct_add, dotProduct_smul, hf.2.2.2.2.1, hf.2.2.2.2.2.2]
  have hV0 (z : E × ℝ) (hz : z ∈ U ×ˢ (univ : Set ℝ)) : V z ≠ 0 := by
    apply smul_ne_zero (hR0 z.1 hz.1)
    have hf := hframe z.1 hz.1
    intro he
    have hu := direction_unit hf.1 hf.2.1 hf.2.2.1 z.2
    rw [he] at hu
    norm_num at hu
  have hN := leadingNormal_smoothOn (hU.prod isOpen_univ)
    (hX.comp contDiffOn_fst (fun z hz => hz.1))
    (hY.comp contDiffOn_fst (fun z hz => hz.1))
    (hC.comp contDiffOn_fst (fun z hz => hz.1)) hV
    (fun z hz => hD z.1 hz.1) hVY hVC hV0
  have hN0 (z : E × ℝ) (hz : z ∈ U ×ˢ (univ : Set ℝ)) :
      leadingNormal (X z.1) (Y z.1) (C z.1) (V z) ≠ 0 :=
    (leading_normal_nondegenerate (hD z.1 hz.1) (hVY z hz) (hVC z hz) (hV0 z hz)).2
  constructor
  · intro z hz
    exact (normalize_smoothAt (hN.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hN0 z hz)).contDiffWithinAt
  · exact (dot_smoothOn hN hN).sqrt (fun z hz => (dot_self_pos (hN0 z hz)).ne')
theorem frozen_coefficients_smoothOn {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hQ : ContDiffOn ℝ ∞ Q U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hC : ContDiffOn ℝ ∞ C U) (hR : ContDiffOn ℝ ∞ R U)
    (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hframe : ∀ x ∈ U, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hR0 : ∀ x ∈ U, R x ≠ 0) (d : E) :
    ContDiffOn ℝ ∞ (frozenFirst Q X Y C R e₁ e₂ d) (U ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (frozenSize X Y C R e₁ e₂) (U ×ˢ univ) := by
  obtain ⟨hN, hS⟩ := frozen_normals_smoothOn hU hX hY hC hR h₁ h₂ hD hframe hR0
  exact ⟨dot_smoothOn (frozenError_smoothOn hU hQ hR h₁ h₂ d) hN, hS⟩
theorem actual_first_eq_frozen {Q X Y C e₁ e₂ : E → Vec} {R α : E → ℝ} {x d : E}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x)
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0) :
    fderiv ℝ (fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)) x d ⬝ᵥ
        frozenNormal X Y C R e₁ e₂ (x, α x) =
      frozenFirst Q X Y C R e₁ e₂ d (x, α x) := by
  rw [circular_velocity_derivative hQ hR h₁ h₂ hα]
  exact first_normal_derivative_independent
    (angularDirection_normal_perp (R x) (α x) hframe.1 hframe.2.1 hframe.2.2.1
      hframe.2.2.2.1 hframe.2.2.2.2.2.1 hframe.2.2.2.2.1 hframe.2.2.2.2.2.2) _ _
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_spatialError_bound {Q : E → Vec} {R : E → ℝ} {e₁ e₂ : E → Vec}
    (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂)
    {K : Set E} (hK : IsCompact K) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : E → ℝ) x, x ∈ K →
      ‖spatialError Q R e₁ e₂ α x v‖ ≤ C := by
  have hDQ : Continuous (fun x => fderiv ℝ Q x v) :=
    ((hQ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hDR : Continuous (fun x => fderiv ℝ R x v) :=
    ((hR.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hD₁ : Continuous (fun x => fderiv ℝ e₁ x v) :=
    ((h₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hD₂ : Continuous (fun x => fderiv ℝ e₂ x v) :=
    ((h₂.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  let L : E → ℝ := fun x => ‖fderiv ℝ Q x v‖ +
    |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
      |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖)
  have hL : Continuous L :=
    (hDQ.norm.add (hDR.abs.mul (h₁.continuous.norm.add h₂.continuous.norm))).add
      (hR.continuous.abs.mul (hD₁.norm.add hD₂.norm))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun α x hx => ?_⟩
  exact (spatialError_bound Q R e₁ e₂ α x v).trans
    ((le_abs_self (L x)).trans ((hC x hx).trans (le_max_right _ _)))
theorem compact_spatialError_bound_on {Q : E → Vec} {R : E → ℝ} {e₁ e₂ : E → Vec}
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hR : ContDiffOn ℝ ∞ R U)
    (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : E → ℝ) x, x ∈ K →
      ‖spatialError Q R e₁ e₂ α x v‖ ≤ C := by
  have hDQ : ContinuousOn (fun x => fderiv ℝ Q x v) U :=
    ((hQ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hDR : ContinuousOn (fun x => fderiv ℝ R x v) U :=
    ((hR.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hD₁ : ContinuousOn (fun x => fderiv ℝ e₁ x v) U :=
    ((h₁.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hD₂ : ContinuousOn (fun x => fderiv ℝ e₂ x v) U :=
    ((h₂.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  let L : E → ℝ := fun x => ‖fderiv ℝ Q x v‖ +
    |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
      |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖)
  have hL : ContinuousOn L U :=
    (hDQ.norm.add (hDR.abs.mul (h₁.continuousOn.norm.add h₂.continuousOn.norm))).add
      (hR.continuousOn.abs.mul (hD₁.norm.add hD₂.norm))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hL.mono hKU)
  refine ⟨max 0 C, le_max_left _ _, fun α x hx => ?_⟩
  exact (spatialError_bound Q R e₁ e₂ α x v).trans
    ((le_abs_self (L x)).trans ((hC x hx).trans (le_max_right _ _)))
theorem circular_first_normal_bound {Q : E → Vec} {R : E → ℝ}
    {e₁ e₂ : E → Vec} {α : E → ℝ} {x v : E} {n : Vec}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x) (hn : n ⬝ᵥ n = 1)
    (horth : angularDirection (e₁ x) (e₂ x) (α x) ⬝ᵥ n = 0) :
    |fderiv ℝ (fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ n| ≤
      4 * ‖spatialError Q R e₁ e₂ α x v‖ := by
  rw [circular_velocity_derivative hQ hR h₁ h₂ hα]
  exact first_normal_bound hn horth _ _
theorem circular_second_normal_bound {Q : E → Vec} {R : E → ℝ}
    {e₁ e₂ : E → Vec} {α : E → ℝ} {x v : E}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x)
    (hunit : angularDirection (e₁ x) (e₂ x) (α x) ⬝ᵥ
      angularDirection (e₁ x) (e₂ x) (α x) = 1) :
    |fderiv ℝ (fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ
      angularDirection (e₁ x) (e₂ x) (α x) - R x * fderiv ℝ α x v| ≤
      4 * ‖spatialError Q R e₁ e₂ α x v‖ := by
  rw [circular_velocity_derivative hQ hR h₁ h₂ hα]
  exact second_normal_error_bound hunit _ _
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem circular_turn_dominates {Q : E → Vec} {R : E → ℝ}
    {e₁ e₂ : E → Vec} {α : E → ℝ} {x v : E} {r C T : ℝ}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x)
    (hunit : angularDirection (e₁ x) (e₂ x) (α x) ⬝ᵥ
      angularDirection (e₁ x) (e₂ x) (α x) = 1)
    (hr : 0 < r) (hRx : r ≤ R x) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hbound : ‖spatialError Q R e₁ e₂ α x v‖ ≤ C)
    (hlarge : (T + 4 * C + 1) / r < fderiv ℝ α x v) :
    T + 1 < fderiv ℝ (fun y => Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ
      angularDirection (e₁ x) (e₂ x) (α x) := by
  have herr := circular_second_normal_bound (v := v) hQ hR h₁ h₂ hα hunit
  have hE := abs_le.mp (herr.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 4)))
  have hprod : T + 4 * C + 1 < r * fderiv ℝ α x v := by
    have hd := (div_lt_iff₀ hr).mp hlarge
    nlinarith
  have hdpos : 0 < fderiv ℝ α x v := by
    have hpos : 0 < (T + 4 * C + 1) / r := div_pos (by linarith) hr
    exact hpos.trans hlarge
  have hscale := mul_le_mul_of_nonneg_right hRx hdpos.le
  linarith [hE.1]
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame RealModes VelocityFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def circularSpatialProfile (Q X Y C : E → Vec) (R : E → ℝ)
    (e₁ e₂ : E → Vec) (α : E → ℝ) (β : ℝ) (x d : E) : BoundaryProfile :=
  circularBoundaryProfile (X x) (Y x) (C x)
    (fderiv ℝ (fun y => Q y+R y • direction (e₁ y) (e₂ y) (α y)) x d)
    (e₁ x) (e₂ x) (R x) (α x) β
lemma circularSpatialProfile_size (Q X Y C : E → Vec) (R : E → ℝ)
    (e₁ e₂ : E → Vec) (α : E → ℝ) (β : ℝ) (x d : E) :
    profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 0 =
      frozenSize X Y C R e₁ e₂ (x,α x) := rfl
lemma circularSpatialProfile_first {Q X Y C e₁ e₂ : E → Vec} {R α : E → ℝ}
    {x d : E} (β : ℝ) (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x)
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0) :
    profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 1 =
      frozenFirst Q X Y C R e₁ e₂ d (x,α x) :=
  actual_first_eq_frozen hQ hR h₁ h₂ hα hframe
theorem circularSpatialProfile_mixed_dominates {Q X Y C e₁ e₂ : E → Vec}
    {R α : E → ℝ} {x d : E} (β : ℝ) {r B T : ℝ}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α x)
    (hD : gramDet (Y x) (C x) ≠ 0)
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hr : 0 < r) (hRx : r ≤ R x) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hbound : ‖spatialError Q R e₁ e₂ α x d‖ ≤ B)
    (hlarge : (T+4*B+1)/r < fderiv ℝ α x d) :
    T+1 < |profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 2| := by
  have hunit := angularDirection_unit hframe.1 hframe.2.1 hframe.2.2.1 (α x)
  have hdom := circular_turn_dominates hQ hR h₁ h₂ hα hunit hr hRx hB hT hbound hlarge
  have he := (circularBoundaryProfile_coefficients (X := X x)
    (W := fderiv ℝ (fun y => Q y+R y • direction (e₁ y) (e₂ y) (α y)) x d)
    (α := α x) (β := β) hD (hr.trans_le hRx).ne'
    hframe.1 hframe.2.1 hframe.2.2.1 hframe.2.2.2.1 hframe.2.2.2.2.2.1
    hframe.2.2.2.2.1 hframe.2.2.2.2.2.2).1
  change T+1 < |profileCoefficients
    (circularBoundaryProfile (X x) (Y x) (C x) _ (e₁ x) (e₂ x) (R x) (α x) β) 2|
  rw [he]
  exact hdom.trans_le (le_abs_self _)
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma frozenSize_pos {X Y C e₁ e₂ : E → Vec} {R : E → ℝ} {x : E}
    (hD : gramDet (Y x) (C x) ≠ 0) (hR : R x ≠ 0)
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (α : ℝ) : 0 < frozenSize X Y C R e₁ e₂ (x,α) := by
  apply normalSize_positive hD
  · simp [direction,dotProduct_smul,dotProduct_add,hframe.2.2.2.1,hframe.2.2.2.2.2.1]
  · simp [direction,dotProduct_smul,dotProduct_add,hframe.2.2.2.2.1,hframe.2.2.2.2.2.2]
  · apply smul_ne_zero hR
    intro he
    have hh := direction_unit hframe.1 hframe.2.1 hframe.2.2.1 α
    rw [he] at hh
    norm_num at hh
theorem compact_frozen_coefficient_bounds {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hC : ContDiffOn ℝ ∞ C U)
    (hR : ContDiffOn ℝ ∞ R U) (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hframe : ∀ x ∈ U, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (hR0 : ∀ x ∈ U, R x ≠ 0) (d : E) :
    ∃ sLo sHi B : ℝ, 0 < sLo ∧ 0 < sHi ∧ 0 ≤ B ∧ ∀ x ∈ K, ∀ α : ℝ,
      sLo ≤ frozenSize X Y C R e₁ e₂ (x,α) ∧
      frozenSize X Y C R e₁ e₂ (x,α) ≤ sHi ∧
      |frozenFirst Q X Y C R e₁ e₂ d (x,α)| ≤ B := by
  obtain ⟨hfirst,hsize⟩ := frozen_coefficients_smoothOn hU hQ hX hY hC hR h₁ h₂ hD hframe hR0 d
  let Z : Set (E × ℝ) := K ×ˢ Icc (-Real.pi) Real.pi
  have hZ : IsCompact Z := hK.prod isCompact_Icc
  have hZU : Z ⊆ U ×ˢ univ := fun z hz => ⟨hKU hz.1,mem_univ _⟩
  have hs : ContinuousOn (frozenSize X Y C R e₁ e₂) Z := hsize.continuousOn.mono hZU
  have hf : ContinuousOn (frozenFirst Q X Y C R e₁ e₂ d) Z := hfirst.continuousOn.mono hZU
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1,1,0,zero_lt_one,zero_lt_one,le_rfl,?_⟩
    simp [hempty]
  have hZne : Z.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨(x,0),hx,by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨z,hz,hmin⟩ := hZ.exists_isMinOn hZne hs
  obtain ⟨S,hS⟩ := hZ.exists_bound_of_continuousOn hs
  obtain ⟨B,hB⟩ := hZ.exists_bound_of_continuousOn hf
  refine ⟨frozenSize X Y C R e₁ e₂ z,max 1 S,max 0 B,
    frozenSize_pos (hD z.1 (hKU hz.1)) (hR0 z.1 (hKU hz.1)) (hframe z.1 (hKU hz.1)) z.2,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),le_max_left _ _,?_⟩
  intro x hx α
  let θ := (α : Real.Angle).toReal
  have hθ : θ ∈ Icc (-Real.pi) Real.pi :=
    ⟨(Real.Angle.toReal_mem_Ioc (α : Real.Angle)).1.le,(Real.Angle.toReal_mem_Ioc (α : Real.Angle)).2⟩
  have hcos : Real.cos θ = Real.cos α := (Real.Angle.cos_toReal _).trans (Real.Angle.cos_coe _)
  have hsin : Real.sin θ = Real.sin α := (Real.Angle.sin_toReal _).trans (Real.Angle.sin_coe _)
  have hsizeEq : frozenSize X Y C R e₁ e₂ (x,θ) = frozenSize X Y C R e₁ e₂ (x,α) := by
    simp only [frozenSize,direction,hcos,hsin]
  have hfirstEq : frozenFirst Q X Y C R e₁ e₂ d (x,θ) =
      frozenFirst Q X Y C R e₁ e₂ d (x,α) := by
    simp only [frozenFirst,frozenError,frozenNormal,direction,hcos,hsin]
  have hxθ : (x,θ) ∈ Z := ⟨hx,hθ⟩
  rw [← hsizeEq,← hfirstEq]
  exact ⟨hmin hxθ,(le_abs_self _).trans ((hS _ hxθ).trans (le_max_right _ _)),
    (hB _ hxθ).trans (le_max_right _ _)⟩
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_circular_profile_threshold {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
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
      ∀ (α : E → ℝ) x, x ∈ K → DifferentiableAt ℝ α x → ∀ β : ℝ,
        circularSpatialProfile Q X Y C R e₁ e₂ α β x d ∈ regularBoundaryProfiles ∧
        sLo ≤ profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 0 ∧
        profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 0 ≤ sHi ∧
        |profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 1| ≤ D ∧
        (Λ < fderiv ℝ α x d →
          H+2 < |profileCoefficients (circularSpatialProfile Q X Y C R e₁ e₂ α β x d) 2|) := by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hcoef⟩ := compact_frozen_coefficient_bounds
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe (fun x hx => (hRpos x hx).ne') d
  obtain ⟨B,hB,herror⟩ := compact_spatialError_bound_on hU hK hKU hQ hR h₁ h₂ d
  have hrcont : ContinuousOn R K := hR.continuousOn.mono hKU
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,fun H _ => ⟨1,zero_lt_one,?_⟩⟩
    simp [hE]
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne hrcont
  have hr : 0 < R p := hRpos p (hKU hp)
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,fun H hH =>
    ⟨(H+1+4*B+1)/(R p),div_pos (by positivity) hr,?_⟩⟩
  intro α x hx hα β
  have hxU := hKU hx
  have hf := hframe x hxU
  have hQx := (hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hRx := (hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h1x := (h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h2x := (h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hreg : circularSpatialProfile Q X Y C R e₁ e₂ α β x d ∈ regularBoundaryProfiles :=
    circularBoundaryProfile_regular (hD x hxU) (hRpos x hxU).ne'
      hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
  refine ⟨hreg,?_,?_,?_,?_⟩
  · exact (hcoef x hx (α x)).1
  · exact (hcoef x hx (α x)).2.1
  · rw [circularSpatialProfile_first β hQx hRx h1x h2x hα hf]
    exact (hcoef x hx (α x)).2.2
  · intro hlarge
    have hh := circularSpatialProfile_mixed_dominates (X := X) (Y := Y) (C := C) β hQx hRx h1x h2x hα
      (hD x hxU) hf hr (hmin hx) hB (by linarith : 0 ≤ H+1) (herror α x hx) hlarge
    linarith
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def circularFamilyProfile (Q X Y C : E → Vec) (R : E → ℝ)
    (e₁ e₂ : E → Vec) (α : E × ℝ → ℝ) (d : E) (z : E × ℝ) : BoundaryProfile :=
  circularBoundaryProfile (X z.1) (Y z.1) (C z.1)
    (fderiv ℝ (fun w : E × ℝ => Q w.1 + R w.1 • direction (e₁ w.1) (e₂ w.1) (α w)) z (d,0))
    (e₁ z.1) (e₂ z.1) (R z.1) (α z) (fderiv ℝ α z (0,1))
lemma fderiv_slice_first {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {x : E} {t : ℝ} (hf : DifferentiableAt ℝ f (x,t)) (d : E) :
    fderiv ℝ (fun y => f (y,t)) x d = fderiv ℝ f (x,t) (d,0) := by
  have hslice : HasFDerivAt (fun y : E => (y,t))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact congrArg (fun L : E →L[ℝ] F => L d) (hf.hasFDerivAt.comp x hslice).fderiv
lemma circularFamilyProfile_spatial {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
    {α : E × ℝ → ℝ} {x : E} {t : ℝ}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α (x,t)) (d : E) :
    circularFamilyProfile Q X Y C R e₁ e₂ α d (x,t) =
      circularSpatialProfile Q X Y C R e₁ e₂ (fun y => α (y,t))
        (fderiv ℝ α (x,t) (0,1)) x d := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (x,t))
  have hd := (hQ.hasFDerivAt.comp (x,t) hf).add ((hR.hasFDerivAt.comp (x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (x,t) hf))))
  change HasFDerivAt (fun w : E × ℝ =>
    Q w.1 + R w.1 • direction (e₁ w.1) (e₂ w.1) (α w)) _ (x,t) at hd
  unfold circularFamilyProfile circularSpatialProfile
  rw [fderiv_slice_first hd.differentiableAt]
lemma circularFamilyProfile_smoothOn {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
    {U : Set E} {α : E × ℝ → ℝ} (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hC : ContDiffOn ℝ ∞ C U)
    (hR : ContDiffOn ℝ ∞ R U) (h₁ : ContDiffOn ℝ ∞ e₁ U) (h₂ : ContDiffOn ℝ ∞ e₂ U)
    (hα : ContDiffOn ℝ ∞ α (U ×ˢ univ))
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0) (d : E) :
    ContDiffOn ℝ ∞ (circularFamilyProfile Q X Y C R e₁ e₂ α d) (U ×ˢ univ) := by
  have hX' : ContDiffOn ℝ ∞ (fun z : E × ℝ => X z.1) (U ×ˢ univ) := hX.comp contDiffOn_fst (fun z hz => hz.1)
  have hY' : ContDiffOn ℝ ∞ (fun z : E × ℝ => Y z.1) (U ×ˢ univ) := hY.comp contDiffOn_fst (fun z hz => hz.1)
  have hC' : ContDiffOn ℝ ∞ (fun z : E × ℝ => C z.1) (U ×ˢ univ) := hC.comp contDiffOn_fst (fun z hz => hz.1)
  have hR' : ContDiffOn ℝ ∞ (fun z : E × ℝ => R z.1) (U ×ˢ univ) := hR.comp contDiffOn_fst (fun z hz => hz.1)
  have h1' : ContDiffOn ℝ ∞ (fun z : E × ℝ => e₁ z.1) (U ×ˢ univ) := h₁.comp contDiffOn_fst (fun z hz => hz.1)
  have h2' : ContDiffOn ℝ ∞ (fun z : E × ℝ => e₂ z.1) (U ×ˢ univ) := h₂.comp contDiffOn_fst (fun z hz => hz.1)
  have hV : ContDiffOn ℝ ∞ (fun z : E × ℝ =>
      R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) (U ×ˢ univ) :=
    hR'.smul ((hα.cos.smul h1').add (hα.sin.smul h2'))
  have hW := ((hQ.comp contDiffOn_fst (fun z hz => hz.1)).add hV).fderiv_of_isOpen
    (hU.prod isOpen_univ) (m := ∞) (by simp)
  have hβ := hα.fderiv_of_isOpen (hU.prod isOpen_univ) (m := ∞) (by simp)
  have hn : ContDiffOn ℝ ∞ (fun z : E × ℝ => realNormalPart (Y z.1) (C z.1) (X z.1))
      (U ×ˢ univ) := by
    intro z hz
    exact (contDiffAt_realNormalPart
      (hY'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hC'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hX'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz)) (hD z.1 hz.1)).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hX'.sub hn).add hV
  · exact hY'
  · exact hC'
  · exact hW.clm_apply contDiffOn_const
  · exact (hR'.mul (hβ.clm_apply contDiffOn_const)).smul
      (((hα.sin.neg).smul h1').add (hα.cos.smul h2'))
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_circular_family_threshold {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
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
      ∀ α : E × ℝ → ℝ, ContDiffOn ℝ ∞ α (U ×ˢ univ) →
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
  intro α hα x hx t
  have hxU := hKU hx
  have hαat : DifferentiableAt ℝ α (x,t) :=
    (hα.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (x,t) ∈ U ×ˢ univ from ⟨hxU,mem_univ t⟩))).differentiableAt (by simp)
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
lemma circularFamilyProfile_turn_iff (Q X Y C e₁ e₂ : E → Vec) (R : E → ℝ)
    (α : E × ℝ → ℝ) (d x : E) (t : ℝ)
    (hD : gramDet (Y x) (C x) ≠ 0) (hR : R x ≠ 0)
    (hf : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0) :
    profileCoefficients (circularFamilyProfile Q X Y C R e₁ e₂ α d (x,t)) 3 = 0 ↔
      fderiv ℝ α (x,t) (0,1) = 0 := by
  exact circularBoundaryProfile_turn_iff hD hR hf.1 hf.2.1 hf.2.2.1
    hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open NormalFrame VelocityFrame RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma circularFamilyProfile_frozen_coefficients {Q X Y C e₁ e₂ : E → Vec} {R : E → ℝ}
    {α : E × ℝ → ℝ} {x : E} {t : ℝ}
    (hQ : DifferentiableAt ℝ Q x) (hR : DifferentiableAt ℝ R x)
    (h₁ : DifferentiableAt ℝ e₁ x) (h₂ : DifferentiableAt ℝ e₂ x)
    (hα : DifferentiableAt ℝ α (x,t))
    (hframe : e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
      Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧ Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0)
    (d : E) :
    profileCoefficients (circularFamilyProfile Q X Y C R e₁ e₂ α d (x,t)) 0 =
      frozenSize X Y C R e₁ e₂ (x,α (x,t)) ∧
    profileCoefficients (circularFamilyProfile Q X Y C R e₁ e₂ α d (x,t)) 1 =
      frozenFirst Q X Y C R e₁ e₂ d (x,α (x,t)) := by
  rw [circularFamilyProfile_spatial hQ hR h₁ h₂ hα d]
  refine ⟨rfl,?_⟩
  exact circularSpatialProfile_first _ hQ hR h₁ h₂
    (hα.comp x (differentiableAt_id.prodMk (differentiableAt_const t))) hframe
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame PhaseGeometry
public def inducedCoordinateMetric (F : RField 4) (p : Base) : PhaseMean.Tensor :=
  ![realMetric F dx dx p,realMetric F dx dy p,realMetric F dy dy p]
lemma inducedCoordinateMetric_smooth {F : RField 4} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (inducedCoordinateMetric F) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact real_dot_smooth (contDiff_real_coordDeriv hF dx) (contDiff_real_coordDeriv hF dx)
  · exact real_dot_smooth (contDiff_real_coordDeriv hF dx) (contDiff_real_coordDeriv hF dy)
  · exact real_dot_smooth (contDiff_real_coordDeriv hF dy) (contDiff_real_coordDeriv hF dy)
lemma inducedCoordinateMetric_derivative {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v : Base) (i : Fin 3) :
    fderiv ℝ (inducedCoordinateMetric F) p v i =
      coordDeriv v (fun q => inducedCoordinateMetric F q i) p := by
  have he := congrArg (fun L : Base →L[ℝ] ℝ => L v)
    (fderiv_apply ((inducedCoordinateMetric_smooth hF).differentiable (by simp) p) i)
  exact he.symm
lemma induced_connection_yy {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base) :
    metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p) 2 =
      (((coordDeriv dy F p ⬝ᵥ coordDeriv dy F p) *
          (coordDeriv dx F p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p) -
        (coordDeriv dx F p ⬝ᵥ coordDeriv dy F p) *
          (coordDeriv dy F p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p)) /
          gramDet (coordDeriv dx F p) (coordDeriv dy F p),
       ((coordDeriv dx F p ⬝ᵥ coordDeriv dx F p) *
          (coordDeriv dy F p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p) -
        (coordDeriv dx F p ⬝ᵥ coordDeriv dy F p) *
          (coordDeriv dx F p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p)) /
          gramDet (coordDeriv dx F p) (coordDeriv dy F p)) := by
  have ha : coordDeriv dy (realMetric F dx dy) p - coordDeriv dx (realMetric F dy dy) p/2 =
      coordDeriv dx F p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p := by
    simp only [realMetric_partial hF,real_second_coordDeriv_comm hF p dy dx]
    rw [dotProduct_comm (coordDeriv dy F p) (coordDeriv dx (coordDeriv dy F) p)]
    ring
  have hb : coordDeriv dy (realMetric F dy dy) p/2 =
      coordDeriv dy F p ⬝ᵥ coordDeriv dy (coordDeriv dy F) p := by
    rw [realMetric_partial hF,dotProduct_comm (coordDeriv dy (coordDeriv dy F) p)]
    ring
  simp only [metricConnectionAt,Matrix.cons_val_two,inducedCoordinateMetric_derivative hF]
  change ((realMetric F dy dy p *
      (coordDeriv dy (realMetric F dx dy) p - coordDeriv dx (realMetric F dy dy) p/2) -
      realMetric F dx dy p * (coordDeriv dy (realMetric F dy dy) p/2)) / _,
    (realMetric F dx dx p * (coordDeriv dy (realMetric F dy dy) p/2) -
      realMetric F dx dy p *
      (coordDeriv dy (realMetric F dx dy) p - coordDeriv dx (realMetric F dy dy) p/2)) / _) = _
  rw [ha,hb]
  rfl
lemma acceleration_connection_decomposition {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base) :
    let Gamma := metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p) 2
    coordDeriv dy (coordDeriv dy F) p = Gamma.1 • coordDeriv dx F p +
      Gamma.2 • coordDeriv dy F p + realSecondForm F dy dy p := by
  dsimp only
  rw [induced_connection_yy hF p]
  unfold realSecondForm realNormalPart
  abel
lemma negative_acceleration_of_positive_hessian {F : RField 4}
    (hF : ContDiff ℝ ∞ F) (p : Base)
    (hpos : 0 < coordinateMetricHessian (inducedCoordinateMetric F) (Prod.fst : Base → ℝ) p dy dy) :
    ∃ μ ν : ℝ, μ < 0 ∧ coordDeriv dy (coordDeriv dy F) p =
      μ • coordDeriv dx F p + ν • coordDeriv dy F p + realSecondForm F dy dy p := by
  let Gamma := metricConnectionAt (inducedCoordinateMetric F p,fderiv ℝ (inducedCoordinateMetric F) p) 2
  refine ⟨Gamma.1,Gamma.2,?_,acceleration_connection_decomposition hF p⟩
  rw [coordinateMetricHessian_fst_dy] at hpos
  exact neg_pos.mp hpos
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
lemma no_opposite_ray_of_normalized {B n : Vec} (hB : B ≠ 0)
    (hn : n ⬝ᵥ n = 1) (hanti : normalize B ≠ -n) :
    ∀ r : ℝ, 0 < r → n ≠ -r • B := by
  intro r hr he
  have hp := dot_self_pos hB
  have hs : Real.sqrt (B ⬝ᵥ B) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : r ^ 2 * (B ⬝ᵥ B) = 1 := by
    rw [he] at hn
    simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_mul_neg,
      ← mul_assoc, ← pow_two, neg_sq] using hn
  have hroot : (r * Real.sqrt (B ⬝ᵥ B)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt hp.le, hsq]
  have hpos : 0 < r * Real.sqrt (B ⬝ᵥ B) := mul_pos hr (Real.sqrt_pos.mpr hp)
  have heq : r * Real.sqrt (B ⬝ᵥ B) = 1 := by nlinarith
  have hr' : r = (Real.sqrt (B ⬝ᵥ B))⁻¹ := by
    apply mul_right_cancel₀ hs
    rw [heq, inv_mul_cancel₀ hs]
  apply hanti
  rw [he, neg_smul, neg_neg, hr']
  rfl
lemma projected_second_form {X Y B C : Vec} {a b : ℝ}
    (hD : gramDet Y C ≠ 0) (hC : C = a • X + b • Y + B) :
    realNormalPart Y C B = -a • realNormalPart Y C X := by
  have hlin := realNormalPart_linear Y C
  have he := congrArg (realNormalPart Y C) hC
  rw [realNormalPart_self_right _ _ hD] at he
  simp only [hlin.map_add, hlin.map_smul, realNormalPart_self_left _ _ hD,
    smul_zero, add_zero] at he
  simpa only [neg_smul] using (eq_neg_of_add_eq_zero_right he.symm)
lemma projection_preserves_no_opposite_ray {X Y B C n : Vec} {a b : ℝ}
    (hD : gramDet X Y ≠ 0) (ha : a ≠ 0)
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B)
    (hXn : X ⬝ᵥ n = 0) (hYn : Y ⬝ᵥ n = 0)
    (hanti : ∀ r : ℝ, 0 < r → n ≠ -r • B) :
    ∀ r : ℝ, 0 < r → realNormalPart Y C B ≠ -r • realNormalPart Y C n := by
  intro r hr hrel
  have hlin := realNormalPart_linear Y C
  have himage : realNormalPart Y C (B + r • n) = 0 := by
    rw [hlin.map_add, hlin.map_smul, hrel]
    simp [neg_smul]
  have hz : B + r • n = 0 := projected_normal_kernel hD ha hXB hYB hC
    (by simp [dotProduct_add, dotProduct_smul, hXB, hXn])
    (by simp [dotProduct_add, dotProduct_smul, hYB, hYn]) himage
  apply hanti (1 / r) (one_div_pos.mpr hr)
  ext i
  have hi : B i + r * n i = 0 := congrFun hz i
  change n i = -(1 / r) * B i
  field_simp [hr.ne']
  linear_combination hi
lemma projected_tangent_no_opposite_ray {X Y B C n : Vec} {a b : ℝ}
    (hD : gramDet X Y ≠ 0) (ha : a < 0)
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B)
    (hXn : X ⬝ᵥ n = 0) (hYn : Y ⬝ᵥ n = 0)
    (hanti : ∀ r : ℝ, 0 < r → n ≠ -r • B) :
    ∀ r : ℝ, 0 < r → realNormalPart Y C X ≠ -r • realNormalPart Y C n := by
  have hD' := (velocity_gram_pos hD ha.ne hXB hYB hC).ne'
  have hsecond := projected_second_form hD' hC
  intro r hr hx
  have he : realNormalPart Y C B = -((-a) * r) • realNormalPart Y C n := by
    rw [hsecond, hx, smul_smul]
    congr 1
    ring
  exact projection_preserves_no_opposite_ray hD ha.ne hXB hYB hC hXn hYn hanti
    ((-a) * r) (mul_pos (neg_pos.mpr ha) hr) he
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped Matrix ContDiff
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes
public def projectedFirst (X Y C n : Vec) (t : ℝ) : Vec :=
  first (realNormalPart Y C X) (realNormalPart Y C n) t
public def projectedSecond (X Y C n : Vec) (t : ℝ) : Vec :=
  unitPerp Y C (projectedFirst X Y C n t)
lemma projected_blend_nonzero {X Y B C n : Vec} {a b t : ℝ}
    (hD : gramDet X Y ≠ 0) (ha : a < 0)
    (hXB : X ⬝ᵥ B = 0) (hYB : Y ⬝ᵥ B = 0)
    (hC : C = a • X + b • Y + B)
    (hXn : X ⬝ᵥ n = 0) (hYn : Y ⬝ᵥ n = 0) (hn : n ⬝ᵥ n = 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hB : t < 1 → B ≠ 0)
    (hanti : t < 1 → normalize B ≠ -n) :
    blend (realNormalPart Y C X) (realNormalPart Y C n) t ≠ 0 := by
  have hn0 : n ≠ 0 := by
    intro hz
    rw [hz] at hn
    norm_num at hn
  have hpn := projected_normal_ne_zero hD ha.ne hXB hYB hC hXn hYn hn0
  have hD' := (velocity_gram_pos hD ha.ne hXB hYB hC).ne'
  apply blend_nonzero_of_not_opposite hpn ht
  · intro ht0 hpX
    have ht1 : t < 1 := by rw [ht0]; norm_num
    have hpb := projected_normal_ne_zero hD ha.ne hXB hYB hC hXB hYB (hB ht1)
    apply hpb
    rw [projected_second_form hD' hC, hpX, smul_zero]
  · intro ht1
    exact projected_tangent_no_opposite_ray hD ha hXB hYB hC hXn hYn
      (no_opposite_ray_of_normalized (hB ht1) hn (hanti ht1))
theorem projected_frame_orthonormal {X Y C n : Vec} {t : ℝ}
    (hD : gramDet Y C ≠ 0)
    (hn : blend (realNormalPart Y C X) (realNormalPart Y C n) t ≠ 0) :
    projectedFirst X Y C n t ⬝ᵥ projectedFirst X Y C n t = 1 ∧
      projectedSecond X Y C n t ⬝ᵥ projectedSecond X Y C n t = 1 ∧
      projectedFirst X Y C n t ⬝ᵥ projectedSecond X Y C n t = 0 ∧
      Y ⬝ᵥ projectedFirst X Y C n t = 0 ∧ C ⬝ᵥ projectedFirst X Y C n t = 0 ∧
      Y ⬝ᵥ projectedSecond X Y C n t = 0 ∧ C ⬝ᵥ projectedSecond X Y C n t = 0 := by
  have hx := realNormalPart_perp Y C X hD
  have hn' := realNormalPart_perp Y C n hD
  exact frame_orthonormal_of_nonzero hD hn hx.1 hn'.1 hx.2 hn'.2
lemma projectedFirst_zero (X Y C n : Vec) :
    projectedFirst X Y C n 0 = normalize (realNormalPart Y C X) := by
  simp [projectedFirst, first, blend]
lemma projectedFirst_one (X Y C n : Vec) :
    projectedFirst X Y C n 1 = normalize (realNormalPart Y C n) := by
  simp [projectedFirst, first, blend]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem projected_frame_smoothOn {X Y C n : E → Vec} {t : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hC : ContDiffOn ℝ ∞ C U) (hn : ContDiffOn ℝ ∞ n U) (ht : ContDiffOn ℝ ∞ t U)
    (hD : ∀ x ∈ U, gramDet (Y x) (C x) ≠ 0)
    (hblend : ∀ x ∈ U, blend (realNormalPart (Y x) (C x) (X x))
      (realNormalPart (Y x) (C x) (n x)) (t x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => projectedFirst (X x) (Y x) (C x) (n x) (t x)) U ∧
      ContDiffOn ℝ ∞ (fun x => projectedSecond (X x) (Y x) (C x) (n x) (t x)) U := by
  have hfirst (x : E) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ (fun z => projectedFirst (X z) (Y z) (C z) (n z) (t z)) x := by
    have hy := hY.contDiffAt (hU.mem_nhds hx)
    have hc := hC.contDiffAt (hU.mem_nhds hx)
    exact first_smoothAt_of_nonzero
      (contDiffAt_realNormalPart hy hc (hX.contDiffAt (hU.mem_nhds hx)) (hD x hx))
      (contDiffAt_realNormalPart hy hc (hn.contDiffAt (hU.mem_nhds hx)) (hD x hx))
      (ht.contDiffAt (hU.mem_nhds hx)) (hblend x hx)
  refine ⟨fun x hx => (hfirst x hx).contDiffWithinAt, ?_⟩
  intro x hx
  have hy := hY.contDiffAt (hU.mem_nhds hx)
  have hc := hC.contDiffAt (hU.mem_nhds hx)
  have hpx := realNormalPart_perp (Y x) (C x) (X x) (hD x hx)
  have hpn := realNormalPart_perp (Y x) (C x) (n x) (hD x hx)
  exact (contDiffAt_unitPerp hy hc (hfirst x hx) (hD x hx)
    (normalize_nonzero (hblend x hx))
    (first_perp hpx.1 hpn.1 _) (first_perp hpx.2 hpn.2 _)).contDiffWithinAt
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma nonopposite_region_open {Ω : Set E} (hΩ : IsOpen Ω) {B n : E → Vec}
    (hB : ContDiffOn ℝ ∞ B Ω) (hn : ContDiffOn ℝ ∞ n Ω) :
    IsOpen {x | x ∈ Ω ∧ B x ≠ 0 ∧ normalize (B x) ≠ -n x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hb := hB.contDiffAt (hΩ.mem_nhds hx.1)
  have hn' := hn.contDiffAt (hΩ.mem_nhds hx.1)
  have hanti := ((normalize_smoothAt hb hx.2.1).continuousAt.ne_iff_eventually_ne
    hn'.continuousAt.neg).mp hx.2.2
  filter_upwards [hΩ.mem_nhds hx.1, hb.continuousAt.eventually_ne hx.2.1, hanti] with y hy hb' ha'
  exact ⟨hy, hb', ha'⟩
theorem exists_projected_collar_frame {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {X Y C B n : E → Vec} {μ ν : E → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hB : ContDiffOn ℝ ∞ B Ω)
    (hn : ContDiffOn ℝ ∞ n Ω)
    (hgeom : ∀ x ∈ Ω, gramDet (X x) (Y x) ≠ 0 ∧ μ x < 0 ∧
      X x ⬝ᵥ B x = 0 ∧ Y x ⬝ᵥ B x = 0 ∧
      C x = μ x • X x + ν x • Y x + B x ∧
      X x ⬝ᵥ n x = 0 ∧ Y x ⬝ᵥ n x = 0 ∧ n x ⬝ᵥ n x = 1)
    (hboundary : ∀ x ∈ K, B x ≠ 0 ∧ normalize (B x) ≠ -n x) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧
      ∃ e₁ e₂ : E → Vec, ContDiffOn ℝ ∞ e₁ Ω ∧ ContDiffOn ℝ ∞ e₂ Ω ∧
        (∀ x ∈ Ω, e₁ x ⬝ᵥ e₁ x = 1 ∧ e₂ x ⬝ᵥ e₂ x = 1 ∧ e₁ x ⬝ᵥ e₂ x = 0 ∧
          Y x ⬝ᵥ e₁ x = 0 ∧ C x ⬝ᵥ e₁ x = 0 ∧
          Y x ⬝ᵥ e₂ x = 0 ∧ C x ⬝ᵥ e₂ x = 0) ∧
        (∀ x ∈ W, e₁ x = normalize (RealModes.realNormalPart (Y x) (C x) (X x))) := by
  let U : Set E := {x | x ∈ Ω ∧ B x ≠ 0 ∧ normalize (B x) ≠ -n x}
  have hU : IsOpen U := nonopposite_region_open hΩ hB hn
  have hKU : K ⊆ U := fun x hx => ⟨hKΩ hx, hboundary x hx⟩
  obtain ⟨W, hW, hKW, hWU, χ, ψ, hχ, _, _, _, hχr, _, _, hχs, hχone, _⟩ :=
    CollarVelocity.nested_compact_cutoffs hK hU hKU
  let t : E → ℝ := fun x => 1 - χ x
  have ht : ContDiff ℝ ∞ t := contDiff_const.sub hχ
  have hDt (x : E) (hx : x ∈ Ω) : gramDet (Y x) (C x) ≠ 0 := by
    obtain ⟨hd, hm, hxb, hyb, hc, _, _, _⟩ := hgeom x hx
    exact (velocity_gram_pos hd hm.ne hxb hyb hc).ne'
  have hblend (x : E) (hx : x ∈ Ω) :
      blend (RealModes.realNormalPart (Y x) (C x) (X x))
        (RealModes.realNormalPart (Y x) (C x) (n x)) (t x) ≠ 0 := by
    obtain ⟨hd, hm, hxb, hyb, hc, hxn, hyn, hn1⟩ := hgeom x hx
    have htr : t x ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hl, hu⟩ := hχr x
      exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have htu : t x < 1 → x ∈ U := by
      intro hlt
      apply hχs
      apply subset_tsupport χ
      apply Function.mem_support.mpr
      intro hz
      dsimp [t] at hlt
      linarith
    exact projected_blend_nonzero hd hm hxb hyb hc hxn hyn hn1 htr
      (fun h => (htu h).2.1) (fun h => (htu h).2.2)
  obtain ⟨he₁, he₂⟩ := projected_frame_smoothOn hΩ hX hY hC hn ht.contDiffOn hDt hblend
  refine ⟨W, hW, hKW, hWU.trans (fun _ hx => hx.1),
    (fun x => projectedFirst (X x) (Y x) (C x) (n x) (t x)),
    (fun x => projectedSecond (X x) (Y x) (C x) (n x) (t x)),
    he₁, he₂, ?_, ?_⟩
  · exact fun x hx => projected_frame_orthonormal (hDt x hx) (hblend x hx)
  · intro x hx
    have ht0 : t x = 0 := by simp [t, hχone x hx]
    simpa only [ht0] using projectedFirst_zero (X x) (Y x) (C x) (n x)
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PositiveDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ρ : B × ℝ → ℝ} {U : Set B}
public def clock (ρ : B × ℝ → ℝ) (b : B) (t : ℝ) : ℝ := ∫ s in 0..t, ρ (b, s)
lemma clock_smoothOn [FiniteDimensional ℝ B] (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : B × ℝ => clock ρ z.1 z.2) (U ×ˢ univ) := by
  apply (hU.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨G, hG, he⟩ := SmoothParameterIntegral.exists_smooth_extension_near hU hρ hz.1
  apply (PeriodicPrimitive.contDiff_rawPrimitive_joint hG).contDiffAt.congr_of_eventuallyEq
  have he' := (continuous_fst.continuousAt : Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually he
  filter_upwards [he'] with w hw
  change (∫ s in 0..w.2, ρ (w.1, s)) = ∫ s in 0..w.2, G (w.1, s)
  congr 1
  funext s
  exact (hw s).symm
lemma hasDerivAt_clock (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b : B} (hb : b ∈ U) (t : ℝ) : HasDerivAt (clock ρ b) (ρ (b, t)) t :=
  ((LocalPeriodicCalculus.smooth_slice hU hρ hb).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
lemma clock_strictMono (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t)) {b : B} (hb : b ∈ U) :
    StrictMono (clock ρ b) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_clock hU hρ hb t).deriv]
  exact hpos b hb t
lemma clock_continuous (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b : B} (hb : b ∈ U) : Continuous (clock ρ b) :=
  (show Differentiable ℝ (clock ρ b) from
    fun t => (hasDerivAt_clock hU hρ hb t).differentiableAt).continuous
lemma clock_period (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {b : B} (hb : b ∈ U) (t : ℝ) : clock ρ b (t + 1) = clock ρ b t + 1 := by
  rw [clock, (hper b hb).intervalIntegral_add_eq_add 0 t
    (fun x y => (LocalPeriodicCalculus.smooth_slice hU hρ hb).continuous.intervalIntegrable x y)]
  simp only [zero_add, hmass b hb, clock]
omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
@[simp] lemma clock_zero (ρ : B × ℝ → ℝ) (b : B) : clock ρ b 0 = 0 := by simp [clock]
lemma clock_surjective (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    {b : B} (hb : b ∈ U) : Function.Surjective (clock ρ b) := by
  exact (clock_continuous hU hρ hb).surjective
    ((hper b hb).tendsto_atTop_intervalIntegral_of_pos (by rw [hmass b hb]; norm_num) zero_lt_one)
    ((hper b hb).tendsto_atBot_intervalIntegral_of_pos (by rw [hmass b hb]; norm_num) zero_lt_one)
end ClosedSurfaceR4.PositiveDensity
end
end

section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PositiveDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ρ : B × ℝ → ℝ} {U : Set B}
public def inverseClock (ρ : B × ℝ → ℝ) (b : B) (θ : ℝ) : ℝ :=
  Function.invFun (clock ρ b) θ
omit [FiniteDimensional ℝ B] in
lemma clock_inverseClock (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1) {b : B} (hb : b ∈ U) (θ : ℝ) :
    clock ρ b (inverseClock ρ b θ) = θ :=
  Function.rightInverse_invFun (clock_surjective hU hρ hper hmass hb) θ
omit [FiniteDimensional ℝ B] in
lemma inverseClock_clock (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t)) {b : B} (hb : b ∈ U) (t : ℝ) :
    inverseClock ρ b (clock ρ b t) = t :=
  Function.leftInverse_invFun (clock_strictMono hU hρ hpos hb).injective t
omit [FiniteDimensional ℝ B] in
lemma inverseClock_period (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1) {b : B} (hb : b ∈ U) (θ : ℝ) :
    inverseClock ρ b (θ + 1) = inverseClock ρ b θ + 1 := by
  apply (clock_strictMono hU hρ hpos hb).injective
  rw [clock_inverseClock hU hρ hper hmass hb, clock_period hU hρ hper hmass hb,
    clock_inverseClock hU hρ hper hmass hb]
private def equation_PositiveDensityInverse (ρ : B × ℝ → ℝ) (z : (B × ℝ) × ℝ) : ℝ :=
  clock ρ z.1.1 z.2 - z.1.2
private lemma equation_smoothOn (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (equation_PositiveDensityInverse ρ) ((U ×ˢ univ) ×ˢ univ) := by
  exact ((clock_smoothOn hU hρ).comp
    (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun z hz => ⟨hz.1.1, mem_univ _⟩)).sub
    contDiffOn_fst.snd
private lemma equation_partial_PositiveDensityInverse (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b : B} (hb : b ∈ U) (θ t : ℝ) :
    fderiv ℝ (equation_PositiveDensityInverse ρ) ((b, θ), t) ∘L ContinuousLinearMap.inr ℝ (B × ℝ) ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ (ρ (b, t)) := by
  have hc : ContDiffAt ℝ ∞ (equation_PositiveDensityInverse ρ) ((b, θ), t) :=
    (equation_smoothOn hU hρ).contDiffAt
      (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨⟨hb, mem_univ θ⟩, mem_univ t⟩)
  have hi : HasFDerivAt (fun s : ℝ => ((b, θ), s))
      (ContinuousLinearMap.inr ℝ (B × ℝ) ℝ) t := hasFDerivAt_prodMk_right (b, θ) t
  have hcomp := (hc.differentiableAt (by simp)).hasFDerivAt.comp t hi
  exact hcomp.unique ((hasDerivAt_clock hU hρ hb t).sub_const θ).hasFDerivAt
private lemma equation_partial_invertible_PositiveDensityInverse (hU : IsOpen U)
    (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t)) {b : B} (hb : b ∈ U) (θ t : ℝ) :
    (fderiv ℝ (equation_PositiveDensityInverse ρ) ((b, θ), t) ∘L ContinuousLinearMap.inr ℝ (B × ℝ) ℝ).IsInvertible := by
  rw [equation_partial_PositiveDensityInverse hU hρ hb]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (ρ (b, t))⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, (hpos b hb t).ne']
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, (hpos b hb t).ne']
theorem inverseClock_smoothOn (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1) :
    ContDiffOn ℝ ∞ (fun z : B × ℝ => inverseClock ρ z.1 z.2) (U ×ˢ univ) := by
  apply (hU.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  let u : (B × ℝ) × ℝ := (z, inverseClock ρ z.1 z.2)
  have hu : u ∈ (U ×ˢ univ) ×ˢ univ := ⟨hz, mem_univ _⟩
  have hc := (equation_smoothOn hU hρ).contDiffAt
    (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds hu)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi := equation_partial_invertible_PositiveDensityInverse hU hρ hpos hz.1 z.2 (inverseClock ρ z.1 z.2)
  have hs := hc.contDiffAt_implicitFunction hn hi
  have he := hc.eventually_apply_implicitFunction hn hi
  have hnear : ∀ᶠ w : B × ℝ in 𝓝 z, w.1 ∈ U :=
    continuous_fst.continuousAt.eventually (hU.mem_nhds hz.1)
  have heq : (fun w : B × ℝ => inverseClock ρ w.1 w.2) =ᶠ[𝓝 z]
      hc.implicitFunction hn hi := by
    filter_upwards [he, hnear] with w hw hwu
    apply (clock_strictMono hU hρ hpos hwu).injective
    rw [clock_inverseClock hU hρ hper hmass hwu]
    change clock ρ w.1 (hc.implicitFunction hn hi w) - w.2 =
      clock ρ z.1 (inverseClock ρ z.1 z.2) - z.2 at hw
    rw [clock_inverseClock hU hρ hper hmass hz.1, sub_self] at hw
    exact (sub_eq_zero.mp hw).symm
  exact hs.congr_of_eventuallyEq heq
end ClosedSurfaceR4.PositiveDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PositiveDensity
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ρ : B × ℝ → ℝ} {F : B × ℝ → E} {U : Set B}
public def reparametrize (ρ : B × ℝ → ℝ) (F : B × ℝ → E) (z : B × ℝ) : E :=
  F (z.1, inverseClock ρ z.1 z.2)
omit [CompleteSpace E] in
lemma reparametrize_smoothOn (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (reparametrize ρ F) (U ×ˢ univ) :=
  hF.comp (contDiffOn_fst.prodMk (inverseClock_smoothOn hU hρ hpos hper hmass))
    (fun _ hz => ⟨hz.1, mem_univ _⟩)
omit [FiniteDimensional ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
lemma reparametrize_periodic (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    (hFper : ∀ b ∈ U, Function.Periodic (fun t => F (b, t)) 1)
    {b : B} (hb : b ∈ U) : Function.Periodic (fun t => reparametrize ρ F (b, t)) 1 := by
  intro t
  simp only [reparametrize, inverseClock_period hU hρ hpos hper hmass hb]
  exact hFper b hb _
omit [CompleteSpace E] in
theorem reparametrize_mean (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos : ∀ b ∈ U, ∀ t, 0 < ρ (b, t))
    (hper : ∀ b ∈ U, Function.Periodic (fun t => ρ (b, t)) 1)
    (hmass : ∀ b ∈ U, (∫ t in 0..1, ρ (b, t)) = 1)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) {b : B} (hb : b ∈ U) :
    (∫ θ in 0..1, reparametrize ρ F (b, θ)) = ∫ t in 0..1, ρ (b, t) • F (b, t) := by
  have hri := reparametrize_smoothOn hU hρ hpos hper hmass hF
  have hsub := intervalIntegral.integral_deriv_smul_comp
    (a := 0) (b := 1) (f := clock ρ b) (f' := fun t => ρ (b, t))
    (g := fun θ => reparametrize ρ F (b, θ))
    (fun t _ => hasDerivAt_clock hU hρ hb t)
    (LocalPeriodicCalculus.smooth_slice hU hρ hb).continuous.continuousOn
    (LocalPeriodicCalculus.smooth_slice hU hri hb).continuous
  have h1 : clock ρ b 1 = 1 := hmass b hb
  simpa only [Function.comp_apply, reparametrize, inverseClock_clock hU hρ hpos hb,
    clock_zero, h1] using hsub.symm
end ClosedSurfaceR4.PositiveDensity
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PositiveDensity
variable {B E F : Type}
public def pullbackDensity (ρ : B × ℝ → ℝ) (σ : E → B) : E × ℝ → ℝ :=
  fun z => ρ (σ z.1, z.2)
lemma clock_pullback (ρ : B × ℝ → ℝ) (σ : E → B) (x : E) (t : ℝ) :
    clock (pullbackDensity ρ σ) x t = clock ρ (σ x) t := rfl
lemma inverseClock_pullback (ρ : B × ℝ → ℝ) (σ : E → B) (x : E) (t : ℝ) :
    inverseClock (pullbackDensity ρ σ) x t = inverseClock ρ (σ x) t := rfl
lemma reparametrize_pullback (ρ : B × ℝ → ℝ) (σ : E → B) (f : B × ℝ → F)
    (z : E × ℝ) :
    reparametrize (pullbackDensity ρ σ) (fun w => f (σ w.1, w.2)) z =
      reparametrize ρ f (σ z.1, z.2) := rfl
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma pullbackDensity_smoothOn {ρ : B × ℝ → ℝ} {σ : E → B} {U : Set E} {W : Set B}
    (hρ : ContDiffOn ℝ ∞ ρ (W ×ˢ univ)) (hσ : ContDiffOn ℝ ∞ σ U)
    (hσW : MapsTo σ U W) :
    ContDiffOn ℝ ∞ (pullbackDensity ρ σ) (U ×ˢ univ) := by
  exact hρ.comp ((hσ.comp contDiffOn_fst (fun z hz => hz.1)).prodMk contDiffOn_snd)
    (fun z hz => ⟨hσW hz.1, mem_univ _⟩)
end ClosedSurfaceR4.PositiveDensity
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicCorrector
open CovarianceCorrector PeriodicCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def gramDet (Y C : E) : ℝ :=
  inner ℝ Y Y * inner ℝ C C - (inner ℝ Y C) ^ 2
public def spanSolve (Y C : E) : (ℝ × ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a =>
      ((inner ℝ C C * a.1 - inner ℝ Y C * a.2) / gramDet Y C) • Y +
      ((inner ℝ Y Y * a.2 - inner ℝ Y C * a.1) / gramDet Y C) • C
    map_add' := by intros; dsimp; module
    map_smul' := by intros; dsimp; module }
omit [CompleteSpace E] in
lemma spanSolve_pairings (Y C : E) (hD : gramDet Y C ≠ 0) (a : ℝ × ℝ) :
    inner ℝ Y (spanSolve Y C a) = a.1 ∧
      inner ℝ C (spanSolve Y C a) = a.2 := by
  change inner ℝ Y (_ • Y + _ • C) = a.1 ∧
    inner ℝ C (_ • Y + _ • C) = a.2
  have hc : inner ℝ C Y = inner ℝ Y C := (real_inner_comm C Y).symm
  simp only [inner_add_right, real_inner_smul_right, hc]
  constructor
  · calc
      _ = a.1 * gramDet Y C / gramDet Y C := by unfold gramDet; ring
      _ = a.1 := mul_div_cancel_right₀ _ hD
  · calc
      _ = a.2 * gramDet Y C / gramDet Y C := by unfold gramDet; ring
      _ = a.2 := mul_div_cancel_right₀ _ hD
lemma average_spanSolve (Y C : E) {H K : Period → ℝ}
    (hH : Continuous H) (hK : Continuous K)
    (hmH : average H = 0) (hmK : average K = 0) :
    average (fun t => spanSolve Y C (H t, K t)) = 0 := by
  have hi := integrable_of_continuous (hH.prodMk hK)
  have he := (spanSolve Y C).integral_comp_comm hi
  have hm : (∫ t, (H t, K t) ∂AddCircle.haarAddCircle) = (0, 0) := by
    apply Prod.ext
    · have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
      change (∫ t, H t ∂AddCircle.haarAddCircle) =
        (∫ t, (H t, K t) ∂AddCircle.haarAddCircle).1 at hx
      exact hx.symm.trans hmH
    · have hx := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi
      change (∫ t, K t ∂AddCircle.haarAddCircle) =
        (∫ t, (H t, K t) ∂AddCircle.haarAddCircle).2 at hx
      exact hx.symm.trans hmK
  change (∫ t, spanSolve Y C (H t, K t) ∂AddCircle.haarAddCircle) = 0
  rw [he, hm]
  exact (spanSolve Y C).map_zero
lemma average_fluctuation {r : Period → ℝ} (hr : Continuous r) :
    average (fluctuation r) = 0 := by
  change CovarianceCorrector.average (fun t => r t - CovarianceCorrector.average r) = 0
  rw [average_sub hr continuous_const, CovarianceCorrector.average_const, sub_self]
theorem exists_integrated_covariance [FiniteDimensional ℝ E]
    {V : Period → E} (hV : Continuous V) {v : E} (hv : average V = v)
    {r : Period → ℝ} (hr : Continuous r) (hr0 : average r = 0)
    (hVs : ContDiff ℝ ∞ (fun t : ℝ => V (t : Period)))
    (hrs : ContDiff ℝ ∞ (fun t : ℝ => r (t : Period)))
    {q : ℝ} (hq : 0 < q) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) :
    ∃ Z W : Period → E, Continuous Z ∧ Continuous W ∧
      ContDiff ℝ ∞ (fun t : ℝ => Z (t : Period)) ∧
      ContDiff ℝ ∞ (fun t : ℝ => W (t : Period)) ∧
      average Z = 0 ∧ average W = 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => Z (s : Period)) (W (t : Period)) t) ∧
      fluctuation (fun t => inner ℝ (V t) (W t)) = r := by
  obtain ⟨W, hW, hWs, hW0, hsolve⟩ :=
    exists_smooth_covariance_corrector hV hv hr hr0 hVs hrs hq hcircle
  obtain ⟨Z, hZ, hZs, hZ0, hZd⟩ := exists_circle_primitive hWs hW0
  exact ⟨Z, W, hZ, hW, hZs, hWs, hZ0, hW0, hZd, hsolve⟩
omit [CompleteSpace E] in
theorem slow_pairing_constraint {Y U : ℝ → E} {H : ℝ → ℝ}
    {y : ℝ} {C U' : E} {H' j : ℝ}
    (hY : HasDerivAt Y C y) (hU : HasDerivAt U U' y)
    (hH : HasDerivAt H H' y)
    (he : ∀ t, inner ℝ (Y t) (U t) = H t)
    (hC : inner ℝ C (U y) = H' - j) :
    inner ℝ (Y y) U' = j := by
  have hd := hY.inner ℝ hU
  have heq : (fun t => inner ℝ (Y t) (U t)) = H := funext he
  rw [heq] at hd
  have hu := hd.unique hH
  linarith
end ClosedSurfaceR4.PeriodicCorrector
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicCorrector
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem contDiff_gramDet {Y C : A → E} (hY : ContDiff ℝ ∞ Y) (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (fun p => gramDet (Y p) (C p)) :=
  ((hY.inner ℝ hY).mul (hC.inner ℝ hC)).sub ((hY.inner ℝ hC).pow 2)
theorem contDiff_spanSolve {Y C : A → E} {a : A → ℝ × ℝ}
    (hY : ContDiff ℝ ∞ Y) (hC : ContDiff ℝ ∞ C) (ha : ContDiff ℝ ∞ a)
    (hD : ∀ p, gramDet (Y p) (C p) ≠ 0) :
    ContDiff ℝ ∞ (fun p => spanSolve (Y p) (C p) (a p)) := by
  have hd := contDiff_gramDet hY hC
  change ContDiff ℝ ∞ (fun p =>
    ((inner ℝ (C p) (C p) * (a p).1 - inner ℝ (Y p) (C p) * (a p).2) /
      gramDet (Y p) (C p)) • Y p +
    ((inner ℝ (Y p) (Y p) * (a p).2 - inner ℝ (Y p) (C p) * (a p).1) /
      gramDet (Y p) (C p)) • C p)
  exact ((((hC.inner ℝ hC).mul ha.fst).sub ((hY.inner ℝ hC).mul ha.snd)).div hd hD).smul hY |>.add
    (((((hY.inner ℝ hY).mul ha.snd).sub ((hY.inner ℝ hC).mul ha.fst)).div hd hD).smul hC)
end ClosedSurfaceR4.PeriodicCorrector
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m6 : Prop := ∀ {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y C : A → E}, ContDiff ℝ ∞ Y → ContDiff ℝ ∞ C → ContDiff ℝ ∞ (fun p => OAI.ClosedSurfaceR4.PeriodicCorrector.gramDet (Y p) (C p))
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m6
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 => h a0 a1 a2 a3 a4 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
