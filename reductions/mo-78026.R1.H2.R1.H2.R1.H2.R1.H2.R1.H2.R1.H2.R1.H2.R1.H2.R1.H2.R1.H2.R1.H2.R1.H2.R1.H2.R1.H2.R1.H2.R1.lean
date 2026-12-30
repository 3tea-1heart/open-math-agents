import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector
local instance independentExactPhaseOriginalProfilesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independentExactPhaseOriginalProfilesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independentExactPhaseOriginalProfilesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independentExactPhaseOriginalProfilesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independentExactPhaseOriginalProfilesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independentExactPhaseOriginalProfilesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_phase_primitive_original_profiles [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C,
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A₀.vectorChartRead i W ∘ e.symm) z p-
          l.geometricLeadingProfile (A₀.jetChartMap i F ∘ e.symm) ((A₀.jetChartMap_smooth i hF).comp hi)
            (fun _ hp => hQO (hFQ hp)) p ((ℓ p/z : ℝ) : Period)‖ < ε) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hall := data.independent_exact_phase_primitive_five_profiles A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  obtain ⟨ρ,hρ,hstable⟩ := A₀.phase_geometricLeadingProfile_stability i hF hi l hSc
    (fun _ hp => hQO (hFQ hp)) hC (fun _ hp => (hCS hp).1) (ε/2) (half_pos hε)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,hslow,hprofile,V,hV,hcorrection,hexterior⟩ :=
    hall (min (ε/2) ρ) (lt_min (half_pos hε) hρ) ζ hζ
  have hslowρ : A₀.WeightedBound 1 3 ρ (G-F) :=
    fun j => (hslow j).mono_const (min_le_right _ _)
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hexterior⟩
  · intro p hp
    have hfirst :
        ‖SurfaceVelocityFamily.Loop.primitiveJetProfile (A₀.vectorChartRead i W ∘ e.symm) z p-
          l.geometricLeadingProfile (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi)
            hGO p ((ℓ p/z : ℝ) : Period)‖ ≤ ε/2 :=
      (hprofile p (hCS hp)).trans (min_le_left _ _)
    have hsecond := hstable G hG hGO hslowρ p hp ((ℓ p/z : ℝ) : Period)
    have htriangle := dist_triangle
      (SurfaceVelocityFamily.Loop.primitiveJetProfile (A₀.vectorChartRead i W ∘ e.symm) z p)
      (l.geometricLeadingProfile (A₀.jetChartMap i G ∘ e.symm) ((A₀.jetChartMap_smooth i hG).comp hi)
        hGO p ((ℓ p/z : ℝ) : Period))
      (l.geometricLeadingProfile (A₀.jetChartMap i F ∘ e.symm) ((A₀.jetChartMap_smooth i hF).comp hi)
        (fun _ hp => hQO (hFQ hp)) p ((ℓ p/z : ℝ) : Period))
    simp only [dist_eq_norm] at htriangle
    linarith
  · exact fun j => (hslow j).mono_const ((min_le_left _ _).trans (by linarith))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_exactPhaseBoundaryProfilesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_exactPhaseBoundaryProfilesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_exactPhaseBoundaryProfilesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_exactPhaseBoundaryProfilesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_exactPhaseBoundaryProfilesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_exactPhaseBoundaryProfilesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_phase_primitive_boundary_profiles [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![a q^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C,
        ‖realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (SurfaceJetCoordinates.baseEquiv p)-
          boundaryProfileMap (l.geometricLeadingProfile (A₀.jetChartMap i F ∘ e.symm)
            ((A₀.jetChartMap_smooth i hF).comp hi)
            (fun _ hp => hQO (hFQ hp)) p ((ℓ p/z : ℝ) : Period))‖ < ε) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hall := data.independent_exact_phase_primitive_original_profiles A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
  intro ε hε ζ hζ
  let δ := ε/(‖boundaryProfileMap‖+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    hall δ hδ ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    exact A₀.phaseRealChartMap_profile_error i hi hW.1 z p _ hε (hprofiles p hp)
  · exact fun j => (hslow j).mono_const (div_le_self hε.le (by linarith [norm_nonneg boundaryProfileMap]))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_exactCircularPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_exactCircularPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_exactCircularPrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_exactCircularPrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_exactCircularPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_exactCircularPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_circular_primitive_profiles [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {Z : TopologicalSpace.Opens GeometricJet} (hOZ : (O : Set LowJet) ⊆ jetDomain Z)
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
        ‖realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (baseEquiv p)-
          surfaceCircularProfile (A₀.phaseRealChartMap i e.symm F) a e₁ e₂ α (baseEquiv p,t)‖ < ε) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    data.independent_exact_phase_primitive_boundary_profiles A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l (ha.comp baseEquiv.contDiff) hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS ε hε ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,hslow,V,hV,hcorrection,hext⟩
  intro p hp
  obtain ⟨t,ht,heq⟩ := A₀.phase_circular_period_profile i hF hi ha hOZ l hamp h₁ h₂ hα hvel
    (fun _ hp => hQO (hFQ hp)) (hCS hp).1 ((ℓ p/z : ℝ) : Period)
  refine ⟨t,ht,?_⟩
  rw [← heq]
  exact hprofiles p hp
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_exactCircularCurvesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_exactCircularCurvesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_exactCircularCurvesDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_exactCircularCurvesDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_exactCircularCurvesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_exactCircularCurvesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_circular_primitive_curves [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {Z : TopologicalSpace.Opens GeometricJet} (hOZ : (O : Set LowJet) ⊆ jetDomain Z)
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    {ι : Type*} {Curves : ι → Set SmallModes.Base} {b c k : ι → SmallModes.Base → ℝ}
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactive : ∀ j x, x ∈ Curves j → A₀.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurv : ∀ j x, x ∈ Curves j → k j x ≤
      RealModes.coordinateGauss (fun y => A₀.phaseMetricRead i e.symm h y 0)
        (fun y => A₀.phaseMetricRead i e.symm h y 1)
        (fun y => A₀.phaseMetricRead i e.symm h y 2) x)
    (η : ℝ) (hη : 0 < η)
    (havoid : ∀ z : ℝ, 0 < z → z < η → ∀ j x, x ∈ Curves j →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : SmallModes.Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile (A₀.phaseRealChartMap i e.symm F)
        a e₁ e₂ α (x,t)‖ < η →
      k j x ≤ RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p →
      RealModes.realSecondForm G (b j x,c j x) (b j x,c j x) p ≠ 0 ∧
      VelocityFrame.normalize (RealModes.realSecondForm G (b j x,c j x) (b j x,c j x) p) ≠
        -profilePreferred (realBoundaryProfile G z p)) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z x)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  intro ε hε ζ hζ
  let δ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    data.independent_exact_circular_primitive_profiles A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro j x hx
    obtain ⟨t,ht,herror⟩ := hprofiles (baseEquiv.symm x) (hCurveC j x hx)
    rw [baseEquiv.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (A₀.phaseRealChartMap i e.symm W) (A₀.phaseRealChartMap_smooth i hi hW.1) x
      (herror.trans_le (min_le_right _ _))
    rw [A₀.phaseGauss_isometry i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · exact fun j => (hslow j).mono_const (min_le_left _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_exactCircularBoundaryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_exactCircularBoundaryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_exactCircularBoundaryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_exactCircularBoundaryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_exactCircularBoundarySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_exactCircularBoundarySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_exact_circular_primitive_boundary [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a) (hamp : l.HasSpatialAmplitude (a ∘ baseEquiv))
    {Z : TopologicalSpace.Opens GeometricJet} (hOZ : (O : Set LowJet) ⊆ jetDomain Z)
    {e₁ e₂ : GeometricJet → NormalFrame.Vec}
    (h₁ : ContDiffOn ℝ ∞ e₁ Z) (h₂ : ContDiffOn ℝ ∞ e₂ Z)
    {α : GeometricJet × ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel : ∀ J ∈ O, ∀ t, l.velocity (J,t) =
      velocityRadius (normal J) (a (decode J).1) •
        VelocityFrame.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    {ι : Type*} {Curves : ι → Set SmallModes.Base} {b c k : ι → SmallModes.Base → ℝ}
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactive : ∀ j x, x ∈ Curves j → A₀.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurv : ∀ j x, x ∈ Curves j → k j x ≤
      RealModes.coordinateGauss (fun y => A₀.phaseMetricRead i e.symm h y 0)
        (fun y => A₀.phaseMetricRead i e.symm h y 1)
        (fun y => A₀.phaseMetricRead i e.symm h y 2) x)
    (η : ℝ) (hη : 0 < η)
    (havoid : ∀ z : ℝ, 0 < z → z < η → ∀ j x, x ∈ Curves j →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : SmallModes.Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile (A₀.phaseRealChartMap i e.symm F)
        a e₁ e₂ α (x,t)‖ < η →
      k j x ≤ RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p →
      RealModes.realSecondForm G (b j x,c j x) (b j x,c j x) p ≠ 0 ∧
      VelocityFrame.normalize (RealModes.realSecondForm G (b j x,c j x) (b j x,c j x) p) ≠
        -profilePreferred (realBoundaryProfile G z p))
    {E : Set SmallModes.Base}
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hactiveE : ∀ x ∈ E, A₀.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hdetE : ∀ x ∈ E, A₀.phaseMetricRead i e.symm h x 0 * A₀.phaseMetricRead i e.symm h x 2 -
      (A₀.phaseMetricRead i e.symm h x 1)^2 ≠ 0)
    (B slopeBound : ℝ)
    (hcurvE : ∀ x ∈ E, -B ≤ RealModes.coordinateGauss
      (fun y => A₀.phaseMetricRead i e.symm h y 0)
      (fun y => A₀.phaseMetricRead i e.symm h y 1)
      (fun y => A₀.phaseMetricRead i e.symm h y 2) x)
    (hcross : ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ E, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : SmallModes.Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile (A₀.phaseRealChartMap i e.symm F)
        a e₁ e₂ α (x,t)‖ < η → ∀ κ : ℝ,
      RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p =
        κ*NormalFrame.gramDet (SmallModes.coordDeriv SmallModes.dx G p) (SmallModes.coordDeriv SmallModes.dy G p) →
      -B ≤ RealModes.coordinateGauss (RealModes.realMetric G SmallModes.dx SmallModes.dx)
        (RealModes.realMetric G SmallModes.dx SmallModes.dy) (RealModes.realMetric G SmallModes.dy SmallModes.dy) p →
      ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        0 < orderedCrossing G (1,r) (1,s) p κ ∧ 0 < orderedCrossing G (1,s) (1,r) p κ ∧
        ((0 < RealModes.realSecondForm G (1,r) (1,r) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p) ∧
          0 < RealModes.realSecondForm G (1,s) (1,s) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p)) ∨
         (0 < RealModes.realSecondForm G (1,r) (1,r) p ⬝ᵥ RealModes.realSecondForm G (1,s) (1,s) p ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile G z p) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm G (1,r) (1,r) p ⬝ᵥ w ∧
            0 < RealModes.realSecondForm G (1,s) (1,s) p ⬝ᵥ w)))
    (hregular : ∀ p ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      surfaceCircularProfile (A₀.phaseRealChartMap i e.symm F) a e₁ e₂ α (baseEquiv p,t) ∈
        regularBoundaryProfiles) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := A₀.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  intro ε hε ζ hζ
  let hGO : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S O := fun _ hp => hQO (hFQ hp)
  have hreg : ∀ p ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
      boundaryProfileMap (l.geometricLeadingProfile (A₀.jetChartMap i F ∘ e.symm)
        ((A₀.jetChartMap_smooth i hF).comp hi) hGO p (t : Period)) ∈ regularBoundaryProfiles := by
    intro p hp t ht
    rw [A₀.phase_circular_geometric_profile i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t]
    exact hregular p hp t ht
  obtain ⟨δreg,hδreg,hnearreg⟩ := l.compact_leading_regularity
    ((A₀.jetChartMap_smooth i hF).comp hi) hGO hC (fun p hp => (hCS hp).1) hreg
  let δ := min ε (min η δreg)
  have hδ : 0 < δ := lt_min hε (lt_min hη hδreg)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ δreg := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩ :=
    data.independent_exact_circular_primitive_profiles A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,?_,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    obtain ⟨t,ht,herror⟩ := hprofiles p hp
    have heq := A₀.phase_circular_geometric_profile i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t
    rw [← heq] at herror
    exact hnearreg p hp t ht _ (herror.trans_le hδr)
  · intro j x hx
    obtain ⟨t,ht,herror⟩ := hprofiles (baseEquiv.symm x) (hCurveC j x hx)
    rw [baseEquiv.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (A₀.phaseRealChartMap i e.symm W) (A₀.phaseRealChartMap_smooth i hi hW.1) x
      (herror.trans_le hδη)
    rw [A₀.phaseGauss_isometry i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · intro x hx r s hr hs
    obtain ⟨t,ht,herror⟩ := hprofiles (baseEquiv.symm x) (hEC x hx)
    rw [baseEquiv.apply_symm_apply] at herror
    let H := A₀.phaseRealChartMap i e.symm W
    have hDH : NormalFrame.gramDet (SmallModes.coordDeriv SmallModes.dx H x)
        (SmallModes.coordDeriv SmallModes.dy H x) ≠ 0 := by
      rw [A₀.phaseMetricRead_isometry_det i hi hW (hactiveE x hx)]
      exact hdetE x hx
    apply hcross z hz (hzζ.trans_le (min_le_right _ _)) x hx t ht H
      (A₀.phaseRealChartMap_smooth i hi hW.1) x (herror.trans_le hδη)
      _ (RealModes.coordinateGauss_eq_curvature_mul H x hDH) _ r s hr hs
    rw [A₀.phaseGauss_isometry i hi hW (hactiveE x hx)]
    exact hcurvE x hx
  · exact fun j => (hslow j).mono_const (min_le_left _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_constructedCircularBoundaryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_constructedCircularBoundaryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_constructedCircularBoundaryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_constructedCircularBoundaryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_constructedCircularBoundarySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_constructedCircularBoundarySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_constructed_circular_primitive_boundary [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (A₀.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (A₀.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c k : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hk : ∀ j, ContDiff ℝ ∞ (k j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hkb : ∀ j, ∀ x ∈ Curves j, -B ≤ k j x)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (A₀.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + k j x*(b j x)^2)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactive : ∀ j x, x ∈ Curves j → A₀.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurv : ∀ j x, x ∈ Curves j → k j x ≤
      RealModes.coordinateGauss (fun y => A₀.phaseMetricRead i e.symm h y 0)
        (fun y => A₀.phaseMetricRead i e.symm h y 1)
        (fun y => A₀.phaseMetricRead i e.symm h y 2) x)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hactiveE : ∀ x ∈ E, A₀.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hcurvE : ∀ x ∈ E, -B ≤ RealModes.coordinateGauss
      (fun y => A₀.phaseMetricRead i e.symm h y 0)
      (fun y => A₀.phaseMetricRead i e.symm h y 1)
      (fun y => A₀.phaseMetricRead i e.symm h y 2) x) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := A₀.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hFr := A₀.phaseRealChartMap_smooth i hi hF
  obtain ⟨Z,hTZ,hZU,O,hOZ,l,hQc,hQO,hamp,hzero,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,havoid,hcross⟩ :=
    actual_analytic_curve_crossing_loop hFr ha hT hU hTU hn hI hN hHess haT hboundary
      hCurves hCurvesT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q := lowJet (A₀.jetChartMap i F ∘ e.symm) '' closure (S : Set JetPolynomial.Base)
  have heq : A₀.phaseRealChartMap i e.symm F ∘ baseEquiv = A₀.jetChartMap i F ∘ e.symm :=
    A₀.phaseRealChartMap_comp_base i e.symm F
  have hQT : Q ⊆ lowJet (A₀.phaseRealChartMap i e.symm F ∘ baseEquiv) '' (baseEquiv ⁻¹' T) := by
    rintro _ ⟨p,hp,rfl⟩
    rw [heq]
    exact mem_image_of_mem _ (hST (mem_image_of_mem _ hp))
  have hQ : IsCompact Q := hSc.image (lowJet_smooth ((A₀.jetChartMap_smooth i hF).comp hi)).continuous
  have hFQ : MapsTo (lowJet (A₀.jetChartMap i F ∘ e.symm)) S Q :=
    fun p hp => mem_image_of_mem _ (subset_closure hp)
  have hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = normal J := by
    intro J hJ hp
    exact hzero J hJ (haoff _ hp)
  have hdetE (x : SmallModes.Base) (hx : x ∈ E) :
      A₀.phaseMetricRead i e.symm h x 0 * A₀.phaseMetricRead i e.symm h x 2 -
        (A₀.phaseMetricRead i e.symm h x 1)^2 ≠ 0 := by
    have hh := (A₀.phaseMetricRead_positive i h e he hi (hCS (hEC x hx)).2 (hactiveE x hx)).2
    rw [baseEquiv.apply_symm_apply] at hh
    exact ne_of_gt hh
  exact data.independent_exact_circular_primitive_boundary A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp hOZ h₁ h₂ hα (fun J hJ t => hvel J t) S hSc hTS hQ
    (hQT.trans hQO) hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
    hCurveC hactive hcurv η hη havoid hEC hactiveE hdetE B slopeBound hcurvE hcross
    (fun p hp t _ => hreg _ (hST (mem_image_of_mem _ (subset_closure (hCS hp).1))) t)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_preservingCircularBoundaryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_preservingCircularBoundaryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_preservingCircularBoundaryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_preservingCircularBoundaryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_preservingCircularBoundarySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_preservingCircularBoundarySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_preserving_circular_primitive_boundary [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (A₀.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (A₀.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, A₀.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (A₀.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + (coordinateGauss (fun y => A₀.phaseMetricRead i e.symm h y 0)
        (fun y => A₀.phaseMetricRead i e.symm h y 1)
        (fun y => A₀.phaseMetricRead i e.symm h y 2) x)*(b j x)^2)
 :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := A₀.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hactiveR (x : SmallModes.Base) (hx : x ∈ baseEquiv '' C) :
      A₀.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0 := by
    rcases hx with ⟨p,hp,rfl⟩
    simpa only [baseEquiv.symm_apply_apply] using hactiveC p hp
  have hdetR (x : SmallModes.Base) (hx : x ∈ baseEquiv '' C) :
      A₀.phaseMetricRead i e.symm h x 0 * A₀.phaseMetricRead i e.symm h x 2 -
        (A₀.phaseMetricRead i e.symm h x 1)^2 ≠ 0 := by
    rcases hx with ⟨p,hp,rfl⟩
    exact ne_of_gt (A₀.phaseMetricRead_positive i h e he hi (hCS hp).2 (hactiveC p hp)).2
  obtain ⟨V,hV,hCV,γ,hγ,hγeq,B,hB,hbound,_⟩ := A₀.phase_gauss_representative i hi h
    (hC.image baseEquiv.continuous) hactiveR hdetR
  have hmem (j : ι) (x : SmallModes.Base) (hx : x ∈ Curves j) : x ∈ baseEquiv '' C := by
    exact ⟨baseEquiv.symm x,hCurveC j x hx,baseEquiv.apply_symm_apply x⟩
  have hmemE (x : SmallModes.Base) (hx : x ∈ E) : x ∈ baseEquiv '' C :=
    ⟨baseEquiv.symm x,hEC x hx,baseEquiv.apply_symm_apply x⟩
  have hγbound (x : SmallModes.Base) (hx : x ∈ baseEquiv '' C) : -B ≤ γ x :=
    (abs_le.mp (hbound x hx)).1
  apply data.independent_constructed_circular_primitive_boundary A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
    slopeBound hSlope hb hc (fun _ => hγ) hbc B (le_trans (by norm_num) hB)
    (fun j x hx => hγbound x (hmem j x hx))
    (fun j x hx hz => ?_) S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
    h htarget hC hCS hCurveC
    (fun j x hx => hactiveR x (hmem j x hx))
    (fun j x hx => le_of_eq (hγeq x (hCV (hmem j x hx))))
    hEC (fun x hx => hactiveR x (hmemE x hx))
    (fun x hx => ?_)
  · rw [hγeq x (hCV (hmem j x hx))]
    exact hold j x hx hz
  · rw [← hγeq x (hCV (hmemE x hx))]
    exact hγbound x (hmemE x hx)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance preservingCircularBoundaryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance preservingCircularBoundaryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance preservingCircularBoundaryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance preservingCircularBoundaryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance preservingCircularBoundarySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance preservingCircularBoundarySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem preserving_circular_primitive_boundary [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (data.A.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (data.A.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, data.A.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (data.A.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + (coordinateGauss (fun y => data.A.phaseMetricRead i e.symm h y 0)
        (fun y => data.A.phaseMetricRead i e.symm h y 1)
        (fun y => data.A.phaseMetricRead i e.symm h y 2) x)*(b j x)^2)
 :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := data.A.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hactiveR (x : SmallModes.Base) (hx : x ∈ baseEquiv '' C) :
      data.A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0 := by
    rcases hx with ⟨p,hp,rfl⟩
    simpa only [baseEquiv.symm_apply_apply] using hactiveC p hp
  have hdetR (x : SmallModes.Base) (hx : x ∈ baseEquiv '' C) :
      data.A.phaseMetricRead i e.symm h x 0 * data.A.phaseMetricRead i e.symm h x 2 -
        (data.A.phaseMetricRead i e.symm h x 1)^2 ≠ 0 := by
    rcases hx with ⟨p,hp,rfl⟩
    exact ne_of_gt (data.A.phaseMetricRead_positive i h e he hi (hCS hp).2 (hactiveC p hp)).2
  obtain ⟨V,hV,hCV,γ,hγ,hγeq,B,hB,hbound,_⟩ := data.A.phase_gauss_representative i hi h
    (hC.image baseEquiv.continuous) hactiveR hdetR
  have hmem (j : ι) (x : SmallModes.Base) (hx : x ∈ Curves j) : x ∈ baseEquiv '' C := by
    exact ⟨baseEquiv.symm x,hCurveC j x hx,baseEquiv.apply_symm_apply x⟩
  have hmemE (x : SmallModes.Base) (hx : x ∈ E) : x ∈ baseEquiv '' C :=
    ⟨baseEquiv.symm x,hEC x hx,baseEquiv.apply_symm_apply x⟩
  have hγbound (x : SmallModes.Base) (hx : x ∈ baseEquiv '' C) : -B ≤ γ x :=
    (abs_le.mp (hbound x hx)).1
  apply data.constructed_circular_primitive_boundary hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
    slopeBound hSlope hb hc (fun _ => hγ) hbc B (le_trans (by norm_num) hB)
    (fun j x hx => hγbound x (hmem j x hx))
    (fun j x hx hz => ?_) S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
    h htarget hC hCS hCurveC
    (fun j x hx => hactiveR x (hmem j x hx))
    (fun j x hx => le_of_eq (hγeq x (hCV (hmem j x hx))))
    hEC (fun x hx => hactiveR x (hmemE x hx))
    (fun x hx => ?_)
  · rw [hγeq x (hCV (hmem j x hx))]
    exact hold j x hx hz
  · rw [← hγeq x (hCV (hmemE x hx))]
    exact hγbound x (hmemE x hx)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_preservingCircularNormalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_preservingCircularNormalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_preservingCircularNormalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_preservingCircularNormalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_preservingCircularNormalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_preservingCircularNormalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_preserving_circular_primitive_normal [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (A₀.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (A₀.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, A₀.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (A₀.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + (coordinateGauss (fun y => A₀.phaseMetricRead i e.symm h y 0)
        (fun y => A₀.phaseMetricRead i e.symm h y 1)
        (fun y => A₀.phaseMetricRead i e.symm h y 2) x)*(b j x)^2)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := A₀.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      (∃ U₀ : Set SmallModes.Base, IsOpen U₀ ∧ baseEquiv '' C ⊆ U₀ ∧
        ∃ ν : SmallModes.Base → NormalFrame.Vec, ContDiffOn ℝ ∞ ν U₀ ∧
          (∀ p ∈ U₀, ν p ⬝ᵥ ν p = 1) ∧
          (∀ p ∈ U₀, ∀ v : SmallModes.Base,
            SmallModes.coordDeriv v (A₀.phaseRealChartMap i e.symm W) p ⬝ᵥ ν p = 0) ∧
          (∀ p ∈ U₀, p ∉ V → ν p =
            profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z p)) ∧
          (∀ j p, p ∈ Curves j → ν p ≠ -normalize
            (realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j p,c j p) (b j p,c j p) p)) ∧
          ∀ j,
            let H := A₀.phaseRealChartMap i e.symm W
            let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
              (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) (x j)
            0 < orderedCrossing H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ ∧
            0 < orderedCrossing H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ ∧
            0 < realSecondForm H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j) ∧
            0 < realSecondForm H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hrest⟩ :=
    data.independent_preserving_circular_primitive_boundary A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
      slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
      h htarget hC hCS hCurveC hactiveC hEC hold ε hε ζ hζ
  let H := A₀.phaseRealChartMap i e.symm W
  let Y : ι → SmallModes.Base → SmallModes.Base := fun j p => (b j p,c j p)
  have hmem (j : ι) (p : SmallModes.Base) (hp : p ∈ Curves j) : p ∈ baseEquiv '' C :=
    ⟨baseEquiv.symm p,hCurveC j p hp,baseEquiv.apply_symm_apply p⟩
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,hνavoid,hνcross⟩ :=
    compact_slope_crossing_normal (T := baseEquiv '' C) (A₀.phaseRealChartMap_smooth i hi hW.1) z hV
      (by rintro _ ⟨p,hp,rfl⟩; exact hreg p hp) Y (fun j => (hb j).prodMk (hc j))
      left right x hxinj
      (fun j => ⟨baseEquiv.symm (x j),hEC _ (hxE j),baseEquiv.apply_symm_apply _⟩)
      hxV Curves (fun j => (hCurves j).isClosed) honly
      (fun j p _ hp => (havoid j p hp).2) hfirst slopeBound hslopes
      (coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy))
      (fun j => hcross (x j) (hxE j))
  refine ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,?_,hrest⟩
  exact ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,
    (fun j p hp => hνavoid j p (hmem j p hp) hp),hνcross⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes
private lemma scalar_partial_smooth_AmplitudeBoundaryMetric {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (v : Base) :
    ContDiff ℝ ∞ (coordDeriv v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma scalar_partial_mul {f g : Base → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v p : Base) :
    coordDeriv v (fun x => f x*g x) p = coordDeriv v f p*g p+f p*coordDeriv v g p := by
  unfold coordDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring
private lemma scalar_partial_add {f g : Base → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v p : Base) :
    coordDeriv v (fun x => f x+g x) p = coordDeriv v f p+coordDeriv v g p := by
  unfold coordDeriv
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl
lemma square_twoJet_zero {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) {p : Base}
    (hzero : a p = 0) (hnonneg : ∀ᶠ q in 𝓝 p, 0 ≤ a q) :
    (fun q => (a q)^2) p = 0 ∧
      (∀ v, coordDeriv v (fun q => (a q)^2) p = 0) ∧
      ∀ v w, coordDeriv v (coordDeriv w (fun q => (a q)^2)) p = 0 := by
  have hmin : IsLocalMin a p := by simpa only [IsLocalMin,IsMinFilter,hzero] using hnonneg
  have hda : fderiv ℝ a p = 0 := hmin.fderiv_eq_zero
  have hd (v : Base) : coordDeriv v a p = 0 := by simp [coordDeriv,hda]
  have heq (w : Base) : coordDeriv w (fun q => (a q)^2) =
      fun q => coordDeriv w a q*a q+a q*coordDeriv w a q := by
    funext q
    simpa only [pow_two] using scalar_partial_mul ha ha w q
  refine ⟨by simp [hzero],?_,?_⟩
  · intro v
    rw [heq]
    simp [hzero]
  · intro v w
    rw [heq,scalar_partial_add ((scalar_partial_smooth_AmplitudeBoundaryMetric ha w).mul ha)
      (ha.mul (scalar_partial_smooth_AmplitudeBoundaryMetric ha w)),
      scalar_partial_mul (scalar_partial_smooth_AmplitudeBoundaryMetric ha w) ha,
      scalar_partial_mul ha (scalar_partial_smooth_AmplitudeBoundaryMetric ha w)]
    simp [hzero,hd]
lemma coordinateGauss_add_square_boundary {E F G a : Base → ℝ}
    (hE : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ a) {p : Base}
    (hzero : a p = 0) (hnonneg : ∀ᶠ q in 𝓝 p, 0 ≤ a q) :
    coordinateGauss (fun q => E q+(a q)^2) F G p = coordinateGauss E F G p := by
  obtain ⟨hz,hd,hdd⟩ := square_twoJet_zero ha hzero hnonneg
  have hsq : ContDiff ℝ ∞ (fun q => (a q)^2) := ha.pow 2
  have hfirst (v : Base) : coordDeriv v (fun q => E q+(a q)^2) =
      fun q => coordDeriv v E q+coordDeriv v (fun q => (a q)^2) q := by
    funext q
    exact scalar_partial_add hE hsq v q
  have hsecond (v w : Base) : coordDeriv v (coordDeriv w (fun q => E q+(a q)^2)) p =
      coordDeriv v (coordDeriv w E) p := by
    rw [hfirst,scalar_partial_add (scalar_partial_smooth_AmplitudeBoundaryMetric hE w)
      (scalar_partial_smooth_AmplitudeBoundaryMetric hsq w),hdd,add_zero]
  unfold coordinateGauss
  rw [hsecond]
  simp only [hfirst,hd,hzero,zero_pow (by decide : 2 ≠ 0),add_zero]
lemma factor_square_twoJet_zero {a f : Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) {p : Base} (hzero : a p = 0)
    (hnonneg : ∀ᶠ q in 𝓝 p, 0 ≤ a q) :
    (fun q => f q*(a q)^2) p = 0 ∧
      (∀ v, coordDeriv v (fun q => f q*(a q)^2) p = 0) ∧
      ∀ v w, coordDeriv v (coordDeriv w (fun q => f q*(a q)^2)) p = 0 := by
  obtain ⟨hz,hd,hdd⟩ := square_twoJet_zero ha hzero hnonneg
  have hsq : ContDiff ℝ ∞ (fun q => (a q)^2) := ha.pow 2
  have heq (w : Base) : coordDeriv w (fun q => f q*(a q)^2) =
      fun q => coordDeriv w f q*(a q)^2+f q*coordDeriv w (fun q => (a q)^2) q := by
    funext q
    exact scalar_partial_mul hf hsq w q
  refine ⟨by simp [hzero],?_,?_⟩
  · intro v
    rw [heq]
    simp only [hz,hd,mul_zero,add_zero]
  · intro v w
    rw [heq,scalar_partial_add ((scalar_partial_smooth_AmplitudeBoundaryMetric hf w).mul hsq)
      (hf.mul (scalar_partial_smooth_AmplitudeBoundaryMetric hsq w)),
      scalar_partial_mul (scalar_partial_smooth_AmplitudeBoundaryMetric hf w) hsq,
      scalar_partial_mul hf (scalar_partial_smooth_AmplitudeBoundaryMetric hsq w)]
    simp only [hz,hd,hdd,mul_zero,add_zero]
lemma coordinateGauss_add_factor_square_boundary {E F G a f : Base → ℝ}
    (hE : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) {p : Base}
    (hzero : a p = 0) (hnonneg : ∀ᶠ q in 𝓝 p, 0 ≤ a q) :
    coordinateGauss (fun q => E q+f q*(a q)^2) F G p = coordinateGauss E F G p := by
  obtain ⟨hz,hd,hdd⟩ := factor_square_twoJet_zero ha hf hzero hnonneg
  have hsq : ContDiff ℝ ∞ (fun q => f q*(a q)^2) := hf.mul (ha.pow 2)
  have hfirst (v : Base) : coordDeriv v (fun q => E q+f q*(a q)^2) =
      fun q => coordDeriv v E q+coordDeriv v (fun q => f q*(a q)^2) q := by
    funext q
    exact scalar_partial_add hE hsq v q
  have hsecond (v w : Base) : coordDeriv v (coordDeriv w (fun q => E q+f q*(a q)^2)) p =
      coordDeriv v (coordDeriv w E) p := by
    rw [hfirst,scalar_partial_add (scalar_partial_smooth_AmplitudeBoundaryMetric hE w)
      (scalar_partial_smooth_AmplitudeBoundaryMetric hsq w),hdd,add_zero]
  unfold coordinateGauss
  rw [hsecond]
  simp only [hfirst,hd,hz,add_zero]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.JetPolynomial
lemma tensorCoordinatePullback_inverse
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {p : Base} (hp : p ∈ e.target) (H : PhaseMean.Tensor) :
    tensorCoordinatePullbackValue e.symm p (tensorCoordinatePullbackValue e (e.symm p) H) = H := by
  have hinv : e ∘ e.symm =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact e.right_inv hq
  have hchain : (fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p) =
      ContinuousLinearMap.id ℝ Base := by
    rw [← fderiv_comp p (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
      hinv.fderiv_eq,fderiv_id]
  have hcancel (v : SmallModes.Base) :
      tensorCoordinateDerivative e (e.symm p) (tensorCoordinateDerivative e.symm p v) = v := by
    change planeCoordinateIsometry
      ((fderiv ℝ e (e.symm p)) (planeCoordinateIsometry.symm
        (planeCoordinateIsometry ((fderiv ℝ e.symm p) (planeCoordinateIsometry.symm v))))) = v
    rw [LinearIsometryEquiv.symm_apply_apply]
    change planeCoordinateIsometry (((fderiv ℝ e (e.symm p)).comp
      (fderiv ℝ e.symm p)) (planeCoordinateIsometry.symm v)) = v
    rw [hchain,ContinuousLinearMap.id_apply,LinearIsometryEquiv.apply_symm_apply]
  funext j
  change PhaseMean.evaluate (PhaseMean.pullback (tensorCoordinateDerivative e (e.symm p)) H)
    (tensorCoordinateDerivative e.symm p (PhaseMean.firstDirection j))
    (tensorCoordinateDerivative e.symm p (PhaseMean.secondDirection j)) = H j
  rw [PhaseMean.evaluate_pullback,hcancel,hcancel]
  fin_cases j <;> simp [PhaseMean.evaluate,PhaseMean.firstDirection,PhaseMean.secondDirection,SmallModes.dx,SmallModes.dy]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
local instance selfReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance selfReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance selfReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance selfReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance selfReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance selfReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorChartRead_restore_self (i : A.centers) (f : Base → PhaseMean.Tensor)
    {x : Base} (hx : x ∈ (chart (i : M)).target)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    A.tensorChartRead i (A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (f y))) x = f x := by
  have hb := A.tensorTriv_domain i ((chart (i : M)).map_target hx)
  change fiberToThree (localize (i : M) (A.outer i)
    (A.bundleComponent A.tensorTriv i (A.bundleRestore A.tensorTriv i (fun y => fiberFromThree (f y)))) x) = _
  rw [localize,indicator_of_mem hx]
  simp only [ho,one_pow,one_smul,bundleComponent,bundleRestore,
    (chart (i : M)).right_inv hx]
  rw [(A.tensorTriv i).continuousLinearMapAt_symmL hb,fiberToThree_fromThree]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates
local instance primitiveReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance primitiveReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseMetricRead_primitive (i : A.centers)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (g h : SmoothMetric M) (χ : Base → ℝ) (a : SmallModes.Base → ℝ)
    (htarget : h.inner = g.inner + A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {p : Base} (hp : p ∈ e.target) (hactive : A.chartWeight i (e.symm p) ≠ 0) :
    A.phaseMetricRead i e.symm h (baseEquiv p) =
      A.phaseMetricRead i e.symm g (baseEquiv p) +
        χ (e.symm p) • ![(a (baseEquiv p))^2,0,0] := by
  have hx : e.symm p ∈ (chart (i : M)).target := by
    by_contra hn
    simp [chartWeight,hn] at hactive
  have hw : A.weight i ((chart (i : M)).symm (e.symm p)) ≠ 0 := by
    simpa only [chartWeight,indicator_of_mem hx] using hactive
  have ho := A.outer_one i _ (subset_tsupport (A.weight i) hw)
  simp only [phaseMetricRead,baseEquiv.symm_apply_apply]
  rw [htarget,A.tensorChartRead_add,Pi.add_apply,map_add,
    A.tensorChartRead_restore_self i _ hx ho,localizedTensorPullback,map_smul,e.right_inv hp,
    tensorCoordinatePullback_inverse e he hi hp]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates
local instance boundaryGaussReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance boundaryGaussReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance boundaryGaussReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance boundaryGaussReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance boundaryGaussReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance boundaryGaussReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseMetricRead_primitive_germ (i : A.centers)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (g h : SmoothMetric M) (χ : Base → ℝ) (a : SmallModes.Base → ℝ)
    (htarget : h.inner = g.inner + A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {x : SmallModes.Base} (hx : baseEquiv.symm x ∈ e.target)
    (hactive : A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0) :
    A.phaseMetricRead i e.symm h =ᶠ[𝓝 x] fun y => A.phaseMetricRead i e.symm g y +
      χ (e.symm (baseEquiv.symm y)) • ![(a y)^2,0,0] := by
  have ht := (e.open_target.preimage baseEquiv.symm.continuous).mem_nhds hx
  have hn := (isOpen_ne.preimage ((A.chartWeight_smooth i).continuous.comp
    (hi.continuous.comp baseEquiv.symm.continuous))).mem_nhds hactive
  filter_upwards [ht,hn] with y hy hya
  have hh := A.phaseMetricRead_primitive i e he hi g h χ a htarget hy hya
  simpa only [baseEquiv.apply_symm_apply] using hh
lemma phase_primitive_gauss_zero (i : A.centers)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (g h : SmoothMetric M) {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (htarget : h.inner = g.inner + A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {x : SmallModes.Base} (hx : baseEquiv.symm x ∈ e.target)
    (hactive : A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hz : a x = 0) (hnonneg : ∀ᶠ y in 𝓝 x, 0 ≤ a y) :
    RealModes.coordinateGauss (fun y => A.phaseMetricRead i e.symm h y 0)
      (fun y => A.phaseMetricRead i e.symm h y 1) (fun y => A.phaseMetricRead i e.symm h y 2) x =
    RealModes.coordinateGauss (fun y => A.phaseMetricRead i e.symm g y 0)
      (fun y => A.phaseMetricRead i e.symm g y 1) (fun y => A.phaseMetricRead i e.symm g y 2) x := by
  have heq := A.phaseMetricRead_primitive_germ i e he hi g h χ a htarget hx hactive
  have h0 := heq.mono (fun y hy => congrFun hy 0)
  have h1 : (fun y => A.phaseMetricRead i e.symm h y 1) =ᶠ[𝓝 x]
      (fun y => A.phaseMetricRead i e.symm g y 1) :=
    heq.mono (fun y hy => by simpa using congrFun hy 1)
  have h2 : (fun y => A.phaseMetricRead i e.symm h y 2) =ᶠ[𝓝 x]
      (fun y => A.phaseMetricRead i e.symm g y 2) :=
    heq.mono (fun y hy => by simpa using congrFun hy 2)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero] at h0
  rw [RealModes.coordinateGauss_germ h0 h1 h2]
  exact RealModes.coordinateGauss_add_factor_square_boundary
    (contDiff_pi.mp (A.phaseMetricRead_smooth i hi g) 0) ha
    (hχ.comp (hi.comp baseEquiv.symm.contDiff)) hz hnonneg
lemma phase_primitive_boundary_crossing (i : A.centers)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (h : SmoothMetric M) {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    (htarget : h.inner = g.inner + A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {x : SmallModes.Base} (hx : baseEquiv.symm x ∈ e.target)
    (hactive : A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0)
    (hz : a x = 0) (hnonneg : ∀ᶠ y in 𝓝 x, 0 ≤ a y)
    (hD : NormalFrame.gramDet
      (SmallModes.coordDeriv SmallModes.dx (A.phaseRealChartMap i e.symm F) x)
      (SmallModes.coordDeriv SmallModes.dy (A.phaseRealChartMap i e.symm F) x) ≠ 0)
    (hB : RealModes.realSecondForm (A.phaseRealChartMap i e.symm F)
      SmallModes.dy SmallModes.dy x ≠ 0) (b c : ℝ) :
    let H := A.phaseRealChartMap i e.symm F
    let κ := RealModes.coordinateGaussianCurvature
      (RealModes.realMetric H SmallModes.dx SmallModes.dx)
      (RealModes.realMetric H SmallModes.dx SmallModes.dy)
      (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
    VelocityFrame.orderedCrossing H SmallModes.dy (b,c) x κ =
      ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx H) x ⬝ᵥ
        VelocityFrame.normalize (RealModes.realSecondForm H SmallModes.dy SmallModes.dy x))*b +
        Real.sqrt (RealModes.realSecondForm H SmallModes.dy SmallModes.dy x ⬝ᵥ
          RealModes.realSecondForm H SmallModes.dy SmallModes.dy x)*c)^2 +
        (RealModes.coordinateGauss (fun y => A.phaseMetricRead i e.symm h y 0)
          (fun y => A.phaseMetricRead i e.symm h y 1)
          (fun y => A.phaseMetricRead i e.symm h y 2) x)*b^2 := by
  dsimp only
  rw [VelocityFrame.orderedCrossing_dy (A.phaseRealChartMap_smooth i hi hF.1) x hD hB,
    ← RealModes.coordinateGauss_eq_curvature_mul _ _ hD,
    A.phaseGauss_isometry i hi hF hactive,
    ← A.phase_primitive_gauss_zero i e he hi g h hχ ha htarget hx hactive hz hnonneg]
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance preservingCircularNormalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance preservingCircularNormalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance preservingCircularNormalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance preservingCircularNormalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance preservingCircularNormalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance preservingCircularNormalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem preserving_circular_primitive_normal [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (data.A.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (data.A.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, data.A.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (data.A.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + (coordinateGauss (fun y => data.A.phaseMetricRead i e.symm h y 0)
        (fun y => data.A.phaseMetricRead i e.symm h y 1)
        (fun y => data.A.phaseMetricRead i e.symm h y 2) x)*(b j x)^2)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := data.A.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      (∃ U₀ : Set SmallModes.Base, IsOpen U₀ ∧ baseEquiv '' C ⊆ U₀ ∧
        ∃ ν : SmallModes.Base → NormalFrame.Vec, ContDiffOn ℝ ∞ ν U₀ ∧
          (∀ p ∈ U₀, ν p ⬝ᵥ ν p = 1) ∧
          (∀ p ∈ U₀, ∀ v : SmallModes.Base,
            SmallModes.coordDeriv v (data.A.phaseRealChartMap i e.symm W) p ⬝ᵥ ν p = 0) ∧
          (∀ p ∈ U₀, p ∉ V → ν p =
            profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z p)) ∧
          (∀ j p, p ∈ Curves j → ν p ≠ -normalize
            (realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j p,c j p) (b j p,c j p) p)) ∧
          ∀ j,
            let H := data.A.phaseRealChartMap i e.symm W
            let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
              (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) (x j)
            0 < orderedCrossing H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ ∧
            0 < orderedCrossing H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ ∧
            0 < realSecondForm H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j) ∧
            0 < realSecondForm H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hrest⟩ :=
    data.preserving_circular_primitive_boundary hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
      slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
      h htarget hC hCS hCurveC hactiveC hEC hold ε hε ζ hζ
  let H := data.A.phaseRealChartMap i e.symm W
  let Y : ι → SmallModes.Base → SmallModes.Base := fun j p => (b j p,c j p)
  have hmem (j : ι) (p : SmallModes.Base) (hp : p ∈ Curves j) : p ∈ baseEquiv '' C :=
    ⟨baseEquiv.symm p,hCurveC j p hp,baseEquiv.apply_symm_apply p⟩
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,hνavoid,hνcross⟩ :=
    compact_slope_crossing_normal (T := baseEquiv '' C) (data.A.phaseRealChartMap_smooth i hi hW.1) z hV
      (by rintro _ ⟨p,hp,rfl⟩; exact hreg p hp) Y (fun j => (hb j).prodMk (hc j))
      left right x hxinj
      (fun j => ⟨baseEquiv.symm (x j),hEC _ (hxE j),baseEquiv.apply_symm_apply _⟩)
      hxV Curves (fun j => (hCurves j).isClosed) honly
      (fun j p _ hp => (havoid j p hp).2) hfirst slopeBound hslopes
      (coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy))
      (fun j => hcross (x j) (hxE j))
  refine ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,?_,hrest⟩
  exact ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,
    (fun j p hp => hνavoid j p (hmem j p hp) hp),hνcross⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_geometricCircularNormalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_geometricCircularNormalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_geometricCircularNormalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_geometricCircularNormalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_geometricCircularNormalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_geometricCircularNormalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_geometric_circular_primitive_normal [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (A₀.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (A₀.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (ha0 : ∀ p, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, A₀.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      let H := A₀.phaseRealChartMap i e.symm F
      let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) x
      0 < orderedCrossing H SmallModes.dy (b j x,c j x) x κ)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (A₀.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := A₀.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      (∃ U₀ : Set SmallModes.Base, IsOpen U₀ ∧ baseEquiv '' C ⊆ U₀ ∧
        ∃ ν : SmallModes.Base → NormalFrame.Vec, ContDiffOn ℝ ∞ ν U₀ ∧
          (∀ p ∈ U₀, ν p ⬝ᵥ ν p = 1) ∧
          (∀ p ∈ U₀, ∀ v : SmallModes.Base,
            SmallModes.coordDeriv v (A₀.phaseRealChartMap i e.symm W) p ⬝ᵥ ν p = 0) ∧
          (∀ p ∈ U₀, p ∉ V → ν p =
            profilePreferred (realBoundaryProfile (A₀.phaseRealChartMap i e.symm W) z p)) ∧
          (∀ j p, p ∈ Curves j → ν p ≠ -normalize
            (realSecondForm (A₀.phaseRealChartMap i e.symm W) (b j p,c j p) (b j p,c j p) p)) ∧
          ∀ j,
            let H := A₀.phaseRealChartMap i e.symm W
            let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
              (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) (x j)
            0 < orderedCrossing H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ ∧
            0 < orderedCrossing H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ ∧
            0 < realSecondForm H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j) ∧
            0 < realSecondForm H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hFiso : IsSmoothIsometricImmersion M g F := ⟨hF,fun p v w => by rw [hmetric]; rfl⟩
  have hs : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (A₀.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + (coordinateGauss (fun y => A₀.phaseMetricRead i e.symm h y 0)
        (fun y => A₀.phaseMetricRead i e.symm h y 1)
        (fun y => A₀.phaseMetricRead i e.symm h y 2) x)*(b j x)^2 := by
    intro j x hx hz
    have hcx := hCurveC j x hx
    have hd := RealModes.gramDet_ne_zero_of_injective _ (hI x (hTU (hCurvesT j hx)))
    rw [← A₀.phase_primitive_boundary_crossing i e he hi hFiso h hχ ha htarget
      (hCS hcx).2 (hactiveC _ hcx) hz (Filter.Eventually.of_forall ha0) hd
      (hboundary x (hCurvesT j hx) hz).1 (b j x) (c j x)]
    exact hold j x hx hz
  exact data.independent_preserving_circular_primitive_normal A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess (fun p _ => ha0 p) hboundary hCurves hCurvesT hP hlocal
    hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
    ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hs left right x hxinj hxE
    hV hxV honly hfirst hslopes
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance geometricCircularNormalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance geometricCircularNormalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance geometricCircularNormalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance geometricCircularNormalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance geometricCircularNormalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance geometricCircularNormalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem geometric_circular_primitive_normal [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (data.A.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (data.A.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (ha0 : ∀ p, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, data.A.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      let H := data.A.phaseRealChartMap i e.symm F
      let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) x
      0 < orderedCrossing H SmallModes.dy (b j x,c j x) x κ)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      (∀ p ∈ C, realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z (baseEquiv p) ∈
        regularBoundaryProfiles) ∧
      (∀ j x, x ∈ Curves j →
        RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j x,c j x) (b j x,c j x) x ≠ 0 ∧
        VelocityFrame.normalize (RealModes.realSecondForm (data.A.phaseRealChartMap i e.symm W)
          (b j x,c j x) (b j x,c j x) x) ≠
          -profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z x)) ∧
      (∀ x ∈ E, ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        let H := data.A.phaseRealChartMap i e.symm W
        let κ := RealModes.coordinateGaussianCurvature
          (RealModes.realMetric H SmallModes.dx SmallModes.dx)
          (RealModes.realMetric H SmallModes.dx SmallModes.dy)
          (RealModes.realMetric H SmallModes.dy SmallModes.dy) x
        0 < orderedCrossing H (1,r) (1,s) x κ ∧ 0 < orderedCrossing H (1,s) (1,r) x κ ∧
        ((0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x) ∧
          0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ profilePreferred (realBoundaryProfile H z x)) ∨
         (0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ RealModes.realSecondForm H (1,s) (1,s) x ∧
          ∃ w : NormalFrame.Vec, profilePreferred (realBoundaryProfile H z x) ⬝ᵥ w = 0 ∧
            0 < RealModes.realSecondForm H (1,r) (1,r) x ⬝ᵥ w ∧
            0 < RealModes.realSecondForm H (1,s) (1,s) x ⬝ᵥ w))) ∧
      (∃ U₀ : Set SmallModes.Base, IsOpen U₀ ∧ baseEquiv '' C ⊆ U₀ ∧
        ∃ ν : SmallModes.Base → NormalFrame.Vec, ContDiffOn ℝ ∞ ν U₀ ∧
          (∀ p ∈ U₀, ν p ⬝ᵥ ν p = 1) ∧
          (∀ p ∈ U₀, ∀ v : SmallModes.Base,
            SmallModes.coordDeriv v (data.A.phaseRealChartMap i e.symm W) p ⬝ᵥ ν p = 0) ∧
          (∀ p ∈ U₀, p ∉ V → ν p =
            profilePreferred (realBoundaryProfile (data.A.phaseRealChartMap i e.symm W) z p)) ∧
          (∀ j p, p ∈ Curves j → ν p ≠ -normalize
            (realSecondForm (data.A.phaseRealChartMap i e.symm W) (b j p,c j p) (b j p,c j p) p)) ∧
          ∀ j,
            let H := data.A.phaseRealChartMap i e.symm W
            let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
              (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) (x j)
            0 < orderedCrossing H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ ∧
            0 < orderedCrossing H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ ∧
            0 < realSecondForm H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j) ∧
            0 < realSecondForm H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
        ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  have hFiso : IsSmoothIsometricImmersion M g F := ⟨hF,fun p v w => by rw [hmetric]; rfl⟩
  have hs : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      0 < ((SmallModes.coordDeriv SmallModes.dy (SmallModes.coordDeriv SmallModes.dx
        (data.A.phaseRealChartMap i e.symm F)) x ⬝ᵥ
        normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x))*b j x +
        Real.sqrt (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x ⬝ᵥ
          realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy x)*c j x)^2 + (coordinateGauss (fun y => data.A.phaseMetricRead i e.symm h y 0)
        (fun y => data.A.phaseMetricRead i e.symm h y 1)
        (fun y => data.A.phaseMetricRead i e.symm h y 2) x)*(b j x)^2 := by
    intro j x hx hz
    have hcx := hCurveC j x hx
    have hd := RealModes.gramDet_ne_zero_of_injective _ (hI x (hTU (hCurvesT j hx)))
    rw [← data.A.phase_primitive_boundary_crossing i e he hi hFiso h hχ ha htarget
      (hCS hcx).2 (hactiveC _ hcx) hz (Filter.Eventually.of_forall ha0) hd
      (hboundary x (hCurvesT j hx) hz).1 (b j x) (c j x)]
    exact hold j x hx hz
  exact data.preserving_circular_primitive_normal hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess (fun p _ => ha0 p) hboundary hCurves hCurvesT hP hlocal
    hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
    ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hs left right x hxinj hxE
    hV hxV honly hfirst hslopes
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_globalCircularNormalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_globalCircularNormalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_globalCircularNormalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_globalCircularNormalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_globalCircularNormalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_globalCircularNormalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_global_circular_primitive_normal [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (A₀.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (A₀.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (ha0 : ∀ p, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, A₀.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      let H := A₀.phaseRealChartMap i e.symm F
      let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) x
      0 < orderedCrossing H SmallModes.dy (b j x,c j x) x κ)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B : SmoothingAtlas M) (curves : ι → PhaseBoundaryCurve B)
    (n₀ : PreferredNormal F)
    (hglobal : ∀ j p, p ∈ (curves j).carrier → (curves j).second F p ≠ 0 ∧
      spaceCoordinates (n₀.vector p) ≠ -normalize ((curves j).second F p))
    {D : Set M} (hD : IsOpen D) (hDr : interior (closure D) = D)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDw : ∀ p ∈ closure D, A₀.weight i p ≠ 0)
    (E₀ : Set M) (hE₀ : E₀.Finite) (hE₀f : Disjoint E₀ (frontier D))
    (hsupport : A₀.phaseSurfaceSupport i e K = closure D)
    (hDC : ∀ p ∈ closure D, e (chart (i : M) p) ∈ C)
    (hcurveChart : ∀ j p, p ∈ (curves j).carrier → p ∈ closure D →
      baseEquiv (e (chart (i : M) p)) ∈ Curves j)
    (hvector : ∀ j p, p ∈ (curves j).carrier → p ∈ closure D →
      (b j (baseEquiv (e (chart (i : M) p))),c j (baseEquiv (e (chart (i : M) p)))) =
        fderiv ℝ (surfacePhaseTransition ((curves j).index : M) (curves j).phase (i : M) e)
          ((curves j).coordinate p) SmallModes.dy)
    (hworldBoundary : ∀ p ∈ frontier D,
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy
        (baseEquiv (e (chart (i : M) p))) ≠ 0 ∧
      spaceCoordinates (n₀.vector p) ≠ -normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F)
        SmallModes.dy SmallModes.dy (baseEquiv (e (chart (i : M) p)))))
    (haFrontier : ∀ p ∈ frontier D, a (baseEquiv (e (chart (i : M) p))) = 0)
    (hpositive : ∀ j p, p ∈ (curves j).carrier → p ∈ frontier D →
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n₀.vector p))
    (hVfrontier : ∀ p ∈ frontier D, baseEquiv (e (chart (i : M) p)) ∉ V)
    (hσD : ∀ j, (surfacePhaseChart (i : M) e).symm (x j) ∈ E₀ ∩ D) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W,
        (∀ j p, p ∈ (curves j).carrier → (curves j).second W p ≠ 0 ∧
          spaceCoordinates (N.vector p) ≠ -normalize ((curves j).second W p)) ∧
        (∀ p ∈ E₀, p ∉ D → N.vector p = A₀.unitProjectedNormalField W n₀.vector p) ∧
        (∀ j,
          let H := A₀.phaseRealChartMap i e.symm W
          let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
            (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) (x j)
          let p := (surfacePhaseChart (i : M) e).symm (x j)
          0 < orderedCrossing H (b (left j) (x j),c (left j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) κ ∧
          0 < orderedCrossing H (b (right j) (x j),c (right j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) κ ∧
          0 < realSecondForm H (b (left j) (x j),c (left j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ spaceCoordinates (N.vector p) ∧
          0 < realSecondForm H (b (right j) (x j),c (right j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ spaceCoordinates (N.vector p)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        A₀.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          A₀.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (A₀.weight i), V =ᶠ[𝓝 p] G) ∧
          ∀ p ∉ A₀.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hFiso : IsSmoothIsometricImmersion M g F := ⟨hF,fun p v w => by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,hextend⟩ := A₀.geometric_normal_extension B hFiso n₀ houter
    curves hglobal i e he hi hD hDr hDs hDe hDw E₀ hE₀ hE₀f
    (fun j p => (b j p,c j p)) (fun j => (hb j).continuous.prodMk (hc j).continuous)
    hvector hworldBoundary hpositive (fun j p hp hpf =>
      hold j _ (hcurveChart j p hp (frontier_subset_closure hpf)) (haFrontier p hpf))
  intro ε hε ζ hζ
  let ε₀ := min ε (ρ/4)
  let ζ₀ := min ζ (ρ/4)
  have hε₀ : 0 < ε₀ := lt_min hε (by positivity)
  have hζ₀ : 0 < ζ₀ := lt_min hζ (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hlocal,hrest⟩ :=
    data.independent_geometric_circular_primitive_normal A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes ε₀ hε₀ ζ₀ hζ₀
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hunit,hnormal,hcanonical,hνavoid,hνcross⟩ := hlocal
  obtain ⟨G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩ := hrest
  have hsmall : ε₀+z^8 < ρ := by
    have hz8 : z^8 ≤ z := calc
      z^8 = z*z^7 := by ring
      _ ≤ z*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
      _ = z := mul_one _
    have heps : ε₀ ≤ ρ/4 := min_le_right _ _
    have hzz : z < ρ/4 := hzζ.trans_le (min_le_right _ _)
    linarith
  have hGF₂ : A₀.WeightedBound 1 2 ε₀ (G-F) := fun j => (hGF j).mono_order (by decide)
  obtain ⟨N,hNav,hNmatch⟩ := hextend G V₀ W hG hV₀ h hW ε₀ (z^8) hε₀.le
    (pow_nonneg hz.le _) hsmall hGF₂ hWV
    (fun p hp => hVsupport p (by rwa [hsupport])) z U₀ hU₀ ν hν hunit hnormal
    (fun p hp => hCU₀ ⟨e (chart (i : M) p),hDC p hp,rfl⟩)
    (fun p hp => hcanonical _ (hCU₀ ⟨e (chart (i : M) p),hDC p (frontier_subset_closure hp),rfl⟩)
      (hVfrontier p hp))
    (fun j p hp hpD => ⟨(havoid j _ (hcurveChart j p hp (subset_closure hpD))).1,
      hνavoid j _ (hcurveChart j p hp (subset_closure hpD))⟩)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hdata,N,hNav,
    (fun p hp hpD => (hNmatch p hp).2 hpD),?_,G,hG,?_,V₀,hV₀,hWV,hVouter,hVsupport⟩
  · intro j
    have hxT : x j ∈ (surfacePhaseChart (i : M) e).target := by
      constructor
      · change baseEquiv.symm (x j) ∈ e.target
        exact (hCS (hEC _ (hxE j))).2
      · change e.symm (baseEquiv.symm (x j)) ∈ (chart (i : M)).target
        have ha := hactiveC _ (hEC _ (hxE j))
        by_contra hh
        simp only [SmoothingAtlas.chartWeight,indicator_of_notMem hh] at ha
        exact ha rfl
    have heq : spaceCoordinates (N.vector ((surfacePhaseChart (i : M) e).symm (x j))) = ν (x j) := by
      rw [(hNmatch _ (hσD j).1).1 (hσD j).2,A₀.phaseNormalLift_coordinates]
      exact congrArg ν ((surfacePhaseChart (i : M) e).right_inv hxT)
    dsimp only
    rw [heq]
    exact hνcross j
  · exact fun j => (hGF j).mono_const (min_le_left _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c d : PhaseBoundaryCurve B)
theorem exterior_crossing_preservation (A : SmoothingAtlas M)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {K : Set M} (hK : IsCompact K) (hKc : K ⊆ c.carrier) (hKd : K ⊆ d.carrier)
    (O : Set M) (hKO : K ⊆ closure O)
    (hpositive : ∀ p ∈ K, 0 < c.second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
      0 < d.second F p ⬝ᵥ spaceCoordinates (n.vector p))
    (hcross : ∀ p ∈ K, 0 < c.crossing d F p ∧ 0 < d.crossing c F p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ∀ h : SmoothMetric M, IsSmoothIsometricImmersion M h W →
      ∀ b a : ℝ, 0 ≤ b → 0 ≤ a → b+a < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 a (W-V) →
      (∀ y ∈ O, V =ᶠ[𝓝 y] G) → ∀ p ∈ K,
      (0 < c.second W p ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField W n.vector p) ∧
       0 < d.second W p ⬝ᵥ spaceCoordinates (A.unitProjectedNormalField W n.vector p)) ∧
      0 < c.crossing d W p ∧ 0 < d.crossing c W p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Q : K → JetPolynomial.Base := fun p => c.phase (chart (c.index : M) p)
  have hQ : Continuous Q := ((chart (c.index : M)).trans c.phase).continuousOn.comp_continuous
    continuous_subtype_val (fun p => c.source (hKc p.property))
  obtain ⟨S,hS,hQS,hSc,_⟩ := CollarVelocity.compact_open_thickening (isCompact_range hQ)
    isOpen_univ (subset_univ _)
  let P := phaseExteriorDomain (c.index : M) c.phase O
  have hP := phaseExteriorDomain_properties (c.index : M) c.phase O
  have hu : Continuous (fun p : K => d.directionIn c p) :=
    (d.directionIn_continuousOn c).comp_continuous continuous_subtype_val
      (fun p => ⟨hKd p.property,hKc p.property⟩)
  have hleft {h : SmoothMetric M} {W : M → Space} (hW : IsSmoothIsometricImmersion M h W)
      (p : K) := c.second_eq W (hKc p.property)
  have hright {h : SmoothMetric M} {W : M → Space} (hW : IsSmoothIsometricImmersion M h W)
      (p : K) := d.second_in_chart c hW (hKd p.property) (hKc p.property)
  have hrev {h : SmoothMetric M} {W : M → Space} (hW : IsSmoothIsometricImmersion M h W)
      (p : K) := d.reverse_crossing_in_chart c hW (hKd p.property) (hKc p.property)
  obtain ⟨ρ,hρ,hpres⟩ := A.compact_phase_exterior_crossing_preservation B hF.1
    (IsSmoothIsometricImmersion.mfderiv_injective hF) n houter c.index c.inverse_smooth hS hSc
    continuous_subtype_val hQ O P (fun y hy => (hP y hy).1) (fun y hy => (hP y hy).2)
    (fun p : K => hKO p.property)
    (fun p : K => ⟨phaseExteriorDomain_closure (c.index : M) c.phase O
      (c.source (hKc p.property)) (hKO p.property),hQS (mem_range_self p)⟩)
    (fun p : K => B.phase_gram_at_source c.index c.phase c.smooth c.inverse_smooth hF
      (c.source (hKc p.property)) (c.active p (hKc p.property)))
    (v := fun _ => dy) (w := fun p : K => d.directionIn c p) continuous_const hu
    (fun p : K => by
      have hh := hpositive p p.property
      rw [hleft hF p,hright hF p] at hh
      exact hh)
    (fun p : K => by
      have hh := hcross p p.property
      rw [hrev hF p] at hh
      exact hh)
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV h hW b a hb ha hba hGF hWV hext p hp
  have hh := hpres G V W hG hV hW.1 b a hb ha hba hGF hWV hext (⟨p,hp⟩ : K)
  rw [hleft hW ⟨p,hp⟩,hright hW ⟨p,hp⟩,hrev hW ⟨p,hp⟩]
  exact hh
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes VelocityFrame
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [Fintype ι]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem finite_exterior_crossing_preservation
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (curves : ι → PhaseBoundaryCurve B)
    {D : Set M} (hDr : interior (closure D) = D)
    {E : Set M} (hE : E.Finite)
    (hold : ∀ j k, j ≠ k → ∀ p ∈ E, p ∈ (curves j).carrier → p ∈ (curves k).carrier →
      (0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
       0 < (curves k).second F p ⬝ᵥ spaceCoordinates (n.vector p)) ∧
      0 < (curves j).crossing (curves k) F p ∧ 0 < (curves k).crossing (curves j) F p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G V W : M → Space,
      ContMDiff planeModel spaceModel ∞ G → ContMDiff planeModel spaceModel ∞ V →
      ∀ h : SmoothMetric M, IsSmoothIsometricImmersion M h W →
      ∀ b a : ℝ, 0 ≤ b → 0 ≤ a → b+a < ρ →
      A.WeightedBound 1 2 b (G-F) → A.WeightedBound 1 2 a (W-V) →
      (∀ p ∉ closure D, V =ᶠ[𝓝 p] G) → ∀ N : PreferredNormal W,
      (∀ p ∈ E, p ∉ D → N.vector p = A.unitProjectedNormalField W n.vector p) →
      ∀ j k, j ≠ k → ∀ p ∈ E, p ∉ D → p ∈ (curves j).carrier → p ∈ (curves k).carrier →
      (0 < (curves j).second W p ⬝ᵥ spaceCoordinates (N.vector p) ∧
       0 < (curves k).second W p ⬝ᵥ spaceCoordinates (N.vector p)) ∧
      0 < (curves j).crossing (curves k) W p ∧ 0 < (curves k).crossing (curves j) W p := by
  classical
  let P := {q : ι × ι // q.1 ≠ q.2}
  let K : P → Set M := fun q => {p | p ∈ E ∧ p ∉ D ∧
    p ∈ (curves q.val.1).carrier ∧ p ∈ (curves q.val.2).carrier}
  have hp (q : P) := (curves q.val.1).exterior_crossing_preservation (curves q.val.2) A
    hF n houter (hE.subset (fun _ h => h.1)).isCompact
    (show K q ⊆ (curves q.val.1).carrier from fun _ h => h.2.2.1)
    (show K q ⊆ (curves q.val.2).carrier from fun _ h => h.2.2.2)
    (closure D)ᶜ (by
      intro p hp
      rw [closure_compl,hDr]
      exact hp.2.1)
    (fun p hp => (hold q.val.1 q.val.2 q.property p hp.1 hp.2.2.1 hp.2.2.2).1)
    (fun p hp => (hold q.val.1 q.val.2 q.property p hp.1 hp.2.2.1 hp.2.2.2).2)
  choose r hr hpres using hp
  obtain ⟨ρ,hρ,_,hle⟩ := finite_positive_threshold r hr
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV h hW b a hb ha hba hGF hWV hext N hN j k hjk p hp hpD hpj hpk
  have hh := hpres ⟨(j,k),hjk⟩ G V W hG hV h hW b a hb ha
    (hba.trans_le (hle ⟨(j,k),hjk⟩)) hGF hWV hext p ⟨hp,hpD,hpj,hpk⟩
  rw [hN p hp hpD]
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance globalCircularNormalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance globalCircularNormalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance globalCircularNormalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance globalCircularNormalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance globalCircularNormalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance globalCircularNormalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem global_circular_primitive_normal [T2Space M] (data : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : data.A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (data.A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (data.A.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (data.A.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (data.A.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (ha0 : ∀ p, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (data.A.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + data.A.bundleRestore data.A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, data.A.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      let H := data.A.phaseRealChartMap i e.symm F
      let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) x
      0 < orderedCrossing H SmallModes.dy (b j x,c j x) x κ)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B : SmoothingAtlas M) (curves : ι → PhaseBoundaryCurve B)
    (n₀ : PreferredNormal F)
    (hglobal : ∀ j p, p ∈ (curves j).carrier → (curves j).second F p ≠ 0 ∧
      spaceCoordinates (n₀.vector p) ≠ -normalize ((curves j).second F p))
    {D : Set M} (hD : IsOpen D) (hDr : interior (closure D) = D)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDw : ∀ p ∈ closure D, data.A.weight i p ≠ 0)
    (E₀ : Set M) (hE₀ : E₀.Finite) (hE₀f : Disjoint E₀ (frontier D))
    (hsupport : data.A.phaseSurfaceSupport i e K = closure D)
    (hDC : ∀ p ∈ closure D, e (chart (i : M) p) ∈ C)
    (hcurveChart : ∀ j p, p ∈ (curves j).carrier → p ∈ closure D →
      baseEquiv (e (chart (i : M) p)) ∈ Curves j)
    (hvector : ∀ j p, p ∈ (curves j).carrier → p ∈ closure D →
      (b j (baseEquiv (e (chart (i : M) p))),c j (baseEquiv (e (chart (i : M) p)))) =
        fderiv ℝ (surfacePhaseTransition ((curves j).index : M) (curves j).phase (i : M) e)
          ((curves j).coordinate p) SmallModes.dy)
    (hworldBoundary : ∀ p ∈ frontier D,
      realSecondForm (data.A.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy
        (baseEquiv (e (chart (i : M) p))) ≠ 0 ∧
      spaceCoordinates (n₀.vector p) ≠ -normalize (realSecondForm (data.A.phaseRealChartMap i e.symm F)
        SmallModes.dy SmallModes.dy (baseEquiv (e (chart (i : M) p)))))
    (haFrontier : ∀ p ∈ frontier D, a (baseEquiv (e (chart (i : M) p))) = 0)
    (hpositive : ∀ j p, p ∈ (curves j).carrier → p ∈ frontier D →
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n₀.vector p))
    (hVfrontier : ∀ p ∈ frontier D, baseEquiv (e (chart (i : M) p)) ∉ V)
    (hσD : ∀ j, (surfacePhaseChart (i : M) e).symm (x j) ∈ E₀ ∩ D) :
    ∀ ε : ℝ, 0 < ε → ∀ ζ : ℝ, 0 < ζ →
    ∃ z : ℝ, 0 < z ∧ z < ζ ∧ z ≤ 1 ∧ ∃ W : M → Space,
      IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W,
        (∀ j p, p ∈ (curves j).carrier → (curves j).second W p ≠ 0 ∧
          spaceCoordinates (N.vector p) ≠ -normalize ((curves j).second W p)) ∧
        (∀ p ∈ E₀, p ∉ D → N.vector p = data.A.unitProjectedNormalField W n₀.vector p) ∧
        (∀ j,
          let H := data.A.phaseRealChartMap i e.symm W
          let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
            (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) (x j)
          let p := (surfacePhaseChart (i : M) e).symm (x j)
          0 < orderedCrossing H (b (left j) (x j),c (left j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) κ ∧
          0 < orderedCrossing H (b (right j) (x j),c (right j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) κ ∧
          0 < realSecondForm H (b (left j) (x j),c (left j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ spaceCoordinates (N.vector p) ∧
          0 < realSecondForm H (b (right j) (x j),c (right j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ spaceCoordinates (N.vector p)) ∧
      ∃ G : M → Space, ∃ _hG : ContMDiff planeModel spaceModel ∞ G,
        data.A.WeightedBound 1 3 ε (G-F) ∧
        ∃ V : M → Space, ContMDiff planeModel spaceModel ∞ V ∧
          data.A.WeightedBound 1 2 (z^8) (W-V) ∧
          (∀ p ∉ tsupport (data.A.weight i), V =ᶠ[𝓝 p] G) ∧
          ∀ p ∉ data.A.phaseSurfaceSupport i e K, V =ᶠ[𝓝 p] G := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hFiso : IsSmoothIsometricImmersion M g F := ⟨hF,fun p v w => by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,hextend⟩ := data.A.geometric_normal_extension B hFiso n₀ data.outer_locally_one
    curves hglobal i e he hi hD hDr hDs hDe hDw E₀ hE₀ hE₀f
    (fun j p => (b j p,c j p)) (fun j => (hb j).continuous.prodMk (hc j).continuous)
    hvector hworldBoundary hpositive (fun j p hp hpf =>
      hold j _ (hcurveChart j p hp (frontier_subset_closure hpf)) (haFrontier p hpf))
  intro ε hε ζ hζ
  let ε₀ := min ε (ρ/4)
  let ζ₀ := min ζ (ρ/4)
  have hε₀ : 0 < ε₀ := lt_min hε (by positivity)
  have hζ₀ : 0 < ζ₀ := lt_min hζ (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hlocal,hrest⟩ :=
    data.geometric_circular_primitive_normal hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes ε₀ hε₀ ζ₀ hζ₀
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hunit,hnormal,hcanonical,hνavoid,hνcross⟩ := hlocal
  obtain ⟨G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩ := hrest
  have hsmall : ε₀+z^8 < ρ := by
    have hz8 : z^8 ≤ z := calc
      z^8 = z*z^7 := by ring
      _ ≤ z*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
      _ = z := mul_one _
    have heps : ε₀ ≤ ρ/4 := min_le_right _ _
    have hzz : z < ρ/4 := hzζ.trans_le (min_le_right _ _)
    linarith
  have hGF₂ : data.A.WeightedBound 1 2 ε₀ (G-F) := fun j => (hGF j).mono_order (by decide)
  obtain ⟨N,hNav,hNmatch⟩ := hextend G V₀ W hG hV₀ h hW ε₀ (z^8) hε₀.le
    (pow_nonneg hz.le _) hsmall hGF₂ hWV
    (fun p hp => hVsupport p (by rwa [hsupport])) z U₀ hU₀ ν hν hunit hnormal
    (fun p hp => hCU₀ ⟨e (chart (i : M) p),hDC p hp,rfl⟩)
    (fun p hp => hcanonical _ (hCU₀ ⟨e (chart (i : M) p),hDC p (frontier_subset_closure hp),rfl⟩)
      (hVfrontier p hp))
    (fun j p hp hpD => ⟨(havoid j _ (hcurveChart j p hp (subset_closure hpD))).1,
      hνavoid j _ (hcurveChart j p hp (subset_closure hpD))⟩)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hdata,N,hNav,
    (fun p hp hpD => (hNmatch p hp).2 hpD),?_,G,hG,?_,V₀,hV₀,hWV,hVouter,hVsupport⟩
  · intro j
    have hxT : x j ∈ (surfacePhaseChart (i : M) e).target := by
      constructor
      · change baseEquiv.symm (x j) ∈ e.target
        exact (hCS (hEC _ (hxE j))).2
      · change e.symm (baseEquiv.symm (x j)) ∈ (chart (i : M)).target
        have ha := hactiveC _ (hEC _ (hxE j))
        by_contra hh
        simp only [SmoothingAtlas.chartWeight,indicator_of_notMem hh] at ha
        exact ha rfl
    have heq : spaceCoordinates (N.vector ((surfacePhaseChart (i : M) e).symm (x j))) = ν (x j) := by
      rw [(hNmatch _ (hσD j).1).1 (hσD j).2,data.A.phaseNormalLift_coordinates]
      exact congrArg ν ((surfacePhaseChart (i : M) e).right_inv hxT)
    dsimp only
    rw [heq]
    exact hνcross j
  · exact fun j => (hGF j).mono_const (min_le_left _ _)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation RealModes CovarianceCorrector GeometryPreservation
local instance independent_boundaryCircularPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance independent_boundaryCircularPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance independent_boundaryCircularPrimitiveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance independent_boundaryCircularPrimitiveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance independent_boundaryCircularPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance independent_boundaryCircularPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
open SurfaceJetCoordinates SurfaceVelocityFamily VelocityFrame
variable {g : SmoothMetric M} {F : M → Space}
theorem independent_circular_primitive_boundary_step [T2Space M] (data : MetricGoodPhaseData g F) (A₀ : SmoothingAtlas M)
    (houter : ∀ i x, x ∈ tsupport (A₀.weight i) → A₀.outer i =ᶠ[𝓝 x] (fun _ => 1))
    (hF : ContMDiff planeModel spaceModel ∞ F) (hmetric : g.inner = inducedTensor F)
    (i : A₀.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {χ : JetPolynomial.Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ e.source)
    (hcover : (A₀.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source)
    {a : SmallModes.Base → ℝ} (ha : ContDiff ℝ ∞ a)
    {n : SmallModes.Base → NormalFrame.Vec} {T U : Set SmallModes.Base}
    (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ (A₀.phaseRealChartMap i e.symm F) p))
    (hN : ∀ p ∈ U, SmallModes.coordDeriv SmallModes.dx (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧
      SmallModes.coordDeriv SmallModes.dy (A₀.phaseRealChartMap i e.symm F) p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < PhaseGeometry.coordinateMetricHessian
      (RealModes.inducedCoordinateMetric (A₀.phaseRealChartMap i e.symm F)) Prod.fst p SmallModes.dy SmallModes.dy)
    (ha0 : ∀ p, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 →
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p ≠ 0 ∧
      normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy p) ≠ -n p)
    {ι : Type*} [Finite ι] {Curves : ι → Set SmallModes.Base}
    (hCurves : ∀ j, IsCompact (Curves j)) (hCurvesT : ∀ j, Curves j ⊆ T)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p (0,1) ≠ 0)
    {E : Set SmallModes.Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c : ι → SmallModes.Base → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hbc : ∀ j, ∀ x ∈ Curves j, b j x ≠ 0 ∨ c j x ≠ 0)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (hSc : IsCompact (closure (S : Set JetPolynomial.Base))) (hTS : MapsTo e e.source S)
    (hST : baseEquiv '' closure (S : Set JetPolynomial.Base) ⊆ T)
    (K : Set JetPolynomial.Base) (hK : IsCompact K) (hKS : K ⊆ S)
    (hKA : e.symm '' K ⊆ (A₀.chartWeightCompact i : Set JetPolynomial.Base))
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (haoff : ∀ p ∉ K, a (baseEquiv p) = 0)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + A₀.bundleRestore A₀.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e χ (fun q => ![(a (baseEquiv q))^2,0,0]) y)))
    {C : Set JetPolynomial.Base} (hC : IsCompact C)
    (hCS : C ⊆ (S : Set JetPolynomial.Base) ∩ e.target)
    (hCurveC : ∀ j x, x ∈ Curves j → baseEquiv.symm x ∈ C)
    (hactiveC : ∀ p ∈ C, A₀.chartWeight i (e.symm p) ≠ 0)
    (hEC : ∀ x ∈ E, baseEquiv.symm x ∈ C)
    (hold : ∀ j, ∀ x ∈ Curves j, a x = 0 →
      let H := A₀.phaseRealChartMap i e.symm F
      let κ := coordinateGaussianCurvature (realMetric H SmallModes.dx SmallModes.dx)
        (realMetric H SmallModes.dx SmallModes.dy) (realMetric H SmallModes.dy SmallModes.dy) x
      0 < orderedCrossing H SmallModes.dy (b j x,c j x) x κ)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (left right : σ → ι) (x : σ → SmallModes.Base) (hxinj : Function.Injective x)
    (hxE : ∀ j, x j ∈ E)
    {V : Set SmallModes.Base} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V)
    (honly : ∀ j k, x j ∈ Curves k → k = left j ∨ k = right j)
    (hfirst : ∀ j, b (left j) (x j) ≠ 0 ∧ b (right j) (x j) ≠ 0)
    (hslopes : ∀ j, |c (left j) (x j)/b (left j) (x j)| ≤ slopeBound ∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B : SmoothingAtlas M) (curves : ι → PhaseBoundaryCurve B)
    (n₀ : PreferredNormal F)
    (hglobal : ∀ j p, p ∈ (curves j).carrier → (curves j).second F p ≠ 0 ∧
      spaceCoordinates (n₀.vector p) ≠ -normalize ((curves j).second F p))
    {D : Set M} (hD : IsOpen D) (hDr : interior (closure D) = D)
    (hDs : closure D ⊆ (chart (i : M)).source)
    (hDe : MapsTo (chart (i : M)) (closure D) e.source)
    (hDw : ∀ p ∈ closure D, A₀.weight i p ≠ 0)
    (E₀ : Set M) (hE₀ : E₀.Finite) (hE₀f : Disjoint E₀ (frontier D))
    (hsupport : A₀.phaseSurfaceSupport i e K = closure D)
    (hDC : ∀ p ∈ closure D, e (chart (i : M) p) ∈ C)
    (hcurveChart : ∀ j p, p ∈ (curves j).carrier → p ∈ closure D →
      baseEquiv (e (chart (i : M) p)) ∈ Curves j)
    (hvector : ∀ j p, p ∈ (curves j).carrier → p ∈ closure D →
      (b j (baseEquiv (e (chart (i : M) p))),c j (baseEquiv (e (chart (i : M) p)))) =
        fderiv ℝ (surfacePhaseTransition ((curves j).index : M) (curves j).phase (i : M) e)
          ((curves j).coordinate p) SmallModes.dy)
    (hworldBoundary : ∀ p ∈ frontier D,
      realSecondForm (A₀.phaseRealChartMap i e.symm F) SmallModes.dy SmallModes.dy
        (baseEquiv (e (chart (i : M) p))) ≠ 0 ∧
      spaceCoordinates (n₀.vector p) ≠ -normalize (realSecondForm (A₀.phaseRealChartMap i e.symm F)
        SmallModes.dy SmallModes.dy (baseEquiv (e (chart (i : M) p)))))
    (haFrontier : ∀ p ∈ frontier D, a (baseEquiv (e (chart (i : M) p))) = 0)
    (hpositive : ∀ j p, p ∈ (curves j).carrier → p ∈ frontier D →
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n₀.vector p))
    (hVfrontier : ∀ p ∈ frontier D, baseEquiv (e (chart (i : M) p)) ∉ V)
    (hσD : ∀ j, (surfacePhaseChart (i : M) e).symm (x j) ∈ E₀ ∩ D)    (hinsideCover : ∀ p ∈ E₀, p ∈ D → ∃ s, (surfacePhaseChart (i : M) e).symm (x s) = p)
    (hglobalCross : ∀ j k, j ≠ k → ∀ p ∈ E₀,
      p ∈ (curves j).carrier → p ∈ (curves k).carrier →
      (0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n₀.vector p) ∧
       0 < (curves k).second F p ⬝ᵥ spaceCoordinates (n₀.vector p)) ∧
      0 < (curves j).crossing (curves k) F p ∧ 0 < (curves k).crossing (curves j) F p) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W,
        (∀ j p, p ∈ (curves j).carrier → (curves j).second W p ≠ 0 ∧
          spaceCoordinates (N.vector p) ≠ -normalize ((curves j).second W p)) ∧
        ∀ j k, j ≠ k → ∀ p ∈ E₀, p ∈ (curves j).carrier → p ∈ (curves k).carrier →
          (0 < (curves j).second W p ⬝ᵥ spaceCoordinates (N.vector p) ∧
           0 < (curves k).second W p ⬝ᵥ spaceCoordinates (N.vector p)) ∧
          0 < (curves j).crossing (curves k) W p ∧ 0 < (curves k).crossing (curves j) W p := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hFiso : IsSmoothIsometricImmersion M g F := ⟨hF,fun p v w => by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,houtside⟩ := A₀.finite_exterior_crossing_preservation B hFiso n₀
    houter curves hDr hE₀ hglobalCross
  have hsmall : 0 < ρ/4 := by positivity
  obtain ⟨z,hz,hzρ,hz1,W,hW,hdata,N,hNav,hNout,hNcross,G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩ :=
    data.independent_global_circular_primitive_normal A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes B curves n₀ hglobal hD hDr hDs hDe hDw E₀ hE₀ hE₀f
      hsupport hDC hcurveChart hvector hworldBoundary haFrontier hpositive hVfrontier hσD
      (ρ/4) hsmall (ρ/4) hsmall
  have hz8 : z^8 ≤ z := calc
    z^8 = z*z^7 := by ring
    _ ≤ z*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
    _ = z := mul_one _
  have hsum : ρ/4+z^8 < ρ := by linarith
  have hout := houtside G V₀ W hG hV₀ h hW (ρ/4) (z^8) hsmall.le (pow_nonneg hz.le _)
    hsum (fun j => (hGF j).mono_order (by decide)) hWV
    (fun p hp => hVsupport p (by rwa [hsupport])) N hNout
  have hsource (p : M) (hp : p ∈ D) : p ∈ (surfacePhaseChart (i : M) e).source :=
    ⟨hDs (subset_closure hp),hDe (subset_closure hp)⟩
  have hsecond (j : ι) (p : M) (hp : p ∈ (curves j).carrier) (hpD : p ∈ D) :
      (curves j).second W p = realSecondForm (A₀.phaseRealChartMap i e.symm W)
        (b j (baseEquiv (e (chart (i : M) p))),c j (baseEquiv (e (chart (i : M) p))))
        (b j (baseEquiv (e (chart (i : M) p))),c j (baseEquiv (e (chart (i : M) p))))
        (baseEquiv (e (chart (i : M) p))) := by
    rw [(curves j).second_transition A₀ i e he hi hW hp (hsource p hpD)
      (hDw p (subset_closure hpD)),← hvector j p hp (subset_closure hpD)]
  have hcrossing (j k : ι) (p : M) (hpj : p ∈ (curves j).carrier)
      (hpk : p ∈ (curves k).carrier) (hpD : p ∈ D) :=
    (curves j).crossing_transition (curves k) A₀ i e he hi hW hpj hpk (hsource p hpD)
      (hDw p (subset_closure hpD))
  refine ⟨W,hW,hdata,N,hNav,?_⟩
  intro j k hjk p hpE hpj hpk
  by_cases hpD : p ∈ D
  · obtain ⟨s,hsp⟩ := hinsideCover p hpE hpD
    have hxT : x s ∈ (surfacePhaseChart (i : M) e).target := by
      constructor
      · change baseEquiv.symm (x s) ∈ e.target
        exact (hCS (hEC _ (hxE s))).2
      · change e.symm (baseEquiv.symm (x s)) ∈ (chart (i : M)).target
        have hh := hactiveC _ (hEC _ (hxE s))
        by_contra hn
        simp only [SmoothingAtlas.chartWeight,indicator_of_notMem hn] at hh
        exact hh rfl
    have hxp : baseEquiv (e (chart (i : M) p)) = x s := by
      rw [← hsp]
      exact (surfacePhaseChart (i : M) e).right_inv hxT
    have hj : j = left s ∨ j = right s := by
      apply honly s j
      rw [← hxp]
      exact hcurveChart j p hpj (subset_closure hpD)
    have hk : k = left s ∨ k = right s := by
      apply honly s k
      rw [← hxp]
      exact hcurveChart k p hpk (subset_closure hpD)
    have hjk' := hcrossing j k p hpj hpk hpD
    have hkj' := hcrossing k j p hpk hpj hpD
    dsimp only at hjk' hkj'
    rw [← hvector j p hpj (subset_closure hpD),← hvector k p hpk (subset_closure hpD)] at hjk'
    rw [← hvector k p hpk (subset_closure hpD),← hvector j p hpj (subset_closure hpD)] at hkj'
    rw [hsecond j p hpj hpD,hsecond k p hpk hpD,hjk',hkj',hxp]
    have hs := hNcross s
    dsimp only at hs
    rw [hsp] at hs
    rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact (hjk (hj.trans hk.symm)).elim
    · subst j; subst k
      exact ⟨⟨hs.2.2.1,hs.2.2.2⟩,hs.1,hs.2.1⟩
    · subst j; subst k
      exact ⟨⟨hs.2.2.2,hs.2.2.1⟩,hs.2.1,hs.1⟩
    · exact (hjk (hj.trans hk.symm)).elim
  · exact hout j k hjk p hpE hpD hpj hpk
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
lemma finite_compact_simple_zeros {f df : ℝ → ℝ} (hf : Continuous f)
    {K : Set ℝ} (hK : IsCompact K)
    (hd : ∀ t ∈ K, HasDerivAt f (df t) t)
    (hn : ∀ t ∈ K, f t = 0 → df t ≠ 0) :
    (K ∩ {t | f t = 0}).Finite := by
  apply (hK.inter_right (isClosed_eq hf continuous_const)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  have he : ∀ᶠ s in 𝓝 t, s ≠ t → f s ≠ 0 := by
    simpa only [mem_compl_iff,mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp ((hd t ht.1).eventually_ne (c := 0) (hn t ht.1 ht.2)))
  obtain ⟨U,hsub,hU,htU⟩ := mem_nhds_iff.mp he
  refine ⟨U,hU,?_⟩
  ext s
  constructor
  · rintro ⟨hsU,hsK,hs0⟩
    apply mem_singleton_iff.mpr
    by_contra hst
    exact hsub hsU hst hs0
  · rintro rfl
    exact ⟨htU,ht⟩
lemma curvePhaseVelocity_hasDerivAt {u v w : ℝ → CurvePlane} {L t : ℝ} {ell : CurvePlane}
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (w t) t) :
    HasDerivAt (fun s => curvePhaseVelocity u v L s ell)
      (curvePhaseAcceleration u v w L t ell) t := by
  have hu1 : HasDerivAt (fun s => (u s).1) (v t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2 : HasDerivAt (fun s => (u s).2) (v t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1 : HasDerivAt (fun s => (v s).1) (w t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2 : HasDerivAt (fun s => (v s).2) (w t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hh := (((hu1.const_mul L).const_add ell.1).mul hv1).add
    (((hu2.const_mul L).const_add ell.2).mul hv2)
  refine hh.congr_deriv ?_
  dsimp [curvePhaseAcceleration]
  ring
theorem finite_nondegenerate_curve_tangencies
    (u v w : ℝ → CurvePlane) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ t, HasDerivAt u (v t) t) (hdv : ∀ t, HasDerivAt v (w t) t)
    (L : ℝ) (ell : CurvePlane) {K : Set ℝ} (hK : IsCompact K)
    (hregular : ∀ t ∈ K, v t ≠ 0)
    (hnondeg : ∀ t, v t ≠ 0 → curvePhaseVelocity u v L t ell = 0 →
      curvePhaseAcceleration u v w L t ell ≠ 0) :
    (K ∩ {t | curvePhaseVelocity u v L t ell = 0}).Finite := by
  apply finite_compact_simple_zeros (df := fun t => curvePhaseAcceleration u v w L t ell)
    (by dsimp [curvePhaseVelocity]; fun_prop) hK
  · intro t _
    exact curvePhaseVelocity_hasDerivAt (hdu t) (hdv t)
  · intro t ht hz
    exact hnondeg t (hregular t ht) hz
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
local instance compactCurveVolumeHaar : (volume : Measure CurvePlane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
public def goodCompactCurvePhases (u v w : ℝ → CurvePlane) (L : ℝ) (K : Set ℝ) : Set CurvePlane :=
  {ell | ∀ t ∈ K, curvePhaseVelocity u v L t ell = 0 →
    curvePhaseAcceleration u v w L t ell ≠ 0}
theorem goodCompactCurvePhases_open (u v w : ℝ → CurvePlane) (L : ℝ)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    {K : Set ℝ} (hK : IsCompact K) : IsOpen (goodCompactCurvePhases u v w L K) := by
  rw [isOpen_iff_mem_nhds]
  intro ell hell
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  let F : CurvePlane × ℝ → CurvePlane := fun z =>
    (curvePhaseVelocity u v L z.2 z.1,curvePhaseAcceleration u v w L z.2 z.1)
  have hF : Continuous F := by
    dsimp [F,curvePhaseVelocity,curvePhaseAcceleration]
    fun_prop
  have hne : F (ell,t) ≠ 0 := by
    intro he
    have hv0 : curvePhaseVelocity u v L t ell = 0 := congrArg Prod.fst he
    have ha0 : curvePhaseAcceleration u v w L t ell = 0 := congrArg Prod.snd he
    exact hell t ht hv0 ha0
  filter_upwards [hF.continuousAt.eventually_ne hne] with z hz
  intro hv0 ha0
  apply hz
  exact Prod.ext hv0 ha0
theorem goodCompactCurvePhases_dense
    (u v w : ℝ → CurvePlane) (L : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ t, HasDerivAt u (v t) t) (hdv : ∀ t, HasDerivAt v (w t) t)
    (K : Set ℝ) (hregular : ∀ t ∈ K, v t ≠ 0) :
    Dense (goodCompactCurvePhases u v w L K) := by
  have hnull : volume (goodCompactCurvePhases u v w L K)ᶜ = 0 := by
    apply measure_mono_null _ (curve_phase_all_degenerate_parameters_null u v w hu hv hdu hdv L)
    intro ell hell
    change ¬ (∀ t ∈ K, curvePhaseVelocity u v L t ell = 0 →
      curvePhaseAcceleration u v w L t ell ≠ 0) at hell
    push Not at hell
    obtain ⟨t,ht,hcrit,hdeg⟩ := hell
    exact ⟨t,hregular t ht,hcrit,hdeg⟩
  apply Measure.dense_of_ae (μ := (volume : Measure CurvePlane))
  rw [ae_iff]
  exact hnull
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
lemma quadraticPhaseAlongCurve_hasDerivAt {u : ℝ → CurvePlane} {v ell : CurvePlane}
    {L t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => convexQuadraticPhase ell L (u s))
      ((ell.1+L*(u t).1)*v.1+(ell.2+L*(u t).2)*v.2) t := by
  have hd := (convexQuadraticPhase_hasFDerivAt ell L (u t)).comp_hasDerivAt t hu
  refine hd.congr_deriv ?_
  simp only [phaseLinear_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
lemma quadraticPhaseAlongCurve_deriv (u : ℝ → CurvePlane) (hu : ContDiff ℝ ∞ u)
    (ell : CurvePlane) (L : ℝ) :
    deriv (fun s => convexQuadraticPhase ell L (u s)) =
      fun t => curvePhaseVelocity u (deriv u) L t ell := by
  funext t
  exact (quadraticPhaseAlongCurve_hasDerivAt (ell := ell) (L := L)
    ((hu.differentiable (by simp) t).hasDerivAt)).deriv
theorem exists_finite_critical_quadratic_phases {α : Type*} [Countable α]
    (u : α → ℝ → CurvePlane) (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (K : α → Set ℝ) (hK : ∀ a, IsCompact (K a))
    (hregular : ∀ a t, t ∈ K a → deriv (u a) t ≠ 0) (L : α → ℝ)
    (U : Set CurvePlane) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ell ∈ U, ∀ a,
      (K a ∩ {t | deriv (fun s => convexQuadraticPhase ell (L a) (u a s)) t = 0}).Finite ∧
      ∀ t ∈ K a, deriv (fun s => convexQuadraticPhase ell (L a) (u a s)) t = 0 →
        deriv (deriv (fun s => convexQuadraticPhase ell (L a) (u a s))) t ≠ 0 := by
  let v := fun a => deriv (u a)
  let w := fun a => deriv (v a)
  have hv : ∀ a, ContDiff ℝ ∞ (v a) := fun a => (contDiff_infty_iff_deriv.mp (hu a)).2
  have hdu : ∀ a t, HasDerivAt (u a) (v a t) t := fun a t =>
    ((hu a).differentiable (by simp) t).hasDerivAt
  have hdv : ∀ a t, HasDerivAt (v a) (w a t) t := fun a t =>
    ((hv a).differentiable (by simp) t).hasDerivAt
  obtain ⟨ell,hell,hn⟩ := exists_nondegenerate_curve_phases u v w hu hv hdu hdv L U hU hne
  refine ⟨ell,hell,fun a => ?_⟩
  have hfirst := quadraticPhaseAlongCurve_deriv (u a) (hu a) ell (L a)
  have hsecond : deriv (deriv (fun s => convexQuadraticPhase ell (L a) (u a s))) =
      fun t => curvePhaseAcceleration (u a) (v a) (w a) (L a) t ell := by
    rw [hfirst]
    funext t
    exact (curvePhaseVelocity_hasDerivAt (L := L a) (ell := ell) (hdu a t) (hdv a t)).deriv
  constructor
  · simpa only [hfirst] using finite_nondegenerate_curve_tangencies (u a) (v a) (w a)
      (hu a) (hv a) (hdu a) (hdv a) (L a) ell (hK a) (hregular a) (hn a)
  · intro t ht hc
    rw [hsecond]
    apply hn a t (hregular a t ht)
    simpa only [hfirst] using hc
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
theorem exists_generic_pulled_phases
    (index : α → ι) (u : α → ℝ → CurvePlane) (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (K : α → Set ℝ) (hK : ∀ a, IsCompact (K a))
    (hregular : ∀ a t, t ∈ K a → deriv (u a) t ≠ 0) (L : α → ℝ)
    (first second : κ → ι) (hdistinct : ∀ k, first k ≠ second k)
    (A B : κ → CurvePlane →L[ℝ] CurvePlane)
    (hA : ∀ k, RealModes.coordDet (A k) ≠ 0) (hB : ∀ k, RealModes.coordDet (B k) ≠ 0)
    (offset₁ offset₂ : κ → CurvePlane)
    (U : Set (ι → CurvePlane)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ell ∈ U,
      (∀ a, (K a ∩ {t | deriv (fun s =>
        convexQuadraticPhase (ell (index a)) (L a) (u a s)) t = 0}).Finite) ∧
      (∀ a t, t ∈ K a → deriv (fun s =>
        convexQuadraticPhase (ell (index a)) (L a) (u a s)) t = 0 →
          deriv (deriv (fun s =>
            convexQuadraticPhase (ell (index a)) (L a) (u a s))) t ≠ 0) ∧
      (∀ k, covectorDet (RealModes.pullCovector (A k) (ell (first k)+offset₁ k))
        (RealModes.pullCovector (B k) (ell (second k)+offset₂ k)) ≠ 0) := by
  let v := fun a => deriv (u a)
  let w := fun a => deriv (v a)
  have hv : ∀ a, ContDiff ℝ ∞ (v a) := fun a => (contDiff_infty_iff_deriv.mp (hu a)).2
  have hw : ∀ a, ContDiff ℝ ∞ (w a) := fun a => (contDiff_infty_iff_deriv.mp (hv a)).2
  have hdu : ∀ a t, HasDerivAt (u a) (v a t) t := fun a t =>
    ((hu a).differentiable (by simp) t).hasDerivAt
  have hdv : ∀ a t, HasDerivAt (v a) (w a t) t := fun a t =>
    ((hv a).differentiable (by simp) t).hasDerivAt
  let O : Sum α κ → Set (ι → CurvePlane)
    | .inl a => (fun ell => ell (index a)) ⁻¹'
        goodCompactCurvePhases (u a) (v a) (w a) (L a) (K a)
    | .inr k => {ell | covectorDet (RealModes.pullCovector (A k) (ell (first k)+offset₁ k))
        (RealModes.pullCovector (B k) (ell (second k)+offset₂ k)) ≠ 0}
  have ho : ∀ s, IsOpen (O s) := by
    intro s
    cases s with
    | inl a =>
        exact (goodCompactCurvePhases_open (u a) (v a) (w a) (L a)
        (hu a).continuous (hv a).continuous (hw a).continuous (hK a)).preimage
          (show Continuous (fun ell : ι → CurvePlane => ell (index a)) from continuous_apply (index a))
    | inr k =>
        exact (independent_pulled_covectors_open_dense (hdistinct k) (A k) (B k)
          (hA k) (hB k) (offset₁ k) (offset₂ k)).1
  have hd : ∀ s, Dense (O s) := by
    intro s
    cases s with
    | inl a =>
        exact (goodCompactCurvePhases_dense (u a) (v a) (w a) (L a)
        (hu a) (hv a) (hdu a) (hdv a) (K a) (hregular a)).preimage
          ((ContinuousLinearMap.proj (index a) : (ι → CurvePlane) →L[ℝ] CurvePlane).isOpenMap
            (phaseProjection_surjective (index a)))
    | inr k =>
        exact (independent_pulled_covectors_open_dense (hdistinct k) (A k) (B k)
          (hA k) (hB k) (offset₁ k) (offset₂ k)).2
  obtain ⟨ell,hell,he⟩ := (dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  have hn (a : α) : ∀ t ∈ K a, curvePhaseVelocity (u a) (v a) (L a) t (ell (index a)) = 0 →
      curvePhaseAcceleration (u a) (v a) (w a) (L a) t (ell (index a)) ≠ 0 :=
    mem_iInter.mp he (Sum.inl a)
  have hfirst (a : α) := quadraticPhaseAlongCurve_deriv (u a) (hu a) (ell (index a)) (L a)
  have hsecond (a : α) : deriv (deriv (fun s =>
      convexQuadraticPhase (ell (index a)) (L a) (u a s))) =
      fun t => curvePhaseAcceleration (u a) (v a) (w a) (L a) t (ell (index a)) := by
    rw [hfirst]
    funext t
    exact (curvePhaseVelocity_hasDerivAt (L := L a) (ell := ell (index a))
      (hdu a t) (hdv a t)).deriv
  refine ⟨ell,hell,?_,?_,?_⟩
  · intro a
    rw [hfirst]
    exact finite_compact_simple_zeros
      (df := fun t => curvePhaseAcceleration (u a) (v a) (w a) (L a) t (ell (index a)))
      (by
        have huc := (hu a).continuous
        have hvc : Continuous (deriv (u a)) := (hv a).continuous
        dsimp [curvePhaseVelocity]
        fun_prop) (hK a)
      (fun t _ => curvePhaseVelocity_hasDerivAt (hdu a t) (hdv a t)) (hn a)
  · intro a t ht hc
    rw [hsecond]
    apply hn a t ht
    simpa only [hfirst] using hc
  · intro k
    exact mem_iInter.mp he (Sum.inr k)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
public def centeredAtlasPhase (q : M) (ell : CurvePlane) (L : ℝ) : M → ℝ :=
  centeredConvexPhase ell L (coordinateChart q q) ∘ coordinateChart q
theorem exists_generic_atlas_phases
    (center : ι → M) (L : ι → ℝ) (index : α → ι)
    (u : α → ℝ → CurvePlane) (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (K : α → Set ℝ) (hK : ∀ a, IsCompact (K a))
    (hregular : ∀ a t, t ∈ K a → deriv (u a) t ≠ 0)
    (first second : κ → ι) (hdistinct : ∀ k, first k ≠ second k)
    (base point : κ → M)
    (hbase : ∀ k, point k ∈ (coordinateChart (base k)).source)
    (hfirst : ∀ k, point k ∈ (coordinateChart (center (first k))).source)
    (hsecond : ∀ k, point k ∈ (coordinateChart (center (second k))).source)
    (U : Set (ι → CurvePlane)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ell ∈ U,
      (∀ a, (K a ∩ {t | deriv (fun s =>
        centeredConvexPhase (ell (index a)) (L (index a))
          (coordinateChart (center (index a)) (center (index a))) (u a s)) t = 0}).Finite) ∧
      (∀ a t, t ∈ K a → deriv (fun s =>
        centeredConvexPhase (ell (index a)) (L (index a))
          (coordinateChart (center (index a)) (center (index a))) (u a s)) t = 0 →
        deriv (deriv (fun s => centeredConvexPhase (ell (index a)) (L (index a))
          (coordinateChart (center (index a)) (center (index a))) (u a s))) t ≠ 0) ∧
      (∀ k, covectorDet
        (phaseDerivative (centeredAtlasPhase (center (first k)) (ell (first k)) (L (first k)) ∘
          (coordinateChart (base k)).symm) (coordinateChart (base k) (point k)))
        (phaseDerivative (centeredAtlasPhase (center (second k)) (ell (second k)) (L (second k)) ∘
          (coordinateChart (base k)).symm) (coordinateChart (base k) (point k))) ≠ 0) := by
  let c : ι → CurvePlane := fun i => coordinateChart (center i) (center i)
  let A : κ → CurvePlane →L[ℝ] CurvePlane := fun k =>
    fderiv ℝ (coordinateTransition (center (first k)) (base k)) (coordinateChart (base k) (point k))
  let B : κ → CurvePlane →L[ℝ] CurvePlane := fun k =>
    fderiv ℝ (coordinateTransition (center (second k)) (base k)) (coordinateChart (base k) (point k))
  have hA (k : κ) : coordDet (A k) ≠ 0 := coordinateTransition_det_ne _ _
    (coordinateTransition_mem_chart _ _ (hbase k) (hfirst k))
  have hB (k : κ) : coordDet (B k) ≠ 0 := coordinateTransition_det_ne _ _
    (coordinateTransition_mem_chart _ _ (hbase k) (hsecond k))
  have hur (a : α) : ContDiff ℝ ∞ (fun t => u a t-c (index a)) := (hu a).sub contDiff_const
  have hr : ∀ a t, t ∈ K a → deriv (fun t => u a t-c (index a)) t ≠ 0 := by
    intro a t ht
    simpa only [deriv_sub_const] using hregular a t ht
  obtain ⟨ell,hell,he,hn,hcross⟩ := exists_generic_pulled_phases index
    (fun a t => u a t-c (index a)) hur K hK hr (fun a => L (index a))
    first second hdistinct A B hA hB
    (fun k => L (first k) • (coordinateChart (center (first k)) (point k)-c (first k)))
    (fun k => L (second k) • (coordinateChart (center (second k)) (point k)-c (second k))) U hU hne
  refine ⟨ell,hell,he,hn,?_⟩
  intro k
  simp only [centeredAtlasPhase]
  rw [actual_centered_phase_at _ _ _ _ _ (hbase k) (hfirst k),
    actual_centered_phase_at _ _ _ _ _ (hbase k) (hsecond k)]
  exact hcross k
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates RealModes SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma surfacePhaseChart_refl_apply (q p : M) :
    surfacePhaseChart q (OpenPartialHomeomorph.refl JetPolynomial.Base) p = coordinateChart q p := rfl
lemma surfacePhaseChart_refl_symm_apply (q : M) (x : SmallModes.Base) :
    (surfacePhaseChart q (OpenPartialHomeomorph.refl JetPolynomial.Base)).symm x =
      (coordinateChart q).symm x := by
  simp [surfacePhaseChart_symm_apply,FiniteOrderSmoothing.chart,coordinateChart_symm_apply,
    coordinateInverse,planeModel,baseEquiv,planeCoordinates]
lemma surfacePhaseChart_refl_source (q : M) :
    (surfacePhaseChart q (OpenPartialHomeomorph.refl JetPolynomial.Base)).source =
      (coordinateChart q).source := by
  simp [surfacePhaseChart,FiniteOrderSmoothing.chart,coordinateChart]
lemma surfacePhaseMap_refl (q : M) (F : M → Space) :
    surfacePhaseMap q (OpenPartialHomeomorph.refl JetPolynomial.Base) F = coordinateMap F q := by
  funext x
  simp only [surfacePhaseMap,Function.comp_apply,surfacePhaseChart_refl_symm_apply,
    coordinateChart_symm_apply]
  rfl
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates RealModes SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma surfacePhaseTransition_fderiv_injective (p q : M)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {a : M} (hp : a ∈ (surfacePhaseChart p e).source)
    (hq : a ∈ (surfacePhaseChart q f).source) :
    Function.Injective (fderiv ℝ (surfacePhaseTransition p e q f) (surfacePhaseChart p e a)) := by
  have hh := surfacePhaseTransition_fderiv_cocycle p q p e f e hi hf hfi he hp hq hp
  rw [surfacePhaseTransition_self_fderiv p e ((surfacePhaseChart p e).map_source hp)] at hh
  intro v w hvw
  have hv := congrArg (fun L : Base →L[ℝ] Base => L v) hh
  have hw := congrArg (fun L : Base →L[ℝ] Base => L w) hh
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] at hv hw
  exact hv.trans ((congrArg (fderiv ℝ (surfacePhaseTransition q f p e)
    (surfacePhaseChart q f a)) hvw).trans hw.symm)
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SmallModes RealModes SurfaceJetCoordinates PhaseGeometry
namespace PhaseGeometry
public def firstCoordinateCovector (L : Base →L[ℝ] Base) : Base := ((L dx).1,(L dy).1)
lemma firstCoordinateCovector_apply (L : Base →L[ℝ] Base) (v : Base) :
    phaseLinear (firstCoordinateCovector L) v = (L v).1 := by
  have hv : v = v.1 • dx + v.2 • dy := by ext <;> simp [dx,dy]
  conv_rhs => rw [hv]
  simp only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  change (L dx).1*v.1 + (L dy).1*v.2 = _
  ring
lemma phaseDerivative_fst {T : Base → Base} {x : Base} (hT : DifferentiableAt ℝ T x) :
    phaseDerivative (Prod.fst ∘ T) x = firstCoordinateCovector (fderiv ℝ T x) := by
  have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hT.hasFDerivAt).fderiv
  change fderiv ℝ (Prod.fst ∘ T) x = _ at hd
  rw [phaseDerivative,hd]
  rfl
end PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem phase_crossing_first_nonzero (q₀ q₁ q₂ : M)
    (e₀ e₁ e₂ : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he₀ : ContDiff ℝ ∞ e₀) (hi₀ : ContDiff ℝ ∞ e₀.symm)
    (he₁ : ContDiff ℝ ∞ e₁) (hi₁ : ContDiff ℝ ∞ e₁.symm)
    (he₂ : ContDiff ℝ ∞ e₂)
    {p : M} (h₀ : p ∈ (surfacePhaseChart q₀ e₀).source)
    (h₁ : p ∈ (surfacePhaseChart q₁ e₁).source)
    (h₂ : p ∈ (surfacePhaseChart q₂ e₂).source)
    (hcross : covectorDet
      (firstCoordinateCovector (fderiv ℝ (surfacePhaseTransition q₀ e₀ q₁ e₁) (surfacePhaseChart q₀ e₀ p)))
      (firstCoordinateCovector (fderiv ℝ (surfacePhaseTransition q₀ e₀ q₂ e₂) (surfacePhaseChart q₀ e₀ p))) ≠ 0) :
    (fderiv ℝ (surfacePhaseTransition q₁ e₁ q₂ e₂) (surfacePhaseChart q₁ e₁ p) dy).1 ≠ 0 := by
  let L₀₁ := fderiv ℝ (surfacePhaseTransition q₀ e₀ q₁ e₁) (surfacePhaseChart q₀ e₀ p)
  let L₀₂ := fderiv ℝ (surfacePhaseTransition q₀ e₀ q₂ e₂) (surfacePhaseChart q₀ e₀ p)
  let L₁₀ := fderiv ℝ (surfacePhaseTransition q₁ e₁ q₀ e₀) (surfacePhaseChart q₁ e₁ p)
  let v := L₁₀ dy
  have hv : v ≠ 0 := by
    have hI := surfacePhaseTransition_fderiv_injective q₁ q₀ e₁ e₀ he₁ hi₁ he₀ hi₀ h₁ h₀
    intro hz
    have hh : (dy : Base) = 0 := hI (hz.trans (map_zero _).symm)
    exact (show (dy : Base) ≠ 0 by simp [dy]) hh
  have hid := surfacePhaseTransition_fderiv_cocycle q₁ q₀ q₁ e₁ e₀ e₁ hi₁ he₀ hi₀ he₁ h₁ h₀ h₁
  rw [surfacePhaseTransition_self_fderiv q₁ e₁ ((surfacePhaseChart q₁ e₁).map_source h₁)] at hid
  have hv₁ : phaseLinear (firstCoordinateCovector L₀₁) v = 0 := by
    rw [firstCoordinateCovector_apply]
    have hh := congrArg (fun L : Base →L[ℝ] Base => (L dy).1) hid
    exact hh.symm
  have hn := phaseLinear_ne_zero_on_kernel hcross hv hv₁
  rw [firstCoordinateCovector_apply] at hn
  have hc := surfacePhaseTransition_fderiv_cocycle q₁ q₀ q₂ e₁ e₀ e₂ hi₁ he₀ hi₀ he₂ h₁ h₀ h₂
  rw [hc]
  exact hn
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates RealModes SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma phaseTransition_refl_first (q r : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (phi : M → ℝ) (hphi : ∀ p, (surfacePhaseChart r e p).1 = phi p) :
    Prod.fst ∘ surfacePhaseTransition q (OpenPartialHomeomorph.refl JetPolynomial.Base) r e =
      phi ∘ (coordinateChart q).symm := by
  funext x
  change (surfacePhaseChart r e
    ((surfacePhaseChart q (OpenPartialHomeomorph.refl JetPolynomial.Base)).symm x)).1 = _
  rw [surfacePhaseChart_refl_symm_apply,hphi]
  rfl
lemma phaseTransition_refl_covector (q r : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (phi : M → ℝ)
    (hphi : ∀ p, (surfacePhaseChart r e p).1 = phi p)
    {p : M} (hq : p ∈ (coordinateChart q).source)
    (hr : p ∈ (surfacePhaseChart r e).source) :
    firstCoordinateCovector
      (fderiv ℝ (surfacePhaseTransition q (OpenPartialHomeomorph.refl JetPolynomial.Base) r e)
        (coordinateChart q p)) =
      phaseDerivative (phi ∘ (coordinateChart q).symm) (coordinateChart q p) := by
  have hq' : p ∈ (surfacePhaseChart q (OpenPartialHomeomorph.refl JetPolynomial.Base)).source := by
    rwa [surfacePhaseChart_refl_source]
  have hs := surfacePhaseTransition_source q r (OpenPartialHomeomorph.refl JetPolynomial.Base) e hq' hr
  have ht := ((surfacePhaseTransition_smooth q (OpenPartialHomeomorph.refl JetPolynomial.Base)
    contDiff_id r e he) _ hs).contDiffAt
      ((surfacePhaseTransition q (OpenPartialHomeomorph.refl JetPolynomial.Base) r e).open_source.mem_nhds hs)
  have hh := phaseDerivative_fst (ht.differentiableAt (by simp))
  rw [phaseTransition_refl_first q r e phi hphi] at hh
  exact hh.symm
omit [IsManifold planeModel ∞ M] in
lemma centeredPhase_first (q : M) (ell : Base) (L : ℝ)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ∀ x, (baseEquiv (e x)).1 =
      centeredConvexPhase ell L (coordinateChart q q) (baseEquiv x)) (p : M) :
    (surfacePhaseChart q e p).1 = centeredAtlasPhase q ell L p := by
  rw [surfacePhaseChart_apply,he]
  rfl
 theorem generic_phase_crossing_first_nonzero (q q₁ q₂ : M)
    (e₁ e₂ : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he₁ : ContDiff ℝ ∞ e₁) (hi₁ : ContDiff ℝ ∞ e₁.symm)
    (he₂ : ContDiff ℝ ∞ e₂)
    (phi₁ phi₂ : M → ℝ)
    (hphi₁ : ∀ p, (surfacePhaseChart q₁ e₁ p).1 = phi₁ p)
    (hphi₂ : ∀ p, (surfacePhaseChart q₂ e₂ p).1 = phi₂ p)
    {p : M} (hq : p ∈ (coordinateChart q).source)
    (h₁ : p ∈ (surfacePhaseChart q₁ e₁).source)
    (h₂ : p ∈ (surfacePhaseChart q₂ e₂).source)
    (hcross : covectorDet
      (phaseDerivative (phi₁ ∘ (coordinateChart q).symm) (coordinateChart q p))
      (phaseDerivative (phi₂ ∘ (coordinateChart q).symm) (coordinateChart q p)) ≠ 0) :
    (fderiv ℝ (surfacePhaseTransition q₁ e₁ q₂ e₂) (surfacePhaseChart q₁ e₁ p) dy).1 ≠ 0 := by
  apply phase_crossing_first_nonzero q q₁ q₂
    (OpenPartialHomeomorph.refl JetPolynomial.Base) e₁ e₂
    contDiff_id contDiff_id he₁ hi₁ he₂
    (by rwa [surfacePhaseChart_refl_source]) h₁ h₂
  rw [surfacePhaseChart_refl_apply,
    phaseTransition_refl_covector q q₁ e₁ he₁ phi₁ hphi₁ hq h₁,
    phaseTransition_refl_covector q q₂ e₂ he₂ phi₂ hphi₂ hq h₂]
  exact hcross
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {B : SmoothingAtlas M}
namespace PhaseBoundaryCurve
lemma directionIn_first_ne_of_covectors (c d : PhaseBoundaryCurve B)
    (q : M) (phi psi : M → ℝ)
    (hc : ∀ p, (surfacePhaseChart (c.index : M) c.phase p).1 = phi p)
    (hd : ∀ p, (surfacePhaseChart (d.index : M) d.phase p).1 = psi p)
    {p : M} (hq : p ∈ (coordinateChart q).source)
    (hp : p ∈ c.carrier) (hps : p ∈ (surfacePhaseChart (d.index : M) d.phase).source)
    (hind : covectorDet
      (phaseDerivative (phi ∘ (coordinateChart q).symm) (coordinateChart q p))
      (phaseDerivative (psi ∘ (coordinateChart q).symm) (coordinateChart q p)) ≠ 0) :
    (c.directionIn d p).1 ≠ 0 :=
  generic_phase_crossing_first_nonzero q (c.index : M) (d.index : M)
    c.phase d.phase c.smooth c.inverse_smooth d.smooth
    phi psi hc hd hq (c.source hp) hps hind
end PhaseBoundaryCurve
lemma finite_crossing_slope_bound {σ : Type*} [Fintype σ]
    (v w : σ → Base) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j, |(v j).2/(v j).1| ≤ L ∧ |(w j).2/(w j).1| ≤ L := by
  classical
  let L := ∑ j, (|(v j).2/(v j).1| + |(w j).2/(w j).1|)
  have hnon (j : σ) : 0 ≤ |(v j).2/(v j).1| + |(w j).2/(w j).1| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨L,Finset.sum_nonneg (fun j _ => hnon j),?_⟩
  intro j
  have hj : |(v j).2/(v j).1| + |(w j).2/(w j).1| ≤ L :=
    Finset.single_le_sum (fun k _ => hnon k) (Finset.mem_univ j)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hj,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hj⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma same_phase_transition_fderiv (q r : M) (hqr : q = r)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hfe : ∀ x, f x = e x) {p : M} (hp : p ∈ (surfacePhaseChart q e).source) :
    fderiv ℝ (surfacePhaseTransition q e r f) (surfacePhaseChart q e p) =
      ContinuousLinearMap.id ℝ Base := by
  have hfun : (surfacePhaseTransition q e r f : Base → Base) = surfacePhaseTransition q e q e := by
    funext x
    change surfacePhaseChart r f ((surfacePhaseChart q e).symm x) =
      surfacePhaseChart q e ((surfacePhaseChart q e).symm x)
    simp only [surfacePhaseChart_apply,hfe,← hqr]
  rw [hfun]
  exact surfacePhaseTransition_self_fderiv q e ((surfacePhaseChart q e).map_source hp)
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c : PhaseBoundaryCurve B)
public def inPhase (q : M) (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (K : Set M) : Set Base := (surfacePhaseChart q e) '' (c.carrier ∩ K)
omit [CompactSpace M] in
lemma inPhase_compact (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {K : Set M} (hK : IsCompact K) (hKs : K ⊆ (surfacePhaseChart q e).source) :
    IsCompact (c.inPhase q e K) :=
  (c.compact.inter hK).image_of_continuousOn
    ((surfacePhaseChart q e).continuousOn.mono (fun _ hp => hKs hp.2))
omit [CompactSpace M] [T2Space M] in
lemma inPhase_transition_target (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {K : Set M} (hKs : K ⊆ (surfacePhaseChart q e).source) :
    c.inPhase q e K ⊆ (surfacePhaseTransition (c.index : M) c.phase q e).target := by
  rintro _ ⟨p,hp,rfl⟩
  change surfacePhaseChart q e p ∈
    ((surfacePhaseChart (c.index : M) c.phase).symm.trans (surfacePhaseChart q e)).target
  refine ⟨(surfacePhaseChart q e).map_source (hKs hp.2),?_⟩
  change (surfacePhaseChart q e).symm (surfacePhaseChart q e p) ∈
    (surfacePhaseChart (c.index : M) c.phase).source
  rw [(surfacePhaseChart q e).left_inv (hKs hp.2)]
  exact c.source hp.1
omit [CompactSpace M] [T2Space M] in
lemma coordinate_transition (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    {p : M} (hp : p ∈ c.carrier) :
    surfacePhaseTransition (c.index : M) c.phase q e (c.coordinate p) = surfacePhaseChart q e p := by
  change surfacePhaseChart q e ((surfacePhaseChart (c.index : M) c.phase).symm
    ((surfacePhaseChart (c.index : M) c.phase) p)) = _
  rw [(surfacePhaseChart (c.index : M) c.phase).left_inv (c.source hp)]
omit [CompactSpace M] in
theorem inPhase_direction_coefficients (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {K : Set M} (hK : IsCompact K) (hKs : K ⊆ (surfacePhaseChart q e).source) :
    ∃ b d : Base → ℝ, ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ d ∧
      (∀ x ∈ c.inPhase q e K, b x ≠ 0 ∨ d x ≠ 0) ∧
      ∀ p ∈ c.carrier ∩ K,
        (b (surfacePhaseChart q e p),d (surfacePhaseChart q e p)) =
          fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase q e) (c.coordinate p) dy := by
  let T := surfacePhaseTransition (c.index : M) c.phase q e
  obtain ⟨v,hv,hspec⟩ := compact_transverse_vector T
    (surfacePhaseTransition_smooth (c.index : M) c.phase c.inverse_smooth q e he)
    (surfacePhaseTransition_smooth q e hi (c.index : M) c.phase c.smooth)
    (c.inPhase_compact q e hK hKs) (c.inPhase_transition_target q e hKs)
  refine ⟨fun x => (v x).1,fun x => (v x).2,hv.fst,hv.snd,?_,?_⟩
  · intro x hx
    by_contra hh
    push Not at hh
    exact (hspec x hx).2 (Prod.ext hh.1 hh.2)
  · intro p hp
    change v (surfacePhaseChart q e p) = _
    have hx : surfacePhaseChart q e p ∈ c.inPhase q e K := mem_image_of_mem _ hp
    rw [(hspec _ hx).1]
    have hxt : c.coordinate p ∈ T.source := by
      refine ⟨(surfacePhaseChart (c.index : M) c.phase).map_source (c.source hp.1),?_⟩
      change (surfacePhaseChart (c.index : M) c.phase).symm
        ((surfacePhaseChart (c.index : M) c.phase) p) ∈ (surfacePhaseChart q e).source
      rw [(surfacePhaseChart (c.index : M) c.phase).left_inv (c.source hp.1)]
      exact hKs hp.2
    rw [← c.coordinate_transition q e hp.1,T.left_inv hxt]
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {A B : SmoothingAtlas M} {i : A.centers}
  {e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base}
  {F : M → Space} {amp phi : M → ℝ} {D : Set M}
namespace SupportedPrimitivePatch
variable (d : SupportedPrimitivePatch A i e F amp phi D)
omit [T2Space M] in
lemma coordinate_mem_compact {p : M} (hp : p ∈ closure D) :
    baseEquiv.symm (surfacePhaseChart (i : M) e p) ∈ d.compactSet := by
  change baseEquiv.symm (baseEquiv (e (chart (i : M) p))) ∈ _
  rw [baseEquiv.symm_apply_apply]
  exact d.closed_coordinates p hp
omit [T2Space M] in
lemma coordinate_mem_region {p : M} (hp : p ∈ closure D) :
    surfacePhaseChart (i : M) e p ∈ d.region := by
  apply d.window_region
  refine ⟨baseEquiv.symm (surfacePhaseChart (i : M) e p),?_,baseEquiv.apply_symm_apply _⟩
  exact subset_closure (d.support_window (d.coordinate_mem_compact hp))
public def curve (_d : SupportedPrimitivePatch A i e F amp phi D) (c : PhaseBoundaryCurve B) : Set Base := c.inPhase (i : M) e (closure D)
lemma curve_compact (c : PhaseBoundaryCurve B) : IsCompact (d.curve c) :=
  c.inPhase_compact (i : M) e isClosed_closure.isCompact d.source_closed
omit [T2Space M] in
lemma curve_region (c : PhaseBoundaryCurve B) : d.curve c ⊆ d.region := by
  rintro x ⟨p,hp,rfl⟩
  exact d.coordinate_mem_region hp.2
omit [T2Space M] in
lemma curve_compact_coordinates (c : PhaseBoundaryCurve B) :
    ∀ x ∈ d.curve c, baseEquiv.symm x ∈ d.compactSet := by
  rintro x ⟨p,hp,rfl⟩
  exact d.coordinate_mem_compact hp.2
theorem curve_coefficients (c : PhaseBoundaryCurve B) :
    ∃ b k : Base → ℝ, ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ k ∧
      (∀ x ∈ d.curve c, b x ≠ 0 ∨ k x ≠ 0) ∧
      ∀ p ∈ c.carrier ∩ closure D,
        (b (surfacePhaseChart (i : M) e p),k (surfacePhaseChart (i : M) e p)) =
          fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (i : M) e) (c.coordinate p) dy :=
  c.inPhase_direction_coefficients (i : M) e d.phase_smooth d.inverse_smooth
    isClosed_closure.isCompact d.source_closed
public def innerCrossings (_d : SupportedPrimitivePatch A i e F amp phi D) (E : Set M) : Set Base := (surfacePhaseChart (i : M) e) '' (E ∩ D)
omit [T2Space M] in
lemma innerCrossings_finite {E : Set M} (hE : E.Finite) : (d.innerCrossings E).Finite :=
  (hE.inter_of_left D).image _
omit [T2Space M] in
lemma innerCrossings_positive (E : Set M) : ∀ x ∈ d.innerCrossings E, 0 < d.amplitude x := by
  rintro x ⟨p,hp,rfl⟩
  exact (d.amplitude_positive _).mpr ⟨p,hp.2,rfl⟩
omit [T2Space M] in
lemma innerCrossings_region (E : Set M) : d.innerCrossings E ⊆ d.region := by
  rintro x ⟨p,hp,rfl⟩
  exact d.coordinate_mem_region (subset_closure hp.2)
omit [T2Space M] in
lemma innerCrossings_compact_coordinates (E : Set M) :
    ∀ x ∈ d.innerCrossings E, baseEquiv.symm x ∈ d.compactSet := by
  rintro x ⟨p,hp,rfl⟩
  exact d.coordinate_mem_compact (subset_closure hp.2)
end SupportedPrimitivePatch
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {A B : SmoothingAtlas M} {i : A.centers}
  {e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base}
  {F : M → Space} {amp phi : M → ℝ} {D : Set M}
namespace SupportedPrimitivePatch
variable (d : SupportedPrimitivePatch A i e F amp phi D)
omit [T2Space M] in
include d in
lemma current_second (c₀ : PhaseBoundaryCurve B)
    (hi : (i : M) = (c₀.index : M)) (he : ∀ x, e x = c₀.phase x)
    {g : SmoothMetric M} (hF : IsSmoothIsometricImmersion M g F)
    {p : M} (hp : p ∈ c₀.carrier) (hpD : p ∈ closure D) :
    c₀.second F p = realSecondForm (A.phaseRealChartMap i e.symm F) dy dy
      (surfacePhaseChart (i : M) e p) := by
  have hs := c₀.second_transition A i e d.phase_smooth d.inverse_smooth hF hp
    (d.source_closed hpD) (d.active_closed p hpD)
  have ht := same_phase_transition_fderiv (c₀.index : M) (i : M) hi.symm c₀.phase e he (c₀.source hp)
  change fderiv ℝ (surfacePhaseTransition (c₀.index : M) c₀.phase (i : M) e)
    (c₀.coordinate p) = ContinuousLinearMap.id ℝ Base at ht
  dsimp only at hs
  rw [ht,ContinuousLinearMap.id_apply] at hs
  exact hs
omit [T2Space M] in
lemma zero_amplitude_frontier (c : PhaseBoundaryCurve B) (hD : IsOpen D)
    {p : M} (hp : p ∈ c.carrier ∩ closure D)
    (ha : d.amplitude (surfacePhaseChart (i : M) e p) = 0) : p ∈ frontier D := by
  refine ⟨hp.2,?_⟩
  rw [hD.interior_eq]
  intro hpin
  have hpos := (d.amplitude_positive _).mpr ⟨p,hpin,rfl⟩
  rw [ha] at hpos
  exact lt_irrefl _ hpos
omit [T2Space M] in
lemma old_boundary_crossing (c₀ c : PhaseBoundaryCurve B)
    (hi : (i : M) = (c₀.index : M)) (he : ∀ x, e x = c₀.phase x)
    (hD : IsOpen D) (hfront : c₀.carrier = frontier D)
    {g : SmoothMetric M} (hF : IsSmoothIsometricImmersion M g F)
    (b k : Base → ℝ)
    (hv : ∀ p ∈ c.carrier ∩ closure D,
      (b (surfacePhaseChart (i : M) e p),k (surfacePhaseChart (i : M) e p)) =
        fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (i : M) e) (c.coordinate p) dy)
    (hpositive : ∀ p ∈ c.carrier ∩ frontier D, 0 < c₀.crossing c F p) :
    ∀ x ∈ d.curve c, d.amplitude x = 0 →
      0 < orderedCrossing (A.phaseRealChartMap i e.symm F) dy (b x,k x) x
        (coordinateGaussianCurvature (realMetric (A.phaseRealChartMap i e.symm F) dx dx)
          (realMetric (A.phaseRealChartMap i e.symm F) dx dy)
          (realMetric (A.phaseRealChartMap i e.symm F) dy dy) x) := by
  rintro x ⟨p,hp,rfl⟩ ha
  have hpf := d.zero_amplitude_frontier c hD hp ha
  have hp₀ : p ∈ c₀.carrier := hfront.symm ▸ hpf
  have hcross := c₀.crossing_transition c A i e d.phase_smooth d.inverse_smooth hF hp₀ hp.1
    (d.source_closed hp.2) (d.active_closed p hp.2)
  have ht := same_phase_transition_fderiv (c₀.index : M) (i : M) hi.symm c₀.phase e he (c₀.source hp₀)
  change fderiv ℝ (surfacePhaseTransition (c₀.index : M) c₀.phase (i : M) e)
    (c₀.coordinate p) = ContinuousLinearMap.id ℝ Base at ht
  dsimp only at hcross
  rw [ht,ContinuousLinearMap.id_apply,← hv p hp] at hcross
  have hc := hpositive p ⟨hp.1,hpf⟩
  rw [hcross] at hc
  exact hc
end SupportedPrimitivePatch
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
local instance patchStepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance patchStepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance patchStepDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance patchStepDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance patchStepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance patchStepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SupportedPrimitivePatch
variable {A : SmoothingAtlas M} {i : A.centers}
    {e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base}
    {F : M → Space} {amp phi : M → ℝ} {D : Set M}
theorem boundary_step {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
    (d : SupportedPrimitivePatch A i e F amp phi D)
    (c₀ : PhaseBoundaryCurve B) (hi : (i : M) = (c₀.index : M))
    (he : ∀ x, e x = c₀.phase x)
    (curves : ι → PhaseBoundaryCurve B)
    (hpair : ∀ j k, j ≠ k → ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier = ∅)
    (hD : IsOpen D) (hDr : interior (closure D) = D) (hfront : c₀.carrier = frontier D)
    (hEf : Disjoint (boundaryCrossingSet curves univ) (frontier D))
    {g : SmoothMetric M} (data : MetricGoodPhaseData g F)
    (hF : IsSmoothIsometricImmersion M g F) (n : PreferredNormal F)
    (hgeom : FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) F n)
    (hcurrent : ∀ p ∈ c₀.carrier, c₀.second F p ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize (c₀.second F p))
    (hfrontGeom : ∀ j p, p ∈ (curves j).carrier ∩ frontier D →
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
      0 < c₀.crossing (curves j) F p)
    (hfirst : ∀ j p, p ∈ boundaryCrossingSet curves univ ∩ D → p ∈ (curves j).carrier →
      (fderiv ℝ (surfacePhaseTransition ((curves j).index : M) (curves j).phase
        (i : M) e) ((curves j).coordinate p) dy).1 ≠ 0)
    {P : Set SmallModes.Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ j, d.curve (curves j)) \ P,
      ∃ N : Set SmallModes.Base, IsOpen N ∧ p ∈ N ∧ ∃ f : SmallModes.Base → ℝ, ContDiffOn ℝ ∞ f N ∧
        (∀ x ∈ (⋃ j, d.curve (curves j)) ∩ N, f x = 0) ∧ fderiv ℝ f p dy ≠ 0)
    (h : SmoothMetric M)
    (htarget : h.inner = g.inner + (fun p => (amp p)^2 • SmoothingAtlas.phaseDifferentialSquare phi p)) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W, FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) W N := by
  classical
  let E₀ := boundaryCrossingSet curves (univ : Set ι)
  have hE₀ : E₀.Finite := boundaryCrossingSet_finite curves univ hpair
  let σ := E₀ ∩ D
  let : Fintype σ := (hE₀.inter_of_left D).fintype
  obtain ⟨l,r,hlr,honly⟩ := boundaryCrossingSet_select curves univ htriple
  let left : σ → ι := fun p => l ⟨p,p.2.1⟩
  let right : σ → ι := fun p => r ⟨p,p.2.1⟩
  let x : σ → SmallModes.Base := fun p => surfacePhaseChart (i : M) e p
  choose b k hb hk hbk hv using fun j => d.curve_coefficients (curves j)
  have hsource (p : σ) : (p : M) ∈ (surfacePhaseChart (i : M) e).source :=
    d.source_closed (subset_closure p.2.2)
  have hxback (p : σ) : (surfacePhaseChart (i : M) e).symm (x p) = p :=
    (surfacePhaseChart (i : M) e).left_inv (hsource p)
  have hxinj : Function.Injective x := by
    intro p q hpq
    apply Subtype.ext
    have hh := congrArg (surfacePhaseChart (i : M) e).symm hpq
    simpa only [hxback] using hh
  have hxE (p : σ) : x p ∈ d.innerCrossings E₀ := ⟨p,p.2,rfl⟩
  have hxl (p : σ) : (p : M) ∈ (curves (left p)).carrier := (hlr ⟨p,p.2.1⟩).2.2.2.1
  have hxr (p : σ) : (p : M) ∈ (curves (right p)).carrier := (hlr ⟨p,p.2.1⟩).2.2.2.2
  have hfirst' (p : σ) : b (left p) (x p) ≠ 0 ∧ b (right p) (x p) ≠ 0 := by
    have hf (j : ι) (hp : (p : M) ∈ (curves j).carrier) : b j (x p) ≠ 0 := by
      have hh := congrArg Prod.fst (hv j p ⟨hp,subset_closure p.2.2⟩)
      change b j (x p) = _ at hh
      rw [hh]
      exact hfirst j p p.2 hp
    exact ⟨hf _ (hxl p),hf _ (hxr p)⟩
  obtain ⟨L,hL,hslopes⟩ := finite_crossing_slope_bound
    (fun p : σ => (b (left p) (x p),k (left p) (x p)))
    (fun p : σ => (b (right p) (x p),k (right p) (x p)))
  have hmetric : g.inner = inducedTensor F := by
    funext p
    ext v w
    exact (hF.2 p v w).symm
  have htarget' : h.inner = g.inner + A.bundleRestore A.tensorTriv i
      (fun y => fiberFromThree (localizedTensorPullback e d.cutoff
        (fun q => ![(d.amplitude (baseEquiv q))^2,0,0]) y)) := by
    rw [d.tensor]
    exact htarget
  have hCS : d.compactSet ⊆ (d.window : Set JetPolynomial.Base) ∩ e.target :=
    fun _ hx => ⟨d.support_window hx,d.target hx⟩
  let ell : JetPolynomial.Base →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hell₀ : ell (coordinateVector 0) = 1 := by simp [ell,coordinateVector]
  have hell₁ : ell (coordinateVector 1) = 0 := by simp [ell,coordinateVector]
  have hworld : ∀ p ∈ frontier D,
      realSecondForm (A.phaseRealChartMap i e.symm F) dy dy (surfacePhaseChart (i : M) e p) ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize
        (realSecondForm (A.phaseRealChartMap i e.symm F) dy dy (surfacePhaseChart (i : M) e p)) := by
    intro p hp
    have hpc : p ∈ c₀.carrier := hfront.symm ▸ hp
    rw [← d.current_second c₀ hi he hF hpc hp.1]
    exact hcurrent p hpc
  have honly' : ∀ p j, x p ∈ d.curve (curves j) → j = left p ∨ j = right p := by
    intro p j hp
    obtain ⟨q,hq,hqp⟩ := hp
    have heq : q = (p : M) := (surfacePhaseChart (i : M) e).injOn
      (d.source_closed hq.2) (hsource p) hqp
    subst q
    exact honly ⟨p,p.2.1⟩ j hq.1
  have hafront : ∀ p ∈ frontier D, d.amplitude (surfacePhaseChart (i : M) e p) = 0 := by
    intro p hp
    have hz : ¬ 0 < d.amplitude (surfacePhaseChart (i : M) e p) := by
      rw [d.amplitude_positive]
      rintro ⟨q,hq,heq⟩
      have hqp := (surfacePhaseChart (i : M) e).injOn
        (d.source_closed (subset_closure hq)) (d.source_closed hp.1) heq
      subst q
      exact hp.2 (hD.interior_eq.symm ▸ hq)
    exact le_antisymm (le_of_not_gt hz) (d.amplitude_nonneg _)
  have hvfront : ∀ p ∈ frontier D, surfacePhaseChart (i : M) e p ∉ (surfacePhaseChart (i : M) e) '' D := by
    intro p hp hpin
    obtain ⟨q,hq,heq⟩ := hpin
    have hqp := (surfacePhaseChart (i : M) e).injOn
      (d.source_closed (subset_closure hq)) (d.source_closed hp.1) heq
    subst q
    exact hp.2 (hD.interior_eq.symm ▸ hq)
  obtain ⟨W,hW,hgood,N,havoid,hcross⟩ :=
    data.independent_circular_primitive_boundary_step A d.outer hF.1 hmetric i e
      d.phase_smooth d.inverse_smooth d.cutoff_smooth d.cutoff_compact d.cutoff_source d.cover
      d.amplitude_smooth d.region_compact d.open_region d.region_open d.normal_smooth
      d.immersion d.normal_properties d.convexity d.amplitude_nonneg d.boundary
      (fun j => d.curve_compact (curves j)) (fun j => d.curve_region (curves j)) hP hlocal
      (d.innerCrossings_finite hE₀) (d.innerCrossings_region E₀) (d.innerCrossings_positive E₀)
      L hL hb hk hbk d.window d.window_compact d.phase_window d.window_region
      d.compactSet d.compact d.support_window d.inverse_support d.cutoff_one d.amplitude_off
      ell hell₀ hell₁ h htarget' d.compact hCS
      (fun j => d.curve_compact_coordinates (curves j)) d.compact_active
      (d.innerCrossings_compact_coordinates E₀)
      (fun j => d.old_boundary_crossing c₀ (curves j) hi he hD hfront hF (b j) (k j)
        (hv j) (fun p hp => (hfrontGeom j p hp).2))
      left right x hxinj hxE (V := (surfacePhaseChart (i : M) e) '' D)
      ((surfacePhaseChart (i : M) e).isOpen_image_of_subset_source hD
        (fun p hp => d.source_closed (subset_closure hp)))
      (fun p => ⟨p,p.2.2,rfl⟩) honly' hfirst' hslopes B curves n
      (fun j p hp => ⟨hgeom.nonzero j p hp,hgeom.avoids j p hp⟩)
      hD hDr (fun p hp => (d.source_closed hp).1) (fun p hp => (d.source_closed hp).2)
      d.active_closed E₀ hE₀ hEf d.support d.closed_coordinates
      (fun j p hp hpD => ⟨p,⟨hp,hpD⟩,rfl⟩)
      (fun j p hp hpD => hv j p ⟨hp,hpD⟩) hworld
      hafront (fun j p hp hpD => (hfrontGeom j p ⟨hp,hpD⟩).1) hvfront
      (fun p => by rw [hxback]; exact p.2)
      (fun p hp hpD => ⟨⟨p,hp,hpD⟩,hxback ⟨p,hp,hpD⟩⟩)
      (fun j k hjk p hp hj hk =>
        ⟨⟨hgeom.positive j k hjk p hp hj hk,hgeom.positive k j hjk.symm p hp hk hj⟩,
          hgeom.crossing j k hjk p hp hj hk,hgeom.crossing k j hjk.symm p hp hk hj⟩)
  exact ⟨W,hW,hgood,N,{
      nonzero := fun j p hp => (havoid j p hp).1
      avoids := fun j p hp => (havoid j p hp).2
      positive := fun j k hjk p hp hj hk => (hcross j k hjk p hp hj hk).1.1
      crossing := fun j k hjk p hp hj hk => (hcross j k hjk p hp hj hk).2.1 }⟩
end SupportedPrimitivePatch
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma surfacePhaseChart_real_apply (q p : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) :
    surfacePhaseChart q e p = ((coordinateChart q).trans (JetPolynomial.realPhaseChart e)) p := by
  change baseEquiv (e (FiniteOrderSmoothing.chart q p)) =
    baseEquiv
      (e (baseEquiv.symm (coordinateChart q p)))
  have hq : coordinateChart q p = baseEquiv (FiniteOrderSmoothing.chart q p) := rfl
  rw [hq,baseEquiv.symm_apply_apply]
lemma surfacePhaseChart_real_source (q : M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) :
    (surfacePhaseChart q e).source =
      ((coordinateChart q).trans (JetPolynomial.realPhaseChart e)).source := by
  ext p
  change (p ∈ (FiniteOrderSmoothing.chart q).source ∧
    FiniteOrderSmoothing.chart q p ∈ e.source) ↔
    (p ∈ (coordinateChart q).source ∧
      baseEquiv.symm (coordinateChart q p) ∈ e.source)
  have hq : coordinateChart q p = baseEquiv (FiniteOrderSmoothing.chart q p) := rfl
  rw [hq,baseEquiv.symm_apply_apply,FiniteOrderSmoothing.chart_source,coordinateChart_source]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
lemma finite_curve_local_definers {ι : Type*} [Fintype ι]
    (C V : ι → Set Base) (f : ι → Base → ℝ)
    (hC : ∀ i, IsClosed (C i)) (hV : ∀ i, IsOpen (V i))
    (hCV : ∀ i, C i ⊆ V i) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (V i))
    (hzero : ∀ i x, x ∈ C i → f i x = 0)
    {K P : Set Base} (hK : K ⊆ ⋃ i, C i)
    (hcross : ∀ i j, i ≠ j → C i ∩ C j ⊆ P)
    (hregular : ∀ i x, x ∈ K \ P → x ∈ C i → fderiv ℝ (f i) x dy ≠ 0) :
    ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ g : Base → ℝ, ContDiffOn ℝ ∞ g N ∧ (∀ x ∈ K ∩ N, g x = 0) ∧
        fderiv ℝ g p dy ≠ 0 := by
  classical
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hK hp.1)
  let W : Set Base := ⋂ j, if j = i then univ else (C j)ᶜ
  have hW : IsOpen W := by
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact isOpen_univ
    · exact (hC j).isOpen_compl
  have hpW : p ∈ W := by
    apply mem_iInter.mpr
    intro j
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji,ite_false,mem_compl_iff]
      intro hj
      exact hp.2 (hcross i j (Ne.symm hji) ⟨hi,hj⟩)
  refine ⟨V i ∩ W,(hV i).inter hW,⟨hCV i hi,hpW⟩,f i,(hf i).mono inter_subset_left,?_,
    hregular i p hp hi⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hK hx.1)
  have hji : j = i := by
    by_contra hne
    have havoid := mem_iInter.mp hx.2.2 j
    simp only [hne,ite_false,mem_compl_iff] at havoid
    exact havoid hj
  exact hzero i x (by simpa only [hji] using hj)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
lemma finite_boundary_local_definers {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) (f : Base → X)
    {K P : Set Base} (hf : ∀ p ∈ K, ContinuousAt f p)
    (hcover : ∀ p ∈ K, ∃ i, f p ∈ C i)
    (hcross : ∀ i j, i ≠ j → ∀ p ∈ K, f p ∈ C i → f p ∈ C j → p ∈ P)
    (hlocal : ∀ i p, p ∈ K \ P → f p ∈ C i →
      ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧ ∃ g : Base → ℝ,
        ContDiffOn ℝ ∞ g N ∧ (∀ x ∈ N, f x ∈ C i → g x = 0) ∧
          fderiv ℝ g p dy ≠ 0) :
    ∀ p ∈ K \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ g : Base → ℝ, ContDiffOn ℝ ∞ g N ∧ (∀ x ∈ K ∩ N, g x = 0) ∧
        fderiv ℝ g p dy ≠ 0 := by
  classical
  intro p hp
  obtain ⟨i,hi⟩ := hcover p hp.1
  obtain ⟨N,hN,hpN,g,hg,hzero,hderiv⟩ := hlocal i p hp hi
  have hav : ∀ᶠ x in 𝓝 p, ∀ j, j ≠ i → f x ∉ C j := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall (fun _ h => (h hji).elim)
    · have hj : f p ∉ C j := fun hj => hp.2 (hcross i j (Ne.symm hji) p hp.1 hi hj)
      filter_upwards [(hf p hp.1).eventually ((hC j).isOpen_compl.mem_nhds hj)] with x hx _
      exact hx
  obtain ⟨W,hWsub,hW,hpW⟩ := mem_nhds_iff.mp hav
  refine ⟨N ∩ W,hN.inter hW,⟨hpN,hpW⟩,g,hg.mono inter_subset_left,?_,hderiv⟩
  intro x hx
  obtain ⟨j,hj⟩ := hcover x hx.1
  have hji : j = i := by
    by_contra h
    exact hWsub hx.2.2 j h hj
  exact hzero x hx.2.1 (by simpa only [hji] using hj)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
theorem exists_generic_atlas_phases_on
    (center : ι → M) (L : ι → ℝ) (index : α → ι)
    (u : α → ℝ → CurvePlane) (V : α → Set ℝ) (hV : ∀ a, IsOpen (V a))
    (hu : ∀ a, ContDiffOn ℝ ∞ (u a) (V a))
    (K : α → Set ℝ) (hK : ∀ a, IsCompact (K a)) (hKV : ∀ a, K a ⊆ V a)
    (hregular : ∀ a t, t ∈ K a → deriv (u a) t ≠ 0)
    (first second : κ → ι) (hdistinct : ∀ k, first k ≠ second k)
    (base point : κ → M)
    (hbase : ∀ k, point k ∈ (coordinateChart (base k)).source)
    (hfirst : ∀ k, point k ∈ (coordinateChart (center (first k))).source)
    (hsecond : ∀ k, point k ∈ (coordinateChart (center (second k))).source)
    (U : Set (ι → CurvePlane)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ell ∈ U,
      (∀ a, (K a ∩ {t | deriv (fun s =>
        centeredConvexPhase (ell (index a)) (L (index a))
          (coordinateChart (center (index a)) (center (index a))) (u a s)) t = 0}).Finite) ∧
      (∀ a t, t ∈ K a → deriv (fun s =>
        centeredConvexPhase (ell (index a)) (L (index a))
          (coordinateChart (center (index a)) (center (index a))) (u a s)) t = 0 →
        deriv (deriv (fun s => centeredConvexPhase (ell (index a)) (L (index a))
          (coordinateChart (center (index a)) (center (index a))) (u a s))) t ≠ 0) ∧
      (∀ k, covectorDet
        (phaseDerivative (centeredAtlasPhase (center (first k)) (ell (first k)) (L (first k)) ∘
          (coordinateChart (base k)).symm) (coordinateChart (base k) (point k)))
        (phaseDerivative (centeredAtlasPhase (center (second k)) (ell (second k)) (L (second k)) ∘
          (coordinateChart (base k)).symm) (coordinateChart (base k) (point k))) ≠ 0) := by
  choose W hW hKW hWV v hv he using fun a =>
    CollarVelocity.compact_smooth_extension (hK a) (hV a) (hKV a) (hu a)
  have hsame (a : α) (t : ℝ) (ht : t ∈ K a) : v a =ᶠ[𝓝 t] u a := by
    filter_upwards [(hW a).mem_nhds (hKW a ht)] with s hs
    exact he a hs
  have hreg : ∀ a t, t ∈ K a → deriv (v a) t ≠ 0 := by
    intro a t ht
    rw [(hsame a t ht).deriv_eq]
    exact hregular a t ht
  obtain ⟨ell,hell,hfinite,hn,hcross⟩ := exists_generic_atlas_phases center L index
    v hv K hK hreg first second hdistinct base point hbase hfirst hsecond U hU hne
  let phi (a : α) : CurvePlane → ℝ := centeredConvexPhase (ell (index a)) (L (index a))
    (coordinateChart (center (index a)) (center (index a)))
  have hc (a : α) (t : ℝ) (ht : t ∈ K a) :
      (fun s => phi a (v a s)) =ᶠ[𝓝 t] (fun s => phi a (u a s)) :=
    (hsame a t ht).fun_comp (phi a)
  refine ⟨ell,hell,?_,?_,hcross⟩
  · intro a
    apply (hfinite a).subset
    rintro t ⟨ht,hzero⟩
    exact ⟨ht,(hc a t ht).deriv_eq.trans hzero⟩
  · intro a t ht hzero
    change deriv (deriv (fun s => phi a (u a s))) t ≠ 0
    rw [← (hc a t ht).deriv.deriv_eq]
    apply hn a t ht
    exact (hc a t ht).deriv_eq.trans hzero
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
lemma coordinateTransition_derivative_injective (q p : M) {x : CurvePlane}
    (hx : x ∈ (coordinateTransition q p).source) :
    Function.Injective (fderiv ℝ (coordinateTransition q p) x) := by
  let e := coordinateTransition q p
  have hd := (((coordinateTransition_smoothOn q p) x hx).contDiffAt
    (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hi := (((coordinateTransition_symm_smoothOn q p) (e x) (e.map_source hx)).contDiffAt
    (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hc : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ CurvePlane := by
    rw [← fderiv_comp x hi hd,he.fderiv_eq,fderiv_id]
  intro v w hvw
  have hh := congrArg (fderiv ℝ e.symm (e x)) hvw
  change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) v =
    ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) w at hh
  simpa only [hc,ContinuousLinearMap.id_apply] using hh
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
public def circularArcDomain (q p : M) (r : ℝ) : Set ℝ :=
  circularBoundaryParam p r ⁻¹' (coordinateChart q).source
public def circularArc (q p : M) (r : ℝ) : ℝ → CurvePlane :=
  coordinateChart q ∘ circularBoundaryParam p r
lemma circularArcDomain_open (q p : M) {r : ℝ}
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    IsOpen (circularArcDomain q p r) :=
  (coordinateChart q).open_source.preimage (circularBoundaryParam_smooth p hreg).continuous
lemma circularArc_smooth (q p : M) {r : ℝ}
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target) :
    ContDiffOn ℝ ∞ (circularArc q p r) (circularArcDomain q p r) := by
  exact ((coordinateChart_smoothOn q).comp
    (circularBoundaryParam_smooth p hreg).contMDiffOn (fun _ ht => ht)).contDiffOn
lemma circularArc_regular (q p : M) {r : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target)
    {t : ℝ} (ht : t ∈ circularArcDomain q p r) : deriv (circularArc q p r) t ≠ 0 := by
  let x := circularParam (coordinateChart p p) r t
  have hx : x ∈ (coordinateTransition q p).source := ⟨circularBoundaryParam_target p hreg t,ht⟩
  have hd := ((((coordinateTransition_smoothOn q p) x hx).contDiffAt
    ((coordinateTransition q p).open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcurve := hd.comp_hasDerivAt t (circularParam_hasDerivAt (coordinateChart p p) r t)
  have he : circularArc q p r = coordinateTransition q p ∘ circularParam (coordinateChart p p) r := rfl
  rw [he,hcurve.deriv]
  intro hz
  have hinj := coordinateTransition_derivative_injective q p hx
  apply circularVelocity_ne_zero hr.ne' t
  apply hinj
  simpa only [map_zero] using hz
variable [T2Space M]
public def circularArcCompact (q p : M) (r R : ℝ) : Set ℝ :=
  Icc (-Real.pi) Real.pi ∩ circularBoundaryParam p r ⁻¹' circularDiskClosure q R
lemma circularArcCompact_compact (q p : M) {r R : ℝ}
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target)
    (hQ : circularCoordinateRegion q R ⊆ (coordinateChart q).target) :
    IsCompact (circularArcCompact q p r R) :=
  isCompact_Icc.inter_right ((circularDiskClosure_compact q R hQ).isClosed.preimage
    (circularBoundaryParam_smooth p hreg).continuous)
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularArcCompact_subset (q p : M) {r R : ℝ}
    (hQ : circularCoordinateRegion q R ⊆ (coordinateChart q).target) :
    circularArcCompact q p r R ⊆ circularArcDomain q p r := by
  intro t ht
  exact circularDiskClosure_source q R hQ ht.2
omit [IsManifold planeModel ∞ M] [T2Space M] in
lemma circularArcCompact_covers (q p : M) {r R : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target)
    {x : M} (hx : x ∈ circularBoundary p r ∩ circularDiskClosure q R) :
    ∃ t ∈ circularArcCompact q p r R, circularBoundaryParam p r t = x := by
  rw [circularBoundary_image p hr hreg] at hx
  obtain ⟨t,ht,he⟩ := hx.1
  exact ⟨t,⟨ht,by simpa only [mem_preimage,he] using hx.2⟩,he⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
public def circularAngularTangent (c x : CurvePlane) : CurvePlane := (-(x.2-c.2),x.1-c.1)
lemma circularAngularTangent_param (c : CurvePlane) (r t : ℝ) :
    circularAngularTangent c (circularParam c r t) = circularVelocity r t := by
  ext <;> dsimp [circularAngularTangent,circularParam,circularVelocity] <;> ring
public def circularPhaseDerivative (q p : M) (ell : CurvePlane) (L : ℝ) (x : M) : ℝ :=
  phaseLinear (phaseDerivative (centeredAtlasPhase q ell L ∘ (coordinateChart p).symm)
    (coordinateChart p x))
    (circularAngularTangent (coordinateChart p p) (coordinateChart p x))
lemma circularPhaseDerivative_eq_deriv (q p : M) (ell : CurvePlane) (L : ℝ) {r t : ℝ}
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target)
    (ht : t ∈ circularArcDomain q p r) :
    circularPhaseDerivative q p ell L (circularBoundaryParam p r t) =
      deriv (fun s => centeredAtlasPhase q ell L (circularBoundaryParam p r s)) t := by
  let x := circularParam (coordinateChart p p) r t
  let f : CurvePlane → ℝ := centeredAtlasPhase q ell L ∘ (coordinateChart p).symm
  have hx : x ∈ (coordinateTransition q p).source := ⟨circularBoundaryParam_target p hreg t,ht⟩
  have hf : DifferentiableAt ℝ f x :=
    ((centeredConvexPhase_smooth ell L (coordinateChart q q)).differentiable (by simp) _).comp x
      ((((coordinateTransition_smoothOn q p) x hx).contDiffAt
        ((coordinateTransition q p).open_source.mem_nhds hx)).differentiableAt (by simp))
  have hd := hf.hasFDerivAt.comp_hasDerivAt t (circularParam_hasDerivAt (coordinateChart p p) r t)
  have he : (fun s => centeredAtlasPhase q ell L (circularBoundaryParam p r s)) =
      f ∘ circularParam (coordinateChart p p) r := rfl
  rw [he,hd.deriv]
  unfold circularPhaseDerivative
  simp only [circularBoundaryParam]
  rw [(coordinateChart p).right_inv (circularBoundaryParam_target p hreg t),
    circularAngularTangent_param,phaseLinear_phaseDerivative]
public def circularPhaseTangencies (q p : M) (ell : CurvePlane) (L r R : ℝ) : Set M :=
  circularBoundary p r ∩ circularDiskClosure q R ∩ {x | circularPhaseDerivative q p ell L x = 0}
lemma circularPhaseTangencies_finite (q p : M) (ell : CurvePlane) (L : ℝ) {r R : ℝ}
    (hr : 0 < r) (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target)
    (hQ : circularCoordinateRegion q R ⊆ (coordinateChart q).target)
    (hfinite : (circularArcCompact q p r R ∩ {t |
      deriv (fun s => centeredAtlasPhase q ell L (circularBoundaryParam p r s)) t = 0}).Finite) :
    (circularPhaseTangencies q p ell L r R).Finite := by
  apply (hfinite.image (circularBoundaryParam p r)).subset
  rintro x ⟨⟨hx,hQx⟩,hzero⟩
  obtain ⟨t,ht,rfl⟩ := circularArcCompact_covers q p hr hreg ⟨hx,hQx⟩
  refine ⟨t,⟨ht,?_⟩,rfl⟩
  change deriv (fun s => centeredAtlasPhase q ell L (circularBoundaryParam p r s)) t = 0
  rw [← circularPhaseDerivative_eq_deriv q p ell L hreg
    (circularArcCompact_subset q p hQ ht)]
  exact hzero
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma phase_chart_transverse_definer_at {φ ρ : Base → ℝ} {f : Base → Base}
    {p : Base} (hφ : DifferentiableAt ℝ φ (f p)) (hρ : DifferentiableAt ℝ ρ (f p))
    (hf : DifferentiableAt ℝ f p) (hphase : φ ∘ f =ᶠ[𝓝 p] Prod.fst)
    (hD : coordDet (fderiv ℝ f p) ≠ 0)
    (hcross : covectorDet (phaseDerivative φ (f p)) (phaseDerivative ρ (f p)) ≠ 0) :
    fderiv ℝ (ρ ∘ f) p dy ≠ 0 := by
  have hcomp (ψ : Base → ℝ) (hψ : DifferentiableAt ℝ ψ (f p)) :
      phaseDerivative (ψ ∘ f) p = pullCovector (fderiv ℝ f p) (phaseDerivative ψ (f p)) := by
    unfold phaseDerivative
    rw [fderiv_comp p hψ hf]
    change ((fderiv ℝ ψ (f p)) ((fderiv ℝ f p) dx),
      (fderiv ℝ ψ (f p)) ((fderiv ℝ f p) dy)) = _
    conv_lhs => rw [← phaseLinear_phaseDerivative ψ (f p)]
    rfl
  have hfirst : pullCovector (fderiv ℝ f p) (phaseDerivative φ (f p)) = dx := by
    rw [← hcomp φ hφ]
    unfold phaseDerivative
    rw [hphase.fderiv_eq,fderiv_fst]
    rfl
  have hdet := covectorDet_pullback (fderiv ℝ f p)
    (phaseDerivative φ (f p)) (phaseDerivative ρ (f p))
  rw [hfirst,← hcomp ρ hρ] at hdet
  have hne := mul_ne_zero hD hcross
  rw [← hdet] at hne
  simpa only [covectorDet,dx,phaseDerivative,one_mul,zero_mul,sub_zero] using hne
lemma phase_chart_transverse_definer {φ ρ : Base → ℝ} {f : Base → Base}
    (hφ : ContDiff ℝ ∞ φ) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    {p : Base} (hphase : φ ∘ f =ᶠ[𝓝 p] Prod.fst)
    (hD : coordDet (fderiv ℝ f p) ≠ 0)
    (hcross : covectorDet (phaseDerivative φ (f p)) (phaseDerivative ρ (f p)) ≠ 0) :
    fderiv ℝ (ρ ∘ f) p dy ≠ 0 := by
  have hfirst : pullCovector (fderiv ℝ f p) (phaseDerivative φ (f p)) = dx := by
    rw [← phaseDerivative_comp_smooth hφ hf]
    unfold phaseDerivative
    rw [hphase.fderiv_eq,fderiv_fst]
    rfl
  have hdet := covectorDet_pullback (fderiv ℝ f p)
    (phaseDerivative φ (f p)) (phaseDerivative ρ (f p))
  rw [hfirst,← phaseDerivative_comp_smooth hρ hf] at hdet
  have hne := mul_ne_zero hD hcross
  rw [← hdet] at hne
  simpa only [covectorDet,dx,phaseDerivative,one_mul,zero_mul,sub_zero] using hne
lemma circular_radius_phase_determinant (φ : Base → ℝ) (c p : Base) :
    covectorDet (phaseDerivative φ p) (phaseDerivative (circularRadiusSquared c) p) =
      -2 * phaseLinear (phaseDerivative φ p)
        (FiniteOrderSmoothing.circularAngularTangent c p) := by
  have hx := circularRadiusSquared_derivative c p dx
  have hy := circularRadiusSquared_derivative c p dy
  unfold covectorDet phaseDerivative
  change coordDeriv dx φ p * coordDeriv dy (circularRadiusSquared c) p -
    coordDeriv dy φ p * coordDeriv dx (circularRadiusSquared c) p = _
  rw [hx,hy]
  simp only [phaseLinear_apply,FiniteOrderSmoothing.circularAngularTangent,dx,dy]
  dsimp [coordDeriv]
  ring
lemma phase_chart_circular_definer {φ : Base → ℝ} {f : Base → Base}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    {p : Base} (hphase : φ ∘ f =ᶠ[𝓝 p] Prod.fst)
    (hD : coordDet (fderiv ℝ f p) ≠ 0) (c : Base) (r : ℝ)
    (hcross : phaseLinear (phaseDerivative φ (f p))
      (FiniteOrderSmoothing.circularAngularTangent c (f p)) ≠ 0) :
    fderiv ℝ (fun x => circularRadiusSquared c (f x) - r^2) p dy ≠ 0 := by
  have h := phase_chart_transverse_definer hφ (circularRadiusSquared_smooth c) hf
    hphase hD (by rw [circular_radius_phase_determinant]; exact mul_ne_zero (by norm_num) hcross)
  have he : (fun x => circularRadiusSquared c (f x) - r^2) =
      (circularRadiusSquared c ∘ f) - (fun _ => r^2) := rfl
  rw [he,fderiv_sub (((circularRadiusSquared_smooth c).comp hf).differentiable (by simp) p) (differentiableAt_const _)]
  simpa using h
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma circular_boundary_phase_definer (q b : M) (ell : Base) (L r : ℝ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hdom : e.source ⊆ (coordinateChart q).target)
    (hphase : ∀ x, (e x).1 = centeredConvexPhase ell L (coordinateChart q q) x)
    {p : Base} (hp : p ∈ e.target)
    (hboundary : (coordinateChart q).symm (e.symm p) ∈ circularBoundary b r)
    (htrans : circularPhaseDerivative q b ell L ((coordinateChart q).symm (e.symm p)) ≠ 0) :
    ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧ ∃ g : Base → ℝ,
      ContDiffOn ℝ ∞ g N ∧
      (∀ x ∈ N, (coordinateChart q).symm (e.symm x) ∈ circularBoundary b r → g x = 0) ∧
      fderiv ℝ g p dy ≠ 0 := by
  let m : Base → M := fun x => (coordinateChart q).symm (e.symm x)
  let f : Base → Base := coordinateTransition b q ∘ e.symm
  let φ : Base → ℝ := centeredAtlasPhase q ell L ∘ (coordinateChart b).symm
  let ρ : Base → ℝ := circularRadiusSquared (coordinateChart b b)
  let N : Set Base := e.target ∩ e.symm ⁻¹' (coordinateTransition b q).source
  have hN : IsOpen N := e.open_target.inter
    ((coordinateTransition b q).open_source.preimage hi.continuous)
  have hxp : e.symm p ∈ (coordinateTransition b q).source :=
    ⟨hdom (e.map_target hp),hboundary.1⟩
  have hpN : p ∈ N := ⟨hp,hxp⟩
  have hf : ContDiffOn ℝ ∞ f N :=
    (coordinateTransition_smoothOn b q).comp hi.contDiffOn (fun _ hx => hx.2)
  have hfp : DifferentiableAt ℝ f p := (hf.contDiffAt (hN.mem_nhds hpN)).differentiableAt (by simp)
  have hqm : m p ∈ (coordinateChart q).source := (coordinateChart q).map_target hxp.1
  have hfpeq : f p = coordinateChart b (m p) := rfl
  have hback : f p ∈ (coordinateTransition q b).source := by
    rw [hfpeq]
    exact coordinateTransition_mem_chart q b hboundary.1 hqm
  have hφ : DifferentiableAt ℝ φ (f p) :=
    ((centeredConvexPhase_smooth ell L (coordinateChart q q)).differentiable (by simp) _).comp _
      (((coordinateTransition_smoothOn q b).contDiffAt
        ((coordinateTransition q b).open_source.mem_nhds hback)).differentiableAt (by simp))
  have hcomp : φ ∘ f =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [hN.mem_nhds hpN] with x hx
    have hbx : m x ∈ (coordinateChart b).source := hx.2.2
    change centeredConvexPhase ell L (coordinateChart q q)
      (coordinateChart q ((coordinateChart b).symm (coordinateChart b (m x)))) = x.1
    rw [(coordinateChart b).left_inv hbx]
    change centeredConvexPhase ell L (coordinateChart q q)
      (coordinateChart q ((coordinateChart q).symm (e.symm x))) = x.1
    rw [(coordinateChart q).right_inv hx.2.1,← hphase,e.right_inv hx.1]
  have hdet : coordDet (fderiv ℝ f p) ≠ 0 := by
    rw [show f = coordinateTransition b q ∘ e.symm from rfl,
      fderiv_comp p (((coordinateTransition_smoothOn b q).contDiffAt
        ((coordinateTransition b q).open_source.mem_nhds hxp)).differentiableAt (by simp))
        (hi.differentiable (by simp) p),coordDet_comp]
    exact mul_ne_zero (coordinateTransition_det_ne b q hxp)
      (coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source hi.contDiffOn
        he.contDiffOn (fun _ hx => e.map_target hx) (fun x hx => e.right_inv hx) hp)
  have hangle : phaseLinear (phaseDerivative φ (f p))
      (circularAngularTangent (coordinateChart b b) (f p)) ≠ 0 := htrans
  have hcross : covectorDet (phaseDerivative φ (f p)) (phaseDerivative ρ (f p)) ≠ 0 := by
    rw [show ρ = circularRadiusSquared (coordinateChart b b) from rfl,
      circular_radius_phase_determinant]
    exact mul_ne_zero (by norm_num) hangle
  have hd := phase_chart_transverse_definer_at hφ
    ((circularRadiusSquared_smooth (coordinateChart b b)).differentiable (by simp) _) hfp
    hcomp hdet hcross
  refine ⟨N,hN,hpN,fun x => ρ (f x)-r^2,
    ((circularRadiusSquared_smooth (coordinateChart b b)).comp_contDiffOn hf).sub contDiffOn_const,
    ?_,?_⟩
  · intro x hx hb
    exact sub_eq_zero.mpr hb.2
  · change fderiv ℝ ((circularRadiusSquared (coordinateChart b b) ∘ f) - (fun _ => r^2)) p dy ≠ 0
    rw [fderiv_sub (((circularRadiusSquared_smooth (coordinateChart b b)).comp_contDiffOn hf).contDiffAt
      (hN.mem_nhds hpN) |>.differentiableAt (by simp)) (differentiableAt_const _)]
    simpa using hd
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {ι : Type*} [Fintype ι]
theorem circular_phase_defining_family (q : M) (ell : Base) (L R : ℝ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hdom : e.source ⊆ (coordinateChart q).target)
    (hphase : ∀ x, (e x).1 = centeredConvexPhase ell L (coordinateChart q q) x)
    (hQ : circularCoordinateRegion q R ⊆ (coordinateChart q).target)
    (hcover : circularDiskClosure q R ⊆ ((coordinateChart q).trans e).source)
    (center : ι → M) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hreg : ∀ j, circularCoordinateRegion (center j) (r j) ⊆ (coordinateChart (center j)).target)
    (E₀ : Set M) (hE₀ : E₀.Finite)
    (hcross : ∀ j k, j ≠ k → circularBoundary (center j) (r j) ∩ circularBoundary (center k) (r k) ⊆ E₀)
    (htan : ∀ j, (circularPhaseTangencies q (center j) ell L (r j) R).Finite) :
    let E := (coordinateChart q).trans e
    let Curves := fun j => E '' (circularBoundary (center j) (r j) ∩ circularDiskClosure q R)
    (∀ j, IsCompact (Curves j)) ∧ ∃ P : Set Base, P.Finite ∧
      ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
        ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧
          (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p dy ≠ 0 := by
  classical
  let E := (coordinateChart q).trans e
  let C := fun j => circularBoundary (center j) (r j)
  let S := circularDiskClosure q R
  let Curves := fun j => E '' (C j ∩ S)
  let Z := E₀ ∪ ⋃ j, circularPhaseTangencies q (center j) ell L (r j) R
  let P := E '' Z
  have hZ : Z.Finite := hE₀.union (Set.finite_iUnion htan)
  have hP : P.Finite := hZ.image E
  have hS : IsCompact S := circularDiskClosure_compact q R hQ
  have hC (j : ι) : IsCompact (C j) := circularBoundary_compact (center j) (hr j) (hreg j)
  have hcompact (j : ι) : IsCompact (Curves j) :=
    ((hC j).inter hS).image_of_continuousOn (E.continuousOn.mono (fun _ hp => hcover hp.2))
  have hback {x : Base} (hx : x ∈ ⋃ j, Curves j) : x ∈ E.target ∧ E.symm x ∈ S := by
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact ⟨E.map_source (hcover hy.2),by rw [E.left_inv (hcover hy.2)]; exact hy.2⟩
  have hpoint {j : ι} {x : Base} (hx : x ∈ Curves j) : E.symm x ∈ C j := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [E.left_inv (hcover hy.2)]
    exact hy.1
  refine ⟨hcompact,P,hP,?_⟩
  apply finite_boundary_local_definers C (fun j => (hC j).isClosed) E.symm
  · intro p hp
    exact E.continuousAt_symm (hback hp).1
  · intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact ⟨j,hpoint hj⟩
  · intro j k hjk p hp hpj hpk
    have hz : E.symm p ∈ Z := Or.inl (hcross j k hjk ⟨hpj,hpk⟩)
    exact ⟨E.symm p,hz,E.right_inv (hback hp).1⟩
  · intro j p hp hpj
    have hpE : p ∈ E.target := (hback hp.1).1
    have hpT : p ∈ e.target := hpE.1
    have hnt : circularPhaseDerivative q (center j) ell L (E.symm p) ≠ 0 := by
      intro hz
      apply hp.2
      refine ⟨E.symm p,Or.inr (mem_iUnion.mpr ⟨j,?_⟩),E.right_inv hpE⟩
      exact ⟨⟨hpj,(hback hp.1).2⟩,hz⟩
    exact circular_boundary_phase_definer q (center j) ell L (r j) e he hi hdom hphase
      hpT hpj hnt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma circular_boundary_phase_definer_at (q b : M) (ell : Base) (L r : ℝ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hphase : ∀ x, (e x).1 = centeredConvexPhase ell L (coordinateChart q q) x)
    {p : Base} (hp : p ∈ e.target) (hdom : e.symm p ∈ (coordinateChart q).target)
    (hboundary : (coordinateChart q).symm (e.symm p) ∈ circularBoundary b r)
    (htrans : circularPhaseDerivative q b ell L ((coordinateChart q).symm (e.symm p)) ≠ 0) :
    ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧ ∃ g : Base → ℝ,
      ContDiffOn ℝ ∞ g N ∧
      (∀ x ∈ N, (coordinateChart q).symm (e.symm x) ∈ circularBoundary b r → g x = 0) ∧
      fderiv ℝ g p dy ≠ 0 := by
  let m : Base → M := fun x => (coordinateChart q).symm (e.symm x)
  let f : Base → Base := coordinateTransition b q ∘ e.symm
  let φ : Base → ℝ := centeredAtlasPhase q ell L ∘ (coordinateChart b).symm
  let ρ : Base → ℝ := circularRadiusSquared (coordinateChart b b)
  let N : Set Base := e.target ∩ e.symm ⁻¹' (coordinateTransition b q).source
  have hN : IsOpen N := e.open_target.inter
    ((coordinateTransition b q).open_source.preimage hi.continuous)
  have hxp : e.symm p ∈ (coordinateTransition b q).source :=
    ⟨hdom,hboundary.1⟩
  have hpN : p ∈ N := ⟨hp,hxp⟩
  have hf : ContDiffOn ℝ ∞ f N :=
    (coordinateTransition_smoothOn b q).comp hi.contDiffOn (fun _ hx => hx.2)
  have hfp : DifferentiableAt ℝ f p := (hf.contDiffAt (hN.mem_nhds hpN)).differentiableAt (by simp)
  have hqm : m p ∈ (coordinateChart q).source := (coordinateChart q).map_target hxp.1
  have hfpeq : f p = coordinateChart b (m p) := rfl
  have hback : f p ∈ (coordinateTransition q b).source := by
    rw [hfpeq]
    exact coordinateTransition_mem_chart q b hboundary.1 hqm
  have hφ : DifferentiableAt ℝ φ (f p) :=
    ((centeredConvexPhase_smooth ell L (coordinateChart q q)).differentiable (by simp) _).comp _
      (((coordinateTransition_smoothOn q b).contDiffAt
        ((coordinateTransition q b).open_source.mem_nhds hback)).differentiableAt (by simp))
  have hcomp : φ ∘ f =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [hN.mem_nhds hpN] with x hx
    have hbx : m x ∈ (coordinateChart b).source := hx.2.2
    change centeredConvexPhase ell L (coordinateChart q q)
      (coordinateChart q ((coordinateChart b).symm (coordinateChart b (m x)))) = x.1
    rw [(coordinateChart b).left_inv hbx]
    change centeredConvexPhase ell L (coordinateChart q q)
      (coordinateChart q ((coordinateChart q).symm (e.symm x))) = x.1
    rw [(coordinateChart q).right_inv hx.2.1,← hphase,e.right_inv hx.1]
  have hdet : coordDet (fderiv ℝ f p) ≠ 0 := by
    rw [show f = coordinateTransition b q ∘ e.symm from rfl,
      fderiv_comp p (((coordinateTransition_smoothOn b q).contDiffAt
        ((coordinateTransition b q).open_source.mem_nhds hxp)).differentiableAt (by simp))
        (hi.differentiable (by simp) p),coordDet_comp]
    exact mul_ne_zero (coordinateTransition_det_ne b q hxp)
      (coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source hi.contDiffOn
        he.contDiffOn (fun _ hx => e.map_target hx) (fun x hx => e.right_inv hx) hp)
  have hangle : phaseLinear (phaseDerivative φ (f p))
      (circularAngularTangent (coordinateChart b b) (f p)) ≠ 0 := htrans
  have hcross : covectorDet (phaseDerivative φ (f p)) (phaseDerivative ρ (f p)) ≠ 0 := by
    rw [show ρ = circularRadiusSquared (coordinateChart b b) from rfl,
      circular_radius_phase_determinant]
    exact mul_ne_zero (by norm_num) hangle
  have hd := phase_chart_transverse_definer_at hφ
    ((circularRadiusSquared_smooth (coordinateChart b b)).differentiable (by simp) _) hfp
    hcomp hdet hcross
  refine ⟨N,hN,hpN,fun x => ρ (f x)-r^2,
    ((circularRadiusSquared_smooth (coordinateChart b b)).comp_contDiffOn hf).sub contDiffOn_const,
    ?_,?_⟩
  · intro x hx hb
    exact sub_eq_zero.mpr hb.2
  · change fderiv ℝ ((circularRadiusSquared (coordinateChart b b) ∘ f) - (fun _ => r^2)) p dy ≠ 0
    rw [fderiv_sub (((circularRadiusSquared_smooth (coordinateChart b b)).comp_contDiffOn hf).contDiffAt
      (hN.mem_nhds hpN) |>.differentiableAt (by simp)) (differentiableAt_const _)]
    simpa using hd
variable [T2Space M] {ι : Type*} [Fintype ι]
theorem circular_phase_defining_family_local (q : M) (ell : Base) (L R : ℝ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hphase : ∀ x, (e x).1 = centeredConvexPhase ell L (coordinateChart q q) x)
    (hQ : circularCoordinateRegion q R ⊆ (coordinateChart q).target)
    (hcover : circularDiskClosure q R ⊆ ((coordinateChart q).trans e).source)
    (center : ι → M) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hreg : ∀ j, circularCoordinateRegion (center j) (r j) ⊆ (coordinateChart (center j)).target)
    (E₀ : Set M) (hE₀ : E₀.Finite)
    (hcross : ∀ j k, j ≠ k → circularBoundary (center j) (r j) ∩ circularBoundary (center k) (r k) ⊆ E₀)
    (htan : ∀ j, (circularPhaseTangencies q (center j) ell L (r j) R).Finite) :
    let E := (coordinateChart q).trans e
    let Curves := fun j => E '' (circularBoundary (center j) (r j) ∩ circularDiskClosure q R)
    (∀ j, IsCompact (Curves j)) ∧ ∃ P : Set Base, P.Finite ∧
      ∀ p ∈ (⋃ j, Curves j) \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
        ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧
          (∀ x ∈ (⋃ j, Curves j) ∩ N, f x = 0) ∧ fderiv ℝ f p dy ≠ 0 := by
  classical
  let E := (coordinateChart q).trans e
  let C := fun j => circularBoundary (center j) (r j)
  let S := circularDiskClosure q R
  let Curves := fun j => E '' (C j ∩ S)
  let Z := E₀ ∪ ⋃ j, circularPhaseTangencies q (center j) ell L (r j) R
  let P := E '' Z
  have hZ : Z.Finite := hE₀.union (Set.finite_iUnion htan)
  have hP : P.Finite := hZ.image E
  have hS : IsCompact S := circularDiskClosure_compact q R hQ
  have hC (j : ι) : IsCompact (C j) := circularBoundary_compact (center j) (hr j) (hreg j)
  have hcompact (j : ι) : IsCompact (Curves j) :=
    ((hC j).inter hS).image_of_continuousOn (E.continuousOn.mono (fun _ hp => hcover hp.2))
  have hback {x : Base} (hx : x ∈ ⋃ j, Curves j) : x ∈ E.target ∧ E.symm x ∈ S := by
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact ⟨E.map_source (hcover hy.2),by rw [E.left_inv (hcover hy.2)]; exact hy.2⟩
  have hpoint {j : ι} {x : Base} (hx : x ∈ Curves j) : E.symm x ∈ C j := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [E.left_inv (hcover hy.2)]
    exact hy.1
  refine ⟨hcompact,P,hP,?_⟩
  apply finite_boundary_local_definers C (fun j => (hC j).isClosed) E.symm
  · intro p hp
    exact E.continuousAt_symm (hback hp).1
  · intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact ⟨j,hpoint hj⟩
  · intro j k hjk p hp hpj hpk
    have hz : E.symm p ∈ Z := Or.inl (hcross j k hjk ⟨hpj,hpk⟩)
    exact ⟨E.symm p,hz,E.right_inv (hback hp).1⟩
  · intro j p hp hpj
    have hpE : p ∈ E.target := (hback hp.1).1
    have hpT : p ∈ e.target := hpE.1
    have hnt : circularPhaseDerivative q (center j) ell L (E.symm p) ≠ 0 := by
      intro hz
      apply hp.2
      refine ⟨E.symm p,Or.inr (mem_iUnion.mpr ⟨j,?_⟩),E.right_inv hpE⟩
      exact ⟨⟨hpj,(hback hp.1).2⟩,hz⟩
    exact circular_boundary_phase_definer_at q (center j) ell L (r j) e he hi hphase
      hpT hpE.2 hpj hnt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {A B : SmoothingAtlas M} {i : A.centers}
  {e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base}
  {F : M → Space} {amp phi : M → ℝ} {D : Set M}
namespace SupportedPrimitivePatch
lemma circular_definers (d : SupportedPrimitivePatch A i e F amp phi D)
    (ell : Base) (L R : ℝ) (hR : 0 < R)
    (hD : D = circularCoordinateDisk (i : M) R)
    (hphase : ∀ x, (JetPolynomial.realPhaseChart e x).1 =
      centeredConvexPhase ell L (coordinateChart (i : M) i) x)
    (hreg : circularCoordinateRegion (i : M) R ⊆ (coordinateChart (i : M)).target)
    {ι : Type*} [Fintype ι] (curves : ι → PhaseBoundaryCurve B)
    (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hcarrier : ∀ j, (curves j).carrier = circularBoundary ((curves j).index : M) (r j))
    (hregions : ∀ j, circularCoordinateRegion ((curves j).index : M) (r j) ⊆
      (coordinateChart ((curves j).index : M)).target)
    (E₀ : Set M) (hE₀ : E₀.Finite)
    (hcross : ∀ j k, j ≠ k → (curves j).carrier ∩ (curves k).carrier ⊆ E₀)
    (htan : ∀ j, (circularPhaseTangencies (i : M) ((curves j).index : M)
      ell L (r j) R).Finite) :
    ∃ P : Set Base, P.Finite ∧ ∀ p ∈ (⋃ j, d.curve (curves j)) \ P,
      ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧ ∃ f : Base → ℝ,
        ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ (⋃ j, d.curve (curves j)) ∩ N, f x = 0) ∧
        fderiv ℝ f p dy ≠ 0 := by
  have hcl : closure D = circularDiskClosure (i : M) R := by
    rw [hD,circularCoordinateDisk_closure (i : M) hR hreg]
  have hc : circularDiskClosure (i : M) R ⊆
      ((coordinateChart (i : M)).trans (JetPolynomial.realPhaseChart e)).source := by
    rw [← surfacePhaseChart_real_source,← hcl]
    exact d.source_closed
  have hC (j : ι) : d.curve (curves j) =
      ((coordinateChart (i : M)).trans (JetPolynomial.realPhaseChart e)) ''
        (circularBoundary ((curves j).index : M) (r j) ∩ circularDiskClosure (i : M) R) := by
    change (surfacePhaseChart (i : M) e) '' ((curves j).carrier ∩ closure D) = _
    rw [hcarrier,hcl]
    congr 1
    funext p
    exact surfacePhaseChart_real_apply (i : M) p e
  obtain ⟨_,P,hP,hlocal⟩ := circular_phase_defining_family_local (i : M) ell L R
    (JetPolynomial.realPhaseChart e) (JetPolynomial.realPhaseChart_smooth e d.phase_smooth)
    (JetPolynomial.realPhaseChart_symm_smooth e d.inverse_smooth) hphase hreg hc
    (fun j => ((curves j).index : M)) r hr hregions E₀ hE₀
    (fun j k hjk => by simpa only [← hcarrier] using hcross j k hjk) htan
  refine ⟨P,hP,?_⟩
  simpa only [hC] using hlocal
end SupportedPrimitivePatch
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c : PhaseBoundaryCurve B)
theorem realize_circular_boundary_metric
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F) {r r₀ R : ℝ} (hr : 0 < r)
    (hrr₀ : r^2 < r₀^2) (hrR : r < R)
    (hpos : ∀ p, 0 < B.weight c.index p ↔ p ∈ circularCoordinateDisk (c.index : M) r₀)
    (hreg : circularCoordinateRegion (c.index : M) r ⊆ (coordinateChart (c.index : M)).target)
    (hfront : c.carrier = circularBoundary (c.index : M) r)
    (hcover : ∀ x ∈ circularCoordinateRegion (c.index : M) r, baseEquiv.symm x ∈ c.phase.source)
    (ell : Base) (L : ℝ)
    (hphase : ∀ x, (JetPolynomial.realPhaseChart c.phase x).1 =
      centeredConvexPhase ell L (coordinateChart (c.index : M) c.index) x)
    (hconvex : ∀ p ∈ tsupport (B.weight c.index),
      ‖coordinateChart (c.index : M) p-coordinateChart (c.index : M) (c.index : M)‖ ≤ R →
      ∀ v : Base, v ≠ 0 → 0 < coordinateMetricHessian (coordinateMetric g (c.index : M))
        (centeredConvexPhase ell L (coordinateChart (c.index : M) c.index))
        (coordinateChart (c.index : M) p) v v)
    (hboundary : ∀ p ∈ c.carrier, c.second F p ≠ 0 ∧
      spaceCoordinates (n.vector p) ≠ -normalize (c.second F p))
    {amp phi : M → ℝ} (hamp : ContMDiff planeModel 𝓘(ℝ) ∞ amp)
    (hamp0 : ∀ p, 0 ≤ amp p)
    (hamppos : ∀ p, 0 < amp p ↔ p ∈ circularCoordinateDisk (c.index : M) r)
    (hphi : ∀ p ∈ circularCoordinateDisk (c.index : M) r,
      phi =ᶠ[𝓝 p] (fun q => (c.phase (chart (c.index : M) q)) 0))
    {ι : Type*} [Fintype ι] (curves : ι → PhaseBoundaryCurve B) (radii : ι → ℝ)
    (hradii : ∀ j, 0 < radii j)
    (hcarriers : ∀ j, (curves j).carrier = circularBoundary ((curves j).index : M) (radii j))
    (hregions : ∀ j, circularCoordinateRegion ((curves j).index : M) (radii j) ⊆
      (coordinateChart ((curves j).index : M)).target)
    (hpair : ∀ j k, j ≠ k → ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier = ∅)
    (hEf : Disjoint (boundaryCrossingSet curves univ) c.carrier)
    (hgeom : FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) F n)
    (hfrontGeom : ∀ j p, p ∈ (curves j).carrier ∩ c.carrier →
      0 < (curves j).second F p ⬝ᵥ spaceCoordinates (n.vector p) ∧
      0 < c.crossing (curves j) F p)
    (hfirst : ∀ j p, p ∈ boundaryCrossingSet curves univ ∩ circularCoordinateDisk (c.index : M) r →
      p ∈ (curves j).carrier → ((curves j).directionIn c p).1 ≠ 0)
    (htan : ∀ j, (circularPhaseTangencies (c.index : M) ((curves j).index : M)
      ell L (radii j) r).Finite)
    (data : MetricGoodPhaseData g F) (h : SmoothMetric M)
    (htarget : h.inner = g.inner + (fun p => (amp p)^2 • SmoothingAtlas.phaseDifferentialSquare phi p)) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W, FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) W N := by
  obtain ⟨A,i,e,hi,he,_hinverse,⟨d⟩⟩ := c.supported_circular_patch hF n hr hrr₀ hrR
    hpos hreg hfront hcover (centeredConvexPhase_smooth ell L _) hphase hconvex
    hboundary hamp hamp0 hamppos hphi
  have hdisk : circularCoordinateDisk (c.index : M) r = circularCoordinateDisk (i : M) r := by rw [hi]
  have hphase' : ∀ x, (JetPolynomial.realPhaseChart e x).1 =
      centeredConvexPhase ell L (coordinateChart (i : M) i) x := by
    intro x
    rw [hi]
    change (baseEquiv (e (baseEquiv.symm x))).1 = _
    rw [he]
    exact hphase x
  obtain ⟨P,hP,hlocal⟩ := d.circular_definers ell L r hr hdisk hphase'
    (by simpa only [hi] using hreg) curves radii hradii hcarriers hregions
    (boundaryCrossingSet curves univ) (boundaryCrossingSet_finite curves univ hpair)
    (fun j k hjk p hp => boundaryCrossingSet_pair curves (mem_univ _) (mem_univ _) hjk hp.1 hp.2)
    (by simpa only [hi] using htan)
  have hcf : c.carrier = frontier (circularCoordinateDisk (c.index : M) r) :=
    hfront.trans (circularCoordinateDisk_frontier (c.index : M) hr hreg).symm
  apply d.boundary_step c hi he curves hpair htriple
    (circularCoordinateDisk_open _ _) (circularCoordinateDisk_regular _ hr hreg) hcf
    (by rwa [← hcf]) data hF n hgeom hboundary
    (by simpa only [← hcf] using hfrontGeom) ?_ hP hlocal h htarget
  intro j p hp hpj
  rw [surfacePhaseTransition_target_congr ((curves j).index : M) (i : M) (c.index : M)
    hi (curves j).phase e c.phase he]
  exact hfirst j p hp hpj
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
open JetPolynomial (planeCoordinateIsometry)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def circularRadiusField (i : A.centers) : M → ℝ :=
  restore (i : M) (A.outer i)
    (circularRadiusSquared (coordinateChart (i : M) (i : M)) ∘ planeCoordinateIsometry)
lemma circularRadiusField_smooth (i : A.centers) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (A.circularRadiusField i) :=
  restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    ((circularRadiusSquared_smooth _).comp planeCoordinateIsometry.contDiff)
lemma circularRadiusField_germ (i : A.centers) {p : M} (hp : A.weight i p ≠ 0) :
    A.circularRadiusField i =ᶠ[𝓝 p]
      (fun x => circularRadiusSquared (coordinateChart (i : M) (i : M)) (coordinateChart (i : M) x)) := by
  have hs : p ∈ (chart (i : M)).source := A.weight_support i (subset_tsupport _ hp)
  filter_upwards [(chart (i : M)).open_source.mem_nhds hs,
    A.outer_eventually_one_of_weight_ne_zero i hp] with x hx ho
  simp only [circularRadiusField,restore,indicator_of_mem hx,ho,one_smul,Function.comp_apply]
  rfl
lemma circularBoundary_weight_pos (i : A.centers) {r r0 : ℝ}
    (hsmall : r^2 < r0^2)
    (hpos : ∀ x, 0 < A.weight i x ↔ x ∈ circularCoordinateDisk (i : M) r0)
    {p : M} (hp : p ∈ circularBoundary (i : M) r) : 0 < A.weight i p := by
  apply (hpos p).mpr
  exact ⟨hp.1,by change circularRadiusSquared _ _ < r0^2; rw [hp.2]; exact hsmall⟩
lemma circularBoundary_radiusField (i : A.centers) {r r0 : ℝ}
    (hsmall : r^2 < r0^2)
    (hpos : ∀ x, 0 < A.weight i x ↔ x ∈ circularCoordinateDisk (i : M) r0)
    {p : M} (hp : p ∈ circularBoundary (i : M) r) :
    A.circularRadiusField i p = r^2 := by
  rw [(A.circularRadiusField_germ i (A.circularBoundary_weight_pos i hsmall hpos hp).ne').eq_of_nhds]
  exact hp.2
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PublishedInputs
public def compactRegularValues (f : Plane → Plane) (K : Set Plane) : Set Plane :=
  {y | ∀ x ∈ K, f x = y → Function.Surjective (fderiv ℝ f x)}
theorem compact_regular_values_open_dense (f : Plane → Plane)
    (hf : ContDiff ℝ ∞ f) {K : Set Plane} (hK : IsCompact K) :
    IsOpen (compactRegularValues f K) ∧ Dense (compactRegularValues f K) := by
  let C : Set Plane := {x | ¬ Function.Surjective (fderiv ℝ f x)}
  have heq : C = {x | (fderiv ℝ f x).det = 0} := by
    ext x
    change (¬ Function.Surjective (fderiv ℝ f x)) ↔
      LinearMap.det (fderiv ℝ f x).toLinearMap = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    exact not_congr LinearMap.injective_iff_surjective.symm
  have hC : IsClosed C := by
    rw [heq]
    exact isClosed_eq (ContinuousLinearMap.continuous_det.comp
      (hf.continuous_fderiv (by simp))) continuous_const
  have hbad : IsCompact (f '' (K ∩ C)) := (hK.inter_right hC).image hf.continuous
  have hvalues : compactRegularValues f K = (f '' (K ∩ C))ᶜ := by
    ext y
    simp only [compactRegularValues,mem_ofPred_eq,mem_compl_iff,mem_image,mem_inter_iff,C]
    constructor
    · intro hy ⟨x,⟨hx,hc⟩,hxy⟩
      exact hc (hy x hx hxy)
    · intro hy x hx hxy
      by_contra hc
      exact hy ⟨x,⟨hx,hc⟩,hxy⟩
  rw [hvalues]
  refine ⟨hbad.isClosed.isOpen_compl,?_⟩
  have hnull : volume (f '' (K ∩ C)) = 0 :=
    measure_mono_null (image_mono inter_subset_right) (sardSurfaceInput f hf)
  apply Measure.dense_of_ae (μ := (volume : Measure Plane))
  simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hnull
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PublishedInputs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι κ : Type*} [Countable ι] [Countable κ]
theorem exists_generic_radius_parameters
    (pair : ι → E →L[ℝ] Plane) (hpair : ∀ i, Function.Surjective (pair i))
    (triple : κ → E →L[ℝ] (Plane × ℝ)) (htriple : ∀ j, Function.Surjective (triple j))
    (f : ι → Plane → Plane) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (K : ι → Set Plane) (hK : ∀ i, IsCompact (K i))
    (g : κ → Plane → Plane × ℝ) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (L : κ → Set Plane) (hL : ∀ j, IsCompact (L j))
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U,
      (∀ i x, x ∈ K i → f i x = pair i t → Function.Surjective (fderiv ℝ (f i) x)) ∧
      (∀ i, (K i ∩ {x | f i x = pair i t}).Finite) ∧
      ∀ j x, x ∈ L j → g j x ≠ triple j t := by
  let O : Sum ι κ → Set E
    | .inl i => (pair i) ⁻¹' compactRegularValues (f i) (K i)
    | .inr j => (triple j) ⁻¹' (g j '' L j)ᶜ
  have ho : ∀ a, IsOpen (O a) := by
    intro a
    cases a with
    | inl i =>
        exact (compact_regular_values_open_dense (f i) (hf i) (hK i)).1.preimage
          (pair i).continuous
    | inr j =>
        exact (compact_surface_image_open_dense (g j) (hg j) (hL j)).1.preimage
          (triple j).continuous
  have hd : ∀ a, Dense (O a) := by
    intro a
    cases a with
    | inl i =>
        exact (compact_regular_values_open_dense (f i) (hf i) (hK i)).2.preimage
          ((pair i).isOpenMap (hpair i))
    | inr j =>
        exact (compact_surface_image_open_dense (g j) (hg j) (hL j)).2.preimage
          ((triple j).isOpenMap (htriple j))
  obtain ⟨t,htU,ht⟩ := (dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  have hreg (i : ι) : ∀ x ∈ K i, f i x = pair i t →
      Function.Surjective (fderiv ℝ (f i) x) := mem_iInter.mp ht (Sum.inl i)
  refine ⟨t,htU,hreg,fun i => finite_compact_regular_fiber (hf i) (hK i) _ (hreg i),?_⟩
  intro j x hx he
  have hn : triple j t ∉ g j '' L j := mem_iInter.mp ht (Sum.inr j)
  exact hn ⟨x,hx,he⟩
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PublishedInputs
variable {ι : Type*} [DecidableEq ι]
public def radiusPairProjection (i j : ι) : (ι → ℝ) →L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a : Fin 2 => ContinuousLinearMap.proj (if a = 0 then i else j)))
omit [DecidableEq ι] in
@[simp] lemma radiusPairProjection_apply_zero (i j : ι) (t : ι → ℝ) :
    radiusPairProjection i j t 0 = t i := by
  simp [radiusPairProjection]
omit [DecidableEq ι] in
@[simp] lemma radiusPairProjection_apply_one (i j : ι) (t : ι → ℝ) :
    radiusPairProjection i j t 1 = t j := by
  simp [radiusPairProjection]
lemma radiusPairProjection_surjective {i j : ι} (hij : i ≠ j) :
    Function.Surjective (radiusPairProjection i j) := by
  intro y
  refine ⟨Function.update (Function.update (fun _ => 0) i (y 0)) j (y 1),?_⟩
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).injective
  funext a
  fin_cases a
  · simp [hij]
  · simp
public def radiusTripleProjection (i j k : ι) : (ι → ℝ) →L[ℝ] (Plane × ℝ) :=
  (radiusPairProjection i j).prod (ContinuousLinearMap.proj k)
lemma radiusTripleProjection_surjective {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Surjective (radiusTripleProjection i j k) := by
  intro y
  refine ⟨Function.update
    (Function.update (Function.update (fun _ => 0) i (y.1 0)) j (y.1 1)) k y.2,?_⟩
  apply Prod.ext
  · change radiusPairProjection i j _ = y.1
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).injective
    funext a
    fin_cases a
    · simp [hij,hik]
    · simp [hjk]
  · simp [radiusTripleProjection]
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PublishedInputs
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Countable α]
public abbrev DistinctRadiusPairs (ι : Type*) := {p : ι × ι // p.1 ≠ p.2}
public abbrev DistinctRadiusTriples (ι : Type*) :=
  {p : (ι × ι) × ι // p.1.1 ≠ p.1.2 ∧ p.1.1 ≠ p.2 ∧ p.1.2 ≠ p.2}
theorem exists_generic_coordinate_levels
    (ρ : α → ι → Plane → ℝ) (hρ : ∀ a i, ContDiff ℝ ∞ (ρ a i))
    (K : α → Set Plane) (hK : ∀ a, IsCompact (K a))
    (U : Set (ι → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ r ∈ U,
      (∀ a i j, i ≠ j → ∀ x ∈ K a,
        ρ a i x = r i → ρ a j x = r j →
        Function.Surjective (fderiv ℝ (fun y =>
          radiusPairProjection i j (fun k => ρ a k y)) x)) ∧
      (∀ a i j, i ≠ j → (K a ∩ {x | ρ a i x = r i ∧ ρ a j x = r j}).Finite) ∧
      ∀ a i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ K a,
        ¬ (ρ a i x = r i ∧ ρ a j x = r j ∧ ρ a k x = r k) := by
  let p : α × DistinctRadiusPairs ι → (ι → ℝ) →L[ℝ] Plane :=
    fun a => radiusPairProjection a.2.1.1 a.2.1.2
  let q : α × DistinctRadiusTriples ι → (ι → ℝ) →L[ℝ] (Plane × ℝ) :=
    fun a => radiusTripleProjection a.2.1.1.1 a.2.1.1.2 a.2.1.2
  let f : α × DistinctRadiusPairs ι → Plane → Plane :=
    fun a x => p a (fun k => ρ a.1 k x)
  let g : α × DistinctRadiusTriples ι → Plane → Plane × ℝ :=
    fun a x => q a (fun k => ρ a.1 k x)
  have hf : ∀ a, ContDiff ℝ ∞ (f a) := fun a =>
    (p a).contDiff.comp (contDiff_pi.mpr (hρ a.1))
  have hg : ∀ a, ContDiff ℝ ∞ (g a) := fun a =>
    (q a).contDiff.comp (contDiff_pi.mpr (hρ a.1))
  obtain ⟨r,hr,hreg,hfinite,htriple⟩ := exists_generic_radius_parameters p
    (fun a => radiusPairProjection_surjective a.2.2) q
    (fun a => radiusTripleProjection_surjective a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    f hf (fun a => K a.1) (fun a => hK a.1)
    g hg (fun a => K a.1) (fun a => hK a.1) U hU hne
  have hpairEq (a : α) (i j : ι) (hij : i ≠ j) (x : Plane) :
      f (a,⟨(i,j),hij⟩) x = p (a,⟨(i,j),hij⟩) r ↔
        ρ a i x = r i ∧ ρ a j x = r j := by
    constructor
    · intro he
      exact ⟨congrArg (fun z : Plane => z 0) he,congrArg (fun z : Plane => z 1) he⟩
    · rintro ⟨hi,hj⟩
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).injective
      funext b
      fin_cases b
      · exact hi
      · exact hj
  refine ⟨r,hr,?_,?_,?_⟩
  · intro a i j hij x hx hi hj
    exact hreg (a,⟨(i,j),hij⟩) x hx ((hpairEq a i j hij x).mpr ⟨hi,hj⟩)
  · intro a i j hij
    exact (hfinite (a,⟨(i,j),hij⟩)).subset (fun x hx =>
      ⟨hx.1,(hpairEq a i j hij x).mpr hx.2⟩)
  · intro a i j k hij hik hjk x hx he
    apply htriple (a,⟨((i,j),k),hij,hik,hjk⟩) x hx
    apply Prod.ext
    · exact (hpairEq a i j hij x).mpr ⟨he.1,he.2.1⟩
    · exact he.2.2
end ClosedSurfaceR4.PublishedInputs
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PublishedInputs
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem exists_generic_surface_levels (A : SmoothingAtlas M)
    (ρ : ι → M → ℝ) (hρ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ρ i))
    (U : Set (ι → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ r ∈ U,
      (∀ i j, i ≠ j → {p : M | ρ i p = r i ∧ ρ j p = r j}.Finite) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ p : M, ¬ (ρ i p = r i ∧ ρ j p = r j ∧ ρ k p = r k)) ∧
      (∀ i j, i ≠ j → ∀ p : M, ρ i p = r i → ρ j p = r j →
        ∃ q : M, p ∈ (chartAt Plane q).source ∧
          Function.Surjective (fderiv ℝ (fun y => radiusPairProjection i j
            (fun k => ρ k ((chartAt Plane q).symm y))) (chartAt Plane q p))) := by
  classical
  let K : A.centers → Set Plane := fun a => (chartAt Plane (a : M)) '' tsupport (A.weight a)
  have hsource (a : A.centers) : tsupport (A.weight a) ⊆ (chartAt Plane (a : M)).source := by
    simpa only [chart_source] using A.weight_support a
  have hK (a : A.centers) : IsCompact (K a) :=
    (isClosed_tsupport (A.weight a)).isCompact.image_of_continuousOn
      ((chartAt Plane (a : M)).continuousOn.mono (hsource a))
  have hKt (a : A.centers) : K a ⊆ (chartAt Plane (a : M)).target := by
    rintro x ⟨p,hp,rfl⟩
    exact (chartAt Plane (a : M)).map_source (hsource a hp)
  have hs (a : A.centers) (i : ι) : ContDiffOn ℝ ∞
      (fun y => ρ i ((chartAt Plane (a : M)).symm y)) (chartAt Plane (a : M)).target :=
    ((hρ i).comp_contMDiffOn (contMDiffOn_chart_symm (I := planeModel) (x := (a : M)))).contDiffOn
  choose W hW hKW hWt f hf he using fun a i =>
    CollarVelocity.compact_smooth_extension (hK a) (chartAt Plane (a : M)).open_target
      (hKt a) (hs a i)
  have hgerm (a : A.centers) (i : ι) {x : Plane} (hx : x ∈ K a) :
      f a i =ᶠ[𝓝 x] (fun y => ρ i ((chartAt Plane (a : M)).symm y)) := by
    filter_upwards [(hW a i).mem_nhds (hKW a i hx)] with y hy
    exact he a i hy
  obtain ⟨r,hr,hreg,hfinite,htriple⟩ := exists_generic_coordinate_levels f hf K hK U hU hne
  have hcover (p : M) : ∃ a : A.centers, p ∈ tsupport (A.weight a) := by
    by_contra hn
    push Not at hn
    have hz : ∀ a : A.centers, A.weight a p = 0 :=
      fun a => image_eq_zero_of_notMem_tsupport (hn a)
    have hh := A.partition p
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hh
    exact zero_ne_one hh
  have heval (a : A.centers) {p : M} (hp : p ∈ tsupport (A.weight a)) (i : ι) :
      f a i (chartAt Plane (a : M) p) = ρ i p := by
    rw [he a i (hKW a i ⟨p,hp,rfl⟩)]
    change ρ i ((chartAt Plane (a : M)).symm (chartAt Plane (a : M) p)) = ρ i p
    rw [(chartAt Plane (a : M)).left_inv (hsource a hp)]
  refine ⟨r,hr,?_,?_,?_⟩
  · intro i j hij
    have hfin : (⋃ a : A.centers, (chartAt Plane (a : M)).symm ''
        (K a ∩ {x | f a i x = r i ∧ f a j x = r j})).Finite :=
      Set.finite_iUnion (fun a => (hfinite a i j hij).image _)
    apply hfin.subset
    intro p hp
    obtain ⟨a,ha⟩ := hcover p
    exact mem_iUnion.mpr ⟨a,⟨chartAt Plane (a : M) p,
      ⟨⟨p,ha,rfl⟩,by
        change f a i (chartAt Plane (a : M) p) = r i ∧ f a j (chartAt Plane (a : M) p) = r j
        rw [heval a ha i,heval a ha j]
        exact hp⟩,
      (chartAt Plane (a : M)).left_inv (hsource a ha)⟩⟩
  · intro i j k hij hik hjk p hp
    obtain ⟨a,ha⟩ := hcover p
    apply htriple a i j k hij hik hjk (chartAt Plane (a : M) p) ⟨p,ha,rfl⟩
    simpa only [heval a ha i,heval a ha j,heval a ha k] using hp
  · intro i j hij p hi hj
    obtain ⟨a,ha⟩ := hcover p
    let x : Plane := chartAt Plane (a : M) p
    have hx : x ∈ K a := ⟨p,ha,rfl⟩
    have hh := hreg a i j hij x hx
      ((heval a ha i).trans hi) ((heval a ha j).trans hj)
    have heq : (fun y => radiusPairProjection i j (fun k => f a k y)) =ᶠ[𝓝 x]
        (fun y => radiusPairProjection i j (fun k => ρ k ((chartAt Plane (a : M)).symm y))) := by
      have hevery : ∀ᶠ y in 𝓝 x, ∀ k, f a k y = ρ k ((chartAt Plane (a : M)).symm y) :=
        eventually_all.mpr (fun k => hgerm a k hx)
      filter_upwards [hevery] with y hy
      congr 1
      funext k
      exact hy k
    exact ⟨(a : M),hsource a ha,by rw [← heq.fderiv_eq]; exact hh⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma coordDet_ne_of_surjective (A : CurvePlane →L[ℝ] CurvePlane)
    (hA : Function.Surjective A) : coordDet A ≠ 0 := by
  obtain ⟨x,hx⟩ := hA dx
  obtain ⟨y,hy⟩ := hA dy
  let B : CurvePlane →L[ℝ] CurvePlane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
  have he : A.comp B = ContinuousLinearMap.id ℝ CurvePlane := by
    apply ContinuousLinearMap.ext
    intro v
    change A (v.1 • x+v.2 • y) = v
    rw [map_add,map_smul,map_smul,hx,hy]
    exact (base_eq_basis v).symm
  have hd := congrArg coordDet he
  rw [coordDet_comp,coordDet_id] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd
lemma regular_pair_covectors {f g : CurvePlane → ℝ} {x : CurvePlane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hreg : Function.Surjective (fderiv ℝ (fun y => (f y,g y)) x)) :
    covectorDet (phaseDerivative f x) (phaseDerivative g x) ≠ 0 := by
  have h := coordDet_ne_of_surjective _ hreg
  have hd : fderiv ℝ (fun y => (f y,g y)) x = (fderiv ℝ f x).prod (fderiv ℝ g x) :=
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv
  rw [hd] at h
  convert h using 1
  dsimp [coordDet,covectorDet,phaseDerivative]
  ring
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PublishedInputs PhaseGeometry SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
variable {ι : Type*} [Fintype ι]
lemma surface_regular_pair_covectors
    (ρ : ι → M → ℝ) (hρ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ρ i))
    (i j : ι) (q : M) {p : M} (hp : p ∈ (chartAt Plane q).source)
    (hreg : Function.Surjective (fderiv ℝ (fun y => radiusPairProjection i j
      (fun k => ρ k ((chartAt Plane q).symm y))) (chartAt Plane q p))) :
    covectorDet
      (phaseDerivative (ρ i ∘ (coordinateChart q).symm) (coordinateChart q p))
      (phaseDerivative (ρ j ∘ (coordinateChart q).symm) (coordinateChart q p)) ≠ 0 := by
  let x : Plane := chartAt Plane q p
  let z : CurvePlane := coordinateChart q p
  let F : Plane → Plane := fun y => radiusPairProjection i j (fun k => ρ k ((chartAt Plane q).symm y))
  have hx : x ∈ (chartAt Plane q).target := (chartAt Plane q).map_source hp
  have hd (k : ι) : DifferentiableAt ℝ (fun y => ρ k ((chartAt Plane q).symm y)) x :=
    (((hρ k).comp_contMDiffOn (contMDiffOn_chart_symm (I := planeModel) (x := q))).contDiffOn
      x hx).contDiffAt ((chartAt Plane q).open_target.mem_nhds hx) |>.differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F x :=
    (radiusPairProjection i j).differentiableAt.comp x (differentiableAt_pi.mpr hd)
  have hfx : planeCoordinates.symm z = x := by
    change planeCoordinates.symm (planeCoordinates (chartAt Plane q p)) = x
    exact planeCoordinates.symm_apply_apply x
  have heq : (fun y => (ρ i ((coordinateChart q).symm y),ρ j ((coordinateChart q).symm y))) =
      planeCoordinates ∘ F ∘ planeCoordinates.symm := by
    funext y
    apply Prod.ext <;> rfl
  have hFx : HasFDerivAt F (fderiv ℝ F x) (planeCoordinates.symm z) := by
    rw [hfx]
    exact hF.hasFDerivAt
  have hinner := hFx.comp z planeCoordinates.symm.hasFDerivAt
  have hcomp := planeCoordinates.hasFDerivAt.comp z hinner
  have hsurj : Function.Surjective (fderiv ℝ
      (fun y => (ρ i ((coordinateChart q).symm y),ρ j ((coordinateChart q).symm y))) z) := by
    rw [heq,hcomp.fderiv]
    exact planeCoordinates.surjective.comp (hreg.comp planeCoordinates.symm.surjective)
  have hsmall (k : ι) : DifferentiableAt ℝ (ρ k ∘ (coordinateChart q).symm) z := by
    have hk : DifferentiableAt ℝ (fun y => ρ k ((chartAt Plane q).symm y))
        (planeCoordinates.symm z) := by rw [hfx]; exact hd k
    exact hk.comp z planeCoordinates.symm.differentiableAt
  exact regular_pair_covectors (hsmall i) (hsmall j) hsurj
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
public def circularNormalCovector (center base p : M) : CurvePlane :=
  phaseDerivative ((fun x => circularRadiusSquared (coordinateChart center center)
    (coordinateChart center x)) ∘ (coordinateChart base).symm) (coordinateChart base p)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma circularRadiusField_covector (i : A.centers) {r r0 : ℝ}
    (hsmall : r^2 < r0^2)
    (hpos : ∀ x, 0 < A.weight i x ↔ x ∈ circularCoordinateDisk (i : M) r0)
    {p q : M} (hp : p ∈ circularBoundary (i : M) r) (hq : p ∈ (chartAt Plane q).source) :
    phaseDerivative (A.circularRadiusField i ∘ (coordinateChart q).symm) (coordinateChart q p) =
      circularNormalCovector (i : M) q p := by
  have hqs : p ∈ (coordinateChart q).source := by simpa only [coordinateChart_source] using hq
  have ht : Tendsto (coordinateChart q).symm (𝓝 (coordinateChart q p)) (𝓝 p) := by
    simpa only [(coordinateChart q).left_inv hqs] using
      ((coordinateChart q).continuousAt_symm ((coordinateChart q).map_source hqs)).tendsto
  have he := (A.circularRadiusField_germ i
    (A.circularBoundary_weight_pos i hsmall hpos hp).ne').comp_tendsto ht
  unfold phaseDerivative circularNormalCovector
  rw [he.fderiv_eq]
  rfl
variable {ι : Type*} [Fintype ι]
lemma actual_circular_normals_independent
    (index : ι → A.centers) (r r0 : ι → ℝ) (i j : ι)
    (hsmall : ∀ k, (r k)^2 < (r0 k)^2)
    (hpos : ∀ k x, 0 < A.weight (index k) x ↔ x ∈ circularCoordinateDisk (index k : M) (r0 k))
    {p q : M} (hp : p ∈ circularBoundary (index i : M) (r i) ∩
      circularBoundary (index j : M) (r j)) (hq : p ∈ (chartAt Plane q).source)
    (hreg : Function.Surjective (fderiv ℝ (fun y => PublishedInputs.radiusPairProjection i j
      (fun k => A.circularRadiusField (index k) ((chartAt Plane q).symm y))) (chartAt Plane q p))) :
    covectorDet (circularNormalCovector (index i : M) q p)
      (circularNormalCovector (index j : M) q p) ≠ 0 := by
  have hh := surface_regular_pair_covectors (fun k => A.circularRadiusField (index k))
    (fun k => A.circularRadiusField_smooth (index k)) i j q hq hreg
  rw [A.circularRadiusField_covector (index i) (hsmall i) (hpos i) hp.1 hq,
    A.circularRadiusField_covector (index j) (hsmall j) (hpos j) hp.2 hq] at hh
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PublishedInputs
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_generic_circular_radii
    (index : ι → A.centers) (r0 lo hi : ι → ℝ)
    (hlo : ∀ i, 0 < lo i) (hlohi : ∀ i, lo i < hi i) (hhi : ∀ i, hi i < r0 i)
    (hpos : ∀ i p, 0 < A.weight (index i) p ↔ p ∈ circularCoordinateDisk (index i : M) (r0 i)) :
    ∃ r : ι → ℝ, (∀ i, lo i < r i ∧ r i < hi i) ∧
      (∀ i j, i ≠ j → (circularBoundary (index i : M) (r i) ∩
        circularBoundary (index j : M) (r j)).Finite) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        circularBoundary (index i : M) (r i) ∩ circularBoundary (index j : M) (r j) ∩
          circularBoundary (index k : M) (r k) = ∅) ∧
      (∀ i j, i ≠ j → ∀ p ∈ circularBoundary (index i : M) (r i) ∩
          circularBoundary (index j : M) (r j),
        ∃ q : M, p ∈ (chartAt Plane q).source ∧
          Function.Surjective (fderiv ℝ (fun y => radiusPairProjection i j
            (fun k => A.circularRadiusField (index k) ((chartAt Plane q).symm y)))
            (chartAt Plane q p))) := by
  let U : Set (ι → ℝ) := {s | ∀ i, (lo i)^2 < s i ∧ s i < (hi i)^2}
  have hU : IsOpen U := by
    have heq : U = ⋂ i, {s : ι → ℝ | (lo i)^2 < s i ∧ s i < (hi i)^2} := by
      ext s
      simp only [mem_iInter,mem_ofPred_eq]
      rfl
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hUexists : U.Nonempty := by
    refine ⟨fun i => ((lo i)^2+(hi i)^2)/2,?_⟩
    intro i
    have hl := hlo i
    have hh := hlohi i
    constructor <;> nlinarith
  obtain ⟨s,hs,hfinite,htriple,hregular⟩ := exists_generic_surface_levels A
    (fun i => A.circularRadiusField (index i)) (fun i => A.circularRadiusField_smooth (index i))
    U hU hUexists
  let r : ι → ℝ := fun i => Real.sqrt (s i)
  have hspos (i : ι) : 0 < s i := (sq_nonneg (lo i)).trans_lt (hs i).1
  have hrsq (i : ι) : (r i)^2 = s i := Real.sq_sqrt (hspos i).le
  have hrpos (i : ι) : 0 < r i := Real.sqrt_pos.mpr (hspos i)
  have hb (i : ι) : lo i < r i ∧ r i < hi i := by
    have hl := hlo i
    have hh := hlohi i
    have hsq := hrsq i
    have hposr := hrpos i
    have hs' := hs i
    constructor <;> nlinarith
  have hsmall (i : ι) : (r i)^2 < (r0 i)^2 := by
    have h1 := (hb i).2
    have h2 := hhi i
    have h3 := hrpos i
    nlinarith
  have heval (i : ι) {p : M} (hp : p ∈ circularBoundary (index i : M) (r i)) :
      A.circularRadiusField (index i) p = s i :=
    (A.circularBoundary_radiusField (index i) (hsmall i) (hpos i) hp).trans (hrsq i)
  refine ⟨r,hb,?_,?_,?_⟩
  · intro i j hij
    exact (hfinite i j hij).subset (fun p hp => ⟨heval i hp.1,heval j hp.2⟩)
  · intro i j k hij hik hjk
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact htriple i j k hij hik hjk p ⟨heval i hp.1.1,heval j hp.1.2,heval k hp.2⟩
  · intro i j hij p hp
    exact hregular i j hij p (heval i hp.1) (heval j hp.2)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry PublishedInputs
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_transverse_circular_radii
    (index : ι → A.centers) (r0 lo hi : ι → ℝ)
    (hlo : ∀ i, 0 < lo i) (hlohi : ∀ i, lo i < hi i) (hhi : ∀ i, hi i < r0 i)
    (hpos : ∀ i p, 0 < A.weight (index i) p ↔ p ∈ circularCoordinateDisk (index i : M) (r0 i)) :
    ∃ r : ι → ℝ, (∀ i, lo i < r i ∧ r i < hi i) ∧
      (∀ i j, i ≠ j → (circularBoundary (index i : M) (r i) ∩
        circularBoundary (index j : M) (r j)).Finite) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        circularBoundary (index i : M) (r i) ∩ circularBoundary (index j : M) (r j) ∩
          circularBoundary (index k : M) (r k) = ∅) ∧
      (∀ i j, i ≠ j → ∀ p ∈ circularBoundary (index i : M) (r i) ∩
          circularBoundary (index j : M) (r j),
        ∃ q : M, p ∈ (coordinateChart q).source ∧
          covectorDet (circularNormalCovector (index i : M) q p)
            (circularNormalCovector (index j : M) q p) ≠ 0) := by
  obtain ⟨r,hr,hfinite,htriple,hregular⟩ :=
    A.exists_generic_circular_radii index r0 lo hi hlo hlohi hhi hpos
  have hsmall (i : ι) : (r i)^2 < (r0 i)^2 := by
    have h1 := hlo i
    have h2 := hr i
    have h3 := hhi i
    nlinarith
  refine ⟨r,hr,hfinite,htriple,?_⟩
  intro i j hij p hp
  obtain ⟨q,hq,hreg⟩ := hregular i j hij p hp
  exact ⟨q,by simpa only [coordinateChart_source] using hq,
    A.actual_circular_normals_independent index r r0 i j hsmall hpos hp hq hreg⟩
end SmoothingAtlas
public def circularCrossingSet (center : ι → M) (r : ι → ℝ) : Set M :=
  ⋃ a : DistinctRadiusPairs ι, circularBoundary (center a.1.1) (r a.1.1) ∩
    circularBoundary (center a.1.2) (r a.1.2)
omit [IsManifold planeModel ∞ M] [CompactSpace M] [DecidableEq ι] in
lemma circularCrossingSet_finite (center : ι → M) (r : ι → ℝ)
    (hfinite : ∀ i j, i ≠ j → (circularBoundary (center i) (r i) ∩
      circularBoundary (center j) (r j)).Finite) : (circularCrossingSet center r).Finite :=
  Set.finite_iUnion (fun a => hfinite a.1.1 a.1.2 a.2)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [CompactSpace M] [T2Space M] [Fintype ι] [DecidableEq ι] in
lemma boundaryCrossingSet_eq_circular (curves : ι → PhaseBoundaryCurve B) (r : ι → ℝ)
    (hc : ∀ j, (curves j).carrier = circularBoundary ((curves j).index : M) (r j)) :
    boundaryCrossingSet curves univ = circularCrossingSet (fun j => ((curves j).index : M)) r := by
  ext p
  constructor
  · rintro ⟨j,_,k,_,hjk,hj,hk⟩
    exact mem_iUnion.mpr ⟨⟨(j,k),hjk⟩,by rw [← hc j,← hc k]; exact ⟨hj,hk⟩⟩
  · intro hp
    obtain ⟨⟨⟨j,k⟩,hjk⟩,hp⟩ := mem_iUnion.mp hp
    exact ⟨j,mem_univ _,k,mem_univ _,hjk,by simpa only [hc] using hp.1,
      by simpa only [hc] using hp.2⟩
omit [CompactSpace M] [Fintype ι] [DecidableEq ι] in
lemma prepared_circular_direction_first (curves : ι → PhaseBoundaryCurve B)
    (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hc : ∀ j, (curves j).carrier = circularBoundary ((curves j).index : M) (r j))
    (hreg : ∀ j, circularCoordinateRegion ((curves j).index : M) (r j) ⊆
      (coordinateChart ((curves j).index : M)).target)
    (hcover : ∀ j x, x ∈ circularCoordinateRegion ((curves j).index : M) (r j) →
      baseEquiv.symm x ∈ (curves j).phase.source)
    (ell : ι → Base) (L : ι → ℝ)
    (hphase : ∀ j x, (baseEquiv ((curves j).phase x)).1 =
      centeredConvexPhase (ell j) (L j) (coordinateChart ((curves j).index : M) (curves j).index)
        (baseEquiv x))
    (hind : ∀ j k, j ≠ k → ∀ p ∈ circularCrossingSet (fun j => ((curves j).index : M)) r,
      p ∈ (coordinateChart ((curves j).index : M)).source →
      p ∈ (coordinateChart ((curves k).index : M)).source →
      covectorDet
        (phaseDerivative (centeredAtlasPhase ((curves j).index : M) (ell j) (L j) ∘
          (coordinateChart ((curves j).index : M)).symm) (coordinateChart ((curves j).index : M) p))
        (phaseDerivative (centeredAtlasPhase ((curves k).index : M) (ell k) (L k) ∘
          (coordinateChart ((curves j).index : M)).symm) (coordinateChart ((curves j).index : M) p)) ≠ 0)
    (a j : ι) (hja : j ≠ a) {p : M}
    (hp : p ∈ boundaryCrossingSet curves univ ∩ circularCoordinateDisk ((curves a).index : M) (r a))
    (hpj : p ∈ (curves j).carrier) : ((curves j).directionIn (curves a) p).1 ≠ 0 := by
  have hps := B.circular_closed_disk_phase_source (curves a).index (hr a) (hreg a)
    (curves a).phase (hcover a) (subset_closure hp.2)
  have hqj : p ∈ (coordinateChart ((curves j).index : M)).source := by
    rw [coordinateChart_source,← chart_source]
    exact ((curves j).source hpj).1
  have hqa : p ∈ (coordinateChart ((curves a).index : M)).source := by
    rw [coordinateChart_source,← chart_source]
    exact hps.1
  apply (curves j).directionIn_first_ne_of_covectors (curves a) ((curves j).index : M)
    (centeredAtlasPhase ((curves j).index : M) (ell j) (L j))
    (centeredAtlasPhase ((curves a).index : M) (ell a) (L a))
    (centeredPhase_first _ _ _ _ (hphase j)) (centeredPhase_first _ _ _ _ (hphase a))
    hqj hpj hps
  apply hind j a hja p _ hqj hqa
  rw [← boundaryCrossingSet_eq_circular curves r hc]
  exact hp.1
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι] [DecidableEq ι]
 theorem circular_boundary_removal_step (curves : ι → PhaseBoundaryCurve B) (a : ι)
    (r r₀ R : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hrr₀ : (r a)^2 < (r₀ a)^2) (hrR : r a < R a)
    (hpos : ∀ p, 0 < B.weight (curves a).index p ↔
      p ∈ circularCoordinateDisk ((curves a).index : M) (r₀ a))
    (hreg : ∀ j, circularCoordinateRegion ((curves j).index : M) (r j) ⊆
      (coordinateChart ((curves j).index : M)).target)
    (hcarrier : ∀ j, (curves j).carrier = circularBoundary ((curves j).index : M) (r j))
    (hcover : ∀ j x, x ∈ circularCoordinateRegion ((curves j).index : M) (r j) →
      baseEquiv.symm x ∈ (curves j).phase.source)
    (ell : ι → Base) (L : ι → ℝ)
    (hphase : ∀ j x, (baseEquiv ((curves j).phase x)).1 =
      centeredConvexPhase (ell j) (L j) (coordinateChart ((curves j).index : M) (curves j).index)
        (baseEquiv x))
    (hpair : ∀ j k, j ≠ k → ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier = ∅)
    (htan : ∀ j, (circularPhaseTangencies ((curves a).index : M) ((curves j).index : M)
      (ell a) (L a) (r j) (r a)).Finite)
    (hind : ∀ j k, j ≠ k → ∀ p ∈ circularCrossingSet (fun j => ((curves j).index : M)) r,
      p ∈ (coordinateChart ((curves j).index : M)).source →
      p ∈ (coordinateChart ((curves k).index : M)).source →
      covectorDet
        (phaseDerivative (centeredAtlasPhase ((curves j).index : M) (ell j) (L j) ∘
          (coordinateChart ((curves j).index : M)).symm) (coordinateChart ((curves j).index : M) p))
        (phaseDerivative (centeredAtlasPhase ((curves k).index : M) (ell k) (L k) ∘
          (coordinateChart ((curves j).index : M)).symm) (coordinateChart ((curves j).index : M) p)) ≠ 0)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F) (hgeom : FiniteBoundaryGeometry curves (boundaryCrossingSet curves univ) F n)
    (hconvex : ∀ p ∈ tsupport (B.weight (curves a).index),
      ‖coordinateChart ((curves a).index : M) p-coordinateChart ((curves a).index : M) (curves a).index‖ ≤ R a →
      ∀ v : Base, v ≠ 0 → 0 < coordinateMetricHessian (coordinateMetric g ((curves a).index : M))
        (centeredConvexPhase (ell a) (L a) (coordinateChart ((curves a).index : M) (curves a).index))
        (coordinateChart ((curves a).index : M) p) v v)
    {amp phi : M → ℝ} (hamp : ContMDiff planeModel 𝓘(ℝ) ∞ amp)
    (hamp0 : ∀ p, 0 ≤ amp p)
    (hamppos : ∀ p, 0 < amp p ↔ p ∈ circularCoordinateDisk ((curves a).index : M) (r a))
    (hphi : ∀ p ∈ circularCoordinateDisk ((curves a).index : M) (r a),
      phi =ᶠ[𝓝 p] (fun q => ((curves a).phase (chart ((curves a).index : M) q)) 0))
    (data : MetricGoodPhaseData g F) (h : SmoothMetric M)
    (htarget : h.inner = g.inner + (fun p => (amp p)^2 • SmoothingAtlas.phaseDifferentialSquare phi p)) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W,
        FiniteBoundaryGeometry (fun j : {j : ι // j ≠ a} => curves j)
          (boundaryCrossingSet (fun j : {j : ι // j ≠ a} => curves j) univ) W N := by
  classical
  apply (curves a).realize_circular_boundary_metric hF n (hr a) hrr₀ hrR hpos (hreg a)
    (hcarrier a) (hcover a) (ell a) (L a)
    (fun x => by exact hphase a (baseEquiv.symm x)) hconvex
    (fun p hp => ⟨hgeom.nonzero a p hp,hgeom.avoids a p hp⟩)
    hamp hamp0 hamppos hphi (fun j : {j : ι // j ≠ a} => curves j)
    (fun j => r j) (fun j => hr j) (fun j => hcarrier j) (fun j => hreg j)
    (fun j k hjk => hpair j k (fun h => hjk (Subtype.ext h)))
    (fun j k l hjk hjl hkl => htriple j k l
      (fun h => hjk (Subtype.ext h)) (fun h => hjl (Subtype.ext h)) (fun h => hkl (Subtype.ext h)))
    (removed_boundary_crossings_disjoint curves a htriple) (hgeom.remove a)
    (hgeom.remove_frontier a) ?_ (fun j => htan j) data h htarget
  intro j p hp hpj
  exact prepared_circular_direction_first curves r hr hcarrier hreg hcover ell L hphase hind a j j.2
    ⟨removed_boundary_crossings_subset curves a hp.1,hp.2⟩ hpj
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
public structure CircularPrimitiveFamily (B : SmoothingAtlas M) (ι : Type*) [Fintype ι] where
  curves : ι → PhaseBoundaryCurve B
  radius : ι → ℝ
  outerRadius : ι → ℝ
  chartRadius : ι → ℝ
  linearPart : ι → Base
  convexPart : ι → ℝ
  radius_pos : ∀ a, 0 < radius a
  radius_outer : ∀ a, (radius a)^2 < (outerRadius a)^2
  radius_chart : ∀ a, radius a < chartRadius a
  weight_positive : ∀ a p, 0 < B.weight (curves a).index p ↔
    p ∈ circularCoordinateDisk ((curves a).index : M) (outerRadius a)
  region : ∀ a, circularCoordinateRegion ((curves a).index : M) (radius a) ⊆
    (coordinateChart ((curves a).index : M)).target
  carrier : ∀ a, (curves a).carrier = circularBoundary ((curves a).index : M) (radius a)
  cover : ∀ a x, x ∈ circularCoordinateRegion ((curves a).index : M) (radius a) →
    baseEquiv.symm x ∈ (curves a).phase.source
  first_coordinate : ∀ a x, (baseEquiv ((curves a).phase x)).1 =
    centeredConvexPhase (linearPart a) (convexPart a)
      (coordinateChart ((curves a).index : M) (curves a).index) (baseEquiv x)
  pair_finite : ∀ a b, a ≠ b → ((curves a).carrier ∩ (curves b).carrier).Finite
  triple_empty : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    (curves a).carrier ∩ (curves b).carrier ∩ (curves c).carrier = ∅
  tangencies_finite : ∀ a b, (circularPhaseTangencies ((curves a).index : M) ((curves b).index : M)
    (linearPart a) (convexPart a) (radius b) (radius a)).Finite
  independent : ∀ a b, a ≠ b → ∀ p ∈ boundaryCrossingSet curves univ,
    p ∈ (coordinateChart ((curves a).index : M)).source →
    p ∈ (coordinateChart ((curves b).index : M)).source →
    covectorDet
      (phaseDerivative (centeredAtlasPhase ((curves a).index : M) (linearPart a) (convexPart a) ∘
        (coordinateChart ((curves a).index : M)).symm) (coordinateChart ((curves a).index : M) p))
      (phaseDerivative (centeredAtlasPhase ((curves b).index : M) (linearPart b) (convexPart b) ∘
        (coordinateChart ((curves a).index : M)).symm) (coordinateChart ((curves a).index : M) p)) ≠ 0
  amplitude : ι → M → ℝ
  phase : ι → M → ℝ
  phase_smooth : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phase a)
  amplitude_smooth : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (amplitude a)
  amplitude_nonneg : ∀ a p, 0 ≤ amplitude a p
  amplitude_positive : ∀ a p, 0 < amplitude a p ↔
    p ∈ circularCoordinateDisk ((curves a).index : M) (radius a)
  phase_germ : ∀ a p, p ∈ circularCoordinateDisk ((curves a).index : M) (radius a) →
    phase a =ᶠ[𝓝 p] (fun q => ((curves a).phase (chart ((curves a).index : M) q)) 0)
namespace CircularPrimitiveFamily
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
 public def restrict (d : CircularPrimitiveFamily B ι) {κ : Type*} [Fintype κ]
    (f : κ → ι) (hf : Function.Injective f) : CircularPrimitiveFamily B κ where
  curves := d.curves ∘ f
  radius := d.radius ∘ f
  outerRadius := d.outerRadius ∘ f
  chartRadius := d.chartRadius ∘ f
  linearPart := d.linearPart ∘ f
  convexPart := d.convexPart ∘ f
  radius_pos a := d.radius_pos (f a)
  radius_outer a := d.radius_outer (f a)
  radius_chart a := d.radius_chart (f a)
  weight_positive a := d.weight_positive (f a)
  region a := d.region (f a)
  carrier a := d.carrier (f a)
  cover a := d.cover (f a)
  first_coordinate a := d.first_coordinate (f a)
  pair_finite a b hab := d.pair_finite (f a) (f b) (fun h => hab (hf h))
  triple_empty a b c hab hac hbc := d.triple_empty (f a) (f b) (f c)
    (fun h => hab (hf h)) (fun h => hac (hf h)) (fun h => hbc (hf h))
  tangencies_finite a b := d.tangencies_finite (f a) (f b)
  independent a b hab p hp hpa hpb := by
    apply d.independent (f a) (f b) (fun h => hab (hf h)) p _ hpa hpb
    obtain ⟨j,_,k,_,hjk,hj,hk⟩ := hp
    exact ⟨f j,mem_univ _,f k,mem_univ _,fun h => hjk (hf h),hj,hk⟩
  amplitude := d.amplitude ∘ f
  phase := d.phase ∘ f
  phase_smooth a := d.phase_smooth (f a)
  amplitude_smooth a := d.amplitude_smooth (f a)
  amplitude_nonneg a := d.amplitude_nonneg (f a)
  amplitude_positive a := d.amplitude_positive (f a)
  phase_germ a := d.phase_germ (f a)
 theorem one_step [DecidableEq ι] (d : CircularPrimitiveFamily B ι) (a : ι)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (n : PreferredNormal F) (hgeom : FiniteBoundaryGeometry d.curves (boundaryCrossingSet d.curves univ) F n)
    (hconvex : ∀ p ∈ tsupport (B.weight (d.curves a).index),
      ‖coordinateChart ((d.curves a).index : M) p-coordinateChart ((d.curves a).index : M) (d.curves a).index‖ ≤ d.chartRadius a →
      ∀ v : Base, v ≠ 0 → 0 < coordinateMetricHessian (coordinateMetric g ((d.curves a).index : M))
        (centeredConvexPhase (d.linearPart a) (d.convexPart a)
          (coordinateChart ((d.curves a).index : M) (d.curves a).index))
        (coordinateChart ((d.curves a).index : M) p) v v)
    (data : MetricGoodPhaseData g F) (h : SmoothMetric M)
    (htarget : h.inner = g.inner + (fun p => (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p)) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) ∧
      ∃ N : PreferredNormal W,
        FiniteBoundaryGeometry (fun j : {j : ι // j ≠ a} => d.curves j)
          (boundaryCrossingSet (fun j : {j : ι // j ≠ a} => d.curves j) univ) W N := by
  apply circular_boundary_removal_step d.curves a d.radius d.outerRadius d.chartRadius
    d.radius_pos (d.radius_outer a) (d.radius_chart a) (d.weight_positive a) d.region d.carrier d.cover
    d.linearPart d.convexPart d.first_coordinate d.pair_finite d.triple_empty
    (d.tangencies_finite a) ?_ hF n hgeom hconvex (d.amplitude_smooth a)
    (d.amplitude_nonneg a) (d.amplitude_positive a) (d.phase_germ a) data h htarget
  intro j k hjk p hp hj hk
  apply d.independent j k hjk p _ hj hk
  rwa [boundaryCrossingSet_eq_circular d.curves d.radius d.carrier]
end CircularPrimitiveFamily
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace CircularPrimitiveFamily
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
public def ConvexMetric (d : CircularPrimitiveFamily B ι) (g : SmoothMetric M) (a : ι) : Prop :=
  ∀ p ∈ tsupport (B.weight (d.curves a).index),
    ‖coordinateChart ((d.curves a).index : M) p-coordinateChart ((d.curves a).index : M) (d.curves a).index‖ ≤ d.chartRadius a →
    ∀ v : Base, v ≠ 0 → 0 < coordinateMetricHessian (coordinateMetric g ((d.curves a).index : M))
      (centeredConvexPhase (d.linearPart a) (d.convexPart a)
        (coordinateChart ((d.curves a).index : M) (d.curves a).index))
      (coordinateChart ((d.curves a).index : M) p) v v
 theorem realize_sequence (N : ℕ) :
    ∀ (d : CircularPrimitiveFamily B (Fin N)) (g : Fin (N+1) → SmoothMetric M),
    (∀ a : Fin N, (g a.succ).inner = (g a.castSucc).inner +
      (fun p => (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p)) →
    (∀ a : Fin N, d.ConvexMetric (g a.castSucc) a) →
    ∀ (F : M → Space) (n : PreferredNormal F),
    IsSmoothIsometricImmersion M (g 0) F → MetricGoodPhaseData (g 0) F →
    FiniteBoundaryGeometry d.curves (boundaryCrossingSet d.curves univ) F n →
    ∃ W : M → Space, IsSmoothIsometricImmersion M (g (Fin.last N)) W ∧
      Nonempty (MetricGoodPhaseData (g (Fin.last N)) W) ∧ Nonempty (PreferredNormal W) := by
  classical
  induction N with
  | zero =>
    intro d g _ _ F n hF data _
    exact ⟨F,hF,⟨data⟩,⟨n⟩⟩
  | succ N ih =>
    intro d g hstep hconvex F n hF data hgeom
    obtain ⟨W,hW,⟨good⟩,normal,hnew⟩ := d.one_step 0 hF n hgeom (hconvex 0) data
      (g (Fin.succ 0)) (hstep 0)
    let d' := d.restrict (Fin.succ : Fin N → Fin (N+1)) (Fin.succ_injective N)
    let g' : Fin (N+1) → SmoothMetric M := fun a => g a.succ
    have hstep' (a : Fin N) : (g' a.succ).inner = (g' a.castSucc).inner +
        (fun p => (d'.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d'.phase a) p) := by
      simpa only [g',d',restrict,Function.comp_apply,ConvexMetric,Fin.succ_castSucc] using hstep a.succ
    have hconvex' (a : Fin N) : d'.ConvexMetric (g' a.castSucc) a := by
      simpa only [g',d',restrict,Function.comp_apply,ConvexMetric,Fin.succ_castSucc] using hconvex a.succ
    let f : Fin N → {j : Fin (N+1) // j ≠ 0} := fun a => ⟨a.succ,Fin.succ_ne_zero a⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Fin.succ_injective N (congrArg Subtype.val hab)
    have hsub : boundaryCrossingSet d'.curves univ ⊆
        boundaryCrossingSet (fun j : {j : Fin (N+1) // j ≠ 0} => d.curves j) univ := by
      rintro p ⟨a,_,b,_,hab,ha,hb⟩
      exact ⟨f a,mem_univ _,f b,mem_univ _,fun h => hab (hf h),ha,hb⟩
    have hgeom' : FiniteBoundaryGeometry d'.curves (boundaryCrossingSet d'.curves univ) W normal :=
      hnew.restrict f hf hsub
    obtain ⟨V,hV,hgood,hN⟩ := ih d' g' hstep' hconvex' W normal hW good hgeom'
    exact ⟨V,hV,hgood,hN⟩
end CircularPrimitiveFamily
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing.SmoothPrimitiveFamily
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance assemblyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance assemblyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance assemblyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance assemblyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance assemblySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance assemblySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
variable {ι : Type*} [Fintype ι] {u : ∀ p : M, CovariantTwoTensor p}
  (d : SmoothPrimitiveFamily ι u)
public def cycleAmplitude (N : ℕ) (a : ι) (p : M) : ℝ :=
  d.amplitude a p/Real.sqrt (N : ℝ)
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleAmplitude_square (N : ℕ) (a : ι) (p : M) :
    (d.cycleAmplitude N a p)^2 = (N : ℝ)⁻¹*(d.amplitude a p)^2 := by
  rw [cycleAmplitude,div_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  exact div_eq_inv_mul _ _
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleAmplitude_smooth (N : ℕ) (a : ι) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (d.cycleAmplitude N a) :=
  (d.smoothAmplitude a).div_const _
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma cycleAmplitude_pos_iff {N : ℕ} (hN : 0 < N) (a : ι) (p : M) :
    0 < d.cycleAmplitude N a p ↔ 0 < d.amplitude a p :=
  div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by exact_mod_cast hN))
lemma cycleMetric_start (A : SmoothingAtlas M) (g : SmoothMetric M) (N : ℕ) :
    (d.cycleMetric A g N 0 ∅).inner = g.inner := by
  funext p
  change g.inner p+d.cycleTensor N 0 ∅ p = g.inner p
  rw [d.cycleTensor_empty]
  simp
lemma cycleMetric_step [DecidableEq ι] (A : SmoothingAtlas M) (g : SmoothMetric M)
    (N c : ℕ) (s : Finset ι) (a : ι) (ha : a ∉ s) (p : M)
    (v w : TangentSpace planeModel p) :
    (d.cycleMetric A g N c (insert a s)).inner p v w =
      (d.cycleMetric A g N c s).inner p v w+(d.cycleAmplitude N a p)^2*
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p v)*
        (show ℝ from mfderiv planeModel 𝓘(ℝ) (d.phase a) p w) := by
  change (g.inner p+d.cycleTensor N c (insert a s) p) v w = _
  rw [d.cycleTensor_insert N c s a ha p]
  change g.inner p v w+(d.cycleTensor N c s p v w+(N : ℝ)⁻¹*d.term a p v w) = _
  rw [d.term_apply,d.cycleAmplitude_square]
  change g.inner p v w+(_+_) = (g.inner p v w+d.cycleTensor N c s p v w)+_
  ring
lemma cycleMetric_next (e : SmoothPrimitiveFamily ι u) (A : SmoothingAtlas M)
    (g : SmoothMetric M) (N c : ℕ) :
    (d.cycleMetric A g N c Finset.univ).inner = (e.cycleMetric A g N (c+1) ∅).inner := by
  funext p
  change g.inner p+d.cycleTensor N c Finset.univ p = g.inner p+e.cycleTensor N (c+1) ∅ p
  rw [d.cycleTensor_complete,e.cycleTensor_empty]
lemma cycleMetric_finish (A : SmoothingAtlas M) (g : SmoothMetric M) {N : ℕ} (hN : 0 < N) :
    (d.cycleMetric A g N N ∅).inner = g.inner+u := by
  funext p
  change g.inner p+d.cycleTensor N N ∅ p = g.inner p+u p
  rw [d.cycleTensor_empty,div_self (by exact_mod_cast (Nat.ne_of_gt hN)),one_smul]
end ClosedSurfaceR4.FiniteOrderSmoothing.SmoothPrimitiveFamily
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance prefixFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance prefixFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance prefixDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance prefixDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance prefixSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance prefixSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
omit [CompactSpace M] [T2Space M] in
lemma metric_eq_of_inner_eq {g h : SmoothMetric M} (he : g.inner = h.inner) : g = h := by
  cases g
  cases h
  cases he
  rfl
namespace CircularPrimitiveFamily
variable {B : SmoothingAtlas M} {N : ℕ} (d : CircularPrimitiveFamily B (Fin N))
public def totalTensor (p : M) : CovariantTwoTensor p :=
  ∑ a, (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p
public def smoothFamily : SmoothPrimitiveFamily (Fin N) d.totalTensor where
  amplitude := d.amplitude
  phase := d.phase
  smoothAmplitude := d.amplitude_smooth
  smoothPhase := d.phase_smooth
  sum_eq _ := rfl
public def prefixIndices (k : Fin (N+1)) : Finset (Fin N) :=
  Finset.univ.filter (fun a => a.val < k.val)
lemma prefixIndices_zero : prefixIndices (0 : Fin (N+1)) = ∅ := by
  ext a
  simp [prefixIndices]
lemma prefixIndices_last : prefixIndices (Fin.last N) = Finset.univ := by
  ext a
  simp [prefixIndices]
lemma prefixIndices_step (a : Fin N) : prefixIndices a.succ = insert a (prefixIndices a.castSucc) := by
  ext b
  simp only [prefixIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Fin.val_succ,Fin.val_castSucc]
  constructor
  · intro h
    by_cases he : b = a
    · exact Or.inl he
    · exact Or.inr (by have hn : b.val ≠ a.val := fun h => he (Fin.ext h); omega)
  · intro h
    rcases h with rfl | h <;> omega
lemma not_mem_prefixIndices (a : Fin N) : a ∉ prefixIndices a.castSucc := by
  simp [prefixIndices]
public def prefixMetric (g : SmoothMetric M) (k : Fin (N+1)) : SmoothMetric M :=
  d.smoothFamily.cycleMetric B g 1 0 (prefixIndices k)
omit [T2Space M] in
lemma prefixMetric_inner (g : SmoothMetric M) (k : Fin (N+1)) :
    (d.prefixMetric g k).inner = g.inner +
      (fun p => ∑ a ∈ prefixIndices k, (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p) := by
  funext p
  change g.inner p + (d.smoothFamily.cycleTensor 1 0 (prefixIndices k) p) = _
  simp [SmoothPrimitiveFamily.cycleTensor,SmoothPrimitiveFamily.term,smoothFamily]
omit [T2Space M] in
lemma prefixMetric_zero (g : SmoothMetric M) : d.prefixMetric g 0 = g := by
  apply metric_eq_of_inner_eq
  rw [d.prefixMetric_inner,prefixIndices_zero]
  funext p
  simp
omit [T2Space M] in
lemma prefixMetric_step (g : SmoothMetric M) (a : Fin N) :
    (d.prefixMetric g a.succ).inner = (d.prefixMetric g a.castSucc).inner +
      (fun p => (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p) := by
  rw [d.prefixMetric_inner,d.prefixMetric_inner,prefixIndices_step]
  funext p
  simp only [Pi.add_apply,Finset.sum_insert (not_mem_prefixIndices a)]
  abel
omit [T2Space M] in
lemma prefixMetric_last (g : SmoothMetric M) :
    (d.prefixMetric g (Fin.last N)).inner = g.inner+d.totalTensor := by
  rw [d.prefixMetric_inner,prefixIndices_last]
  rfl
 theorem realize_total (g h : SmoothMetric M)
    (htarget : h.inner = g.inner+d.totalTensor)
    (hconvex : ∀ a : Fin N, d.ConvexMetric (d.prefixMetric g a.castSucc) a)
    {F : M → Space} (n : PreferredNormal F) (hF : IsSmoothIsometricImmersion M g F)
    (data : MetricGoodPhaseData g F)
    (hgeom : FiniteBoundaryGeometry d.curves (boundaryCrossingSet d.curves univ) F n) :
    ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) := by
  have hstart : d.prefixMetric g 0 = g := d.prefixMetric_zero g
  have hend : d.prefixMetric g (Fin.last N) = h :=
    metric_eq_of_inner_eq ((d.prefixMetric_last g).trans htarget.symm)
  have hF' : IsSmoothIsometricImmersion M (d.prefixMetric g 0) F := by rwa [hstart]
  have hdata : MetricGoodPhaseData (d.prefixMetric g 0) F := by rwa [hstart]
  obtain ⟨W,hW,hgood,_⟩ := realize_sequence N d (d.prefixMetric g)
    (d.prefixMetric_step g) hconvex F n hF' hdata hgeom
  rw [hend] at hW hgood
  exact ⟨W,hW,hgood⟩
end CircularPrimitiveFamily
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
lemma finite_cycle_order {m j j' k k' : ℕ} (hj : j < m) (hj' : j' < m) :
    j'+m*k' < j+m*k ↔ k' < k ∨ k' = k ∧ j' < j := by
  by_cases hk : k' < k
  · have hb := Nat.mul_le_mul_left m hk
    simp only [Nat.mul_succ] at hb
    constructor
    · exact fun _ => Or.inl hk
    · intro _
      nlinarith
  by_cases he : k' = k
  · subst k'
    simp only [lt_self_iff_false,false_or,true_and]
    omega
  · have hk' : k < k' := by omega
    have hb := Nat.mul_le_mul_left m hk'
    simp only [Nat.mul_succ] at hb
    constructor
    · intro h
      exfalso
      nlinarith
    · rintro (h | ⟨h,_⟩) <;> contradiction
 theorem finite_cycle_prefix_sum {V : Type*} [AddCommMonoid V] {N m : ℕ}
    (T : Fin N → Fin m → V) (u : V) (hsum : ∀ k, ∑ j, T k j = u)
    (k : Fin N) (j : Fin m) :
    (∑ a ∈ CircularPrimitiveFamily.prefixIndices
        ((finProdFinEquiv (k,j)).castSucc),
      T a.divNat a.modNat) =
      k.val • u + ∑ b ∈ CircularPrimitiveFamily.prefixIndices j.castSucc, T k b := by
  classical
  have horder (k' : Fin N) (j' : Fin m) :
      (finProdFinEquiv (k',j')).val < (finProdFinEquiv (k,j)).val ↔
        k'.val < k.val ∨ k' = k ∧ j'.val < j.val := by
    change j'.val+m*k'.val < j.val+m*k.val ↔ _
    rw [Fin.ext_iff]
    exact finite_cycle_order j.isLt j'.isLt
  have hprefix : (∑ a ∈ CircularPrimitiveFamily.prefixIndices
        ((finProdFinEquiv (k,j)).castSucc), T a.divNat a.modNat) =
      ∑ k' : Fin N, ∑ j' : Fin m,
        if k'.val < k.val ∨ k' = k ∧ j'.val < j.val then T k' j' else 0 := by
    rw [CircularPrimitiveFamily.prefixIndices,Finset.sum_filter]
    rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k' _
    apply Finset.sum_congr rfl
    intro j' _
    have hinv : (finProdFinEquiv (k',j')).divNat = k' ∧
        (finProdFinEquiv (k',j')).modNat = j' := by
      exact Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k',j'))
    simp only [Fin.val_castSucc,horder,hinv.1,hinv.2]
  rw [hprefix]
  have hinner (k' : Fin N) :
      (∑ j' : Fin m, if k'.val < k.val ∨ k' = k ∧ j'.val < j.val then T k' j' else 0) =
      (if k'.val < k.val then u else 0) +
        (if k' = k then ∑ b ∈ CircularPrimitiveFamily.prefixIndices j.castSucc, T k b else 0) := by
    by_cases hk : k'.val < k.val
    · have hne : k' ≠ k := by intro h; subst k'; omega
      simp [hk,hne,hsum]
    · by_cases he : k' = k
      · subst k'
        simp [CircularPrimitiveFamily.prefixIndices,Finset.sum_filter]
      · simp [hk,he]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hcount : (∑ k' : Fin N, if k'.val < k.val then u else 0) = k.val • u := by
    rw [← Finset.sum_filter,Finset.sum_const]
    congr 1
    have hf : Finset.univ.filter (fun k' : Fin N => k'.val < k.val) = Finset.Iio k := by
      ext a
      simp
    rw [hf,Fin.card_Iio]
  rw [hcount]
  simp
theorem finite_cycle_total_sum {V : Type*} [AddCommMonoid V] {N m : ℕ}
    (T : Fin N → Fin m → V) (u : V) (hsum : ∀ k, ∑ j, T k j = u) :
    (∑ a : Fin (N*m), T a.divNat a.modNat) = N • u := by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  have hinv (k : Fin N) (j : Fin m) :
      (finProdFinEquiv (k,j)).divNat = k ∧ (finProdFinEquiv (k,j)).modNat = j :=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,j))
  simp_rw [(hinv _ _).1,(hinv _ _).2,hsum]
  simp
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance flatCycleFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance flatCycleFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance flatCycleDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance flatCycleDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance flatCycleSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance flatCycleSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace CircularPrimitiveFamily
variable {B : SmoothingAtlas M} {N m : ℕ}
    (d : CircularPrimitiveFamily B (Fin (N*m)))
    {u : ∀ p : M, CovariantTwoTensor p}
    (f : Fin N → SmoothPrimitiveFamily (Fin m) u)
    (ha : ∀ a p, d.amplitude a p = (f a.divNat).cycleAmplitude N a.modNat p)
    (hp : ∀ a, d.phase a = (f a.divNat).phase a.modNat)
include f ha hp
omit [CompactSpace M] [T2Space M] in
lemma flat_cycle_term (a : Fin (N*m)) (p : M) :
    (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p =
      (N : ℝ)⁻¹ • (f a.divNat).term a.modNat p := by
  rw [ha,hp,SmoothPrimitiveFamily.cycleAmplitude_square]
  simp only [SmoothPrimitiveFamily.term,smul_smul]
omit [T2Space M] in
lemma prefixMetric_cycle (g : SmoothMetric M) (k : Fin N) (j : Fin m) :
    d.prefixMetric g (finProdFinEquiv (k,j)).castSucc =
      (f k).cycleMetric B g N k.val (prefixIndices j.castSucc) := by
  apply metric_eq_of_inner_eq
  rw [d.prefixMetric_inner]
  funext p
  change g.inner p + _ = g.inner p + (f k).cycleTensor N k.val (prefixIndices j.castSucc) p
  congr 1
  simp_rw [d.flat_cycle_term f ha hp]
  rw [← Finset.smul_sum]
  rw [finite_cycle_prefix_sum (fun a b => (f a).term b p) (u p)
    (fun a => (f a).sum_eq p) k j]
  rw [smul_add,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  change ((N : ℝ)⁻¹ * (k.val : ℝ)) • u p + _ = _
  rw [mul_comm]
  rfl
omit [CompactSpace M] [T2Space M] in
lemma totalTensor_cycle (hN : 0 < N) : d.totalTensor = u := by
  funext p
  change (∑ a, (d.amplitude a p)^2 • SmoothingAtlas.phaseDifferentialSquare (d.phase a) p) = u p
  simp_rw [d.flat_cycle_term f ha hp]
  rw [← Finset.smul_sum,finite_cycle_total_sum (fun a b => (f a).term b p) (u p)
    (fun a => (f a).sum_eq p),← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hN)),one_smul]
end CircularPrimitiveFamily
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance pathBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance pathBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance pathBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance pathBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance pathBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance pathBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma exists_tensorWeighted_bound (m : ℕ) {T : ∀ p : M, CovariantTwoTensor p}
    (hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (T p))) :
    ∃ C : ℝ, 0 ≤ C ∧ A.TensorWeightedBound 1 m C T := by
  classical
  choose C hC hb using fun i : A.centers => compact_smooth_bound
    (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hT)
    (localize_compact (i : M) (A.weight_support i) (A.bundleComponent A.tensorTriv i T)) m
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun i => ?_⟩
  exact (hb i).mono_const (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
lemma uniform_induced_tensor_bound {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F : M → Space, ContMDiff planeModel spaceModel ∞ F →
      A.WeightedBound 1 (m+1) C F → A.TensorWeightedBound 1 m D (inducedTensor F) := by
  obtain ⟨D,hD,hbound⟩ := A.global_cubic_remainder_bound m 0 C le_rfl hC
  refine ⟨D,hD,fun F hF hb => ?_⟩
  have hz : A.WeightedBound 1 (m+1) (0*(1*1)) (0 : M → Space) := by
    intro i
    simp only [zero_mul]
    change WeightedEstimates.WeightedBound univ 1 (m+1) 0 (localize (i : M) (A.weight i) 0)
    have he : localize (i : M) (A.weight i) (0 : M → Space) = 0 := by
      funext x
      by_cases hx : x ∈ (chart (i : M)).target <;> simp [localize,hx]
    rw [he]
    exact weightedBound_zero univ 1 (m+1)
  have ht := hbound 1 1 zero_lt_one le_rfl zero_le_one le_rfl 0 F
    contMDiff_const hF hz (by simpa only [one_pow,mul_one] using hb)
  have he : linearMetricTensor (0 : M → Space) F = 0 := by
    funext p
    ext v w
    change inner ℝ (show Space from mfderiv planeModel spaceModel (0 : M → Space) p v)
        (show Space from mfderiv planeModel spaceModel F p w) +
      inner ℝ (show Space from mfderiv planeModel spaceModel F p v)
        (show Space from mfderiv planeModel spaceModel (0 : M → Space) p w) = 0
    have hd : (mfderiv planeModel spaceModel (fun _ : M => (0 : Space)) p :
        TangentSpace planeModel p →L[ℝ] Space) = 0 := mfderiv_const
    change inner ℝ ((mfderiv planeModel spaceModel (fun _ : M => (0 : Space)) p) v)
        (show Space from mfderiv planeModel spaceModel F p w) +
      inner ℝ (show Space from mfderiv planeModel spaceModel F p v)
        ((mfderiv planeModel spaceModel (fun _ : M => (0 : Space)) p) w) = 0
    rw [hd]
    change inner ℝ (0 : Space) (show Space from mfderiv planeModel spaceModel F p w) +
      inner ℝ (show Space from mfderiv planeModel spaceModel F p v) (0 : Space) = 0
    rw [inner_zero_left,inner_zero_right,add_zero]
  simpa only [he,zero_add,one_pow,div_one,mul_one] using ht
lemma uniform_short_path_tensor_bound (g : SmoothMetric M) {C : ℝ} (hC : 0 ≤ C)
    (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p))
      (hshort : ∀ p v, inducedForm F p v v ≤ (1/2 : ℝ)*g.inner p v v),
      A.WeightedBound 1 (m+1) C F → ∀ s : ℝ, ∀ hs : 0 ≤ s, s ≤ 1 →
      A.TensorWeightedBound 1 m D (A.shortPathMetric g hF hshort hI s hs).inner := by
  obtain ⟨D,hD,hb⟩ := A.uniform_induced_tensor_bound hC m
  obtain ⟨E,hE,he⟩ := A.exists_tensorWeighted_bound m g.contMDiff
  refine ⟨D+E,add_nonneg hD hE,?_⟩
  intro F hF hI hshort hFC s hs hs1
  have hleft := A.tensorWeightedBound_const_smul (A.inducedTensor_smooth hF) (hb F hF hFC) (1-s)
  have hright := A.tensorWeightedBound_const_smul g.contMDiff he s
  have hsum := A.tensorWeightedBound_add (A.inducedTensor_smooth hF).const_smul_section
    g.contMDiff.const_smul_section zero_le_one hleft hright
  have hid : (A.shortPathMetric g hF hshort hI s hs).inner =
      (1-s) • inducedTensor F+s • g.inner := by
    funext p
    ext v w
    exact A.shortPathMetric_apply g hF hshort hI s hs p v w
  rw [hid]
  intro i
  apply (hsum i).mono_const
  rw [abs_of_nonneg (sub_nonneg.mpr hs1),abs_of_nonneg hs]
  nlinarith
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
local instance cycleBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance cycleBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance cycleBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance cycleBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance cycleBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance cycleBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothPrimitiveFamily
variable {ι : Type*} [Fintype ι] {u : ∀ p : M, CovariantTwoTensor p}
  (d : SmoothPrimitiveFamily ι u) (A : SmoothingAtlas M)
lemma partial_tensor_bound {D : ℝ} (hD : 0 ≤ D) (m : ℕ)
    (hb : ∀ a, A.TensorWeightedBound 1 m D (d.term a)) (s : Finset ι) :
    A.TensorWeightedBound 1 m ((Fintype.card ι : ℝ)*D) (fun p => ∑ a ∈ s, d.term a p) := by
  classical
  intro i
  change WeightedEstimates.WeightedBound univ 1 m _
    (A.bundleLocalize A.tensorTriv i (fun p => ∑ a ∈ s, d.term a p))
  rw [A.bundleLocalize_sum]
  have hh := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ zero_le_one s
    (fun _ : ι => D) (fun a => A.bundleLocalize A.tensorTriv i (d.term a))
    (fun a _ => (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i (d.term_smooth A a)).contDiffOn)
    (fun a _ => hb a i)
  apply hh.mono_const
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hD
lemma scaled_partial_tensor_bound {D : ℝ} (hD : 0 ≤ D) (m : ℕ)
    (hb : ∀ a, A.TensorWeightedBound 1 m D (d.term a)) (N : ℕ) (s : Finset ι) :
    A.TensorWeightedBound 1 m ((Fintype.card ι : ℝ)*D/(N : ℝ))
      ((N : ℝ)⁻¹ • (fun p => ∑ a ∈ s, d.term a p)) := by
  have hh := A.tensorWeightedBound_const_smul
    (ContMDiff.sum_section (fun a _ => d.term_smooth A a))
    (d.partial_tensor_bound A hD m hb s) (N : ℝ)⁻¹
  convert hh using 1
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  ring
lemma cycleMetric_bound {D C : ℝ} (hD : 0 ≤ D) (m : ℕ)
    (hb : ∀ a, A.TensorWeightedBound 1 m D (d.term a))
    (g : SmoothMetric M) (N c : ℕ) (s : Finset ι)
    (hpath : A.TensorWeightedBound 1 m C (g.inner+((c : ℝ)/(N : ℝ)) • u)) :
    A.TensorWeightedBound 1 m (C+(Fintype.card ι : ℝ)*D/(N : ℝ))
      (d.cycleMetric A g N c s).inner := by
  have hsmooth := g.contMDiff.add_section
    ((d.tensor_smooth A).const_smul_section (a := (c : ℝ)/(N : ℝ)))
  have hss : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p ((N : ℝ)⁻¹ • ∑ a ∈ s, d.term a p)) :=
    (ContMDiff.sum_section (fun a _ => d.term_smooth A a)).const_smul_section
  have hh := A.tensorWeightedBound_add hsmooth hss zero_le_one hpath
    (d.scaled_partial_tensor_bound A hD m hb N s)
  have he : (d.cycleMetric A g N c s).inner =
      (g.inner+((c : ℝ)/(N : ℝ)) • u)+(N : ℝ)⁻¹ • (fun p => ∑ a ∈ s, d.term a p) := by
    funext p
    change g.inner p+(((c : ℝ)/(N : ℝ)) • u p+(N : ℝ)⁻¹ • ∑ a ∈ s, d.term a p) = _
    exact (add_assoc _ _ _).symm
  rw [he]
  exact hh
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma exists_cycle_count (D : ℝ) :
    ∃ N : ℕ, 0 < N ∧ (Fintype.card ι : ℝ)*D/(N : ℝ) ≤ 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 ((Fintype.card ι : ℝ)*D))
  have hN0 : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
  refine ⟨N,by exact_mod_cast hN0,?_⟩
  exact (div_le_one hN0).mpr ((le_max_right _ _).trans hN.le)
end SmoothPrimitiveFamily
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
theorem independent_prefix_bounds (m : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ N : ℕ, 0 < N ∧ ∀ (B : SmoothingAtlas M) (g g₀ : SmoothMetric M)
      (c C : ℝ), (∀ p v, c*g.inner p v v ≤ g₀.inner p v v) →
      ∀ (u : ∀ p : M, CovariantTwoTensor p)
        (f : Fin N → SmoothPrimitiveFamily (Fin m) u),
      (∀ k a, A.TensorWeightedBound 1 1 D ((f k).term a)) →
      (∀ k : Fin N, A.TensorWeightedBound 1 1 C (g₀.inner+((k.val : ℝ)/(N : ℝ)) • u)) →
      ∀ d : CircularPrimitiveFamily B (Fin (N*m)),
      (∀ a p, d.amplitude a p = (f a.divNat).cycleAmplitude N a.modNat p) →
      (∀ a, d.phase a = (f a.divNat).phase a.modNat) →
      ∀ a : Fin (N*m), A.TensorWeightedBound 1 1 (C+1) (d.prefixMetric g₀ a.castSucc).inner ∧
        ∀ p v, c*g.inner p v v ≤ (d.prefixMetric g₀ a.castSucc).inner p v v := by
  obtain ⟨N,hN,hcount⟩ := SmoothPrimitiveFamily.exists_cycle_count (ι := Fin m) D
  refine ⟨N,hN,?_⟩
  intro B g g₀ c C hlower u f hb hpath d ha hp a
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [d.prefixMetric_cycle f ha hp g₀ k j]
  have he : (f k).cycleMetric B g₀ N k.val (CircularPrimitiveFamily.prefixIndices j.castSucc) =
      (f k).cycleMetric A g₀ N k.val (CircularPrimitiveFamily.prefixIndices j.castSucc) :=
    metric_eq_of_inner_eq rfl
  rw [he]
  refine ⟨?_,?_⟩
  · have hh := (f k).cycleMetric_bound A hD 1 (hb k) g₀ N k.val
      (CircularPrimitiveFamily.prefixIndices j.castSucc) (hpath k)
    intro i
    apply (hh i).mono_const
    simpa only [Fintype.card_fin] using add_le_add_right hcount C
  · intro p v
    exact (hlower p v).trans ((f k).cycleMetric_lower A g₀ N k.val
      (CircularPrimitiveFamily.prefixIndices j.castSucc) p v)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
namespace ClosedSurfaceR4.PhaseMean
open SmallModes
lemma evaluate_smul_both (H : Tensor) (c : ℝ) (v : Base) :
    evaluate H (c • v) (c • v) = c^2*evaluate H v v := by
  simp only [evaluate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
theorem compact_positive_tensor_lower_bound {T : Set Tensor} (hT : IsCompact T)
    (hpos : ∀ H ∈ T, ∀ v : Base, v ≠ 0 → 0 < evaluate H v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ H ∈ T, ∀ v : Base, c*‖v‖^2 ≤ evaluate H v v := by
  let K : Set (Tensor × Base) := T ×ˢ sphere 0 1
  have hK : IsCompact K := hT.prod (isCompact_sphere 0 1)
  have hf : Continuous (fun z : Tensor × Base => evaluate z.1 z.2 z.2) := by
    unfold evaluate
    fun_prop
  have hp : ∀ z ∈ K, 0 < evaluate z.1 z.2 z.2 := by
    rintro ⟨H,v⟩ ⟨hH,hv⟩
    apply hpos H hH v
    intro hz
    have hn : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hv
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨c,hc,hb⟩ := hK.exists_forall_le' hf.continuousOn hp
  refine ⟨c,hc,?_⟩
  intro H hH v
  by_cases hv : v = 0
  · simp [hv,evaluate]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ hn.ne'
  have hh := hb (H,u) ⟨hH,by simpa only [mem_sphere,dist_zero_right] using hu⟩
  calc
    c*‖v‖^2 ≤ evaluate H u u*‖v‖^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = evaluate H v v := by
      rw [evaluate_smul_both]
      field_simp
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Metric
open scoped Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes PhaseMean
public def positiveMetricJetRegion (c B : ℝ) : Set MetricFirstJet :=
  {j | ‖j‖ ≤ B ∧ ∀ v : Base, c*‖v‖^2 ≤ evaluate j.1 v v}
lemma positiveMetricJetRegion_compact (c B : ℝ) :
    IsCompact (positiveMetricJetRegion c B) := by
  have hclosed : IsClosed {j : MetricFirstJet | ∀ v : Base, c*‖v‖^2 ≤ evaluate j.1 v v} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    unfold evaluate
    fun_prop
  have heq : positiveMetricJetRegion c B =
      closedBall (0 : MetricFirstJet) B ∩ {j | ∀ v : Base, c*‖v‖^2 ≤ evaluate j.1 v v} := by
    ext j
    simp only [positiveMetricJetRegion,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right]
  rw [heq]
  exact (isCompact_closedBall _ _).inter_right hclosed
lemma positiveMetricJetRegion_det {c B : ℝ} (hc : 0 < c)
    {j : MetricFirstJet} (hj : j ∈ positiveMetricJetRegion c B) : metricJetDet j ≠ 0 := by
  have hp : ∀ v : Base, v ≠ 0 → 0 < evaluate j.1 v v := by
    intro v hv
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hj.2 v)
  exact ((tensor_positive_iff j.1).mp hp).2.ne'
theorem uniform_positive_metric_connection {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : MetricFirstJet,
      ‖j‖ ≤ B → (∀ v : Base, c*‖v‖^2 ≤ evaluate j.1 v v) →
      ∀ i, ‖metricConnectionAt j i‖ ≤ D := by
  obtain ⟨D,hD,hb⟩ := compact_metricConnection_bound
    (positiveMetricJetRegion_compact c B)
    (fun _ hj => positiveMetricJetRegion_det hc hj)
  exact ⟨D,hD,fun j hj hpos => hb j ⟨hj,hpos⟩⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseMean PhaseGeometry JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorPlaneRead_metric_lower (g h : SmoothMetric M) (c : ℝ)
    (hlower : ∀ p v, c*g.inner p v v ≤ h.inner p v v)
    (i : A.centers) {x : SmallModes.Base}
    (hx : x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (v : SmallModes.Base) :
    c*evaluate (A.tensorPlaneRead i g.inner x) v v ≤
      evaluate (A.tensorPlaneRead i h.inner x) v v := by
  rw [A.tensorPlaneRead_metric g i hx,A.tensorPlaneRead_metric h i hx,
    coordinateMetric_evaluate,coordinateMetric_evaluate]
  exact hlower (coordinateInverse (i : M) x)
    (mfderiv 𝓘(ℝ,SmallModes.Base) planeModel (coordinateInverse (i : M)) x v)
theorem compact_metric_jet_family (g : SmoothMetric M) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ J : Set MetricFirstJet, IsCompact J ∧
      (∀ j ∈ J, metricJetDet j ≠ 0) ∧
      ∀ h : SmoothMetric M, A.TensorWeightedBound 1 1 C h.inner →
        (∀ p v, c*g.inner p v v ≤ h.inner p v v) →
        ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
          (A.tensorPlaneRead i h.inner x,fderiv ℝ (A.tensorPlaneRead i h.inner) x) ∈ J := by
  classical
  obtain ⟨T,B,hT,hpos,hdet,_,hmem,_,_⟩ := A.metric_plane_read_bounds g
  obtain ⟨d,hd,hdlower⟩ := compact_positive_tensor_lower_bound hT (by
    intro H hH
    exact (tensor_positive_iff H).mpr ⟨hpos H hH,hdet H hH⟩)
  choose E hE hread using fun i : A.centers => A.tensorPlaneRead_bound i 1
  let R : ℝ := (∑ i, E i)*C
  let J := positiveMetricJetRegion (c*d) R
  refine ⟨J,positiveMetricJetRegion_compact _ _,
    fun j hj => positiveMetricJetRegion_det (mul_pos hc hd) hj,?_⟩
  intro h hbound hlower i x hx
  have hb := hread i h.inner 1 C zero_lt_one le_rfl hC h.contMDiff hbound
  have hEi : E i ≤ ∑ k, E k :=
    Finset.single_le_sum (fun k _ => hE k) (Finset.mem_univ i)
  have hv : ‖A.tensorPlaneRead i h.inner x‖ ≤ R :=
    (hb.norm_le (mem_univ x)).trans (mul_le_mul_of_nonneg_right hEi hC)
  have hderiv : ‖fderiv ℝ (A.tensorPlaneRead i h.inner) x‖ ≤ R := by
    have hb' := hb.deriv_le zero_lt_one (le_refl 1) (mem_univ x)
    simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right hEi hC)
  refine ⟨max_le hv hderiv,?_⟩
  intro v
  calc
    (c*d)*‖v‖^2 = c*(d*‖v‖^2) := by ring
    _ ≤ c*evaluate (A.tensorPlaneRead i g.inner x) v v :=
      mul_le_mul_of_nonneg_left (hdlower _ (hmem i x hx) v) hc.le
    _ ≤ evaluate (A.tensorPlaneRead i h.inner x) v v :=
      A.tensorPlaneRead_metric_lower g h c hlower i hx v
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseMean PhaseGeometry JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_atlas_convex_phases (g : SmoothMetric M) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ h : SmoothMetric M, A.TensorWeightedBound 1 1 C h.inner →
        (∀ p v, c*g.inner p v v ≤ h.inner p v v) →
        ∀ (i : A.centers) (p : M), p ∈ tsupport (A.weight i) →
          ‖coordinateChart (i : M) p-coordinateChart (i : M) (i : M)‖ ≤ r →
          ∀ ell : SmallModes.Base, ‖ell‖ ≤ K → ∀ v : SmallModes.Base,
            (L/2)*(v.1^2+v.2^2) ≤ coordinateMetricHessian (coordinateMetric h (i : M))
              (centeredConvexPhase ell L (coordinateChart (i : M) (i : M)))
              (coordinateChart (i : M) p) v v := by
  obtain ⟨J,hJ,hdet,hmem⟩ := A.compact_metric_jet_family g hc hC
  obtain ⟨L,r,hL,hr,hess⟩ := compact_uniform_centered_convex_phases hJ hdet hK
  refine ⟨L,r,hL,hr,?_⟩
  intro h hb hlower i p hp hsmall ell hell v
  have hx : coordinateChart (i : M) p ∈
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    exact ⟨chart (i : M) p,⟨p,hp,rfl⟩,rfl⟩
  have hj := hmem h hb hlower i _ hx
  rw [A.tensorPlaneRead_metric_firstJet h i (A.weight_support i hp) (houter i p hp)] at hj
  exact hess (coordinateMetric h (i : M)) ell _ _ hell hsmall hj v
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseMean PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem local_uniform_convexity (g : SmoothMetric M) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (p : M) :
    ∃ (L : ℝ) (U : Set M), 0 < L ∧ IsOpen U ∧ p ∈ U ∧
      U ⊆ (coordinateChart p).source ∧
      ∀ h : SmoothMetric M, A.TensorWeightedBound 1 1 C h.inner →
        (∀ q v, c*g.inner q v v ≤ h.inner q v v) →
        ∀ q ∈ U, ∀ ell : Base, ‖ell‖ ≤ K → ∀ v : Base,
          (L/2)*(v.1^2+v.2^2) ≤ coordinateMetricHessian (coordinateMetric h p)
            (centeredConvexPhase ell L (coordinateChart p p)) (coordinateChart p q) v v := by
  obtain ⟨B,i,hip,hpos,_hsupport,_hnon,houter⟩ :=
    exists_smoothingAtlas_prescribed_patch p (isCompact_singleton : IsCompact ({p} : Set M))
      (mem_singleton p) (chart p).open_source
      (singleton_subset_iff.mpr (by rw [chart_source]; exact mem_chart_source Plane p))
      (Subset.refl _)
  obtain ⟨D,hD,hchange⟩ := A.tensorWeightedBound_change_atlas B 1
  obtain ⟨L,r,hL,hr,hconvex⟩ := B.uniform_atlas_convex_phases g hc
    (mul_nonneg hD hC) hK houter
  let U : Set M := {q | 0 < B.weight i q} ∩
    ((coordinateChart p).source ∩ (coordinateChart p) ⁻¹' Metric.ball (coordinateChart p p) r)
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (B.weight_smooth i).continuous).inter
      ((coordinateChart p).isOpen_inter_preimage Metric.isOpen_ball)
  have hp : p ∈ U := by
    refine ⟨hpos p (mem_singleton p),?_,?_⟩
    · rw [coordinateChart_source]; exact mem_chart_source Plane p
    · exact Metric.mem_ball_self hr
  refine ⟨L,U,hL,hU,hp,fun q hq => hq.2.1,?_⟩
  intro h hb hlower q hq ell hell v
  have hb' := hchange h.inner 1 C zero_lt_one le_rfl hC h.contMDiff hb
  have hqi : q ∈ tsupport (B.weight i) := subset_tsupport _ hq.1.ne'
  have hsmall : ‖coordinateChart (i : M) q-coordinateChart (i : M) (i : M)‖ ≤ r := by
    rw [hip]
    have hs : coordinateChart p q ∈ Metric.ball (coordinateChart p p) r := hq.2.2
    exact (by simpa only [Metric.mem_ball,dist_eq_norm] using hs :
      ‖coordinateChart p q-coordinateChart p p‖ < r).le
  have hh := hconvex h hb' hlower i q hqi hsmall ell hell v
  simpa only [hip] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseMean PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
omit [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] in
lemma circular_radius_le_of_subordinate (p : M) {r R : ℝ} (hr : 0 < r)
    (hreg : circularCoordinateRegion p r ⊆ (coordinateChart p).target)
    (hsmall : ∀ q ∈ circularDiskClosure p r,
      ‖coordinateChart p q-coordinateChart p p‖ < R) : r ≤ R := by
  let x : Base := ((coordinateChart p p).1+r,(coordinateChart p p).2)
  have hx : x ∈ circularCoordinateRegion p r := by
    change circularRadiusSquared (coordinateChart p p) x ≤ r^2
    dsimp [x,circularRadiusSquared]
    ring_nf
    exact le_refl _
  have hh := hsmall ((coordinateChart p).symm x) ⟨x,hx,rfl⟩
  rw [(coordinateChart p).right_inv (hreg hx)] at hh
  have he : x-coordinateChart p p = (r,0) := by ext <;> simp [x]
  rw [he,Prod.norm_def] at hh
  simpa only [Real.norm_eq_abs,abs_of_pos hr,norm_zero,max_eq_left hr.le] using hh.le
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_convex_circular_atlas (g : SmoothMetric M) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (K : M → ℝ) (hK : ∀ p, 0 ≤ K p) :
    ∃ L : M → ℝ, (∀ p, 0 < L p) ∧
      ∀ R : M → ℝ, (∀ p, 0 < R p) →
      ∀ V : M → Set M, (∀ p, IsOpen (V p)) → (∀ p, p ∈ V p) →
      ∃ (B : SmoothingAtlas M) (r : B.centers → ℝ),
        (∀ i : B.centers, 0 < r i ∧ r i ≤ R (i : M)) ∧
        (∀ i : B.centers, circularDiskClosure (i : M) (r i) ⊆ V i) ∧
        (∀ i : B.centers, circularCoordinateRegion (i : M) (r i) ⊆ (coordinateChart (i : M)).target) ∧
        (∀ i p, 0 ≤ B.weight i p) ∧
        (∀ i p, 0 < B.weight i p ↔ p ∈ circularCoordinateDisk (i : M) (r i)) ∧
        (∀ i p, p ∈ tsupport (B.weight i) → B.outer i =ᶠ[𝓝 p] (fun _ => 1)) ∧
        ∀ h : SmoothMetric M, A.TensorWeightedBound 1 1 C h.inner →
          (∀ q v, c*g.inner q v v ≤ h.inner q v v) →
          ∀ (i : B.centers) (q : M), q ∈ circularDiskClosure (i : M) (r i) →
            ∀ ell : Base, ‖ell‖ ≤ K i → ∀ v : Base,
              (L i/2)*(v.1^2+v.2^2) ≤ coordinateMetricHessian (coordinateMetric h (i : M))
                (centeredConvexPhase ell (L i) (coordinateChart (i : M) (i : M)))
                (coordinateChart (i : M) q) v v := by
  classical
  choose L U hL hU hpU hUs hconvex using fun p =>
    A.local_uniform_convexity g hc hC (hK p) p
  refine ⟨L,hL,?_⟩
  intro R hR V hV hpV
  let W : M → Set M := fun p => (U p ∩ V p) ∩ ((coordinateChart p).source ∩
    (coordinateChart p) ⁻¹' Metric.ball (coordinateChart p p) (R p))
  have hW (p : M) : IsOpen (W p) :=
    ((hU p).inter (hV p)).inter ((coordinateChart p).isOpen_inter_preimage Metric.isOpen_ball)
  have hpW (p : M) : p ∈ W p := by
    refine ⟨⟨hpU p,hpV p⟩,?_,Metric.mem_ball_self (hR p)⟩
    rw [coordinateChart_source]; exact mem_chart_source Plane p
  obtain ⟨B,r,hr,hreg,hinside,hwnon,hwpos,_hsupp,houter⟩ :=
    exists_circular_smoothingAtlas W hW hpW
  refine ⟨B,r,fun i => ⟨hr i,?_⟩,(fun i p hp => (hinside i hp).1.2),hreg,hwnon,hwpos,houter,?_⟩
  · apply circular_radius_le_of_subordinate (i : M) (hr i) (hreg i)
    intro q hq
    have hh : coordinateChart (i : M) q ∈ Metric.ball (coordinateChart (i : M) (i : M)) (R (i : M)) :=
      (hinside i hq).2.2
    simpa only [Metric.mem_ball,dist_eq_norm] using hh
  · intro h hb hlower i q hq ell hell v
    exact hconvex i h hb hlower q (hinside i hq).1.1 ell hell v
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
omit [CompactSpace M] in
lemma circular_weight_support {B : SmoothingAtlas M} (r : B.centers → ℝ)
    (hreg : ∀ i : B.centers, circularCoordinateRegion (i : M) (r i) ⊆ (coordinateChart (i : M)).target)
    (hnon : ∀ i p, 0 ≤ B.weight i p)
    (hpos : ∀ i p, 0 < B.weight i p ↔ p ∈ circularCoordinateDisk (i : M) (r i))
    (i : B.centers) : tsupport (B.weight i) ⊆ circularDiskClosure (i : M) (r i) := by
  apply closure_minimal _ (circularDiskClosure_compact (i : M) (r i) (hreg i)).isClosed
  intro p hp
  have hd := (hpos i p).mp (lt_of_le_of_ne (hnon i p) (Ne.symm hp))
  exact (circularDiskClosure_iff (i : M) (hreg i) p).mpr ⟨hd.1,hd.2.le⟩
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem independent_circular_realization (g : SmoothMetric M) (c C : ℝ)
    (B : SmoothingAtlas M) (r L K : B.centers → ℝ)
    (hL : ∀ i, 0 < L i)
    (hreg : ∀ i : B.centers, circularCoordinateRegion (i : M) (r i) ⊆ (coordinateChart (i : M)).target)
    (hnon : ∀ i p, 0 ≤ B.weight i p)
    (hpos : ∀ i p, 0 < B.weight i p ↔ p ∈ circularCoordinateDisk (i : M) (r i))
    (hphase : ∀ h : SmoothMetric M, A.TensorWeightedBound 1 1 (C+1) h.inner →
      (∀ q v, c*g.inner q v v ≤ h.inner q v v) →
      ∀ (i : B.centers) (q : M), q ∈ circularDiskClosure (i : M) (r i) →
        ∀ ell : Base, ‖ell‖ ≤ K i → ∀ v : Base,
          (L i/2)*(v.1^2+v.2^2) ≤ coordinateMetricHessian (coordinateMetric h (i : M))
            (centeredConvexPhase ell (L i) (coordinateChart (i : M) i))
            (coordinateChart (i : M) q) v v)
    (m : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ N : ℕ, 0 < N ∧ ∀ g₀ : SmoothMetric M,
      (∀ p v, c*g.inner p v v ≤ g₀.inner p v v) →
      ∀ (u : ∀ p : M, CovariantTwoTensor p)
        (f : Fin N → SmoothPrimitiveFamily (Fin m) u),
      (∀ k a, A.TensorWeightedBound 1 1 D ((f k).term a)) →
      (∀ k : Fin N, A.TensorWeightedBound 1 1 C (g₀.inner+((k.val : ℝ)/(N : ℝ)) • u)) →
      ∀ d : CircularPrimitiveFamily B (Fin (N*m)),
      (∀ a p, d.amplitude a p = (f a.divNat).cycleAmplitude N a.modNat p) →
      (∀ a, d.phase a = (f a.divNat).phase a.modNat) →
      (∀ a, d.convexPart a = L (d.curves a).index) →
      (∀ a, ‖d.linearPart a‖ ≤ K (d.curves a).index) →
      ∀ h : SmoothMetric M, h.inner = g₀.inner+u →
      ∀ (F : M → Space) (n : PreferredNormal F), IsSmoothIsometricImmersion M g₀ F →
        MetricGoodPhaseData g₀ F →
        FiniteBoundaryGeometry d.curves (boundaryCrossingSet d.curves univ) F n →
      ∃ W : M → Space, IsSmoothIsometricImmersion M h W ∧ Nonempty (MetricGoodPhaseData h W) := by
  obtain ⟨N,hN,hbounds⟩ := A.independent_prefix_bounds m D hD
  refine ⟨N,hN,?_⟩
  intro g₀ hlower u f hb hpath d ha hp hpart hell h htarget F n hF data hgeom
  have hcv (a : Fin (N*m)) : d.ConvexMetric (d.prefixMetric g₀ a.castSucc) a := by
    intro q hq _hqrad v hv
    obtain ⟨hbound,hlow⟩ := hbounds B g g₀ c C hlower u f hb hpath d ha hp a
    have hqc := circular_weight_support r hreg hnon hpos (d.curves a).index hq
    have he := hphase _ hbound hlow (d.curves a).index q hqc (d.linearPart a) (hell a) v
    rw [hpart]
    have hs : 0 < v.1^2+v.2^2 := by
      by_contra hn
      have h1 : v.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.2])
      have h2 : v.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1])
      exact hv (Prod.ext h1 h2)
    exact (mul_pos (half_pos (hL _)) hs).trans_le he
  apply d.realize_total g₀ h _ hcv n hF data hgeom
  rw [d.totalTensor_cycle f ha hp hN]
  exact htarget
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
local instance centeredPrimitiveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance centeredPrimitiveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance centeredPrimitiveDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance centeredPrimitiveDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance centeredPrimitiveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance centeredPrimitiveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def centeredPhaseFamily (ell : A.centers → Fin 3 → SmallModes.Base)
    (L : A.centers → ℝ) (i : A.centers) (j : Fin 3) : SmallModes.Base → ℝ :=
  centeredConvexPhase (ell i j) (L i) (coordinateChart (i : M) (i : M))
public def centeredAtlasBasis (P : A.centers → PhaseBasis)
    (ell : A.centers → Fin 3 → SmallModes.Base) (L : A.centers → ℝ)
    (i : A.centers) (y : JetPolynomial.Base) : PhaseBasis :=
  centeredSpatialBasis (P i) (ell i) (L i) (coordinateChart (i : M) (i : M))
    (JetPolynomial.planeCoordinateIsometry y)
variable [CompactSpace M]
theorem compact_centered_atlas_primitives
    (P : A.centers → PhaseBasis)
    (T : A.centers → Set PhaseMean.Tensor)
    (hT : ∀ i, IsCompact (T i))
    (hTpos : ∀ i H, H ∈ T i → ∀ j, 0 < (P i).Q j H)
    (J : A.centers → Set MetricFirstJet)
    (hJ : ∀ i, IsCompact (J i))
    (hdet : ∀ i t, t ∈ J i → metricJetDet t ≠ 0)
    (hw : ∀ i p, 0 ≤ A.weight i p)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    ∃ L r eps : A.centers → ℝ,
      (∀ i, 0 < L i ∧ 0 < r i ∧ 0 < eps i) ∧
      ∀ ell : A.centers → Fin 3 → SmallModes.Base,
        (∀ i, ‖ell i-(P i).ξ‖ < eps i) →
        (∀ i p, p ∈ tsupport (A.weight i) →
          ‖coordinateChart (i : M) p-coordinateChart (i : M) (i : M)‖ ≤ r i) →
        ∀ u : ∀ p : M, CovariantTwoTensor p,
          ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
            (fun p => TotalSpace.mk' TensorFiber p (u p)) →
          (∀ p v w, u p v w = u p w v) →
          (∀ i p, p ∈ tsupport (A.weight i) →
            A.tensorChartRead i u (chart (i : M) p) ∈ T i) →
          (∀ a, ContMDiff planeModel 𝓘(ℝ) ∞
            (A.curvedPrimitiveAmplitude (A.centeredAtlasBasis P ell L) u a)) ∧
          (∀ a, ContMDiff planeModel 𝓘(ℝ) ∞
            (A.curvedAtlasPhase (A.centeredPhaseFamily ell L) a)) ∧
          (∀ a, tsupport (A.curvedPrimitiveAmplitude (A.centeredAtlasBasis P ell L) u a) =
            tsupport (A.weight a.1)) ∧
          (∀ p, (∑ a : A.centers × Fin 3,
            A.curvedPrimitiveTensor (A.centeredAtlasBasis P ell L) u a p) = u p) ∧
          (∀ a p (v w : TangentSpace planeModel p),
            A.curvedPrimitiveTensor (A.centeredAtlasBasis P ell L) u a p v w =
              (A.curvedPrimitiveAmplitude (A.centeredAtlasBasis P ell L) u a p)^2 *
                (show ℝ from mfderiv planeModel 𝓘(ℝ)
                  (A.curvedAtlasPhase (A.centeredPhaseFamily ell L) a) p v) *
                (show ℝ from mfderiv planeModel 𝓘(ℝ)
                  (A.curvedAtlasPhase (A.centeredPhaseFamily ell L) a) p w)) := by
  choose L r eps hL hr heps hall using fun i =>
    compact_centered_spatial_basis (P i) (hT i) (hTpos i) (hJ i) (hdet i)
  refine ⟨L,r,eps,fun i => ⟨hL i,hr i,heps i⟩,?_⟩
  intro ell hell hsmall u hu hsymm hvalues
  have hb (i : A.centers) (p : M) (hp : p ∈ tsupport (A.weight i)) :=
    hall i (ell i) (hell i) (coordinateChart (i : M) (i : M))
      (coordinateChart (i : M) p) (hsmall i p hp)
  have hpos : ∀ i j p, p ∈ tsupport (A.weight i) →
      0 < (A.centeredAtlasBasis P ell L i (chart (i : M) p)).Q j
        (A.tensorChartRead i u (chart (i : M) p)) := by
    intro i j p hp
    exact (hb i p hp).2.1 _ (hvalues i p hp) j
  have hQ : ∀ i j p, p ∈ tsupport (A.weight i) →
      ContDiffAt ℝ ∞ (fun y => (A.centeredAtlasBasis P ell L i y).Q j)
        (chart (i : M) p) := by
    intro i j p hp
    exact ((hb i p hp).2.2.1 j).comp (chart (i : M) p)
      JetPolynomial.planeCoordinateIsometry.contDiff.contDiffAt
  have hphi : ∀ i j, ContDiff ℝ ∞ (A.centeredPhaseFamily ell L i j) :=
    fun i j => centeredConvexPhase_smooth _ _ _
  have hfit : ∀ i j p, p ∈ tsupport (A.weight i) →
      (A.centeredAtlasBasis P ell L i (chart (i : M) p)).ξ j =
        phaseDerivative (A.centeredPhaseFamily ell L i j) (coordinateChart (i : M) p) := by
    intro i j p hp
    exact congrFun (hb i p hp).1 j
  refine ⟨fun a => A.curvedPrimitiveAmplitude_smooth _ u hu hQ hpos a,
    fun a => A.curvedAtlasPhase_smooth _ hphi a,?_,
    A.sum_curvedPrimitiveTensor _ u hsymm (fun i j p hp => (hpos i j p hp).le),
    A.curvedPrimitiveTensor_apply _ u _ hphi houter hfit⟩
  intro a
  change closure (Function.support _) = closure (Function.support _)
  congr 1
  ext p
  change A.curvedPrimitiveAmplitude (A.centeredAtlasBasis P ell L) u a p ≠ 0 ↔
    A.weight a.1 p ≠ 0
  have ha := A.curvedPrimitiveAmplitude_nonneg (A.centeredAtlasBasis P ell L) u hw a p
  constructor
  · intro hn
    exact ((A.curvedPrimitiveAmplitude_pos_iff _ u hpos a p).mp
      (lt_of_le_of_ne ha (Ne.symm hn))).ne'
  · intro hn
    exact ((A.curvedPrimitiveAmplitude_pos_iff _ u hpos a p).mpr
      (lt_of_le_of_ne (hw a.1 p) (Ne.symm hn))).ne'
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseMean PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem local_reference_phase_basis (g : SmoothMetric M) (p : M)
    (P : PhaseBasis) (hP : ∀ j, 0 < P.Q j (coordinateMetric g p (coordinateCenter p))) (L : ℝ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (coordinateChart p).source ∧
      ∀ q ∈ U,
        admissiblePhaseCovectors P (fun j => phaseDerivative
          (centeredConvexPhase (P.ξ j) L (coordinateChart p p)) (coordinateChart p q)) ∧
        ∀ j, 0 < (centeredSpatialBasis P P.ξ L (coordinateChart p p)
          (coordinateChart p q)).Q j (coordinateMetric g p (coordinateChart p q)) := by
  let xi : Base → Fin 3 → Base := fun x j =>
    phaseDerivative (centeredConvexPhase (P.ξ j) L (coordinateCenter p)) x
  have hxi : Continuous xi := by
    apply continuous_pi
    intro j
    simp only [xi,centeredConvexPhase_phaseDerivative]
    fun_prop
  have hself : xi (coordinateCenter p) = P.ξ := by
    funext j
    simp only [xi,centeredConvexPhase_phaseDerivative,sub_self,smul_zero,add_zero]
  have hbase : (xi (coordinateCenter p),coordinateMetric g p (coordinateCenter p)) ∈
      positivePhaseParameters P := by
    rw [hself]
    refine ⟨?_,P.nonzero,?_⟩
    · rw [perturbedPhaseOperator_self]
      exact ⟨ContinuousLinearEquiv.refl ℝ PhaseMean.Tensor,rfl⟩
    · intro j
      simpa only [perturbedPhaseCoefficient_self] using hP j
  have hn := (hxi.continuousAt.prodMk (coordinateMetric_continuousAt_center g p)).eventually
    ((positivePhaseParameters_open P).mem_nhds hbase)
  obtain ⟨W,hWsub,hW,hcW⟩ := mem_nhds_iff.mp hn
  let U : Set M := (coordinateChart p).source ∩ (coordinateChart p) ⁻¹' W
  have hc : coordinateChart p p = coordinateCenter p := by
    simp [coordinateChart_apply,chartCoordinates,coordinateCenter,planeModel]
  refine ⟨U,(coordinateChart p).isOpen_inter_preimage hW,⟨?_,?_⟩,fun q hq => hq.1,?_⟩
  · rw [coordinateChart_source]; exact mem_chart_source Plane p
  · change coordinateChart p p ∈ W
    rwa [hc]
  · intro q hq
    have hm := hWsub hq.2
    change (xi (coordinateChart p q),coordinateMetric g p (coordinateChart p q)) ∈
      positivePhaseParameters P at hm
    have ha : admissiblePhaseCovectors P (xi (coordinateChart p q)) := ⟨hm.1,hm.2.1⟩
    rw [hc]
    refine ⟨ha,?_⟩
    intro j
    change 0 < (resolvedPhaseBasis P (xi (coordinateChart p q))).Q j _
    rw [resolvedPhaseBasis_coefficients P ha]
    exact hm.2.2 j
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
theorem extend_compact_chart_inverse (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {K : Set Base} (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ d : OpenPartialHomeomorph Base Base, K ⊆ d.source ∧
      (d : Base → Base) = e ∧ d.source ⊆ e.source ∧ d.target ⊆ e.target ∧
      ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ d.symm := by
  obtain ⟨W,hW,hKW,hWe,B,hB,hBE⟩ := CollarVelocity.compact_smooth_extension
    (hK.image he.continuous) e.open_target (image_subset_iff.mpr (fun x hx => e.map_source (hKe hx))) hi
  let d : OpenPartialHomeomorph Base Base := {
    toFun := e
    invFun := B
    source := e.source ∩ e ⁻¹' W
    target := e.target ∩ W
    map_source' := fun x hx => ⟨e.map_source hx.1,hx.2⟩
    map_target' := by
      intro y hy
      rw [hBE hy.2]
      refine ⟨e.map_target hy.1,?_⟩
      change e (e.symm y) ∈ W
      simpa only [e.right_inv hy.1] using hy.2
    left_inv' := by
      intro x hx
      rw [hBE hx.2]
      exact e.left_inv hx.1
    right_inv' := by
      intro y hy
      rw [hBE hy.2]
      exact e.right_inv hy.1
    open_source := e.open_source.inter (hW.preimage he.continuous)
    open_target := e.open_target.inter hW
    continuousOn_toFun := he.continuous.continuousOn
    continuousOn_invFun := hB.continuous.continuousOn
  }
  exact ⟨d,fun x hx => ⟨hKe hx,hKW (mem_image_of_mem e hx)⟩,
    rfl,fun _ hx => hx.1,fun _ hx => hx.1,he,hB⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def parabolicPhaseMap (k : ℝ) (p : Base) : Base :=
  (p.1+(k/2)*(p.1^2+p.2^2),p.2)
public def parabolicDiscriminant (k : ℝ) (p : Base) : ℝ :=
  1+2*k*p.1-k^2*p.2^2
public def parabolicPhaseInverse (k : ℝ) (p : Base) : Base :=
  ((Real.sqrt (parabolicDiscriminant k p)-1)/k,p.2)
lemma parabolicDiscriminant_map (k : ℝ) (p : Base) :
    parabolicDiscriminant k (parabolicPhaseMap k p) = (1+k*p.1)^2 := by
  simp only [parabolicDiscriminant,parabolicPhaseMap]
  ring
lemma parabolicPhaseMap_smooth (k : ℝ) : ContDiff ℝ ∞ (parabolicPhaseMap k) := by
  unfold parabolicPhaseMap
  fun_prop
lemma parabolicDiscriminant_smooth (k : ℝ) : ContDiff ℝ ∞ (parabolicDiscriminant k) := by
  unfold parabolicDiscriminant
  fun_prop
lemma parabolicPhaseInverse_source {k : ℝ} (hk : k ≠ 0) {p : Base}
    (hp : 0 < parabolicDiscriminant k p) :
    0 < 1+k*(parabolicPhaseInverse k p).1 := by
  have he : 1+k*(parabolicPhaseInverse k p).1 = Real.sqrt (parabolicDiscriminant k p) := by
    dsimp [parabolicPhaseInverse]
    field_simp
    ring
  rw [he]
  exact Real.sqrt_pos.mpr hp
lemma parabolicPhaseInverse_left {k : ℝ} (hk : k ≠ 0) {p : Base}
    (hp : 0 < 1+k*p.1) : parabolicPhaseInverse k (parabolicPhaseMap k p) = p := by
  ext
  · simp only [parabolicPhaseInverse,parabolicDiscriminant_map,Real.sqrt_sq hp.le]
    field_simp
    ring
  · rfl
lemma parabolicPhaseInverse_right {k : ℝ} (hk : k ≠ 0) {p : Base}
    (hp : 0 < parabolicDiscriminant k p) :
    parabolicPhaseMap k (parabolicPhaseInverse k p) = p := by
  have hs := Real.sq_sqrt hp.le
  ext
  · dsimp [parabolicPhaseMap,parabolicPhaseInverse]
    field_simp
    dsimp [parabolicDiscriminant] at hs ⊢
    nlinarith
  · rfl
lemma parabolicPhaseInverse_smooth (k : ℝ) :
    ContDiffOn ℝ ∞ (parabolicPhaseInverse k) {p | 0 < parabolicDiscriminant k p} := by
  apply ContDiffOn.prodMk _ contDiffOn_snd
  exact (((parabolicDiscriminant_smooth k).contDiffOn.sqrt (fun _ hp => ne_of_gt hp)).sub
    contDiffOn_const).div_const k
public def parabolicPhaseChart (k : ℝ) (hk : k ≠ 0) : OpenPartialHomeomorph Base Base where
  toFun := parabolicPhaseMap k
  invFun := parabolicPhaseInverse k
  source := {p | 0 < 1+k*p.1}
  target := {p | 0 < parabolicDiscriminant k p}
  map_source' := fun p hp => by
    change 0 < parabolicDiscriminant k (parabolicPhaseMap k p)
    rw [parabolicDiscriminant_map]
    exact sq_pos_of_pos hp
  map_target' := fun _ hp => parabolicPhaseInverse_source hk hp
  left_inv' := fun _ hp => parabolicPhaseInverse_left hk hp
  right_inv' := fun _ hp => parabolicPhaseInverse_right hk hp
  open_source := isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_fst))
  open_target := isOpen_lt continuous_const (parabolicDiscriminant_smooth k).continuous
  continuousOn_toFun := (parabolicPhaseMap_smooth k).continuous.continuousOn
  continuousOn_invFun := (parabolicPhaseInverse_smooth k).continuousOn
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public def phaseCovectorSquare (ell : Base) : ℝ := ell.1^2+ell.2^2
lemma phaseCovectorSquare_pos {ell : Base} (hell : ell ≠ 0) : 0 < phaseCovectorSquare ell :=
  covector_length_sq_pos hell
public def centeredPhaseCoordinates (ell : Base) (hell : ell ≠ 0) (c : Base) : Base ≃ₜ Base :=
  (Homeomorph.addRight (-c)).trans (phaseEquiv ell hell).toHomeomorph
lemma centeredPhaseCoordinates_apply (ell : Base) (hell : ell ≠ 0) (c x : Base) :
    centeredPhaseCoordinates ell hell c x = phaseEquiv ell hell (x-c) := by
  rfl
lemma centeredPhaseCoordinates_smooth (ell : Base) (hell : ell ≠ 0) (c : Base) :
    ContDiff ℝ ∞ (centeredPhaseCoordinates ell hell c) :=
  (phaseEquiv ell hell).contDiff.comp (contDiff_id.sub contDiff_const)
lemma centeredPhaseCoordinates_inverse_smooth (ell : Base) (hell : ell ≠ 0) (c : Base) :
    ContDiff ℝ ∞ (centeredPhaseCoordinates ell hell c).symm := by
  change ContDiff ℝ ∞ (fun x => (phaseEquiv ell hell).symm x - -c)
  exact (phaseEquiv ell hell).symm.contDiff.sub contDiff_const
public def centeredParabolicChart (ell : Base) (hell : ell ≠ 0) (L : ℝ) (hL : L ≠ 0) (c : Base) :
    OpenPartialHomeomorph Base Base :=
  (centeredPhaseCoordinates ell hell c).transOpenPartialHomeomorph
    (parabolicPhaseChart (L/phaseCovectorSquare ell)
      (div_ne_zero hL (phaseCovectorSquare_pos hell).ne'))
lemma centeredParabolicChart_phase (ell : Base) (hell : ell ≠ 0) (L : ℝ) (hL : L ≠ 0)
    (c x : Base) :
    (centeredParabolicChart ell hell L hL c x).1 = centeredConvexPhase ell L c x := by
  change (parabolicPhaseMap (L/phaseCovectorSquare ell) (centeredPhaseCoordinates ell hell c x)).1 = _
  rw [centeredPhaseCoordinates_apply]
  simp only [parabolicPhaseMap,phaseEquiv_apply,Prod.fst_sub,Prod.snd_sub,
    centeredConvexPhase,convexQuadraticPhase,phaseLinear_apply,phaseCovectorSquare]
  have hA : ell.1^2+ell.2^2 ≠ 0 := (phaseCovectorSquare_pos hell).ne'
  field_simp [hA]
  ring
lemma centeredParabolicChart_smooth (ell : Base) (hell : ell ≠ 0) (L : ℝ) (hL : L ≠ 0)
    (c : Base) : ContDiff ℝ ∞ (centeredParabolicChart ell hell L hL c) :=
  (parabolicPhaseMap_smooth _).comp (centeredPhaseCoordinates_smooth ell hell c)
lemma centeredParabolicChart_inverse_smooth (ell : Base) (hell : ell ≠ 0)
    (L : ℝ) (hL : L ≠ 0) (c : Base) :
    ContDiffOn ℝ ∞ (centeredParabolicChart ell hell L hL c).symm
      (centeredParabolicChart ell hell L hL c).target := by
  exact (centeredPhaseCoordinates_inverse_smooth ell hell c).comp_contDiffOn
    (parabolicPhaseInverse_smooth _)
lemma centeredParabolicChart_source (ell : Base) (hell : ell ≠ 0) (L : ℝ) (hL : L ≠ 0)
    (c x : Base) :
    x ∈ (centeredParabolicChart ell hell L hL c).source ↔
      0 < phaseCovectorSquare ell+L*phaseLinear ell (x-c) := by
  change 0 < 1+(L/phaseCovectorSquare ell)*(phaseEquiv ell hell (x-c)).1 ↔ _
  rw [← mul_pos_iff_of_pos_left (phaseCovectorSquare_pos hell)]
  have hh : phaseCovectorSquare ell*(1+(L/phaseCovectorSquare ell)*(phaseEquiv ell hell (x-c)).1) =
      phaseCovectorSquare ell+L*phaseLinear ell (x-c) := by
    change phaseCovectorSquare ell*(1+(L/phaseCovectorSquare ell)*phaseLinear ell (x-c)) = _
    field_simp [(phaseCovectorSquare_pos hell).ne']
  rw [hh]
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
lemma abs_phaseLinear_le (ell v : Base) : |phaseLinear ell v| ≤ 2*‖ell‖*‖v‖ := by
  calc
    _ ≤ |ell.1*v.1|+|ell.2*v.2| := abs_add_le _ _
    _ = |ell.1| * |v.1| + |ell.2| * |v.2| := by rw [abs_mul,abs_mul]
    _ ≤ ‖ell‖*‖v‖+‖ell‖*‖v‖ := by
      gcongr
      · exact norm_fst_le ell
      · exact norm_fst_le v
      · exact norm_snd_le ell
      · exact norm_snd_le v
    _ = _ := by ring
theorem compact_uniform_centered_charts {P : Set Base} (hP : IsCompact P)
    (hP0 : ∀ ell ∈ P, ell ≠ 0) {L : ℝ} (hL : 0 < L) :
    ∃ r : ℝ, 0 < r ∧ ∀ ell ∈ P, ∀ c : Base,
      ∃ e : OpenPartialHomeomorph Base Base,
        (∀ x, (e x).1 = centeredConvexPhase ell L c x) ∧
        ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
        closedBall c r ⊆ e.source := by
  have hA : Continuous (phaseCovectorSquare : Base → ℝ) := by
    unfold phaseCovectorSquare
    fun_prop
  obtain ⟨d,hd,hbound⟩ := hP.exists_forall_le' hA.continuousOn
    (fun ell hell => phaseCovectorSquare_pos (hP0 ell hell))
  obtain ⟨R₀,hR₀⟩ := hP.isBounded.subset_ball (0 : Base)
  let R := |R₀|+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hnorm : ∀ ell ∈ P, ‖ell‖ ≤ R := by
    intro ell hell
    have hh := hR₀ hell
    rw [mem_ball,dist_zero_right] at hh
    exact hh.le.trans (by dsimp [R]; linarith [le_abs_self R₀])
  let r := d/(1+2*L*R)
  have hden : 0 < 1+2*L*R := by positivity
  have hr : 0 < r := div_pos hd hden
  have heq : (1+2*L*R)*r = d := by
    dsimp [r]
    field_simp
  have hsmall : L*(2*R*r) < d := by nlinarith
  refine ⟨r,hr,?_⟩
  intro ell hell c
  let e := centeredParabolicChart ell (hP0 ell hell) L hL.ne' c
  have hcover : closedBall c r ⊆ e.source := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    apply (centeredParabolicChart_source ell (hP0 ell hell) L hL.ne' c x).mpr
    have hu : |phaseLinear ell (x-c)| ≤ 2*R*r :=
      (abs_phaseLinear_le ell (x-c)).trans (by gcongr; exact hnorm ell hell)
    have hlower := neg_le_of_abs_le hu
    have hb := hbound ell hell
    nlinarith
  obtain ⟨f,hfcover,hfe,_,_,hf,hfi⟩ := extend_compact_chart_inverse e
    (centeredParabolicChart_smooth ell (hP0 ell hell) L hL.ne' c)
    (centeredParabolicChart_inverse_smooth ell (hP0 ell hell) L hL.ne' c)
    (isCompact_closedBall c r) hcover
  exact ⟨f,fun x => by rw [hfe]; exact centeredParabolicChart_phase ell (hP0 ell hell) L hL.ne' c x,
    hf,hfi,hfcover⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4
open SurfaceJetCoordinates SmallModes
public def jetPhaseChart (e : OpenPartialHomeomorph Base Base) :
    OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base :=
  (baseEquiv.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph baseEquiv.symm.toHomeomorph
lemma jetPhaseChart_apply (e : OpenPartialHomeomorph Base Base) (x : JetPolynomial.Base) :
    jetPhaseChart e x = baseEquiv.symm (e (baseEquiv x)) := rfl
lemma jetPhaseChart_symm_apply (e : OpenPartialHomeomorph Base Base) (x : JetPolynomial.Base) :
    (jetPhaseChart e).symm x = baseEquiv.symm (e.symm (baseEquiv x)) := rfl
lemma jetPhaseChart_source (e : OpenPartialHomeomorph Base Base) :
    (jetPhaseChart e).source = baseEquiv ⁻¹' e.source := rfl
lemma jetPhaseChart_smooth {e : OpenPartialHomeomorph Base Base} (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (jetPhaseChart e) :=
  baseEquiv.symm.contDiff.comp (he.comp baseEquiv.contDiff)
lemma jetPhaseChart_symm_smooth {e : OpenPartialHomeomorph Base Base}
    (hi : ContDiff ℝ ∞ e.symm) : ContDiff ℝ ∞ (jetPhaseChart e).symm :=
  baseEquiv.symm.contDiff.comp (hi.comp baseEquiv.contDiff)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma surfacePhaseChart_jetPhaseChart_apply (q p : M) (e : OpenPartialHomeomorph Base Base) :
    surfacePhaseChart q (jetPhaseChart e) p = e (coordinateChart q p) := by
  rw [surfacePhaseChart_apply,jetPhaseChart_apply,baseEquiv.apply_symm_apply]
  rfl
lemma surfacePhaseChart_jetPhaseChart_source (q : M) (e : OpenPartialHomeomorph Base Base) :
    (surfacePhaseChart q (jetPhaseChart e)).source =
      (coordinateChart q).source ∩ (coordinateChart q) ⁻¹' e.source := by
  ext p
  change (p ∈ (FiniteOrderSmoothing.chart q).source ∧
    baseEquiv (FiniteOrderSmoothing.chart q p) ∈ e.source) ↔ _
  rw [FiniteOrderSmoothing.chart_source,coordinateChart_source]
  rfl
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SurfaceJetCoordinates SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
theorem uniform_circular_phase_charts {P : Set Base} (hP : IsCompact P)
    (hP0 : ∀ ell ∈ P, ell ≠ 0) {L : ℝ} (hL : 0 < L) :
    ∃ R : ℝ, 0 < R ∧ ∀ (q : M) (ell : Base), ell ∈ P →
      ∃ e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base,
        ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
        (∀ x, (baseEquiv (e x)).1 = centeredConvexPhase ell L (coordinateChart q q) (baseEquiv x)) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ R → ∀ x ∈ circularCoordinateRegion q r,
          baseEquiv.symm x ∈ e.source := by
  obtain ⟨R,hR,hcharts⟩ := compact_uniform_centered_charts hP hP0 hL
  refine ⟨R,hR,?_⟩
  intro q ell hell
  obtain ⟨e,hphase,he,hi,hcover⟩ := hcharts ell hell (coordinateChart q q)
  refine ⟨jetPhaseChart e,jetPhaseChart_smooth he,jetPhaseChart_symm_smooth hi,?_,?_⟩
  · intro x
    rw [jetPhaseChart_apply,baseEquiv.apply_symm_apply,hphase]
  · intro r hr hrR x hx
    rw [jetPhaseChart_source]
    change baseEquiv (baseEquiv.symm x) ∈ e.source
    rw [baseEquiv.apply_symm_apply]
    apply hcover
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (circularRadiusSquared_le_norm hx).trans (by simpa only [abs_of_nonneg hr] using hrR)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
theorem phase_parameter_balls (P : PhaseBasis) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ j : Fin 3, IsCompact (closedBall (P.ξ j) eps) ∧
        ∀ ell ∈ closedBall (P.ξ j) eps, ell ≠ 0 ∧ ‖ell‖ ≤ ‖P.ξ‖+1 := by
  let eps := min 1 (min (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)))
  have h0 : 0 < ‖P.ξ 0‖ := norm_pos_iff.mpr (P.nonzero 0)
  have h1 : 0 < ‖P.ξ 1‖ := norm_pos_iff.mpr (P.nonzero 1)
  have h2 : 0 < ‖P.ξ 2‖ := norm_pos_iff.mpr (P.nonzero 2)
  have heps : 0 < eps := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have heps1 : eps ≤ 1 := min_le_left _ _
  have hs (j : Fin 3) : eps < ‖P.ξ j‖ := by
    have ha := (min_le_right 1 (min (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))))
    have hb := min_le_left (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))
    have hc := min_le_right (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))
    have hd := min_le_left (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)
    have he := min_le_right (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)
    fin_cases j
    · change eps < ‖P.ξ 0‖
      dsimp only [eps]
      linarith
    · change eps < ‖P.ξ 1‖
      dsimp only [eps]
      linarith
    · change eps < ‖P.ξ 2‖
      dsimp only [eps]
      linarith
  refine ⟨eps,heps,heps1,fun j => ⟨isCompact_closedBall _ _,?_⟩⟩
  intro ell hell
  have hb : ‖ell-P.ξ j‖ ≤ eps := by simpa only [mem_closedBall,dist_eq_norm] using hell
  refine ⟨?_,?_⟩
  · intro hz
    rw [hz,zero_sub,norm_neg] at hb
    exact (not_le_of_gt (hs j)) hb
  · calc
      ‖ell‖ ≤ ‖ell-P.ξ j‖+‖P.ξ j‖ := by simpa only [sub_add_cancel] using norm_add_le (ell-P.ξ j) (P.ξ j)
      _ ≤ eps+‖P.ξ‖ := add_le_add hb (norm_le_pi_norm P.ξ j)
      _ ≤ ‖P.ξ‖+1 := by linarith
end ClosedSurfaceR4.PhaseGeometry
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m16 : Prop := ∀ {T : Set OAI.ClosedSurfaceR4.PhaseMean.Tensor}, IsCompact T → (∀ H ∈ T, ∀ (v : OAI.ClosedSurfaceR4.SmallModes.Base), v ≠ 0 → 0 < OAI.ClosedSurfaceR4.PhaseMean.evaluate H v v) → ∃ c, 0 < c ∧ ∀ H ∈ T, ∀ (v : OAI.ClosedSurfaceR4.SmallModes.Base), c * ‖v‖ ^ 2 ≤ OAI.ClosedSurfaceR4.PhaseMean.evaluate H v v
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m16
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → OAI.SM.m14 → OAI.SM.m15 → OAI.SM.m16 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
