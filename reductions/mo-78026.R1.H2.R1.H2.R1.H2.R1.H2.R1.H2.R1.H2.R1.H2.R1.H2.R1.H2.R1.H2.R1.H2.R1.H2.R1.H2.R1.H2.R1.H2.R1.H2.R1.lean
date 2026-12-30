import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseMean PhaseGeometry SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
public structure ReferenceCircularAtlas (A : SmoothingAtlas M) (gref g : SmoothMetric M) (c C : ℝ) where
  B : SmoothingAtlas M
  P : B.centers → PhaseBasis
  L : B.centers → ℝ
  radius : B.centers → ℝ
  epsilon : B.centers → ℝ
  L_pos : ∀ i, 0 < L i
  radius_pos : ∀ i, 0 < radius i
  epsilon_pos : ∀ i, 0 < epsilon i
  region : ∀ i : B.centers, circularCoordinateRegion (i : M) (radius i) ⊆ (coordinateChart (i : M)).target
  weight_nonneg : ∀ i p, 0 ≤ B.weight i p
  weight_positive : ∀ i p, 0 < B.weight i p ↔ p ∈ circularCoordinateDisk (i : M) (radius i)
  outer : ∀ i p, p ∈ tsupport (B.weight i) → B.outer i =ᶠ[𝓝 p] (fun _ => 1)
  parameters : ∀ i j ell, ell ∈ Metric.closedBall ((P i).ξ j) (epsilon i) →
    ell ≠ 0 ∧ ‖ell‖ ≤ ‖(P i).ξ‖+1
  admissible : ∀ (i : B.centers) p, p ∈ circularDiskClosure (i : M) (radius i) →
    admissiblePhaseCovectors (P i) (fun j => phaseDerivative
      (centeredConvexPhase ((P i).ξ j) (L i) (coordinateChart (i : M) i)) (coordinateChart (i : M) p))
  positive : ∀ (i : B.centers) p, p ∈ circularDiskClosure (i : M) (radius i) → ∀ j,
    0 < (centeredSpatialBasis (P i) (P i).ξ (L i) (coordinateChart (i : M) i)
      (coordinateChart (i : M) p)).Q j (coordinateMetric gref (i : M) (coordinateChart (i : M) p))
  convex : ∀ h : SmoothMetric M, A.TensorWeightedBound 1 1 C h.inner →
    (∀ q v, c*g.inner q v v ≤ h.inner q v v) →
    ∀ (i : B.centers) p, p ∈ circularDiskClosure (i : M) (radius i) →
      ∀ ell : Base, ‖ell‖ ≤ ‖(P i).ξ‖+1 → ∀ v : Base,
        (L i/2)*(v.1^2+v.2^2) ≤ coordinateMetricHessian (coordinateMetric h (i : M))
          (centeredConvexPhase ell (L i) (coordinateChart (i : M) i)) (coordinateChart (i : M) p) v v
  charts : ∀ (i : B.centers) j ell, ell ∈ Metric.closedBall ((P i).ξ j) (epsilon i) →
    ∃ e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base,
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, (baseEquiv (e x)).1 = centeredConvexPhase ell (L i)
        (coordinateChart (i : M) i) (baseEquiv x)) ∧
      ∀ x ∈ circularCoordinateRegion (i : M) (radius i), baseEquiv.symm x ∈ e.source
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exists_reference_circular_atlas (gref g : SmoothMetric M) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) : Nonempty (ReferenceCircularAtlas A gref g c C) := by
  classical
  choose P hP using fun p : M => positive_tensor_has_basis
    (coordinateMetric_positive_center gref p).1 (coordinateMetric_positive_center gref p).2
  choose eps heps heps1 hparams using fun p => phase_parameter_balls (P p)
  obtain ⟨L,hL,hchoose⟩ := A.uniform_convex_circular_atlas g hc hC
    (fun p => ‖(P p).ξ‖+1) (fun _ => by positivity)
  choose R hR hcharts using fun (p : M) (j : Fin 3) =>
    uniform_circular_phase_charts (M := M) (isCompact_closedBall ((P p).ξ j) (eps p))
      (fun ell hell => ((hparams p j).2 ell hell).1) (hL p)
  let R₀ : M → ℝ := fun p => min (R p 0) (min (R p 1) (R p 2))
  have hR₀ (p : M) : 0 < R₀ p := lt_min (hR p 0) (lt_min (hR p 1) (hR p 2))
  have hRle (p : M) (j : Fin 3) : R₀ p ≤ R p j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  choose U hU hpU hUs hgood using fun p => local_reference_phase_basis gref p (P p) (hP p) (L p)
  obtain ⟨B,r,hr,hinside,hreg,hnon,hpos,houter,hconvex⟩ := hchoose R₀ hR₀ U hU hpU
  refine ⟨{
    B := B, P := fun i => P i, L := fun i => L i,
    radius := r, epsilon := fun i => eps i,
    L_pos := fun i => hL i, radius_pos := fun i => (hr i).1,
    epsilon_pos := fun i => heps i, region := hreg,
    weight_nonneg := hnon, weight_positive := hpos, outer := houter,
    parameters := fun i j ell hell => (hparams i j).2 ell hell,
    admissible := fun i p hp => (hgood i p (hinside i hp)).1,
    positive := fun i p hp => (hgood i p (hinside i hp)).2,
    convex := hconvex,
    charts := ?_ }⟩
  intro i j ell hell
  obtain ⟨e,he,hei,heq,hcover⟩ := hcharts (i : M) j (i : M) ell hell
  exact ⟨e,he,hei,heq,hcover (r i) (hr i).1.le ((hr i).2.trans (hRle i j))⟩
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
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
public def localPhases := d.B.centeredPhaseFamily (fun i => (d.P i).ξ) d.L
public def basis := d.B.centeredAtlasBasis d.P (fun i => (d.P i).ξ) d.L
public def globalPhases := d.B.curvedAtlasPhase d.localPhases
omit [CompactSpace M] in
lemma supported (i : d.B.centers) :
    tsupport (d.B.weight i) ⊆ circularDiskClosure (i : M) (d.radius i) :=
  circular_weight_support d.radius d.region d.weight_nonneg d.weight_positive i
omit [CompactSpace M] in
lemma basis_covectors (i : d.B.centers) {p : M} (hp : p ∈ tsupport (d.B.weight i)) :
    (d.basis i (chart (i : M) p)).ξ =
      fun j => phaseDerivative (d.localPhases i j) (coordinateChart (i : M) p) :=
  centeredSpatialBasis_covectors _ _ _ _ _ (d.admissible i p (d.supported i hp))
omit [CompactSpace M] in
lemma basis_smooth (i : d.B.centers) {p : M} (hp : p ∈ tsupport (d.B.weight i)) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (d.basis i y).Q j) (chart (i : M) p) := by
  exact (centeredSpatialBasis_coefficient_smoothAt _ _ _ _
    (d.admissible i p (d.supported i hp)) j).comp (chart (i : M) p)
      JetPolynomial.planeCoordinateIsometry.contDiff.contDiffAt
omit [CompactSpace M] in
lemma operator_identity (p : M) :
    d.B.primitiveFullOperator d.basis (fun a => d.B.weight a.1) d.globalPhases p =
      ContinuousLinearMap.id ℝ (CovariantTwoTensor p) :=
  d.B.primitiveFullOperator_reference d.basis d.localPhases
    (fun _ _ => centeredConvexPhase_smooth _ _ _) d.outer
    (fun i _ _p hp => congrFun (d.basis_covectors i hp) _) p
omit [CompactSpace M] in
lemma coefficient_positive (i : d.B.centers) {p : M} (hp : p ∈ tsupport (d.B.weight i)) (j : Fin 3) :
    0 < d.B.primitiveCoefficientField d.basis (i,j) p (gref.inner p) := by
  have hm := d.B.tensorPlaneRead_metric_on_weight gref i hp
  change d.B.tensorChartRead i gref.inner
    (JetPolynomial.planeCoordinateIsometry.symm (JetPolynomial.planeCoordinateIsometry (chart (i : M) p))) =
    coordinateMetric gref (i : M) (coordinateChart (i : M) p) at hm
  rw [LinearIsometryEquiv.symm_apply_apply] at hm
  rw [d.B.tensorChartRead_on_weight i gref.inner hp] at hm
  change 0 < (d.basis i (chart (i : M) p)).Q j
    (fiberToThree (d.B.bundleComponent d.B.tensorTriv i gref.inner p))
  rw [hm]
  exact d.positive i p (d.supported i hp) j
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance referenceMarginFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance referenceMarginFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance referenceMarginFiberComplete : CompleteSpace TensorFiber := inferInstance
open PhaseMean PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
public def chartCoefficient (i : d.B.centers) (j : Fin 3) (y : JetPolynomial.Base) : TensorFiber →L[ℝ] ℝ :=
  ((d.basis i y).Q j).comp fiberToThree
public def chartReference (i : d.B.centers) (y : JetPolynomial.Base) : TensorFiber :=
  fiberFromThree (d.B.tensorChartRead i gref.inner y)
lemma chartCoefficient_smoothOn (i : d.B.centers) (j : Fin 3) :
    ContDiffOn ℝ ∞ (d.chartCoefficient i j) (d.B.chartWeightCompact i : Set JetPolynomial.Base) := by
  rintro y ⟨p,hp,rfl⟩
  exact ((d.basis_smooth i hp j).clm_comp contDiffAt_const).contDiffWithinAt
omit [T2Space M] in
lemma chartReference_smooth (i : d.B.centers) : ContDiff ℝ ∞ (d.chartReference i) :=
  fiberFromThree.contDiff.comp (d.B.tensorChartRead_smooth i gref.contMDiff)
lemma chartCoefficient_positive (i : d.B.centers) (j : Fin 3) {y : JetPolynomial.Base}
    (hy : y ∈ (d.B.chartWeightCompact i : Set JetPolynomial.Base)) :
    0 < d.chartCoefficient i j y (d.chartReference i y) := by
  obtain ⟨p,hp,rfl⟩ := hy
  change 0 < (d.basis i (chart (i : M) p)).Q j
    (fiberToThree (fiberFromThree (d.B.tensorChartRead i gref.inner (chart (i : M) p))))
  rw [fiberToThree_fromThree,d.B.tensorChartRead_on_weight i gref.inner hp]
  exact d.coefficient_positive i hp j
 theorem inverse_margin (i : d.B.centers) (j : Fin 3) :
    ∃ eps : ℝ, 0 < eps ∧
      ∀ y ∈ (d.B.chartWeightCompact i : Set JetPolynomial.Base),
      ∀ (T : TensorFiber →L[ℝ] TensorFiber) (H : TensorFiber),
        ‖T-ContinuousLinearMap.id ℝ TensorFiber‖ < eps →
        ‖H-d.chartReference i y‖ < eps →
        T.IsInvertible ∧ 0 < d.chartCoefficient i j y (T.inverse H) := by
  let f := fun y : JetPolynomial.Base =>
    ((ContinuousLinearMap.id ℝ TensorFiber,d.chartCoefficient i j y),d.chartReference i y)
  have hf : ContinuousOn f (d.B.chartWeightCompact i : Set JetPolynomial.Base) :=
    (continuousOn_const.prodMk (d.chartCoefficient_smoothOn i j).continuousOn).prodMk
      (d.chartReference_smooth i).continuous.continuousOn
  have hK := (d.B.chartWeightCompact i).isCompact.image_of_continuousOn hf
  obtain ⟨eps,heps,hmargin⟩ := compact_inverse_coefficient_stability hK
    (by rintro _ ⟨y,hy,rfl⟩; rfl)
    (by rintro _ ⟨y,hy,rfl⟩; exact d.chartCoefficient_positive i j hy)
  refine ⟨eps,heps,?_⟩
  intro y hy T H hT hH
  apply hmargin (f y) ⟨y,hy,rfl⟩ ((T,d.chartCoefficient i j y),H)
  change max (max ‖T-ContinuousLinearMap.id ℝ TensorFiber‖
    ‖d.chartCoefficient i j y-d.chartCoefficient i j y‖) ‖H-d.chartReference i y‖ < eps
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  exact max_lt hT hH
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance refOperatorFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance refOperatorFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance refOperatorDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance refOperatorDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance refOperatorSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance refOperatorSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
 theorem operator_stability : ∃ eps : ℝ, 0 < eps ∧
    ∀ (T : ∀ p : M, CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p)
      (u : ∀ p : M, CovariantTwoTensor p),
    (∀ i p, p ∈ tsupport (d.B.weight i) →
      ‖d.B.tensorOperatorFrame i p (T p)-ContinuousLinearMap.id ℝ TensorFiber‖ < eps) →
    (∀ i p, p ∈ tsupport (d.B.weight i) →
      ‖(d.B.tensorTriv i).continuousLinearMapAt ℝ p (u p)-
        d.chartReference i (chart (i : M) p)‖ < eps) →
    (∀ p, (T p).IsInvertible) ∧
      ∀ (a : d.B.centers × Fin 3) p, p ∈ tsupport (d.B.weight a.1) →
        0 < d.B.primitiveCoefficientField d.basis a p ((T p).inverse (u p)) := by
  choose e he hmargin using fun a : d.B.centers × Fin 3 => d.inverse_margin a.1 a.2
  obtain ⟨eps,heps,hle⟩ := finite_positive_lower he
  refine ⟨eps,heps,?_⟩
  intro T u hT hu
  have hlocal (a : d.B.centers × Fin 3) (p : M) (hp : p ∈ tsupport (d.B.weight a.1)) :=
    hmargin a (chart (a.1 : M) p) ⟨p,hp,rfl⟩ (d.B.tensorOperatorFrame a.1 p (T p))
      ((d.B.tensorTriv a.1).continuousLinearMapAt ℝ p (u p))
      ((hT a.1 p hp).trans_le (hle a)) ((hu a.1 p hp).trans_le (hle a))
  constructor
  · intro p
    obtain ⟨i,hi⟩ := d.B.exists_weight_ne_zero p
    have hp := subset_tsupport _ hi
    exact (d.B.tensorOperatorFrame_invertible_iff i (d.B.weight_support i hp) (T p)).mp
      (hlocal (i,0) p hp).1
  · intro a p hp
    rw [d.B.primitiveCoefficient_inverse_in_frame d.basis a.1 (d.B.weight_support a.1 hp) (T p) (u p) a.2]
    exact (hlocal a p hp).2
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance refMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance refMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance refMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance refMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance refMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance refMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensor_frame_read (i : B.centers) (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ∀ p v w, u p v w = u p w v) {p : M} (hp : p ∈ tsupport (B.weight i)) :
    (B.tensorTriv i).continuousLinearMapAt ℝ p (u p) =
      fiberFromThree (B.tensorChartRead i u (chart (i : M) p)) := by
  rw [B.tensorChartRead_on_weight i u hp]
  apply (fiberFromThree_toThree _ ?_).symm
  intro v w
  change B.bundleComponent B.tensorTriv i u p v w = B.bundleComponent B.tensorTriv i u p w v
  rw [B.tensorComponent_apply i u (B.weight_support i hp),
    B.tensorComponent_apply i u (B.weight_support i hp)]
  exact hu p _ _
end SmoothingAtlas
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem metric_frame_tolerance {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F))
    {eta : ℝ} (heta : 0 < eta) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → A.WeightedBound 1 1 eps (G-F) →
      ∀ i p, p ∈ tsupport (d.B.weight i) →
        ‖(d.B.tensorTriv i).continuousLinearMapAt ℝ p
          ((g.inner-inducedTensor (r • G)) p)-d.chartReference i (chart (i : M) p)‖ < eta := by
  obtain ⟨eps,heps,hnear⟩ := A.induced_metric_read_tolerance d.B hF r
    (div_pos heta (show 0 < ‖fiberFromThree‖+1 by positivity))
  refine ⟨eps,heps,?_⟩
  intro G hG hb i p hp
  have hsym : ∀ p v w, (g.inner-inducedTensor (r • G)) p v w =
      (g.inner-inducedTensor (r • G)) p w v := by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv planeModel spaceModel (r • G) p v)
      (mfderiv planeModel spaceModel (r • G) p w) =
      g.inner p w v-inner ℝ (mfderiv planeModel spaceModel (r • G) p w)
      (mfderiv planeModel spaceModel (r • G) p v)
    rw [g.symm,real_inner_comm]
  rw [d.B.tensor_frame_read i _ hsym hp]
  change ‖fiberFromThree (d.B.tensorChartRead i (g.inner-inducedTensor (r • G)) (chart (i : M) p))-
    fiberFromThree (d.B.tensorChartRead i gref.inner (chart (i : M) p))‖ < eta
  rw [← map_sub]
  have hread : d.B.tensorChartRead i (g.inner-inducedTensor (r • G)) (chart (i : M) p)-
      d.B.tensorChartRead i gref.inner (chart (i : M) p) =
      -d.B.tensorChartRead i (inducedTensor (r • G)-inducedTensor (r • F)) (chart (i : M) p) := by
    rw [href]
    simp only [d.B.tensorChartRead_on_weight i _ hp, SmoothingAtlas.bundleComponent,
      Pi.sub_apply,map_sub]
    abel
  rw [hread,map_neg,norm_neg]
  have h := (fiberFromThree.le_opNorm
    (d.B.tensorChartRead i (inducedTensor (r • G)-inducedTensor (r • F)) (chart (i : M) p)))
  have hn := hnear G hG hb i (chart (i : M) p)
  have hmul : ‖fiberFromThree‖ * ‖d.B.tensorChartRead i
      (inducedTensor (r • G)-inducedTensor (r • F)) (chart (i : M) p)‖ < eta := by
    have he := (lt_div_iff₀ (show 0 < ‖fiberFromThree‖+1 by positivity)).mp hn
    nlinarith [norm_nonneg (d.B.tensorChartRead i
      (inducedTensor (r • G)-inducedTensor (r • F)) (chart (i : M) p))]
  exact h.trans_lt hmul
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def circularPhase (i : B.centers) (ell : Base) (L : ℝ) : M → ℝ :=
  restore (i : M) (B.outer i)
    (centeredConvexPhase ell L (coordinateChart (i : M) i) ∘ JetPolynomial.planeCoordinateIsometry)
omit [CompactSpace M] [T2Space M] in
lemma circularPhase_smooth (i : B.centers) (ell : Base) (L : ℝ) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (B.circularPhase i ell L) :=
  restore_smooth (i : M) (B.outer_smooth i) (B.outer_support i)
    ((centeredConvexPhase_smooth _ _ _).comp JetPolynomial.planeCoordinateIsometry.contDiff)
omit [CompactSpace M] [T2Space M] in
lemma circularPhase_sub (i : B.centers) (ell ell₀ : Base) (L : ℝ) :
    B.circularPhase i ell L-B.circularPhase i ell₀ L =
      (ell.1-ell₀.1) • B.circularPhase i (1,0) 0+
        (ell.2-ell₀.2) • B.circularPhase i (0,1) 0 := by
  funext p
  by_cases hp : p ∈ (chart (i : M)).source
  · simp only [circularPhase,restore,hp,indicator_of_mem,Function.comp_apply,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,centeredConvexPhase,
      convexQuadraticPhase,phaseLinear,Prod.fst_sub,Prod.snd_sub,
      add_apply,smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    ring
  · simp only [circularPhase,restore,indicator_of_notMem hp,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_self,mul_zero,add_zero]
omit [CompactSpace M] [T2Space M] in
lemma circularPhase_mfderiv_sub (i : B.centers) (ell ell₀ : Base) (L : ℝ) (p : M) :
    (show Plane →L[ℝ] ℝ from mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell L) p)-
      (show Plane →L[ℝ] ℝ from mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell₀ L) p) =
      (ell.1-ell₀.1) • (show Plane →L[ℝ] ℝ from mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (1,0) 0) p)+
        (ell.2-ell₀.2) • (show Plane →L[ℝ] ℝ from mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (0,1) 0) p) := by
  have h1 := ((B.circularPhase_smooth i ell L) p).mdifferentiableAt (by simp)
  have h0 := ((B.circularPhase_smooth i ell₀ L) p).mdifferentiableAt (by simp)
  have hx := ((B.circularPhase_smooth i (1,0) 0) p).mdifferentiableAt (by simp)
  have hy := ((B.circularPhase_smooth i (0,1) 0) p).mdifferentiableAt (by simp)
  erw [← mfderiv_sub h1 h0,B.circularPhase_sub]
  erw [mfderiv_add (hx.const_smul _) (hy.const_smul _),
    const_smul_mfderiv hx,const_smul_mfderiv hy]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
theorem circularPhase_frame_bound : ∃ D : ℝ, 1 ≤ D ∧
    ∀ i j p, p ∈ tsupport (B.weight j) → ∀ (ell ell₀ : Base) (L : ℝ),
      ‖B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell L) p)-
        B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell₀ L) p)‖ ≤
        D*‖ell-ell₀‖ := by
  choose Dx hDx hx using fun i => B.covectorFrame_bound (B.circularPhase i (1,0) 0)
    (B.circularPhase_smooth i (1,0) 0)
  choose Dy hDy hy using fun i => B.covectorFrame_bound (B.circularPhase i (0,1) 0)
    (B.circularPhase_smooth i (0,1) 0)
  let D := 1+∑ i, (Dx i+Dy i)
  have hD : 1 ≤ D := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => add_nonneg (zero_le_one.trans (hDx i))
      (zero_le_one.trans (hDy i)))
    dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro i j p hp ell ell₀ L
  have he : B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell L) p)-
      B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell₀ L) p) =
      (ell.1-ell₀.1) • B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (1,0) 0) p)+
      (ell.2-ell₀.2) • B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (0,1) 0) p) := by
    unfold covectorFrame
    erw [← ContinuousLinearMap.sub_comp,B.circularPhase_mfderiv_sub]
    erw [ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp]
  rw [he]
  have h1 : |ell.1-ell₀.1| ≤ ‖ell-ell₀‖ := by simpa only [Prod.fst_sub,Real.norm_eq_abs] using norm_fst_le (ell-ell₀)
  have h2 : |ell.2-ell₀.2| ≤ ‖ell-ell₀‖ := by simpa only [Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (ell-ell₀)
  have hxy : Dx i+Dy i ≤ D := by
    have := Finset.single_le_sum (fun i _ => add_nonneg (zero_le_one.trans (hDx i))
      (zero_le_one.trans (hDy i))) (Finset.mem_univ i)
    dsimp only [D]; linarith
  calc
    _ ≤ ‖(ell.1-ell₀.1) • B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (1,0) 0) p)‖+
        ‖(ell.2-ell₀.2) • B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (0,1) 0) p)‖ := norm_add_le _ _
    _ ≤ ‖ell-ell₀‖*Dx i+‖ell-ell₀‖*Dy i := by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul h1 (hx i j p hp) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul h2 (hy i j p hp) (norm_nonneg _) (norm_nonneg _))
    _ = (Dx i+Dy i)*‖ell-ell₀‖ := by ring
    _ ≤ D*‖ell-ell₀‖ := mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SmallModes
local instance perturbationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance perturbationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance perturbationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance perturbationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance perturbationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance perturbationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
public def perturbedPhases (ell : d.B.centers → Fin 3 → Base) :=
  d.B.curvedAtlasPhase (d.B.centeredPhaseFamily ell d.L)
 theorem circular_operator_metric_stability {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F)) :
    ∃ phaseTol weightTol mapTol : ℝ, 0 < phaseTol ∧ 0 < weightTol ∧ 0 < mapTol ∧
      ∀ (ell : d.B.centers → Fin 3 → Base) (psi : (d.B.centers × Fin 3) → M → ℝ),
      (∀ i j, ‖ell i j-(d.P i).ξ j‖ < phaseTol) →
      (∀ a, tsupport (psi a) ⊆ tsupport (d.B.weight a.1)) →
      (∀ a p, |psi a p-d.B.weight a.1 p| < weightTol) →
      ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 1 mapTol (G-F) →
      (∀ p, (d.B.primitiveFullOperator d.basis psi (d.perturbedPhases ell) p).IsInvertible) ∧
      ∀ (a : d.B.centers × Fin 3) p, p ∈ tsupport (d.B.weight a.1) →
        0 < d.B.primitiveCoefficientField d.basis a p
          ((d.B.primitiveFullOperator d.basis psi (d.perturbedPhases ell) p).inverse
            ((g.inner-inducedTensor (r • G)) p)) := by
  obtain ⟨eta,heta,hstable⟩ := d.operator_stability
  obtain ⟨delta,hdelta,hoperator⟩ := d.B.primitive_operator_tolerance d.basis
    (fun a _p hp => d.basis_smooth a.1 hp a.2) d.globalPhases
    (fun a => d.B.curvedAtlasPhase_smooth d.localPhases
      (fun _ _ => centeredConvexPhase_smooth _ _ _) a) heta
  obtain ⟨D,hD,hphase⟩ := d.B.circularPhase_frame_bound
  obtain ⟨mapTol,hmapTol,hmetric⟩ := d.metric_frame_tolerance hF r href heta
  have hDpos : 0 < D+1 := by linarith
  refine ⟨delta/(D+1),delta,mapTol,div_pos hdelta hDpos,hdelta,hmapTol,?_⟩
  intro ell psi hell hs hw G hG hGF
  apply hstable _ _
  · intro i p hp
    have hdiff : ∀ (j : d.B.centers) (a : d.B.centers × Fin 3) p, p ∈ tsupport (d.B.weight j) →
        p ∈ tsupport (d.B.weight a.1) →
        ‖d.B.covectorFrame j p (d.B.primitivePhaseCovector (d.perturbedPhases ell) a p)-
          d.B.covectorFrame j p (d.B.primitivePhaseCovector d.globalPhases a p)‖ < delta := by
      intro j a p hp _ha
      change ‖d.B.covectorFrame j p
          (mfderiv planeModel 𝓘(ℝ) (d.B.circularPhase a.1 (ell a.1 a.2) (d.L a.1)) p)-
        d.B.covectorFrame j p
          (mfderiv planeModel 𝓘(ℝ) (d.B.circularPhase a.1 ((d.P a.1).ξ a.2) (d.L a.1)) p)‖ < delta
      have hbound := hphase a.1 j p hp (ell a.1 a.2) ((d.P a.1).ξ a.2) (d.L a.1)
      have ht := (lt_div_iff₀ hDpos).mp (hell a.1 a.2)
      have hn := norm_nonneg (ell a.1 a.2-(d.P a.1).ξ a.2)
      exact hbound.trans_lt (by nlinarith)
    have hh := hoperator psi (d.perturbedPhases ell) hs hw hdiff i p hp
    have hid : d.B.tensorOperatorFrame i p
        (d.B.primitiveFullOperator d.basis (fun a => d.B.weight a.1) d.globalPhases p) =
        ContinuousLinearMap.id ℝ TensorFiber := by
      rw [d.operator_identity]
      apply ContinuousLinearMap.ext
      intro H
      change (d.B.tensorTriv i).continuousLinearMapAt ℝ p
        ((d.B.tensorTriv i).symmL ℝ p H) = H
      exact (d.B.tensorTriv i).continuousLinearMapAt_symmL
        (d.B.tensorTriv_domain i (d.B.weight_support i hp)) H
    rw [hid] at hh
    exact hh
  · exact hmetric G hG hGF
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance referenceFamilyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance referenceFamilyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance referenceFamilyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance referenceFamilyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance referenceFamilySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance referenceFamilySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem corrected_smooth_family {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F)) :
    ∃ phaseTol weightTol mapTol : ℝ, 0 < phaseTol ∧ 0 < weightTol ∧ 0 < mapTol ∧
      ∀ (ell : d.B.centers → Fin 3 → SmallModes.Base) (psi : (d.B.centers × Fin 3) → M → ℝ),
      (∀ i j, ‖ell i j-(d.P i).ξ j‖ < phaseTol) →
      (∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a)) →
      (∀ a p, 0 ≤ psi a p) →
      (∀ a, tsupport (psi a) ⊆ tsupport (d.B.weight a.1)) →
      (∀ a p, |psi a p-d.B.weight a.1 p| < weightTol) →
      ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 1 mapTol (G-F) →
      ∃ f : SmoothPrimitiveFamily (d.B.centers × Fin 3) (g.inner-inducedTensor (r • G)),
        f.phase = d.perturbedPhases ell ∧
        f.amplitude = d.B.correctedPrimitiveAmplitude d.basis psi (d.perturbedPhases ell)
          (g.inner-inducedTensor (r • G)) ∧
        (∀ a p, 0 ≤ f.amplitude a p) ∧
        (∀ a p, 0 < f.amplitude a p ↔ 0 < psi a p) ∧
        ∀ a, tsupport (f.amplitude a) ⊆ tsupport (psi a) := by
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hstable⟩ := d.circular_operator_metric_stability hF r href
  refine ⟨pt,wt,mt,hpt,hwt,hmt,?_⟩
  intro ell psi hell hpsi hnon hs hw G hG hnear
  obtain ⟨hinv,hpos⟩ := hstable ell psi hell hs hw G hG hnear
  let phi := d.perturbedPhases ell
  let u := g.inner-inducedTensor (r • G)
  have hphi (a : d.B.centers × Fin 3) : ContMDiff planeModel 𝓘(ℝ) ∞ (phi a) :=
    d.B.curvedAtlasPhase_smooth (d.B.centeredPhaseFamily ell d.L)
      (fun _ _ => PhaseGeometry.centeredConvexPhase_smooth _ _ _) a
  have hscaled : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  have hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)) :=
    g.contMDiff.sub_section (A.inducedTensor_smooth hscaled)
  have hsym : ∀ p v w, u p v w = u p w v := by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv planeModel spaceModel (r • G) p v)
      (mfderiv planeModel spaceModel (r • G) p w) =
      g.inner p w v-inner ℝ (mfderiv planeModel spaceModel (r • G) p w)
      (mfderiv planeModel spaceModel (r • G) p v)
    rw [g.symm,real_inner_comm]
  have hp : ∀ a p, p ∈ tsupport (psi a) →
      0 < d.B.primitiveCoefficientField d.basis a p
        (d.B.correctedPrimitiveTensor d.basis psi phi u p) :=
    fun a p hp => hpos a p (hs a hp)
  let amp := d.B.correctedPrimitiveAmplitude d.basis psi phi u
  let f : SmoothPrimitiveFamily (d.B.centers × Fin 3) u := {
    amplitude := amp
    phase := phi
    smoothAmplitude := fun a => d.B.correctedPrimitiveAmplitude_smooth_of_data
      d.basis psi phi hpsi hphi (fun a => (hs a).trans (d.B.weight_support a.1))
      (fun a p ha => d.basis_smooth a.1 (hs a ha) a.2) d.outer hinv u hu hp a
    smoothPhase := hphi
    sum_eq := d.B.correctedPrimitiveAmplitude_reconstruct d.basis psi phi hinv u hsym
      (fun a p ha => (hp a p ha).le) }
  refine ⟨f,rfl,rfl,?_,?_,?_⟩
  · intro a p
    exact mul_nonneg (hnon a p) (Real.sqrt_nonneg _)
  · exact d.B.correctedPrimitiveAmplitude_pos_iff d.basis psi phi u hp
  · intro a
    exact tsupport_mul_subset_left
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Countable κ]
theorem exists_generic_circular_phases
    (center : ι → M) (L r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hreg : ∀ i, circularCoordinateRegion (center i) (r i) ⊆ (coordinateChart (center i)).target)
    (first second : κ → ι) (hdistinct : ∀ k, first k ≠ second k)
    (base point : κ → M)
    (hbase : ∀ k, point k ∈ (coordinateChart (base k)).source)
    (hfirst : ∀ k, point k ∈ (coordinateChart (center (first k))).source)
    (hsecond : ∀ k, point k ∈ (coordinateChart (center (second k))).source)
    (U : Set (ι → CurvePlane)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ell ∈ U,
      (∀ i j, (circularPhaseTangencies (center i) (center j) (ell i) (L i) (r j) (r i)).Finite) ∧
      (∀ k, covectorDet
        (phaseDerivative (centeredAtlasPhase (center (first k)) (ell (first k)) (L (first k)) ∘
          (coordinateChart (base k)).symm) (coordinateChart (base k) (point k)))
        (phaseDerivative (centeredAtlasPhase (center (second k)) (ell (second k)) (L (second k)) ∘
          (coordinateChart (base k)).symm) (coordinateChart (base k) (point k))) ≠ 0) := by
  let K : ι × ι → Set ℝ := fun a => circularArcCompact (center a.1) (center a.2) (r a.2) (r a.1)
  let V : ι × ι → Set ℝ := fun a => circularArcDomain (center a.1) (center a.2) (r a.2)
  let u : ι × ι → ℝ → CurvePlane := fun a => circularArc (center a.1) (center a.2) (r a.2)
  have hK (a : ι × ι) : IsCompact (K a) := circularArcCompact_compact _ _ (hreg a.2) (hreg a.1)
  have hV (a : ι × ι) : IsOpen (V a) := circularArcDomain_open _ _ (hreg a.2)
  have hu (a : ι × ι) : ContDiffOn ℝ ∞ (u a) (V a) := circularArc_smooth _ _ (hreg a.2)
  have hKV (a : ι × ι) : K a ⊆ V a := circularArcCompact_subset _ _ (hreg a.1)
  have hv (a : ι × ι) (t : ℝ) (ht : t ∈ K a) : deriv (u a) t ≠ 0 :=
    circularArc_regular _ _ (hr a.2) (hreg a.2) (hKV a ht)
  obtain ⟨ell,hell,hfinite,_,hcross⟩ := exists_generic_atlas_phases_on center L Prod.fst
    u V hV hu K hK hKV hv first second hdistinct base point hbase hfirst hsecond U hU hne
  refine ⟨ell,hell,?_,hcross⟩
  intro i j
  exact circularPhaseTangencies_finite (center i) (center j) (ell i) (L i)
    (hr j) (hreg j) (hreg i) (hfinite (i,j))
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
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem finite_circular_preparation
    (index : ι → A.centers) (r0 lo hi L : ι → ℝ)
    (hlo : ∀ i, 0 < lo i) (hlohi : ∀ i, lo i < hi i) (hhi : ∀ i, hi i < r0 i)
    (hpos : ∀ i p, 0 < A.weight (index i) p ↔ p ∈ circularCoordinateDisk (index i : M) (r0 i))
    (hreg : ∀ i, circularCoordinateRegion (index i : M) (r0 i) ⊆
      (coordinateChart (index i : M)).target)
    (U : Set (ι → CurvePlane)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (r : ι → ℝ) (ell : ι → CurvePlane), ell ∈ U ∧
      (∀ i, lo i < r i ∧ r i < hi i) ∧
      (circularCrossingSet (fun i => (index i : M)) r).Finite ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        circularBoundary (index i : M) (r i) ∩ circularBoundary (index j : M) (r j) ∩
          circularBoundary (index k : M) (r k) = ∅) ∧
      (∀ i j, i ≠ j → ∀ p ∈ circularBoundary (index i : M) (r i) ∩
          circularBoundary (index j : M) (r j),
        ∃ q : M, p ∈ (coordinateChart q).source ∧
          covectorDet (circularNormalCovector (index i : M) q p)
            (circularNormalCovector (index j : M) q p) ≠ 0) ∧
      (∀ i j, (circularPhaseTangencies (index i : M) (index j : M)
        (ell i) (L i) (r j) (r i)).Finite) ∧
      (∀ i j, i ≠ j → ∀ p ∈ circularCrossingSet (fun k => (index k : M)) r,
        p ∈ (coordinateChart (index i : M)).source →
        p ∈ (coordinateChart (index j : M)).source →
          covectorDet
            (phaseDerivative (centeredAtlasPhase (index i : M) (ell i) (L i) ∘
              (coordinateChart (index i : M)).symm) (coordinateChart (index i : M) p))
            (phaseDerivative (centeredAtlasPhase (index j : M) (ell j) (L j) ∘
              (coordinateChart (index i : M)).symm) (coordinateChart (index i : M) p)) ≠ 0) := by
  classical
  obtain ⟨r,hr,hpair,htriple,htrans⟩ := A.exists_transverse_circular_radii index r0 lo hi
    hlo hlohi hhi hpos
  let P : Set M := circularCrossingSet (fun i => (index i : M)) r
  have hP : P.Finite := circularCrossingSet_finite _ _ hpair
  let : Fintype P := hP.fintype
  let κ := {a : DistinctRadiusPairs ι × P //
    (a.2 : M) ∈ (coordinateChart (index a.1.1.1 : M)).source ∧
    (a.2 : M) ∈ (coordinateChart (index a.1.1.2 : M)).source}
  let : Fintype κ := Fintype.ofFinite κ
  let first : κ → ι := fun a => a.1.1.1.1
  let second : κ → ι := fun a => a.1.1.1.2
  let point : κ → M := fun a => a.1.2
  let base : κ → M := fun a => (index (first a) : M)
  have hrad (i : ι) : 0 < r i := (hlo i).trans (hr i).1
  have hnew (i : ι) : circularCoordinateRegion (index i : M) (r i) ⊆
      (coordinateChart (index i : M)).target := by
    have hs : (r i)^2 ≤ (r0 i)^2 := by
      have h1 := (hr i).2
      have h2 := hhi i
      have h3 := hrad i
      nlinarith
    intro x hx
    exact hreg i (hx.trans hs)
  obtain ⟨ell,hell,htangent,hcross⟩ := exists_generic_circular_phases
    (fun i => (index i : M)) L r hrad hnew first second (fun a => a.1.1.2)
    base point (fun a => a.2.1) (fun a => a.2.1) (fun a => a.2.2) U hU hne
  refine ⟨r,ell,hell,hr,hP,htriple,htrans,htangent,?_⟩
  intro i j hij p hp hi hj
  let a : κ := ⟨(⟨(i,j),hij⟩,⟨p,hp⟩),hi,hj⟩
  exact hcross a
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry SurfaceJetCoordinates SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem prepared_circular_phase_curves (P : ι → Set Base)
    (hP : ∀ i, IsCompact (P i)) (hP0 : ∀ i ell, ell ∈ P i → ell ≠ 0)
    (L : ι → ℝ) (hL : ∀ i, 0 < L i) :
    ∃ R : ι → ℝ, (∀ i, 0 < R i) ∧
      ∀ (index : ι → A.centers) (r₀ lo hi : ι → ℝ),
      (∀ i, 0 < lo i) → (∀ i, lo i < hi i) → (∀ i, hi i < r₀ i) →
      (∀ i, r₀ i ≤ R i) →
      (∀ i p, 0 < A.weight (index i) p ↔ p ∈ circularCoordinateDisk (index i : M) (r₀ i)) →
      (∀ i, circularCoordinateRegion (index i : M) (r₀ i) ⊆ (coordinateChart (index i : M)).target) →
      ∀ U : Set (ι → Base), IsOpen U → U.Nonempty → (∀ ell ∈ U, ∀ i, ell i ∈ P i) →
      ∃ (r : ι → ℝ) (ell : ι → Base) (curves : ι → PhaseBoundaryCurve A),
        ell ∈ U ∧ (∀ i, lo i < r i ∧ r i < hi i) ∧
        (∀ i, (curves i).index = index i) ∧
        (∀ i, (curves i).carrier = circularBoundary (index i : M) (r i)) ∧
        (∀ i x, (baseEquiv ((curves i).phase x)).1 =
          centeredConvexPhase (ell i) (L i) (coordinateChart (index i : M) (index i)) (baseEquiv x)) ∧
        (∀ i x, x ∈ circularCoordinateRegion (index i : M) (r i) →
          baseEquiv.symm x ∈ (curves i).phase.source) ∧
        (circularCrossingSet (fun i => (index i : M)) r).Finite ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier = ∅) ∧
        (∀ i j, i ≠ j → ∀ p ∈ (curves i).carrier ∩ (curves j).carrier,
          ∃ q : M, p ∈ (coordinateChart q).source ∧
            covectorDet (circularNormalCovector (index i : M) q p)
              (circularNormalCovector (index j : M) q p) ≠ 0) ∧
        (∀ i j, (circularPhaseTangencies (index i : M) (index j : M)
          (ell i) (L i) (r j) (r i)).Finite) ∧
        (∀ i j, i ≠ j → ∀ p ∈ circularCrossingSet (fun k => (index k : M)) r,
          p ∈ (coordinateChart (index i : M)).source → p ∈ (coordinateChart (index j : M)).source →
            covectorDet
              (phaseDerivative (centeredAtlasPhase (index i : M) (ell i) (L i) ∘
                (coordinateChart (index i : M)).symm) (coordinateChart (index i : M) p))
              (phaseDerivative (centeredAtlasPhase (index j : M) (ell j) (L j) ∘
                (coordinateChart (index i : M)).symm) (coordinateChart (index i : M) p)) ≠ 0) := by
  choose R hR hcharts using fun i => uniform_circular_phase_charts (M := M) (hP i) (hP0 i) (hL i)
  refine ⟨R,hR,?_⟩
  intro index r₀ lo hi hlo hlohi hhi hrR hpos hreg U hU hne hUP
  obtain ⟨r,ell,hell,hr,hcross,htriple,htrans,htangent,hind⟩ :=
    A.finite_circular_preparation index r₀ lo hi L hlo hlohi hhi hpos hreg U hU hne
  have hrpos (i : ι) : 0 < r i := (hlo i).trans (hr i).1
  have hr0 (i : ι) : r i < r₀ i := (hr i).2.trans (hhi i)
  have hrreg (i : ι) : circularCoordinateRegion (index i : M) (r i) ⊆
      (coordinateChart (index i : M)).target := by
    intro x hx
    apply hreg i
    change circularRadiusSquared (coordinateChart (index i : M) (index i)) x ≤ (r i)^2 at hx
    change circularRadiusSquared (coordinateChart (index i : M) (index i)) x ≤ (r₀ i)^2
    exact hx.trans (by nlinarith [hrpos i,hr0 i])
  choose e he hei hephase hecover using fun i => hcharts i (index i) (ell i) (hUP ell hell i)
  have hcover (i : ι) : ∀ x ∈ circularCoordinateRegion (index i : M) (r i),
      baseEquiv.symm x ∈ (e i).source :=
    hecover i (r i) (hrpos i).le ((hr0 i).le.trans (hrR i))
  let curves : ι → PhaseBoundaryCurve A := fun i =>
    A.circularPhaseBoundaryCurve (index i) (hrpos i) (by nlinarith [hrpos i,hr0 i])
      (hpos i) (hrreg i) (e i) (he i) (hei i) (hcover i)
  refine ⟨r,ell,curves,hell,hr,(fun _ => rfl),(fun _ => rfl),hephase,hcover,
    hcross,htriple,htrans,htangent,hind⟩
end SmoothingAtlas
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
public structure CircularFamilyGeometry (B : SmoothingAtlas M) (ι : Type*) [Fintype ι] where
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
namespace CircularFamilyGeometry
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
public def withAmplitudes (d : CircularFamilyGeometry B ι) (amp phi : ι → M → ℝ)
    (hamp : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (amp a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hamp0 : ∀ a p, 0 ≤ amp a p)
    (hpos : ∀ a p, 0 < amp a p ↔ p ∈ circularCoordinateDisk ((d.curves a).index : M) (d.radius a))
    (hgerm : ∀ a p, p ∈ circularCoordinateDisk ((d.curves a).index : M) (d.radius a) →
      phi a =ᶠ[𝓝 p] (fun q => ((d.curves a).phase (chart ((d.curves a).index : M) q)) 0)) :
    CircularPrimitiveFamily B ι where
  curves := d.curves
  radius := d.radius
  outerRadius := d.outerRadius
  chartRadius := d.chartRadius
  linearPart := d.linearPart
  convexPart := d.convexPart
  radius_pos := d.radius_pos
  radius_outer := d.radius_outer
  radius_chart := d.radius_chart
  weight_positive := d.weight_positive
  region := d.region
  carrier := d.carrier
  cover := d.cover
  first_coordinate := d.first_coordinate
  pair_finite := d.pair_finite
  triple_empty := d.triple_empty
  tangencies_finite := d.tangencies_finite
  independent := d.independent
  amplitude := amp
  phase := phi
  phase_smooth := hphi
  amplitude_smooth := hamp
  amplitude_nonneg := hamp0
  amplitude_positive := hpos
  phase_germ := hgerm
end CircularFamilyGeometry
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
 theorem prepared_circular_family_geometry (P : ι → Set Base)
    (hP : ∀ i, IsCompact (P i)) (hP0 : ∀ i ell, ell ∈ P i → ell ≠ 0)
    (L : ι → ℝ) (hL : ∀ i, 0 < L i) :
    ∃ R : ι → ℝ, (∀ i, 0 < R i) ∧
      ∀ (index : ι → A.centers) (r₀ lo hi : ι → ℝ),
      (∀ i, 0 < lo i) → (∀ i, lo i < hi i) → (∀ i, hi i < r₀ i) →
      (∀ i, r₀ i ≤ R i) →
      (∀ i p, 0 < A.weight (index i) p ↔ p ∈ circularCoordinateDisk (index i : M) (r₀ i)) →
      (∀ i, circularCoordinateRegion (index i : M) (r₀ i) ⊆ (coordinateChart (index i : M)).target) →
      ∀ U : Set (ι → Base), IsOpen U → U.Nonempty → (∀ ell ∈ U, ∀ i, ell i ∈ P i) →
      ∃ d : CircularFamilyGeometry A ι,
        d.linearPart ∈ U ∧ (∀ i, lo i < d.radius i ∧ d.radius i < hi i) ∧
        (∀ i, (d.curves i).index = index i) ∧
        d.outerRadius = r₀ ∧ d.chartRadius = r₀ ∧ d.convexPart = L := by
  obtain ⟨R,hR,hchoose⟩ := A.prepared_circular_phase_curves P hP hP0 L hL
  refine ⟨R,hR,?_⟩
  intro index r₀ lo hi hlo hlohi hhi hrR hpos hreg U hU hne hUP
  obtain ⟨r,ell,curves,hell,hr,hindex,hcarrier,hphase,hcover,hcross,htriple,htrans,htan,hind⟩ :=
    hchoose index r₀ lo hi hlo hlohi hhi hrR hpos hreg U hU hne hUP
  have hrpos (a : ι) : 0 < r a := (hlo a).trans (hr a).1
  have hrr₀ (a : ι) : r a < r₀ a := (hr a).2.trans (hhi a)
  have hc (a : ι) : (curves a).carrier = circularBoundary ((curves a).index : M) (r a) := by
    simpa only [hindex] using hcarrier a
  have hreg' (a : ι) : circularCoordinateRegion ((curves a).index : M) (r a) ⊆
      (coordinateChart ((curves a).index : M)).target := by
    simp only [hindex]
    intro x hx
    apply hreg a
    change circularRadiusSquared (coordinateChart (index a : M) (index a)) x ≤ (r a)^2 at hx
    change circularRadiusSquared (coordinateChart (index a : M) (index a)) x ≤ (r₀ a)^2
    exact hx.trans (by nlinarith [hrpos a,hrr₀ a])
  have hsubset : boundaryCrossingSet curves univ ⊆ circularCrossingSet (fun a => (index a : M)) r := by
    rintro p ⟨a,_,b,_,hab,hpa,hpb⟩
    apply mem_iUnion.mpr
    exact ⟨⟨(a,b),hab⟩,by rw [← hcarrier a,← hcarrier b]; exact ⟨hpa,hpb⟩⟩
  let d : CircularFamilyGeometry A ι := {
    curves := curves, radius := r, outerRadius := r₀, chartRadius := r₀,
    linearPart := ell, convexPart := L,
    radius_pos := hrpos,
    radius_outer := fun a => by nlinarith [hrpos a,hrr₀ a],
    radius_chart := hrr₀,
    weight_positive := fun a => by simpa only [hindex] using hpos a,
    region := hreg', carrier := hc,
    cover := fun a => by simpa only [hindex] using hcover a,
    first_coordinate := fun a => by simpa only [hindex] using hphase a,
    pair_finite := fun a b hab => hcross.subset (fun p hp => hsubset
      (boundaryCrossingSet_pair curves (mem_univ a) (mem_univ b) hab hp.1 hp.2)),
    triple_empty := htriple,
    tangencies_finite := fun a b => by simpa only [hindex] using htan a b,
    independent := by
      intro a b hab p hp hpa hpb
      simpa only [hindex] using hind a b hab p (hsubset hp)
        (by simpa only [hindex] using hpa) (by simpa only [hindex] using hpb) }
  exact ⟨d,hell,hr,hindex,rfl,rfl,rfl⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes PhaseGeometry SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance cycleGeometryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance cycleGeometryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance cycleGeometryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance cycleGeometryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance cycleGeometrySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance cycleGeometrySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem finite_copy_geometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (index : ι → d.B.centers) (component : ι → Fin 3)
    (lo hi : ι → ℝ) (hlo : ∀ a, 0 < lo a) (hlohi : ∀ a, lo a < hi a)
    (hhi : ∀ a, hi a < d.radius (index a))
    {eta : ℝ} (heta : 0 < eta) :
    ∃ q : CircularFamilyGeometry d.B ι,
      (∀ a, lo a < q.radius a ∧ q.radius a < hi a) ∧
      (∀ a, (q.curves a).index = index a) ∧
      (∀ a, q.outerRadius a = d.radius (index a)) ∧
      (∀ a, q.chartRadius a = d.radius (index a)) ∧
      (∀ a, q.convexPart a = d.L (index a)) ∧
      (∀ a, ‖q.linearPart a-(d.P (index a)).ξ (component a)‖ < eta) ∧
      ∀ a, q.linearPart a ∈ Metric.closedBall ((d.P (index a)).ξ (component a))
        (d.epsilon (index a)) := by
  classical
  let eps : ι → ℝ := fun a => min eta (d.epsilon (index a))
  let U : Set (ι → Base) := {ell | ∀ a, ‖ell a-(d.P (index a)).ξ (component a)‖ < eps a}
  have hU : IsOpen U := by
    simp only [U,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    exact isOpen_lt (((continuous_apply a).sub continuous_const).norm) continuous_const
  have hne : U.Nonempty := by
    refine ⟨fun a => (d.P (index a)).ξ (component a),?_⟩
    intro a
    simpa only [sub_self,norm_zero] using lt_min heta (d.epsilon_pos (index a))
  obtain ⟨r,ell,hell,hr,hcross,htriple,htrans,htangent,hind⟩ :=
    d.B.finite_circular_preparation index (fun a => d.radius (index a)) lo hi
      (fun a => d.L (index a)) hlo hlohi hhi
      (fun a => d.weight_positive (index a)) (fun a => d.region (index a)) U hU hne
  have hball (a : ι) : ell a ∈ Metric.closedBall ((d.P (index a)).ξ (component a))
      (d.epsilon (index a)) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact ((hell a).trans_le (min_le_right _ _)).le
  choose e he hei hephase hecover using fun a => d.charts (index a) (component a) (ell a) (hball a)
  have hrpos (a : ι) : 0 < r a := (hlo a).trans (hr a).1
  have hrr (a : ι) : r a < d.radius (index a) := (hr a).2.trans (hhi a)
  have hrreg (a : ι) : circularCoordinateRegion (index a : M) (r a) ⊆
      (coordinateChart (index a : M)).target := by
    intro x hx
    change circularRadiusSquared (coordinateChart (index a : M) (index a)) x ≤ (r a)^2 at hx
    exact d.region (index a) (hx.trans (by nlinarith [hrpos a,hrr a]))
  have hcover (a : ι) : ∀ x ∈ circularCoordinateRegion (index a : M) (r a),
      baseEquiv.symm x ∈ (e a).source := by
    intro x hx
    apply hecover a x
    change circularRadiusSquared (coordinateChart (index a : M) (index a)) x ≤ (r a)^2 at hx
    change circularRadiusSquared (coordinateChart (index a : M) (index a)) x ≤ (d.radius (index a))^2
    exact hx.trans (by nlinarith [hrpos a,hrr a])
  let curves : ι → PhaseBoundaryCurve d.B := fun a =>
    d.B.circularPhaseBoundaryCurve (index a) (hrpos a) (by nlinarith [hrpos a,hrr a])
      (d.weight_positive (index a)) (hrreg a) (e a) (he a) (hei a) (hcover a)
  have hcarrier (a : ι) : (curves a).carrier = circularBoundary (index a : M) (r a) := rfl
  have hsub : boundaryCrossingSet curves univ ⊆ circularCrossingSet (fun a => (index a : M)) r := by
    rintro p ⟨a,_,b,_,hab,hpa,hpb⟩
    exact mem_iUnion.mpr ⟨⟨(a,b),hab⟩,⟨hpa,hpb⟩⟩
  let q : CircularFamilyGeometry d.B ι := {
    curves := curves, radius := r, outerRadius := fun a => d.radius (index a),
    chartRadius := fun a => d.radius (index a), linearPart := ell, convexPart := fun a => d.L (index a),
    radius_pos := hrpos, radius_outer := fun a => by nlinarith [hrpos a,hrr a],
    radius_chart := hrr, weight_positive := fun a => d.weight_positive (index a),
    region := hrreg, carrier := hcarrier, cover := hcover, first_coordinate := hephase,
    pair_finite := fun a b hab => hcross.subset (fun _ hp => hsub
      (boundaryCrossingSet_pair curves (mem_univ a) (mem_univ b) hab hp.1 hp.2)),
    triple_empty := htriple, tangencies_finite := htangent,
    independent := fun a b hab p hp hpa hpb => hind a b hab p (hsub hp) hpa hpb }
  exact ⟨q,hr,(fun _ => rfl),(fun _ => rfl),(fun _ => rfl),(fun _ => rfl),
    (fun a => (hell a).trans_le (min_le_left _ _)),hball⟩
end ReferenceCircularAtlas
namespace SmoothPrimitiveFamily
variable {u : ∀ p : M, CovariantTwoTensor p} {ι κ : Type*} [Fintype ι] [Fintype κ]
public def reindex (f : SmoothPrimitiveFamily ι u) (e : κ ≃ ι) : SmoothPrimitiveFamily κ u where
  amplitude := f.amplitude ∘ e
  phase := f.phase ∘ e
  smoothAmplitude a := f.smoothAmplitude (e a)
  smoothPhase a := f.smoothPhase (e a)
  sum_eq p := by
    simpa only [Function.comp_apply] using
      (e.sum_comp (fun a => (f.amplitude a p)^2 •
        SmoothingAtlas.phaseDifferentialSquare (f.phase a) p)).trans (f.sum_eq p)
end SmoothPrimitiveFamily
namespace CircularFamilyGeometry
variable {B : SmoothingAtlas M} {ι : Type*} [Fintype ι]
public def copiedPhases (q : CircularFamilyGeometry B ι) (a : ι) : M → ℝ :=
  B.circularPhase (q.curves a).index (q.linearPart a) (q.convexPart a)
omit [CompactSpace M] [T2Space M] in
lemma copiedPhases_germ (q : CircularFamilyGeometry B ι)
    (houter : ∀ i p, p ∈ tsupport (B.weight i) → B.outer i =ᶠ[𝓝 p] (fun _ => 1))
    (a : ι) {p : M}
    (hp : p ∈ circularCoordinateDisk ((q.curves a).index : M) (q.radius a)) :
    q.copiedPhases a =ᶠ[𝓝 p]
      (fun x => ((q.curves a).phase (chart ((q.curves a).index : M) x)) 0) := by
  have hw : B.weight (q.curves a).index p ≠ 0 := by
    apply ne_of_gt ((q.weight_positive a p).mpr ?_)
    exact ⟨hp.1,hp.2.trans (q.radius_outer a)⟩
  let loc : B.centers → Fin 3 → Base → ℝ := fun i _ =>
    centeredConvexPhase (q.linearPart a) (q.convexPart a) (coordinateChart (i : M) i)
  have hg := B.curvedAtlasPhase_eventually loc ((q.curves a).index,0)
    (houter (q.curves a).index) (subset_tsupport _ hw)
  change q.copiedPhases a =ᶠ[𝓝 p]
    (centeredConvexPhase (q.linearPart a) (q.convexPart a)
      (coordinateChart ((q.curves a).index : M) (q.curves a).index) ∘
        coordinateChart ((q.curves a).index : M)) at hg
  apply hg.trans
  apply Filter.Eventually.of_forall
  intro x
  have hh := q.first_coordinate a (chart ((q.curves a).index : M) x)
  change ((q.curves a).phase (chart ((q.curves a).index : M) x)) 0 = _ at hh
  exact hh.symm
omit [CompactSpace M] [T2Space M] in
theorem with_cycle_families {N m : ℕ} (q : CircularFamilyGeometry B (Fin (N*m)))
    {u : ∀ p : M, CovariantTwoTensor p}
    (f : Fin N → SmoothPrimitiveFamily (Fin m) u) (hN : 0 < N)
    (hamp : ∀ k a p, 0 ≤ (f k).amplitude a p)
    (hpos : ∀ a p, 0 < (f a.divNat).amplitude a.modNat p ↔
      p ∈ circularCoordinateDisk ((q.curves a).index : M) (q.radius a))
    (hphase : ∀ a, (f a.divNat).phase a.modNat = q.copiedPhases a)
    (houter : ∀ i p, p ∈ tsupport (B.weight i) → B.outer i =ᶠ[𝓝 p] (fun _ => 1)) :
    ∃ D : CircularPrimitiveFamily B (Fin (N*m)),
      D.curves = q.curves ∧ D.radius = q.radius ∧ D.outerRadius = q.outerRadius ∧
      D.chartRadius = q.chartRadius ∧ D.linearPart = q.linearPart ∧ D.convexPart = q.convexPart ∧
      (∀ a p, D.amplitude a p = (f a.divNat).cycleAmplitude N a.modNat p) ∧
      (∀ a, D.phase a = (f a.divNat).phase a.modNat) ∧ D.totalTensor = u := by
  let amp := fun a : Fin (N*m) => (f a.divNat).cycleAmplitude N a.modNat
  let phi := fun a : Fin (N*m) => (f a.divNat).phase a.modNat
  have ha : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (amp a) :=
    fun a => (f a.divNat).cycleAmplitude_smooth N a.modNat
  have hp : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a) :=
    fun a => (f a.divNat).smoothPhase a.modNat
  have hn : ∀ a p, 0 ≤ amp a p := fun a p =>
    div_nonneg (hamp _ _ _) (Real.sqrt_nonneg _)
  have hpos' : ∀ a p, 0 < amp a p ↔
      p ∈ circularCoordinateDisk ((q.curves a).index : M) (q.radius a) := by
    intro a p
    exact ((f a.divNat).cycleAmplitude_pos_iff hN a.modNat p).trans (hpos a p)
  have hg : ∀ a p, p ∈ circularCoordinateDisk ((q.curves a).index : M) (q.radius a) →
      phi a =ᶠ[𝓝 p] (fun x => ((q.curves a).phase (chart ((q.curves a).index : M) x)) 0) := by
    intro a p hpa
    change (f a.divNat).phase a.modNat =ᶠ[𝓝 p] _
    rw [hphase a]
    exact q.copiedPhases_germ houter a hpa
  let D := q.withAmplitudes amp phi ha hp hn hpos' hg
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ _ => rfl),(fun _ => rfl),?_⟩
  exact D.totalTensor_cycle f (fun _ _ => rfl) (fun _ => rfl) hN
end CircularFamilyGeometry
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
public def cycleLinearParts {N m : ℕ} (e : Fin m ≃ (d.B.centers × Fin 3))
    (q : CircularFamilyGeometry d.B (Fin (N*m))) (k : Fin N) (i : d.B.centers) (j : Fin 3) : Base :=
  q.linearPart (finProdFinEquiv (k,e.symm (i,j)))
public def cycleWeights {N m : ℕ} (e : Fin m ≃ (d.B.centers × Fin 3))
    (q : CircularFamilyGeometry d.B (Fin (N*m))) (k : Fin N) (b : d.B.centers × Fin 3) : M → ℝ :=
  shrinkingCircularWeight (b.1 : M) (d.B.weight b.1) (d.radius b.1)
    (q.radius (finProdFinEquiv (k,e.symm b)))
theorem corrected_cycles {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F))
    {phaseBound weightBound mapBound : ℝ}
    (hphaseBound : 0 < phaseBound) (hweightBound : 0 < weightBound)
    (hmapBound : 0 < mapBound)
    {m : ℕ} (e : Fin m ≃ (d.B.centers × Fin 3)) :
    ∃ (mapTol delta : ℝ) (W : ℕ → ℝ),
      0 < mapTol ∧ mapTol ≤ mapBound ∧ 0 < delta ∧
      (∀ i, delta ≤ d.radius i/2) ∧ (∀ j, 0 ≤ W j) ∧
      ∀ N : ℕ, 0 < N →
      ∃ q : CircularFamilyGeometry d.B (Fin (N*m)),
        (∀ a, (q.curves a).index = (e a.modNat).1) ∧
        (∀ a, q.outerRadius a = d.radius (e a.modNat).1) ∧
        (∀ a, q.chartRadius a = d.radius (e a.modNat).1) ∧
        (∀ a, q.convexPart a = d.L (e a.modNat).1) ∧
        (∀ a, ‖q.linearPart a‖ ≤ ‖(d.P (e a.modNat).1).ξ‖+1) ∧
        (∀ a, ‖q.linearPart a-(d.P (e a.modNat).1).ξ (e a.modNat).2‖ < phaseBound) ∧
        (∀ k b j, d.B.WeightedBound 1 j (W j) (d.cycleWeights e q k b)) ∧
        (∀ k b p, |d.cycleWeights e q k b p-d.B.weight b.1 p| < weightBound) ∧
        ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
          A.WeightedBound 1 1 mapTol (G-F) →
        ∃ (f : Fin N → SmoothPrimitiveFamily (Fin m) (g.inner-inducedTensor (r • G)))
          (D : CircularPrimitiveFamily d.B (Fin (N*m))),
          (∀ k a, (f k).amplitude a = d.B.correctedPrimitiveAmplitude d.basis
            (d.cycleWeights e q k) (d.perturbedPhases (d.cycleLinearParts e q k))
            (g.inner-inducedTensor (r • G)) (e a)) ∧
          (∀ k a, (f k).phase a = d.perturbedPhases (d.cycleLinearParts e q k) (e a)) ∧
          D.curves = q.curves ∧ D.radius = q.radius ∧ D.outerRadius = q.outerRadius ∧
          D.chartRadius = q.chartRadius ∧ D.linearPart = q.linearPart ∧ D.convexPart = q.convexPart ∧
          (∀ a p, D.amplitude a p = (f a.divNat).cycleAmplitude N a.modNat p) ∧
          (∀ a, D.phase a = (f a.divNat).phase a.modNat) ∧
          D.totalTensor = g.inner-inducedTensor (r • G) := by
  classical
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hcorrect⟩ := d.corrected_smooth_family hF r href
  obtain ⟨delta,W,hdelta,hdeltaR,hW,hweights⟩ := d.B.independent_radius_box
    (fun b : d.B.centers × Fin 3 => b.1) (fun b => d.radius b.1)
    (fun b => d.weight_nonneg b.1) (fun b => d.radius_pos b.1) (fun b => d.region b.1)
    (fun b => d.weight_positive b.1) (lt_min hwt hweightBound)
  refine ⟨min mt mapBound,delta,W,lt_min hmt hmapBound,min_le_right _ _,hdelta,
    (fun i => hdeltaR (i,0)),hW,?_⟩
  intro N hN
  let ind := fun a : Fin (N*m) => (e a.modNat).1
  let cmp := fun a : Fin (N*m) => (e a.modNat).2
  let lo := fun a : Fin (N*m) => d.radius (ind a)-delta
  let hi := fun a : Fin (N*m) => d.radius (ind a)-delta/2
  have hlo (a : Fin (N*m)) : 0 < lo a := by
    have hh := hdeltaR (ind a,cmp a)
    have hp := d.radius_pos (ind a)
    dsimp only [lo]
    linarith
  have hmid (a : Fin (N*m)) : lo a < hi a := by dsimp only [lo,hi]; linarith
  have hhi (a : Fin (N*m)) : hi a < d.radius (ind a) := by dsimp only [hi]; linarith
  obtain ⟨q,hr,hindex,houter,hchart,hL,hell,hball⟩ :=
    d.finite_copy_geometry ind cmp lo hi hlo hmid hhi (lt_min hpt hphaseBound)
  let copy := fun (k : Fin N) (b : d.B.centers × Fin 3) => finProdFinEquiv (k,e.symm b)
  have hcopy (k : Fin N) (b : d.B.centers × Fin 3) :
      (copy k b).divNat = k ∧ e (copy k b).modNat = b := by
    have hh := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,e.symm b))
    exact ⟨hh.1,by rw [hh.2,e.apply_symm_apply]⟩
  have hcopy' (a : Fin (N*m)) : copy a.divNat (e a.modNat) = a := by
    simp only [copy,e.symm_apply_apply]
    exact finProdFinEquiv.apply_symm_apply a
  let rr := fun (k : Fin N) (b : d.B.centers × Fin 3) => q.radius (copy k b)
  let ell := d.cycleLinearParts e q
  let psi := d.cycleWeights e q
  have hrr (k : Fin N) (b : d.B.centers × Fin 3) :
      d.radius b.1-delta < rr k b ∧ rr k b < d.radius b.1-delta/2 := by
    have hh := hr (copy k b)
    simpa only [lo,hi,ind,(hcopy k b).2,rr] using hh
  have hpsi (k : Fin N) := hweights (rr k) (hrr k)
  have hrsmall (k : Fin N) (b : d.B.centers × Fin 3) : (rr k b)^2 < (d.radius b.1)^2 := by
    have hh := hrr k b
    have hp := (hpsi k).1 b
    have hR := d.radius_pos b.1
    nlinarith
  have hnorm (a : Fin (N*m)) : ‖q.linearPart a‖ ≤ ‖(d.P (ind a)).ξ‖+1 :=
    (d.parameters (ind a) (cmp a) (q.linearPart a) (hball a)).2
  refine ⟨q,hindex,houter,hchart,hL,hnorm,
    (fun a => (hell a).trans_le (min_le_right _ _)),
    (fun k => (hpsi k).2.2.2.2.2),
    (fun k b p => ((hpsi k).2.2.2.2.1 b p).trans_le (min_le_right _ _)),?_⟩
  intro G hG hGF
  have hnon (k : Fin N) (b : d.B.centers × Fin 3) (p : M) : 0 ≤ psi k b p :=
    (shrinkingCircularWeight_nonneg_le (b.1 : M) (d.B.weight b.1)
      (d.weight_nonneg b.1) (hrsmall k b).le p).1
  have hsupp (k : Fin N) (b : d.B.centers × Fin 3) :
      tsupport (psi k b) ⊆ tsupport (d.B.weight b.1) := by
    apply closure_mono
    intro p hp
    change psi k b p ≠ 0 at hp
    change d.B.weight b.1 p ≠ 0
    intro hz
    exact hp (by simp only [psi,cycleWeights,shrinkingCircularWeight,hz,zero_mul])
  have hell' (k : Fin N) (i : d.B.centers) (j : Fin 3) :
      ‖ell k i j-(d.P i).ξ j‖ < pt := by
    have hh := (hell (copy k (i,j))).trans_le (min_le_left _ _)
    simpa only [ind,cmp,(hcopy k (i,j)).2,ell,cycleLinearParts] using hh
  choose fc hphase hamp hnonamp hposamp hsamp using fun k : Fin N =>
    hcorrect (ell k) (psi k) (hell' k) (hpsi k).2.1 (hnon k) (hsupp k)
      (fun b p => ((hpsi k).2.2.2.2.1 b p).trans_le (min_le_left _ _)) G hG
      (fun i => (hGF i).mono_const (min_le_left _ _))
  let f := fun k => (fc k).reindex e
  have hphase' (a : Fin (N*m)) : (f a.divNat).phase a.modNat = q.copiedPhases a := by
    change (fc a.divNat).phase (e a.modNat) = _
    rw [hphase a.divNat]
    change d.B.circularPhase (e a.modNat).1
      (ell a.divNat (e a.modNat).1 (e a.modNat).2) (d.L (e a.modNat).1) = _
    rw [show ell a.divNat (e a.modNat).1 (e a.modNat).2 = q.linearPart a from by
      change q.linearPart (copy a.divNat (e a.modNat)) = q.linearPart a
      rw [hcopy' a]]
    simp only [CircularFamilyGeometry.copiedPhases,hindex a,hL a,ind]
  have hpositive (a : Fin (N*m)) (p : M) :
      0 < (f a.divNat).amplitude a.modNat p ↔
        p ∈ circularCoordinateDisk ((q.curves a).index : M) (q.radius a) := by
    change 0 < (fc a.divNat).amplitude (e a.modNat) p ↔ _
    rw [hposamp a.divNat (e a.modNat) p]
    have hh := (hpsi a.divNat).2.2.1 (e a.modNat) p
    change 0 < psi a.divNat (e a.modNat) p ↔ _ at hh
    simpa only [rr,hcopy' a,hindex a,ind] using hh
  obtain ⟨D,hD⟩ := q.with_cycle_families f hN
    (fun k a p => hnonamp k (e a) p) hpositive hphase' d.outer
  refine ⟨f,D,?_,?_,hD⟩
  · intro k a
    change (fc k).amplitude (e a) = _
    exact congrFun (hamp k) (e a)
  · intro k a
    change (fc k).phase (e a) = _
    exact congrFun (hphase k) (e a)
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.SphericalStart
open Set Manifold
open scoped ContDiff Topology InnerProductSpace
public abbrev Space := EuclideanSpace ℝ (Fin 4)
public abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)
public abbrev Hyperplane (v : Space) := (ℝ ∙ v)ᗮ
public def lift (v : Space) (w : Hyperplane v) : Space := stereoInvFunAux v w
lemma lift_smooth (v : Space) : ContDiff ℝ ∞ (lift v) :=
  contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff
lemma lift_norm {v : Space} (hv : ‖v‖ = 1) (w : Hyperplane v) :
    ‖lift v w‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.property)
lemma lift_inner_lt_one {v : Space} (hv : ‖v‖ = 1) (w : Hyperplane v) :
    inner ℝ v (lift v w) < 1 := by
  apply (inner_lt_one_iff_real_of_norm_eq_one hv (lift_norm hv w)).mpr
  exact (Subtype.coe_ne_coe.mpr (stereoInvFun_ne_north_pole hv w)).symm
theorem lift_fderiv_injective {v : Space} (hv : ‖v‖ = 1) (w : Hyperplane v) :
    Function.Injective (fderiv ℝ (lift v) w) := by
  let U : Set Space := {x | inner ℝ v x ≠ 1}
  have hU : IsOpen U := isOpen_ne_fun (innerSL ℝ v).continuous continuous_const
  have hw : lift v w ∈ U := ne_of_lt (lift_inner_lt_one hv w)
  have hd : DifferentiableAt ℝ (stereoToFun v) (lift v w) := by
    exact ((contDiffOn_stereoToFun (v := v) (n := (1 : ℕ∞ω))).contDiffAt
      (hU.mem_nhds hw)).differentiableAt (by simp)
  have hl := (lift_smooth v).differentiable (by simp) w
  have he : stereoToFun v ∘ lift v = id := by
    funext z
    exact stereo_right_inv hv z
  have hchain : (fderiv ℝ (stereoToFun v) (lift v w)).comp
      (fderiv ℝ (lift v) w) = ContinuousLinearMap.id ℝ (Hyperplane v) := by
    rw [← fderiv_comp w hd hl, he, fderiv_id]
  intro a b hab
  have hab' := congrArg (fderiv ℝ (stereoToFun v) (lift v w)) hab
  change ((fderiv ℝ (stereoToFun v) (lift v w)).comp
    (fderiv ℝ (lift v) w)) a = ((fderiv ℝ (stereoToFun v) (lift v w)).comp
    (fderiv ℝ (lift v) w)) b at hab'
  simpa only [hchain, ContinuousLinearMap.id_apply] using hab'
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ M]
omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ M] in
theorem spherical_immersion_of_hyperplane_immersion {v : Space} (hv : ‖v‖ = 1)
    {F : M → Hyperplane v}
    (hF : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Hyperplane v) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Hyperplane v) F p)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Space) ∞ (lift v ∘ F) ∧
      (∀ p, ‖lift v (F p)‖ = 1) ∧
      ∀ p, Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Space) (lift v ∘ F) p) := by
  have hl := (lift_smooth v).contMDiff
  refine ⟨hl.comp hF, fun p => lift_norm hv (F p), ?_⟩
  intro p
  rw [mfderiv_comp p (hl.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  exact (lift_fderiv_injective hv (F p)).comp (hI p)
public def threeSpaceToHyperplane {v : Space} (hv : v ≠ 0) :
    ThreeSpace ≃ₗᵢ[ℝ] Hyperplane v := by
  letI : Fact (Module.finrank ℝ Space = 3 + 1) := ⟨by simp [Space]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton 3 hv).repr.symm
omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ M] in
theorem spherical_immersion_of_three_space_immersion {v : Space} (hv : ‖v‖ = 1)
    {F : M → ThreeSpace}
    (hF : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ThreeSpace) ∞ F)
    (hI : ∀ p, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ThreeSpace) F p)) :
    ∃ G : M → Space,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Space) ∞ G ∧
      (∀ p, ‖G p‖ = 1) ∧
      ∀ p, Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Space) G p) := by
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hv
    norm_num at hv
  let e := threeSpaceToHyperplane hv0
  have he : ContDiff ℝ ∞ e := e.toContinuousLinearEquiv.contDiff
  have hi : ∀ p, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Hyperplane v) (e ∘ F) p) := by
    intro p
    rw [mfderiv_comp p (he.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      (hF.mdifferentiable (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ThreeSpace :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ThreeSpace) F p
    change Function.Injective ((fderiv ℝ e (F p)).comp D)
    have hde : fderiv ℝ e (F p) = e.toContinuousLinearEquiv.toContinuousLinearMap :=
      e.toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [hde]
    exact e.injective.comp (hI p)
  exact ⟨lift v ∘ (e ∘ F),
    spherical_immersion_of_hyperplane_immersion hv (he.contMDiff.comp hF) hi⟩
end ClosedSurfaceR4.SphericalStart
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes
private lemma inner_spaceCoordinates_symm (X Y : RVec 4) :
    inner ℝ (spaceCoordinates.symm X) (spaceCoordinates.symm Y) = X ⬝ᵥ Y := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (spaceCoordinates_dot (spaceCoordinates.symm X) (spaceCoordinates.symm Y)).symm
private lemma fderiv_realDot_apply {F G : RField 4} {x : Base}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (v : Base) :
    fderiv ℝ (fun y => F y ⬝ᵥ G y) x v =
      F x ⬝ᵥ (fderiv ℝ G x v)+(fderiv ℝ F x v) ⬝ᵥ G x := by
  have hF' := spaceCoordinates.symm.hasFDerivAt.comp x hF.hasFDerivAt
  have hG' := spaceCoordinates.symm.hasFDerivAt.comp x hG.hasFDerivAt
  have hd := fderiv_inner_apply ℝ hF'.differentiableAt hG'.differentiableAt v
  have he : (fun y => inner ℝ (spaceCoordinates.symm (F y)) (spaceCoordinates.symm (G y))) =
      (fun y => F y ⬝ᵥ G y) := funext fun y => inner_spaceCoordinates_symm (F y) (G y)
  simp only [Function.comp_apply] at hd
  rw [he,hF'.fderiv,hG'.fderiv] at hd
  change fderiv ℝ (fun y => F y ⬝ᵥ G y) x v =
    inner ℝ (spaceCoordinates.symm (F x)) (spaceCoordinates.symm (fderiv ℝ G x v))+
      inner ℝ (spaceCoordinates.symm (fderiv ℝ F x v)) (spaceCoordinates.symm (G x)) at hd
  simpa only [inner_spaceCoordinates_symm] using hd
private lemma sphere_real_radial_first {F : RField 4} {x : Base}
    (hF : DifferentiableAt ℝ F x) (hunit : ∀ y, F y ⬝ᵥ F y = 1) (v : Base) :
    F x ⬝ᵥ coordDeriv v F x = 0 := by
  have he : (fun y => F y ⬝ᵥ F y) = (fun _ => (1 : ℝ)) := funext hunit
  have hd := congrArg (fun L : Base →L[ℝ] ℝ => L v)
    (congrArg (fun f : Base → ℝ => fderiv ℝ f x) he)
  rw [fderiv_realDot_apply hF hF] at hd
  simp only [fderiv_const_apply,zero_apply] at hd
  rw [dotProduct_comm (fderiv ℝ F x v) (F x)] at hd
  change F x ⬝ᵥ fderiv ℝ F x v = 0
  linarith
private lemma sphere_real_radial_second {F : RField 4} {U : Set Base}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hunit : ∀ y, F y ⬝ᵥ F y = 1) {x : Base} (hx : x ∈ U) (v w : Base) :
    F x ⬝ᵥ coordDeriv v (coordDeriv w F) x =
      -(coordDeriv v F x ⬝ᵥ coordDeriv w F x) := by
  have hFx := (hF x hx).contDiffAt (hU.mem_nhds hx)
  have he : (fun y => F y ⬝ᵥ coordDeriv w F y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact sphere_real_radial_first
      (((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) hunit w
  have hd := congrArg (fun L : Base →L[ℝ] ℝ => L v) he.fderiv_eq
  rw [fderiv_realDot_apply (hFx.differentiableAt (by simp))
    ((contDiffAt_coordDeriv hFx w).differentiableAt (by simp))] at hd
  simp only [fderiv_const_apply,zero_apply] at hd
  change F x ⬝ᵥ fderiv ℝ (coordDeriv w F) x v =
    -(fderiv ℝ F x v ⬝ᵥ coordDeriv w F x)
  change F x ⬝ᵥ fderiv ℝ (coordDeriv w F) x v+
    fderiv ℝ F x v ⬝ᵥ coordDeriv w F x = 0 at hd
  linarith
lemma sphere_realSecondForm_inward {F : RField 4} {U : Set Base}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hunit : ∀ y, F y ⬝ᵥ F y = 1) {x : Base} (hx : x ∈ U) (v w : Base) :
    realSecondForm F v w x ⬝ᵥ (-F x) =
      coordDeriv v F x ⬝ᵥ coordDeriv w F x := by
  have hFx := ((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hX : coordDeriv dx F x ⬝ᵥ (-F x) = 0 := by
    rw [dotProduct_neg,dotProduct_comm,sphere_real_radial_first hFx hunit,neg_zero]
  have hY : coordDeriv dy F x ⬝ᵥ (-F x) = 0 := by
    rw [dotProduct_neg,dotProduct_comm,sphere_real_radial_first hFx hunit,neg_zero]
  unfold realSecondForm realNormalPart
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,hX,hY,mul_zero,sub_zero]
  rw [dotProduct_neg,dotProduct_comm,sphere_real_radial_second hU hF hunit hx,neg_neg]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem spherical_coordinate_second_nonzero {G : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (hunit : ∀ p, ‖G p‖ = 1)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel G p)) (p : M) :
    ∃ v w : Base, realSecondForm (coordinateMap G p) v w (coordinateCenter p) ≠ 0 := by
  have hcoords : ∀ x, coordinateMap G p x ⬝ᵥ coordinateMap G p x = 1 := by
    intro x
    dsimp only [coordinateMap,Function.comp_apply]
    rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,hunit]
    norm_num
  have hdir : coordDeriv dx (coordinateMap G p) (coordinateCenter p) ≠ 0 := by
    intro hz
    change fderiv ℝ (coordinateMap G p) (coordinateCenter p) dx = 0 at hz
    have hi := coordinateMap_immersion_center hG p (hI p)
    have he : dx = (0 : Base) := hi (by simpa only [map_zero] using hz)
    simp [dx] at he
  have hnorm : 0 < coordDeriv dx (coordinateMap G p) (coordinateCenter p) ⬝ᵥ
      coordDeriv dx (coordinateMap G p) (coordinateCenter p) := by
    have hn : 0 ≤ coordDeriv dx (coordinateMap G p) (coordinateCenter p) ⬝ᵥ
        coordDeriv dx (coordinateMap G p) (coordinateCenter p) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    exact hn.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hdir)
  refine ⟨dx,dx,?_⟩
  intro hz
  have hh := sphere_realSecondForm_inward (coordinateDomain_open p)
    (coordinateMap_smoothOn hG p) hcoords (coordinateCenter_mem p) dx dx
  rw [hz,zero_dotProduct] at hh
  linarith
variable [T2Space M] [CompactSpace M]
theorem metricPhaseData_of_three_space_immersion
    (g : SmoothMetric M) {F : M → SphericalStart.ThreeSpace}
    (hF : ContMDiff planeModel 𝓘(ℝ,SphericalStart.ThreeSpace) ∞ F)
    (hI : ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,SphericalStart.ThreeSpace) F p)) :
    ∃ G : M → Space, ContMDiff planeModel spaceModel ∞ G ∧
      (∀ p, ‖G p‖ = 1) ∧
      (∀ p, Function.Injective (mfderiv planeModel spaceModel G p)) ∧
      Nonempty (MetricGoodPhaseData g G) := by
  let v : Space := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨G,hG,hu,hi⟩ := SphericalStart.spherical_immersion_of_three_space_immersion hv hF hI
  exact ⟨G,hG,hu,hi,MetricGoodPhaseData.nonempty g hG hi
    (spherical_coordinate_second_nonzero hG hu hi)⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Matrix Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame VelocityFrame
lemma constant_norm_radial_first {F : RField 4} {R : ℝ} {x : Base}
    (hF : DifferentiableAt ℝ F x) (hR : ∀ y, F y ⬝ᵥ F y = R) (v : Base) :
    F x ⬝ᵥ coordDeriv v F x = 0 := by
  have he : (fun y => F y ⬝ᵥ F y) = fun _ => R := funext hR
  have hd : coordDeriv v (fun y => F y ⬝ᵥ F y) x = 0 := by
    rw [he]
    simp [coordDeriv]
  rw [real_partial_dot hF hF,dotProduct_comm (coordDeriv v F x) (F x)] at hd
  linarith
lemma constant_norm_radial_second {F : RField 4} {U : Set Base} {R : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hR : ∀ y, F y ⬝ᵥ F y = R)
    {x : Base} (hx : x ∈ U) (v w : Base) :
    F x ⬝ᵥ coordDeriv v (coordDeriv w F) x =
      -(coordDeriv v F x ⬝ᵥ coordDeriv w F x) := by
  have hFx := (hF x hx).contDiffAt (hU.mem_nhds hx)
  have he : (fun y => F y ⬝ᵥ coordDeriv w F y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact constant_norm_radial_first
      (((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) hR w
  have hd : coordDeriv v (fun y => F y ⬝ᵥ coordDeriv w F y) x = 0 := by
    change fderiv ℝ _ x v = 0
    rw [he.fderiv_eq]
    simp
  rw [real_partial_dot (hFx.differentiableAt (by simp))
    ((contDiffAt_coordDeriv hFx w).differentiableAt (by simp))] at hd
  linarith
lemma constant_norm_secondForm_inward {F : RField 4} {U : Set Base} {R : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hR : ∀ y, F y ⬝ᵥ F y = R)
    {x : Base} (hx : x ∈ U) (v w : Base) :
    realSecondForm F v w x ⬝ᵥ (-F x) = coordDeriv v F x ⬝ᵥ coordDeriv w F x := by
  have hFx := ((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hX : coordDeriv dx F x ⬝ᵥ (-F x) = 0 := by
    rw [dotProduct_neg,dotProduct_comm,constant_norm_radial_first hFx hR,neg_zero]
  have hY : coordDeriv dy F x ⬝ᵥ (-F x) = 0 := by
    rw [dotProduct_neg,dotProduct_comm,constant_norm_radial_first hFx hR,neg_zero]
  unfold realSecondForm realNormalPart
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,hX,hY,mul_zero,sub_zero]
  rw [dotProduct_neg,dotProduct_comm,constant_norm_radial_second hU hF hR hx,neg_neg]
lemma positive_pairing_excludes_antipode {X n : Vec} (hp : 0 < X ⬝ᵥ n) :
    X ≠ 0 ∧ normalize X ≠ -n := by
  have hn : X ≠ 0 := by
    intro hz
    rw [hz,zero_dotProduct] at hp
    exact lt_irrefl _ hp
  refine ⟨hn,?_⟩
  intro he
  have hs := dot_normalize_self hn
  rw [he,dotProduct_neg] at hs
  linarith [Real.sqrt_nonneg (X ⬝ᵥ X)]
theorem constant_norm_boundary_geometry {F : RField 4} {U : Set Base} {R r : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hR : ∀ y, F y ⬝ᵥ F y = R)
    (hr : 0 < r) {x : Base} (hx : x ∈ U)
    (hI : Function.Injective (fderiv ℝ F x)) {v : Base} (hv : v ≠ 0) :
    0 < realSecondForm F v v x ⬝ᵥ (r⁻¹ • (-F x)) ∧
    realSecondForm F v v x ≠ 0 ∧
    normalize (realSecondForm F v v x) ≠ -(r⁻¹ • (-F x)) := by
  have hd : coordDeriv v F x ≠ 0 := by
    intro hz
    exact hv (hI (by simpa only [coordDeriv,map_zero] using hz))
  have hp : 0 < realSecondForm F v v x ⬝ᵥ (r⁻¹ • (-F x)) := by
    rw [dotProduct_smul,constant_norm_secondForm_inward hU hF hR hx]
    exact mul_pos (inv_pos.mpr hr) (dot_self_pos hd)
  exact ⟨hp,positive_pairing_excludes_antipode hp⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial SurfaceJetCoordinates RealModes SmallModes VelocityFrame NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c : PhaseBoundaryCurve B)
theorem spherical_second_positive {G : M → Space} {r : ℝ} (hr : 0 < r)
    (hunit : ∀ p, ‖G p‖ = 1) {g : SmoothMetric M}
    (hF : IsSmoothIsometricImmersion M g (r • G))
    {p : M} (hp : p ∈ c.carrier) :
    0 < c.second (r • G) p ⬝ᵥ spaceCoordinates (-G p) ∧
      c.second (r • G) p ≠ 0 ∧
      spaceCoordinates (-G p) ≠ -normalize (c.second (r • G) p) := by
  let H := surfacePhaseMap (c.index : M) c.phase (r • G)
  let x := c.coordinate p
  have hps : p ∈ (surfacePhaseChart (c.index : M) c.phase).source := c.source hp
  have hx : x ∈ (surfacePhaseChart (c.index : M) c.phase).target :=
    (surfacePhaseChart (c.index : M) c.phase).map_source hps
  have hback : (surfacePhaseChart (c.index : M) c.phase).symm x = p :=
    (surfacePhaseChart (c.index : M) c.phase).left_inv hps
  have hg := B.phaseRealChartMap_surface_germ c.index c.phase (r • G) hx
    (by rw [hback]; exact c.active p hp)
  have hHs : ContDiffOn ℝ ∞ H (surfacePhaseChart (c.index : M) c.phase).target := by
    apply ContMDiffOn.contDiffOn
    exact spaceCoordinates.contDiff.contMDiff.comp_contMDiffOn
      (hF.1.comp_contMDiffOn (surfacePhaseChart_symm_smooth (c.index : M) c.phase c.inverse_smooth))
  have hR : ∀ y, H y ⬝ᵥ H y = r^2 := by
    intro y
    simp only [H,surfacePhaseMap,Function.comp_apply,Pi.smul_apply,spaceCoordinates_dot]
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  have hD : gramDet (coordDeriv dx H x) (coordDeriv dy H x) ≠ 0 := by
    change gramDet (fderiv ℝ H x dx) (fderiv ℝ H x dy) ≠ 0
    rw [← hg.fderiv_eq]
    exact B.phase_gram_at_source c.index c.phase c.smooth c.inverse_smooth hF (c.source hp) (c.active p hp)
  have hh := constant_norm_boundary_geometry (surfacePhaseChart (c.index : M) c.phase).open_target
    hHs hR hr hx (injective_of_gramDet_ne_zero _ hD) (show (dy : SmallModes.Base) ≠ 0 by simp [dy])
  have hrad : r⁻¹ • (-H x) = spaceCoordinates (-G p) := by
    change r⁻¹ • (-spaceCoordinates ((r • G) ((surfacePhaseChart (c.index : M) c.phase).symm x))) = _
    rw [hback]
    simp only [Pi.smul_apply,map_smul,map_neg,smul_neg,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [hrad] at hh
  have hsec : c.second (r • G) p = realSecondForm H dy dy x :=
    (c.second_eq (r • G) hp).trans (realSecondForm_eventuallyEq hg dy dy).eq_of_nhds
  rw [hsec]
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hbad
  apply hh.2.2
  simp only [hbad,neg_neg]
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def coreThreshold : ℝ := 1 / ((Fintype.card A.centers : ℝ)+1)
public def weightCore (i : A.centers) : Set M := {p | A.coreThreshold ≤ (A.weight i p)^2}
public def coordinateCore (i : A.centers) : Set Base := (chart (i : M)) '' A.weightCore i
omit [CompactSpace M] in
lemma coreThreshold_pos : 0 < A.coreThreshold := by unfold coreThreshold; positivity
omit [CompactSpace M] in
lemma weightCore_nonzero (i : A.centers) {p : M} (hp : p ∈ A.weightCore i) :
    A.weight i p ≠ 0 := by
  intro hz
  have h := A.coreThreshold_pos
  change A.coreThreshold ≤ (A.weight i p)^2 at hp
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at hp
  exact (not_lt_of_ge hp) h
omit [CompactSpace M] in
lemma weightCore_source (i : A.centers) : A.weightCore i ⊆ (chart (i : M)).source :=
  fun _ hp => A.weight_support i (subset_tsupport _ (A.weightCore_nonzero i hp))
lemma weightCore_compact (i : A.centers) : IsCompact (A.weightCore i) :=
  (isClosed_le continuous_const ((A.weight_smooth i).continuous.pow 2)).isCompact
lemma coordinateCore_compact (i : A.centers) : IsCompact (A.coordinateCore i) :=
  (A.weightCore_compact i).image_of_continuousOn
    ((chart (i : M)).continuousOn.mono (A.weightCore_source i))
omit [CompactSpace M] in
lemma mem_some_weightCore (p : M) : ∃ i : A.centers, p ∈ A.weightCore i := by
  classical
  by_contra hn
  have hi (i : A.centers) : (A.weight i p)^2 ≤ A.coreThreshold :=
    le_of_lt (lt_of_not_ge (fun h => hn ⟨i,h⟩))
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset A.centers)) (fun i _ => hi i)
  rw [A.partition p] at hs
  have hcount : (∑ _i : A.centers, A.coreThreshold) =
      (Fintype.card A.centers : ℝ) / ((Fintype.card A.centers : ℝ)+1) := by
    simp [coreThreshold,div_eq_mul_inv]
  rw [hcount] at hs
  have hlt : (Fintype.card A.centers : ℝ) / ((Fintype.card A.centers : ℝ)+1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact (not_lt_of_ge hs) hlt
omit [CompactSpace M] in
lemma coordinateCore_target (i : A.centers) : A.coordinateCore i ⊆ (chart (i : M)).target := by
  rintro _ ⟨p,hp,rfl⟩
  exact (chart (i : M)).map_source (A.weightCore_source i hp)
omit [CompactSpace M] in
lemma coordinateCore_weight_nonzero (i : A.centers) {x : Base}
    (hx : x ∈ A.coordinateCore i) : A.weight i ((chart (i : M)).symm x) ≠ 0 := by
  obtain ⟨p,hp,rfl⟩ := hx
  rw [(chart (i : M)).left_inv (A.weightCore_source i hp)]
  exact A.weightCore_nonzero i hp
theorem immersion_C1_tolerance {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) 1 f)
    (hI : ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,V) f p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : M → V, ContMDiff planeModel 𝓘(ℝ,V) 1 g →
      A.C1Bound ε (g-f) → ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,V) g p) := by
  classical
  let w : A.centers → Base → ℝ := fun i => localizedWeight (i : M) (A.weight i)
  let l : A.centers → (M → V) → Base → V := fun i h => localize (i : M) (A.weight i) h
  have hw (i : A.centers) : ContDiff ℝ 1 (w i) :=
    (localizedWeight_smooth (i : M) (A.weight_smooth i) (A.weight_support i)).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
  have hl (i : A.centers) : ContDiff ℝ 1 (l i f) :=
    localize_C1 (i : M) (A.weight_smooth i) (A.weight_support i) hf
  have hdata (i : A.centers) : ∃ r D : ℝ, 0 < r ∧ 0 < D ∧
      (∀ x ∈ A.coordinateCore i, ‖w i x‖+‖fderiv ℝ (w i) x‖ ≤ D) ∧
      ∀ x ∈ A.coordinateCore i, ∀ H : Base →L[ℝ] V,
        ‖H-weightedJet (w i) (l i f) x‖ < r → Function.Injective H := by
    obtain ⟨r,hr,hrb⟩ := compact_injective_stability
      ((A.coordinateCore_compact i).image (continuous_weightedJet (hw i) (hl i)))
      (by
        rintro _ ⟨x,hx,rfl⟩
        exact (localized_weightedJet_injective_iff hf (i : M) (A.weight_smooth i)
          (A.weight_support i) (A.coordinateCore_target i hx)
          (A.coordinateCore_weight_nonzero i hx)).mpr (hI _))
    obtain ⟨C,hC⟩ := (A.coordinateCore_compact i).exists_bound_of_continuousOn
      (((hw i).continuous.norm.add ((hw i).continuous_fderiv one_ne_zero).norm).continuousOn)
    refine ⟨r,1+|C|,hr,by positivity,?_,?_⟩
    · intro x hx
      exact (le_abs_self _).trans ((hC x hx).trans (by linarith [le_abs_self C]))
    · intro x hx H hH
      exact hrb _ (mem_image_of_mem _ hx) H hH
  choose r D hr hD hDb hrb using hdata
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : A.centers, ε < r i / D i :=
    Filter.eventually_all.mpr (fun i => gt_mem_nhds (div_pos (hr i) (hD i)))
  obtain ⟨η,hη,hηb⟩ := Metric.eventually_nhds_iff.mp hev
  let ε := η/2
  have hε : 0 < ε := half_pos hη
  have hεi (i : A.centers) : ε < r i / D i :=
    hηb (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hε] using half_lt_self hη) i
  refine ⟨ε,hε,?_⟩
  intro g hg hb p
  obtain ⟨i,hi⟩ := A.mem_some_weightCore p
  let x := chart (i : M) p
  have hx : x ∈ A.coordinateCore i := mem_image_of_mem _ hi
  have hgl : ContDiff ℝ 1 (l i g) :=
    localize_C1 (i : M) (A.weight_smooth i) (A.weight_support i) hg
  have hclose : ‖weightedJet (w i) (l i g) x-weightedJet (w i) (l i f) x‖ < r i := by
    have he : weightedJet (w i) (localize (i : M) (A.weight i) (g-f)) x =
        weightedJet (w i) (l i g) x-weightedJet (w i) (l i f) x := by
      have hlsub : localize (i : M) (A.weight i) (g-f) = l i g-l i f := by
        funext y
        by_cases hy : y ∈ (chart (i : M)).target
        · simp only [l,localize,indicator_of_mem hy,Pi.sub_apply,smul_sub]
        · simp only [l,localize,indicator_of_notMem hy,Pi.sub_apply,sub_self]
      rw [hlsub]
      exact weightedJet_sub ((hl i).differentiable one_ne_zero x)
        (hgl.differentiable one_ne_zero x)
    rw [← he]
    calc
      _ ≤ (‖w i x‖+‖fderiv ℝ (w i) x‖)*ε := norm_weightedJet_le (hb i x).1 (hb i x).2
      _ ≤ D i*ε := mul_le_mul_of_nonneg_right (hDb i x hx) hε.le
      _ < r i := by simpa only [mul_comm] using (lt_div_iff₀ (hD i)).mp (hεi i)
  have hgi := (localized_weightedJet_injective_iff hg (i : M) (A.weight_smooth i)
    (A.weight_support i) (A.coordinateCore_target i hx)
    (A.coordinateCore_weight_nonzero i hx)).mp (hrb i x hx _ hclose)
  change Function.Injective (mfderiv planeModel 𝓘(ℝ,V) g
    ((chart (i : M)).symm (chart (i : M) p))) at hgi
  rw [(chart (i : M)).left_inv (A.weightCore_source i hi)] at hgi
  exact hgi
variable [CompleteSpace V]
include A in
theorem smooth_immersion_of_C1 {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) 1 f)
    (hI : ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,V) f p)) :
    ∃ g : M → V, ContMDiff planeModel 𝓘(ℝ,V) ∞ g ∧
      ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,V) g p) := by
  obtain ⟨ε,hε,hstable⟩ := immersion_C1_tolerance A hf hI
  obtain ⟨η,hη,happrox⟩ := A.smooth_C1_approximation hf hε
  obtain ⟨hs,hb⟩ := happrox (η/2) (half_pos hη) (half_lt_self hη)
  exact ⟨A.smooth 1 (η/2) f,hs,hstable _ (hs.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hb⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
theorem compact_injective_lower_bound {K : Set (Base →L[ℝ] Space)}
    (hK : IsCompact K) (hI : ∀ L ∈ K, Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ L ∈ K, ∀ H : Base →L[ℝ] Space, ‖H-L‖ ≤ c →
      ∀ v : Base, c*‖v‖ ≤ ‖H v‖ := by
  let S : Set ((Base →L[ℝ] Space) × Base) := K ×ˢ sphere 0 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hf : Continuous (fun z : (Base →L[ℝ] Space) × Base => ‖z.1 z.2‖) := by fun_prop
  have hp : ∀ z ∈ S, 0 < ‖z.1 z.2‖ := by
    rintro ⟨L,v⟩ ⟨hL,hv⟩
    apply norm_pos_iff.mpr
    intro hz
    have hv0 : v = 0 := hI L hL (hz.trans L.map_zero.symm)
    have hnorm : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hv
    rw [hv0,norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨μ,hμ,hbound⟩ := hS.exists_forall_le' hf.continuousOn hp
  have hbase (L : Base →L[ℝ] Space) (hL : L ∈ K) (v : Base) : μ*‖v‖ ≤ ‖L v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      exact inv_mul_cancel₀ hn.ne'
    have hh := hbound (L,u) ⟨hL,by simpa only [mem_sphere,dist_zero_right] using hu⟩
    change μ ≤ ‖L u‖ at hh
    rw [show L u = ‖v‖⁻¹ • L v from L.map_smul _ _] at hh
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] at hh
    exact (le_div_iff₀ hn).mp (by simpa only [div_eq_inv_mul] using hh)
  refine ⟨μ/2,half_pos hμ,?_⟩
  intro L hL H hHL v
  have hd : ‖(L-H) v‖ ≤ (μ/2)*‖v‖ := by
    exact ((L-H).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_sub_rev] using hHL) (norm_nonneg v))
  have he : L v = H v+(L-H) v := by simp
  have ht : ‖L v‖ ≤ ‖H v‖+‖(L-H) v‖ := by rw [he]; exact norm_add_le _ _
  have hb := hbase L hL v
  nlinarith
lemma linear_lower_bound_metric_comparison (L : Base →L[ℝ] Space)
    (B : Base →L[ℝ] Base →L[ℝ] ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hL : ∀ v, a*‖v‖ ≤ ‖L v‖) (hB : ‖B‖ ≤ b) (v : Base) :
    a^2/(b+1) * B v v ≤ ‖L v‖^2 := by
  have hBv : B v v ≤ b*‖v‖^2 := by
    calc
      B v v ≤ ‖B v v‖ := le_abs_self _
      _ ≤ ‖B‖*‖v‖*‖v‖ := B.le_opNorm₂ v v
      _ ≤ b*‖v‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg ‖v‖)]
  have hLv : a^2*‖v‖^2 ≤ ‖L v‖^2 := by
    have hh := hL v
    nlinarith [norm_nonneg (L v),mul_nonneg ha.le (norm_nonneg v)]
  have hdiv : 0 ≤ a^2/(b+1) := div_nonneg (sq_nonneg a) (by positivity)
  calc
    a^2/(b+1) * B v v ≤ a^2/(b+1)*(b*‖v‖^2) :=
      mul_le_mul_of_nonneg_left hBv hdiv
    _ = (a^2*(b*‖v‖^2))/(b+1) := by ring
    _ ≤ a^2*‖v‖^2 := by
      apply (div_le_iff₀ (by positivity : 0 < b+1)).2
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖v‖)]
    _ ≤ ‖L v‖^2 := hLv
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_coordinate_metric_lower_bound {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → A.WeightedBound 1 1 δ (G-F) →
      ∀ i : A.centers, ∀ x ∈ A.coordinateCore i, ∀ v : Base,
        c*‖v‖ ≤ ‖fderiv ℝ (A.vectorChartRead i G) x v‖ := by
  classical
  have hcore (i : A.centers) : A.coordinateCore i ⊆ (A.chartWeightCompact i : Set Base) := by
    rintro x ⟨p,hp,rfl⟩
    exact ⟨p,subset_tsupport _ (A.weightCore_nonzero i hp),rfl⟩
  have hdata (i : A.centers) : ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ A.coordinateCore i, ∀ H : Base →L[ℝ] Space,
        ‖H-fderiv ℝ (A.vectorChartRead i F) x‖ ≤ c → ∀ v, c*‖v‖ ≤ ‖H v‖ := by
    have hcont := ((A.vectorChartRead_smooth i hF).fderiv_right (m := ∞) (by simp)).continuous
    obtain ⟨c,hc,hbound⟩ := compact_injective_lower_bound
      ((A.coordinateCore_compact i).image hcont) (by
        rintro _ ⟨x,hx,rfl⟩
        rw [A.vectorChartRead_fderiv i hF (hcore i hx),
          fderiv_comp_chart_symm (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i : M) (A.coordinateCore_target i hx)]
        exact (hImm _).comp ((chart_mdifferentiable (i : M)).symm.mfderiv_injective
          (A.coordinateCore_target i hx)))
    exact ⟨c,hc,fun x hx => hbound _ (mem_image_of_mem _ hx)⟩
  choose c hc hb using hdata
  choose R hR hr using fun i : A.centers => A.vectorChartRead_bound (V := Space) i 1
  obtain ⟨δ,hδ,_,hδi⟩ := finite_positive_threshold (fun i => c i/(R i+1))
    (fun i => div_pos (hc i) (by have := hR i; positivity))
  obtain ⟨a,ha,_,hai⟩ := finite_positive_threshold c hc
  refine ⟨δ,a,hδ,ha,?_⟩
  intro G hG hclose i x hx v
  have hread := hr i (G-F) 1 δ zero_lt_one le_rfl hδ.le (hG.sub hF) hclose
  have hd := hread 1 le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hd
  have he : A.vectorChartRead i (G-F) = A.vectorChartRead i G-A.vectorChartRead i F := by
    funext y
    by_cases hy : y ∈ (chart (i : M)).target <;>
      simp [vectorChartRead,localize,hy,smul_sub]
  rw [he,fderiv_sub ((A.vectorChartRead_smooth i hG).differentiable (by simp) x)
    ((A.vectorChartRead_smooth i hF).differentiable (by simp) x)] at hd
  have hsize : R i*δ ≤ c i := by
    have hRi := hR i
    have he := (le_div_iff₀ (by positivity : 0 < R i+1)).mp (hδi i)
    nlinarith
  exact (mul_le_mul_of_nonneg_right (hai i) (norm_nonneg v)).trans
    (hb i x hx _ (hd.trans hsize) v)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma coordinateChart_differential (i : A.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source) :
    mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart (i : M)) p =
      planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (surfaceDifferential (chart (i : M)) p) := by
  have he : (coordinateChart (i : M) : M → SmallModes.Base) =
      planeCoordinateIsometry ∘ (chart (i : M)) := rfl
  have hleft : MDifferentiable 𝓘(ℝ,Base) 𝓘(ℝ,SmallModes.Base) planeCoordinateIsometry :=
    (planeCoordinateIsometry.contDiff (n := (∞ : ℕ∞ω))).contMDiff.mdifferentiable (by simp)
  have hh := mfderiv_comp p hleft.mdifferentiableAt
    ((chart_mdifferentiable (i : M)).mdifferentiableAt hp)
  rw [mfderiv_eq_fderiv] at hh
  have hd : fderiv ℝ planeCoordinateIsometry (chart (i : M) p) =
      planeCoordinateIsometry.toContinuousLinearEquiv.toContinuousLinearMap :=
    planeCoordinateIsometry.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hd] at hh
  rw [he]
  exact hh
theorem uniform_background_metric_lower_bound (g : SmoothMetric M) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → A.WeightedBound 1 1 δ (G-F) →
      ∀ (p : M) (v : TangentSpace planeModel p),
        c*g.inner p v v ≤ inducedForm G p v v := by
  obtain ⟨δ,a,hδ,ha,hlower⟩ := A.uniform_coordinate_metric_lower_bound hF hImm
  obtain ⟨T,B,_,_,_,hB,_,hbound,_⟩ := A.metric_plane_read_bounds g
  refine ⟨δ,a^2/(4*B+1),hδ,div_pos (sq_pos_of_pos ha) (by positivity),?_⟩
  intro G hG hclose p v
  obtain ⟨i,hi⟩ := A.mem_some_weightCore p
  have hp : p ∈ tsupport (A.weight i) := subset_tsupport _ (A.weightCore_nonzero i hi)
  let u := surfaceDifferential (chart (i : M)) p v
  have hmetric : g.inner p v v ≤ (4*B)*‖u‖^2 := by
    have hcoord : p ∈ (coordinateChart (i : M)).source := by
      simpa only [coordinateChart_source,chart_source] using A.weight_support i hp
    rw [← coordinateMetric_pullback_chart g (i : M) hcoord v v,
      ← A.tensorPlaneRead_metric_on_weight g i hp,A.coordinateChart_differential i (A.weight_support i hp)]
    change PhaseMean.evaluate _ (planeCoordinateIsometry u) (planeCoordinateIsometry u) ≤ _
    calc
      _ ≤ ‖PhaseMean.evaluate _ (planeCoordinateIsometry u) (planeCoordinateIsometry u)‖ := le_abs_self _
      _ ≤ 4*‖A.tensorPlaneRead i g.inner (planeCoordinateIsometry (chart (i : M) p))‖*
          ‖planeCoordinateIsometry u‖*‖planeCoordinateIsometry u‖ := PhaseMean.norm_evaluate_le _ _ _
      _ ≤ (4*B)*‖u‖^2 := by
        rw [planeCoordinateIsometry.norm_map]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hbound i (planeCoordinateIsometry (chart (i : M) p))))
          (sq_nonneg ‖u‖)]
  have hL := hlower G hG hclose i (chart (i : M) p) (mem_image_of_mem _ hi) u
  have he : fderiv ℝ (A.vectorChartRead i G) (chart (i : M) p) u =
      surfaceDifferential G p v := by
    rw [A.vectorChartRead_differential i hG hp]
    rfl
  rw [he] at hL
  have hsq : a^2*‖u‖^2 ≤ ‖surfaceDifferential G p v‖^2 := by
    nlinarith [mul_nonneg ha.le (norm_nonneg u),norm_nonneg (surfaceDifferential G p v)]
  have hc : 0 ≤ a^2/(4*B+1) := by positivity
  have hcomp : a^2/(4*B+1)*g.inner p v v ≤ a^2*‖u‖^2 := by
    calc
      _ ≤ a^2/(4*B+1)*((4*B)*‖u‖^2) := mul_le_mul_of_nonneg_left hmetric hc
      _ = (a^2*((4*B)*‖u‖^2))/(4*B+1) := by ring
      _ ≤ a^2*‖u‖^2 := by
        apply (div_le_iff₀ (by positivity : 0 < 4*B+1)).2
        nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖u‖)]
  exact hcomp.trans (by simpa only [inducedForm,real_inner_self_eq_norm_sq] using hsq)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_induced_metric_upper_bound (g : SmoothMetric M) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F : M → Space, ContMDiff planeModel spaceModel ∞ F →
      A.WeightedBound 1 1 C F → ∀ (p : M) (v : TangentSpace planeModel p),
        inducedForm F p v v ≤ D*g.inner p v v := by
  classical
  obtain ⟨T,B,hT,hpos,hdet,_,hmem,_,_⟩ := A.metric_plane_read_bounds g
  obtain ⟨c,hc,hcoercive⟩ := PhaseMean.compact_positive_tensor_lower_bound hT (by
    intro H hH
    exact (tensor_positive_iff H).mpr ⟨hpos H hH,hdet H hH⟩)
  choose R hR hread using fun i : A.centers => A.vectorChartRead_bound (V := Space) i 1
  let R0 : ℝ := ∑ i : A.centers, R i
  have hR0 : 0 ≤ R0 := Finset.sum_nonneg (fun i _ => hR i)
  let D := (R0*C)^2/c
  have hD : 0 ≤ D := div_nonneg (sq_nonneg _) hc.le
  refine ⟨D,hD,?_⟩
  intro F hF hb p v
  obtain ⟨i,hi⟩ := A.mem_some_weightCore p
  have hp : p ∈ tsupport (A.weight i) := subset_tsupport _ (A.weightCore_nonzero i hi)
  let u := surfaceDifferential (chart (i : M)) p v
  have hlower : c*‖u‖^2 ≤ g.inner p v v := by
    have hm := hcoercive (A.tensorPlaneRead i g.inner
      (planeCoordinateIsometry (chart (i : M) p)))
      (hmem i _ ⟨chart (i : M) p,⟨p,hp,rfl⟩,rfl⟩) (planeCoordinateIsometry u)
    have hs : p ∈ (coordinateChart (i : M)).source := by
      simpa only [coordinateChart_source,chart_source] using A.weight_support i hp
    rw [A.tensorPlaneRead_metric_on_weight g i hp] at hm
    have he := coordinateMetric_pullback_chart g (i : M) hs v v
    rw [A.coordinateChart_differential i (A.weight_support i hp)] at he
    change PhaseMean.evaluate _ (planeCoordinateIsometry u) (planeCoordinateIsometry u) = _ at he
    rw [he,planeCoordinateIsometry.norm_map] at hm
    exact hm
  have hdr := hread i F 1 C zero_lt_one le_rfl hC hF hb
  have hdn := hdr 1 le_rfl (chart (i : M) p) (mem_univ _)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hdn
  have hRi : R i ≤ R0 := Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)
  have hdiff : ‖surfaceDifferential F p v‖ ≤ (R0*C)*‖u‖ := by
    rw [A.vectorChartRead_differential i hF hp]
    change ‖fderiv ℝ (A.vectorChartRead i F) (chart (i : M) p) u‖ ≤ _
    exact ((fderiv ℝ (A.vectorChartRead i F) (chart (i : M) p)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hdn.trans (mul_le_mul_of_nonneg_right hRi hC)) (norm_nonneg u))
  have hsq : ‖surfaceDifferential F p v‖^2 ≤ (R0*C)^2*‖u‖^2 := by
    nlinarith [norm_nonneg (surfaceDifferential F p v),mul_nonneg (mul_nonneg hR0 hC) (norm_nonneg u)]
  calc
    inducedForm F p v v = ‖surfaceDifferential F p v‖^2 := real_inner_self_eq_norm_sq _
    _ ≤ (R0*C)^2*‖u‖^2 := hsq
    _ = D*(c*‖u‖^2) := by dsimp [D]; field_simp
    _ ≤ D*g.inner p v v := mul_le_mul_of_nonneg_left hlower hD
theorem uniform_initial_short_scale (g : SmoothMetric M) {C : ℝ} (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : M → Space, ContMDiff planeModel spaceModel ∞ F →
      A.WeightedBound 1 1 C F → ∀ (p : M) (v : TangentSpace planeModel p),
        inducedForm (r • F) p v v ≤ (1/2 : ℝ)*g.inner p v v := by
  obtain ⟨D,hD,hbound⟩ := A.uniform_induced_metric_upper_bound g hC
  let r := Real.sqrt (1/(2*(D+1)))
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = 1/(2*(D+1)) := Real.sq_sqrt (by positivity)
  have hsmall : r^2*D ≤ (1/2 : ℝ) := by
    rw [hr2,div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by positivity : 0 < 2*(D+1))).2
    nlinarith
  refine ⟨r,hr,?_⟩
  intro F hF hb p v
  have he := congrArg (fun T : ∀ p : M, CovariantTwoTensor p => T p v v)
    (inducedTensor_const_smul hF r)
  change inducedForm (r • F) p v v = r^2*inducedForm F p v v at he
  rw [he]
  have hg : 0 ≤ g.inner p v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos p v hv).le
  exact (mul_le_mul_of_nonneg_left (hbound F hF hb p v) (sq_nonneg r)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hg)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma weightedBound_uniform_norm {f : M → Space} {C : ℝ}
    (hb : A.WeightedBound 1 0 C f) (p : M) :
    ‖f p‖ ≤ (Fintype.card A.centers : ℝ)*C := by
  have hpiece (i : A.centers) : ‖(A.weight i p)^2 • f p‖ ≤ C := by
    by_cases hp : p ∈ (chart (i : M)).source
    · have hh := (hb i).norm_le (mem_univ (chart (i : M) p))
      rw [localize_chart (i : M) (A.weight i) f hp] at hh
      exact hh
    · have hz : A.weight i p = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hp (A.weight_support i h))
      have hC : 0 ≤ C := (norm_nonneg _).trans ((hb i).norm_le (mem_univ 0))
      simpa [hz] using hC
  have he : f p = ∑ i : A.centers, (A.weight i p)^2 • f p := by
    rw [← Finset.sum_smul,A.partition,one_smul]
  rw [he]
  calc
    _ ≤ ∑ i : A.centers, ‖(A.weight i p)^2 • f p‖ := norm_sum_le _ _
    _ ≤ ∑ _i : A.centers, C := Finset.sum_le_sum (fun i _ => hpiece i)
    _ = (Fintype.card A.centers : ℝ)*C := by simp
lemma weightedBound_C1 {f : M → Space} {C : ℝ}
    (hb : A.WeightedBound 1 1 C f) : A.C1Bound C f := by
  intro i x
  refine ⟨(hb i).norm_le (mem_univ x),?_⟩
  have hh := hb i 1 le_rfl x (mem_univ x)
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using hh
variable [CompactSpace M]
theorem weighted_immersion_tolerance {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 1 ε (G-F) →
      ∀ p, Function.Injective (mfderiv planeModel spaceModel G p) := by
  obtain ⟨ε,hε,hs⟩ := A.immersion_C1_tolerance (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hI
  exact ⟨ε,hε,fun G hG hb => hs G (hG.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (A.weightedBound_C1 hb)⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric
open scoped ContDiff
namespace ClosedSurfaceR4.SphericalJets
open WeightedEstimates
public abbrev SafeFirstJet := Space × (JetPolynomial.Base →L[ℝ] Space)
public def safeNormalizeFirstJet (J : SafeFirstJet) : SafeFirstJet :=
  (safeRadialNormalize J.1,(fderiv ℝ safeRadialNormalize J.1).comp J.2)
lemma safeNormalizeFirstJet_continuous : Continuous safeNormalizeFirstJet := by
  exact (safeRadialNormalize_smooth.continuous.comp continuous_fst).prodMk
    (((safeRadialNormalize_smooth.fderiv_right (m := ∞) (by simp)).continuous.comp
      continuous_fst).clm_comp continuous_snd)
theorem safe_normalization_first_jet_stability (C : ℝ) (_hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (x y : Space) (L A : JetPolynomial.Base →L[ℝ] Space),
      ‖x‖ ≤ C → ‖L‖ ≤ C → ‖y-x‖ ≤ δ → ‖A-L‖ ≤ δ →
      ‖safeRadialNormalize y-safeRadialNormalize x‖ ≤ ε ∧
        ‖(fderiv ℝ safeRadialNormalize y).comp A-
          (fderiv ℝ safeRadialNormalize x).comp L‖ ≤ ε := by
  have hu := (isCompact_closedBall (0 : SafeFirstJet) (C+1)).uniformContinuousOn_of_continuous
    safeNormalizeFirstJet_continuous.continuousOn
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 (d/2),lt_min zero_lt_one (half_pos hd),min_le_left _ _,?_⟩
  intro x y L A hx hL hy hA
  let J : SafeFirstJet := (x,L)
  let H : SafeFirstJet := (y,A)
  have hJ : ‖J‖ ≤ C := max_le hx hL
  have hHJ : ‖H-J‖ ≤ min 1 (d/2) := max_le hy hA
  have hH : ‖H‖ ≤ C+1 := by
    calc
      ‖H‖ ≤ ‖H-J‖+‖J‖ := norm_le_norm_sub_add H J
      _ ≤ C+1 := by linarith [min_le_left (1 : ℝ) (d/2)]
  have hdist : dist H J < d := by
    rw [dist_eq_norm]
    exact hHJ.trans_lt ((min_le_right (1 : ℝ) (d/2)).trans_lt (half_lt_self hd))
  have hh := hclose H (by simpa only [mem_closedBall,dist_zero_right] using hH)
    J (by simpa only [mem_closedBall,dist_zero_right] using hJ.trans (by linarith : C ≤ C+1)) hdist
  rw [dist_eq_norm] at hh
  exact ⟨(norm_fst_le _).trans hh.le,(norm_snd_le _).trans hh.le⟩
theorem safe_normalization_C1_stability (f : JetPolynomial.Base → Space)
    (hf : ContDiff ℝ ∞ f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 1 C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : JetPolynomial.Base → Space,
      ContDiff ℝ ∞ q → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 1 δ q →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 1 ε (fun x => safeRadialNormalize (f x+q x)-safeRadialNormalize (f x)) := by
  obtain ⟨δ,hδ,_,hd⟩ := safe_normalization_first_jet_stability C hC hε
  refine ⟨δ,hδ,?_⟩
  intro q hq hqb
  have hpoint (x : JetPolynomial.Base) :
      ‖safeRadialNormalize (f x+q x)-safeRadialNormalize (f x)‖ ≤ ε ∧
      ‖fderiv ℝ (fun x => safeRadialNormalize (f x+q x)-safeRadialNormalize (f x)) x‖ ≤ ε := by
    have hf₁ := hb 1 le_rfl x (mem_univ x)
    have hq₁ := hqb 1 le_rfl x (mem_univ x)
    simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hf₁ hq₁
    have hh := hd (f x) (f x+q x) (fderiv ℝ f x) (fderiv ℝ (f+q) x)
      (hb.norm_le (mem_univ x)) hf₁ (by simpa using hqb.norm_le (mem_univ x)) (by
        rw [fderiv_add (hf.differentiable (by simp) x) (hq.differentiable (by simp) x)]
        simpa using hq₁)
    refine ⟨hh.1,?_⟩
    have hs : HasFDerivAt (fun y => f y+q y) (fderiv ℝ f x+fderiv ℝ q x) x :=
      (hf.differentiable (by simp) x).hasFDerivAt.add
        (hq.differentiable (by simp) x).hasFDerivAt
    have hg := ((safeRadialNormalize_smooth.differentiable (by simp) (f x+q x)).hasFDerivAt.comp x hs).sub
      ((safeRadialNormalize_smooth.differentiable (by simp) (f x)).hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt)
    have hdf : fderiv ℝ (fun y => safeRadialNormalize (f y+q y)-safeRadialNormalize (f y)) x =
        (fderiv ℝ safeRadialNormalize (f x+q x)).comp (fderiv ℝ f x+fderiv ℝ q x)-
          (fderiv ℝ safeRadialNormalize (f x)).comp (fderiv ℝ f x) := hg.fderiv
    rw [hdf]
    have hs' : fderiv ℝ (f+q) x = fderiv ℝ f x+fderiv ℝ q x := hs.fderiv
    rw [hs'] at hh
    exact hh.2
  intro j hj x hx
  interval_cases j
  · simpa using (hpoint x).1
  · simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using (hpoint x).2
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma normalized_difference_localization (i : A.centers) (F Q : M → Space)
    (hF : ∀ p, ‖F p‖ = 1) (hH : ∀ p, (1/2 : ℝ) ≤ ‖F p+Q p‖) :
    localize (i : M) (A.weight i) (radialNormalize ∘ (F+Q)-F) =
      fun x => (A.chartWeight i x)^2 •
        (safeRadialNormalize (A.vectorChartRead i F x+A.vectorChartRead i Q x)-
          safeRadialNormalize (A.vectorChartRead i F x)) := by
  have he : radialNormalize ∘ F = F := by
    funext p
    simp [Function.comp_apply,radialNormalize,hF p]
  have heF := A.normalized_localization_eq i F (fun p => by rw [hF]; norm_num)
  rw [he] at heF
  have heH := A.normalized_localization_eq i (F+Q) hH
  have heR : A.vectorChartRead i (F+Q) = A.vectorChartRead i F+A.vectorChartRead i Q :=
    localize_add _ _ _ _
  have hs : localize (i : M) (A.weight i) (radialNormalize ∘ (F+Q)-F) =
      localize (i : M) (A.weight i) (radialNormalize ∘ (F+Q)) - localize (i : M) (A.weight i) F := by
    funext x
    by_cases hx : x ∈ (chart (i : M)).target <;> simp [localize,hx,smul_sub]
  rw [hs,heH,heF,heR]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,smul_sub]
omit [CompactSpace M] in
lemma weighted_perturbation_annulus {F Q : M → Space} (hF : ∀ p, ‖F p‖ = 1)
    {δ : ℝ} (hδ : (Fintype.card A.centers : ℝ)*δ ≤ 1/2)
    (hb : A.WeightedBound 1 1 δ Q) : ∀ p, (1/2 : ℝ) ≤ ‖F p+Q p‖ := by
  intro p
  have h0 : A.WeightedBound 1 0 δ Q := fun i => (hb i).mono_order (by omega)
  have hn := (A.weightedBound_uniform_norm h0 p).trans hδ
  have he : F p = (F p+Q p)-Q p := by abel
  have ht := norm_sub_le (F p+Q p) (Q p)
  rw [← he,hF] at ht
  linarith
theorem radial_normalization_C1_stability {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : M → Space, ContMDiff planeModel spaceModel ∞ Q →
      A.WeightedBound 1 1 δ Q →
      (∀ p, (1/2 : ℝ) ≤ ‖F p+Q p‖) ∧
      A.WeightedBound 1 1 ε (radialNormalize ∘ (F+Q)-F) := by
  classical
  have hlocal (i : A.centers) : ∃ δ : ℝ, 0 < δ ∧ ∀ Q : M → Space,
      ContMDiff planeModel spaceModel ∞ Q → A.WeightedBound 1 1 δ Q →
      (∀ p, (1/2 : ℝ) ≤ ‖F p+Q p‖) →
      WeightedEstimates.WeightedBound univ 1 1 ε
        (localize (i : M) (A.weight i) (radialNormalize ∘ (F+Q)-F)) := by
    obtain ⟨W,hW,hw⟩ := compact_smooth_bound ((A.chartWeight_smooth i).pow 2)
      (A.chartWeight_square_compact i) 1
    obtain ⟨C,hC,hCbound⟩ := compact_smooth_bound (A.vectorChartRead_smooth i hF)
      (localize_compact (i : M) (A.outer_support i) F) 1
    obtain ⟨η,hη,hstab⟩ := safe_normalization_C1_stability (A.vectorChartRead i F)
      (A.vectorChartRead_smooth i hF) C hC hCbound
      (div_pos hε (by positivity : 0 < 2*(W+1)))
    obtain ⟨R,hR,hr⟩ := A.vectorChartRead_bound (V := Space) i 1
    refine ⟨η/(R+1),div_pos hη (by positivity),?_⟩
    intro Q hQ hb hnorm
    have hread : WeightedEstimates.WeightedBound univ 1 1 η (A.vectorChartRead i Q) := by
      apply (hr Q 1 (η/(R+1)) zero_lt_one le_rfl (by positivity) hQ hb).mono_const
      have : R*(η/(R+1)) ≤ (R+1)*(η/(R+1)) := by gcongr; linarith
      have he : (R+1)*(η/(R+1)) = η := by field_simp
      rwa [he] at this
    have hc := hstab (A.vectorChartRead i Q) (A.vectorChartRead_smooth i hQ) hread
    rw [A.normalized_difference_localization i F Q hunit hnorm]
    apply (hw.smul_real uniqueDiffOn_univ zero_le_one hW (by positivity)
      ((A.chartWeight_smooth i).pow 2).contDiffOn
      ((safeRadialNormalize_smooth.comp ((A.vectorChartRead_smooth i hF).add
        (A.vectorChartRead_smooth i hQ))).sub
        (safeRadialNormalize_smooth.comp (A.vectorChartRead_smooth i hF))).contDiffOn hc).mono_const
    have he : 2*W*(ε/(2*(W+1))) ≤ 2*(W+1)*(ε/(2*(W+1))) := by gcongr; linarith
    simpa only [pow_one,mul_div_cancel₀ ε (by positivity : 2*(W+1) ≠ 0)] using he
  choose d hd hdb using hlocal
  obtain ⟨δ₁,hδ₁,_,hδ₁i⟩ := finite_positive_threshold d hd
  let δ := min (1/(2*((Fintype.card A.centers : ℝ)+1))) δ₁
  have hδ : 0 < δ := lt_min (by positivity) hδ₁
  have hδi (i : A.centers) : δ ≤ d i := (min_le_right _ _).trans (hδ₁i i)
  refine ⟨δ,hδ,?_⟩
  intro Q hQ hb
  have hnorm : ∀ p, (1/2 : ℝ) ≤ ‖F p+Q p‖ := by
    apply A.weighted_perturbation_annulus hunit _ hb
    have hδ0 : δ ≤ 1/(2*((Fintype.card A.centers : ℝ)+1)) := min_le_left _ _
    have hh := (le_div_iff₀ (by positivity : 0 < 2*((Fintype.card A.centers : ℝ)+1))).mp hδ0
    have hn : 0 ≤ (Fintype.card A.centers : ℝ) := by positivity
    nlinarith
  exact ⟨hnorm,fun i => hdb i Q hQ (fun j => (hb j).mono_const (hδi i)) hnorm⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
theorem finite_point_chart_balls {M : Type*} [TopologicalSpace M] [T2Space M]
    (P : Finset M) (e : P → OpenPartialHomeomorph M Plane)
    (he : ∀ p, (p : M) ∈ (e p).source) (U : P → Set M)
    (hU : ∀ p, IsOpen (U p)) (hpU : ∀ p, (p : M) ∈ U p)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : P → ℝ, (∀ p, 0 < r p ∧ r p < η ∧
      closedBall (e p p) (r p) ⊆ (e p).target ∩ (e p).symm ⁻¹' U p) ∧
      Pairwise (fun p q => Disjoint ((e p).symm '' closedBall (e p p) (r p))
        ((e q).symm '' closedBall (e q q) (r q))) := by
  classical
  obtain ⟨V,hV,hdisj⟩ := P.finite_toSet.t2_separation
  have hex (p : P) : ∃ r : ℝ, 0 < r ∧ r < η ∧
      closedBall (e p p) r ⊆ (e p).target ∩ (e p).symm ⁻¹' (U p ∩ V p) := by
    have ho := (e p).isOpen_inter_preimage_symm ((hU p).inter (hV p).2)
    have hp : e p p ∈ (e p).target ∩ (e p).symm ⁻¹' (U p ∩ V p) := by
      refine ⟨(e p).map_source (he p),?_⟩
      change (e p).symm (e p p) ∈ U p ∩ V p
      rw [(e p).left_inv (he p)]
      exact ⟨hpU p,(hV p).1⟩
    obtain ⟨r,hr,hrsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
    refine ⟨min r (η/2),lt_min hr (half_pos hη),?_,?_⟩
    · exact (min_le_right r (η/2)).trans_lt (half_lt_self hη)
    · exact (closedBall_subset_closedBall (min_le_left r (η/2))).trans hrsub
  choose r hr hrη hrsub using hex
  refine ⟨r,fun p => ⟨hr p,hrη p,?_⟩,?_⟩
  · intro x hx
    exact ⟨(hrsub p hx).1,(hrsub p hx).2.1⟩
  · intro p q hpq
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,heq⟩
    have hpV := (hrsub p hy).2.2
    have hqV := (hrsub q hz).2.2
    exact Set.disjoint_left.mp (hdisj p.property q.property
      (fun hpq' => hpq (Subtype.ext hpq'))) hpV (heq ▸ hqV)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def euclideanRestore (p : M) (χ : M → ℝ) (h : Plane → Space) : M → Space :=
  restore p χ (h ∘ (EuclideanSpace.equiv (Fin 2) ℝ).symm)
lemma euclideanRestore_eq (p : M) (χ : M → ℝ) (h : Plane → Space) :
    euclideanRestore p χ h = (chartAt Plane p).source.indicator
      (fun x => χ x • h (chartAt Plane p x)) := by
  funext x
  by_cases hx : x ∈ (chartAt Plane p).source
  · simp [euclideanRestore,restore,chart,hx]
  · simp [euclideanRestore,restore,chart,hx]
lemma euclideanRestore_smooth [IsManifold planeModel ∞ M] (p : M) {χ : M → ℝ}
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ (chartAt Plane p).source) {h : Plane → Space}
    (hh : ContDiff ℝ ∞ h) : ContMDiff planeModel spaceModel ∞ (euclideanRestore p χ h) := by
  exact restore_smooth p hχ (by simpa only [chart_source] using hχs)
    (hh.comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff)
lemma euclideanRestore_tsupport [T2Space M] (p : M) (χ : M → ℝ) {h : Plane → Space}
    {K : Set Plane} (hK : IsCompact K) (hKt : K ⊆ (chartAt Plane p).target)
    (hs : tsupport h ⊆ K) :
    tsupport (euclideanRestore p χ h) ⊆ (chartAt Plane p).symm '' K := by
  have hclosed : IsClosed ((chartAt Plane p).symm '' K) :=
    (hK.image_of_continuousOn ((chartAt Plane p).continuousOn_symm.mono hKt)).isClosed
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hn
  rw [euclideanRestore_eq] at hx
  by_cases hxs : x ∈ (chartAt Plane p).source
  · have hh : h (chartAt Plane p x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hn ⟨chartAt Plane p x,hs hmem,(chartAt Plane p).left_inv hxs⟩
    exact hx (by simp [indicator_of_mem hxs,hh])
  · exact hx (indicator_of_notMem hxs _)
lemma euclideanRestore_chart_germ (p : M) (χ : M → ℝ) (h : Plane → Space)
    {x : Plane} (hx : x ∈ (chartAt Plane p).target)
    (hχ : (fun y => χ ((chartAt Plane p).symm y)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ))) :
    (fun y => euclideanRestore p χ h ((chartAt Plane p).symm y)) =ᶠ[𝓝 x] h := by
  filter_upwards [(chartAt Plane p).open_target.mem_nhds hx,hχ] with y hy hχy
  rw [euclideanRestore_eq,indicator_of_mem ((chartAt Plane p).map_target hy),
    hχy,one_smul,(chartAt Plane p).right_inv hy]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def euclideanChartRead (i : A.centers) (F : M → Space) : Plane → Space :=
  A.vectorChartRead i F ∘ EuclideanSpace.equiv (Fin 2) ℝ
lemma euclideanChartRead_smooth (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ContDiff ℝ ∞ (A.euclideanChartRead i F) :=
  (A.vectorChartRead_smooth i hF).comp (EuclideanSpace.equiv (Fin 2) ℝ).contDiff
omit [CompactSpace M] in
lemma euclideanChartRead_eq (i : A.centers) (F : M → Space) :
    A.euclideanChartRead i F = (chartAt Plane (i : M)).target.indicator
      (fun x => (A.outer i ((chartAt Plane (i : M)).symm x))^2 •
        F ((chartAt Plane (i : M)).symm x)) := by
  funext x
  by_cases hx : x ∈ (chartAt Plane (i : M)).target
  · simp [euclideanChartRead,vectorChartRead,localize,chart,hx]
    rfl
  · simp [euclideanChartRead,vectorChartRead,localize,chart,hx]
omit [CompactSpace M] in
lemma outer_one_chart_germ (i : A.centers) {p : M} (hp : A.weight i p ≠ 0) :
    (fun y => A.outer i ((chartAt Plane (i : M)).symm y)) =ᶠ[𝓝 (chartAt Plane (i : M) p)]
      (fun _ => (1 : ℝ)) := by
  have hps : p ∈ (chartAt Plane (i : M)).source := by
    simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hpt := (chartAt Plane (i : M)).map_source hps
  have hc : ContinuousAt (fun y => A.weight i ((chartAt Plane (i : M)).symm y))
      (chartAt Plane (i : M) p) :=
    (A.weight_smooth i).continuous.continuousAt.comp
      (((chartAt Plane (i : M)).continuousOn_symm _ hpt).continuousAt
        ((chartAt Plane (i : M)).open_target.mem_nhds hpt))
  have hn : ∀ᶠ y in 𝓝 (chartAt Plane (i : M) p),
      A.weight i ((chartAt Plane (i : M)).symm y) ≠ 0 :=
    hc.eventually_ne (by simpa only [(chartAt Plane (i : M)).left_inv hps] using hp)
  exact hn.mono fun y hy => A.outer_one i _ (subset_tsupport _ hy)
omit [CompactSpace M] in
lemma euclideanChartRead_germ (i : A.centers) (F : M → Space) {p : M}
    (hp : A.weight i p ≠ 0) :
    A.euclideanChartRead i F =ᶠ[𝓝 (chartAt Plane (i : M) p)]
      F ∘ (chartAt Plane (i : M)).symm := by
  have hps : p ∈ (chartAt Plane (i : M)).source := by
    simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
  filter_upwards [(chartAt Plane (i : M)).open_target.mem_nhds
    ((chartAt Plane (i : M)).map_source hps),A.outer_one_chart_germ i hp] with y hy ho
  rw [A.euclideanChartRead_eq,indicator_of_mem hy,ho,one_pow,one_smul]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
public def quadraticCorrection (B : Plane →L[ℝ] Plane →L[ℝ] Space) (p x : Plane) : Space :=
  (- (1 / 2 : ℝ)) • B (x-p) (x-p)
lemma quadraticCorrection_smooth (B : Plane →L[ℝ] Plane →L[ℝ] Space) (p : Plane) :
    ContDiff ℝ ∞ (quadraticCorrection B p) := by
  unfold quadraticCorrection
  exact ((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
    (contDiff_id.sub contDiff_const)).const_smul _
lemma quadraticCorrection_fderiv (B : Plane →L[ℝ] Plane →L[ℝ] Space)
    (hB : ∀ v w, B v w = B w v) (p x : Plane) :
    fderiv ℝ (quadraticCorrection B p) x = - B (x-p) := by
  have hd := (B.hasFDerivAt_of_bilinear ((hasFDerivAt_id x).sub_const p)
    ((hasFDerivAt_id x).sub_const p)).const_smul (- (1 / 2 : ℝ))
  change HasFDerivAt (quadraticCorrection B p) _ x at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (- (1/2 : ℝ)) • (B (x-p) v + B v (x-p)) = -(B (x-p) v)
  rw [hB v (x-p)]
  module
lemma quadraticCorrection_second (B : Plane →L[ℝ] Plane →L[ℝ] Space)
    (hB : ∀ v w, B v w = B w v) (p x v w : Plane) :
    fderiv ℝ (fderiv ℝ (quadraticCorrection B p)) x v w = - B v w := by
  have he : fderiv ℝ (quadraticCorrection B p) = fun x => -B (x-p) :=
    funext (quadraticCorrection_fderiv B hB p)
  rw [he]
  have hd := (B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).neg
  change HasFDerivAt (fun x => -B (x-p)) _ x at hd
  rw [hd.fderiv]
  simp
public def cutoffQuadratic (B : Plane →L[ℝ] Plane →L[ℝ] Space) (p : Plane)
    (χ : ContDiffBump p) (x : Plane) : Space := χ x • quadraticCorrection B p x
lemma cutoffQuadratic_smooth (B : Plane →L[ℝ] Plane →L[ℝ] Space) (p : Plane)
    (χ : ContDiffBump p) : ContDiff ℝ ∞ (cutoffQuadratic B p χ) :=
  χ.contDiff.smul (quadraticCorrection_smooth B p)
lemma cutoffQuadratic_germ (B : Plane →L[ℝ] Plane →L[ℝ] Space) (p : Plane)
    (χ : ContDiffBump p) : cutoffQuadratic B p χ =ᶠ[𝓝 p] quadraticCorrection B p := by
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [cutoffQuadratic, hx]
lemma cutoffQuadratic_jets (B : Plane →L[ℝ] Plane →L[ℝ] Space)
    (hB : ∀ v w, B v w = B w v) (p : Plane) (χ : ContDiffBump p) :
    cutoffQuadratic B p χ p = 0 ∧ fderiv ℝ (cutoffQuadratic B p χ) p = 0 ∧
      ∀ v w, fderiv ℝ (fderiv ℝ (cutoffQuadratic B p χ)) p v w = -B v w := by
  have he := cutoffQuadratic_germ B p χ
  refine ⟨?_, ?_, ?_⟩
  · simp [cutoffQuadratic,quadraticCorrection]
  · rw [he.fderiv_eq,quadraticCorrection_fderiv B hB]
    simp
  · intro v w
    rw [he.fderiv.fderiv_eq,quadraticCorrection_second B hB]
lemma cutoffQuadratic_tsupport (B : Plane →L[ℝ] Plane →L[ℝ] Space)
    (p : Plane) (χ : ContDiffBump p) :
    tsupport (cutoffQuadratic B p χ) ⊆ closedBall p χ.rOut := by
  rw [← χ.tsupport_eq]
  change tsupport (fun x => χ x • quadraticCorrection B p x) ⊆ tsupport χ
  exact tsupport_smul_subset_left χ (quadraticCorrection B p)
lemma cutoffQuadratic_compact (B : Plane →L[ℝ] Plane →L[ℝ] Space)
    (p : Plane) (χ : ContDiffBump p) : HasCompactSupport (cutoffQuadratic B p χ) :=
  χ.hasCompactSupport.smul_right
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
public def sphericalSecondFormCLM (F : Plane → Space) (p : Plane) :
    Plane →L[ℝ] Plane →L[ℝ] Space :=
  (ContinuousLinearMap.compL ℝ Plane Space Space (normalSpace F p).starProjection).comp
      (fderiv ℝ (fderiv ℝ F) p) +
    ((ContinuousLinearMap.smulRightL ℝ Plane Space).flip (F p)).comp
      (((innerSL ℝ).restrictScalars ℝ).bilinearComp (fderiv ℝ F p) (fderiv ℝ F p))
lemma sphericalSecondFormCLM_apply (F : Plane → Space) (p v w : Plane) :
    sphericalSecondFormCLM F p v w = sphericalSecondForm F p v w := rfl
lemma sphericalSecondForm_symmetric {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (p v w : Plane) : sphericalSecondForm F p v w = sphericalSecondForm F p w v := by
  unfold sphericalSecondForm secondForm
  rw [hF.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w,real_inner_comm]
lemma sphericalSecondForm_mem {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (p v w : Plane) :
    sphericalSecondForm F p v w ∈ normalSpace F p := by
  apply Submodule.add_mem
  · exact Submodule.starProjection_apply_mem _ _
  · apply Submodule.smul_mem
    simpa using (normalSpace F p).neg_mem (inward_normal_mem hF hunit p)
lemma secondDerivative_add {F Q : Plane → Space}
    (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q) (p v w : Plane) :
    fderiv ℝ (fderiv ℝ (F+Q)) p v w =
      fderiv ℝ (fderiv ℝ F) p v w + fderiv ℝ (fderiv ℝ Q) p v w := by
  have he : fderiv ℝ (F+Q) = fderiv ℝ F + fderiv ℝ Q := by
    funext x
    exact fderiv_add (hF.differentiable (by simp) x) (hQ.differentiable (by simp) x)
  rw [he, fderiv_add
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)
    ((hQ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)]
  rfl
theorem spherical_point_flattening {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (p : Plane) (χ : ContDiffBump p) :
    let Q := cutoffQuadratic (sphericalSecondFormCLM F p) p χ
    let G := radialNormalize ∘ (F+Q)
    G p = F p ∧ fderiv ℝ G p = fderiv ℝ F p ∧
      ∀ v w, sphericalSecondForm G p v w = 0 := by
  dsimp only
  let B := sphericalSecondFormCLM F p
  let Q := cutoffQuadratic B p χ
  let H := F+Q
  let G := radialNormalize ∘ H
  have hB : ∀ v w, B v w = B w v := by
    intro v w
    change sphericalSecondForm F p v w = sphericalSecondForm F p w v
    exact sphericalSecondForm_symmetric hF p v w
  have hQ := cutoffQuadratic_smooth B p χ
  obtain ⟨hq0,hq1,hq2⟩ := cutoffQuadratic_jets B hB p χ
  change Q p = 0 at hq0
  change fderiv ℝ Q p = 0 at hq1
  change ∀ v w, fderiv ℝ (fderiv ℝ Q) p v w = -B v w at hq2
  have hH : ContDiff ℝ ∞ H := hF.add hQ
  have hH0 : H p = F p := by change F p + Q p = F p; rw [hq0,add_zero]
  have hH1 : fderiv ℝ H p = fderiv ℝ F p := by
    rw [show H = F+Q from rfl, fderiv_add (hF.differentiable (by simp) p)
      (hQ.differentiable (by simp) p), hq1, add_zero]
  have hn : F p ≠ 0 := by intro hz; simpa [hz] using hunit p
  have hG0 : G p = F p := by simp [G,Function.comp_apply,hH0,radialNormalize,hunit]
  have hG1 : fderiv ℝ G p = fderiv ℝ F p := by
    ext v
    rw [show G = radialNormalize ∘ H from rfl,
      fderiv_comp p ((radialNormalize_smoothAt (by rw [hH0]; exact hn)).differentiableAt
        (by simp)) (hH.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply,hH0,hH1,
      radialNormalize_fderiv_unit (hunit p),radial_first hF hunit,zero_smul,sub_zero]
  have hN : normalSpace G p = normalSpace F p := by unfold normalSpace; rw [hG1]
  have hrad : radialNormalize ∘ F = F := by
    funext x
    simp [radialNormalize,Function.comp_apply,hunit]
  have hG2 (v w : Plane) : fderiv ℝ (fderiv ℝ G) p v w =
      fderiv ℝ (fderiv ℝ F) p v w - sphericalSecondForm F p v w := by
    have hd := radialNormalize_second_jet_difference hF hH p v w (hunit p) hH0 hH1
    rw [hrad,secondDerivative_add hF hQ,hq2] at hd
    change _ - _ = _ - inner ℝ (F p) _ • F p at hd
    have ho : inner ℝ (F p) (sphericalSecondForm F p v w) = 0 := by
      rw [real_inner_comm]
      exact sphericalSecondForm_radial_orthogonal hF hunit p v w
    change fderiv ℝ (fderiv ℝ G) p v w - _ = _ at hd
    change _ = (_ + -sphericalSecondForm F p v w - _) -
      inner ℝ (F p) (_ + -sphericalSecondForm F p v w - _) • F p at hd
    have hc : fderiv ℝ (fderiv ℝ F) p v w + -sphericalSecondForm F p v w -
        fderiv ℝ (fderiv ℝ F) p v w = -sphericalSecondForm F p v w := by abel
    rw [hc,inner_neg_right,ho,neg_zero,zero_smul,sub_zero] at hd
    exact sub_eq_iff_eq_add.mp hd |>.trans (by abel)
  refine ⟨hG0,hG1,?_⟩
  intro v w
  change sphericalSecondForm G p v w = 0
  change (normalSpace G p).starProjection (fderiv ℝ (fderiv ℝ G) p v w) +
    inner ℝ (fderiv ℝ G p v) (fderiv ℝ G p w) • G p = 0
  simp only [hN,hG2,map_sub,hG1,hG0]
  rw [Submodule.starProjection_eq_self_iff.mpr (sphericalSecondForm_mem hF hunit p v w)]
  change secondForm F p v w - sphericalSecondForm F p v w + _ = 0
  unfold sphericalSecondForm
  abel
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.SphericalJets
lemma norm_sphericalSecondFormCLM_le (F : Plane → Space) (p : Plane) :
    ‖sphericalSecondFormCLM F p‖ ≤ ‖fderiv ℝ (fderiv ℝ F) p‖ +
      ‖fderiv ℝ F p‖^2 * ‖F p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v w
  rw [sphericalSecondFormCLM_apply,sphericalSecondForm]
  calc
    _ ≤ ‖secondForm F p v w‖ +
        ‖inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) • F p‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ F) p v w‖ +
        (‖fderiv ℝ F p v‖ * ‖fderiv ℝ F p w‖) * ‖F p‖ := by
      apply add_le_add
      · exact (normalSpace F p).norm_starProjection_apply_le _
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ ‖fderiv ℝ (fderiv ℝ F) p‖ * ‖v‖ * ‖w‖ +
        ((‖fderiv ℝ F p‖ * ‖v‖) * (‖fderiv ℝ F p‖ * ‖w‖)) * ‖F p‖ := by
      apply add_le_add
      · exact ContinuousLinearMap.le_opNorm₂ _ _ _
      · gcongr
        · exact (fderiv ℝ F p).le_opNorm v
        · exact (fderiv ℝ F p).le_opNorm w
    _ = (‖fderiv ℝ (fderiv ℝ F) p‖ + ‖fderiv ℝ F p‖^2 * ‖F p‖) * ‖v‖ * ‖w‖ := by ring
lemma norm_sphericalSecondFormCLM_of_bounds {F : Plane → Space} {p : Plane}
    {C₁ C₂ : ℝ} (h₁ : ‖fderiv ℝ F p‖ ≤ C₁) (h₂ : ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C₂)
    (hp : ‖F p‖ = 1) : ‖sphericalSecondFormCLM F p‖ ≤ C₂+C₁^2 := by
  apply (norm_sphericalSecondFormCLM_le F p).trans
  rw [hp,mul_one]
  gcongr
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma euclideanChartRead_compact (i : A.centers) (F : M → Space) :
    HasCompactSupport (A.euclideanChartRead i F) :=
  (localize_compact (i : M) (A.outer_support i) F).comp_homeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
theorem uniform_spherical_correction_tensor {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : A.centers) (p : M), A.weight i p ≠ 0 →
      ‖sphericalSecondFormCLM (A.euclideanChartRead i F) (chartAt Plane (i : M) p)‖ ≤ K := by
  classical
  have hb (i : A.centers) : ∃ K : ℝ, 0 ≤ K ∧ ∀ p : M, A.weight i p ≠ 0 →
      ‖sphericalSecondFormCLM (A.euclideanChartRead i F) (chartAt Plane (i : M) p)‖ ≤ K := by
    let f := A.euclideanChartRead i F
    have hf := A.euclideanChartRead_smooth i hF
    have hc := A.euclideanChartRead_compact i F
    have hd := hf.fderiv_right (m := ∞) (by simp)
    have hdd := hd.fderiv_right (m := ∞) (by simp)
    obtain ⟨C₁,h₁⟩ := hd.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
    obtain ⟨C₂,h₂⟩ := hdd.continuous.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
    have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁ 0)
    have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h₂ 0)
    refine ⟨C₂+C₁^2,by positivity,?_⟩
    intro p hp
    apply norm_sphericalSecondFormCLM_of_bounds (h₁ _) (h₂ _)
    have he := (A.euclideanChartRead_germ i F hp).eq_of_nhds
    have hps : p ∈ (chartAt Plane (i : M)).source := by
      simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
    simp only [Function.comp_apply,(chartAt Plane (i : M)).left_inv hps] at he
    exact (congrArg norm he).trans (hunit p)
  choose K hK hb using hb
  refine ⟨∑ i, K i,Finset.sum_nonneg (fun i _ => hK i),?_⟩
  intro i p hp
  exact (hb i p hp).trans (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
local instance linearNormed : NormedAddCommGroup (Plane →L[ℝ] Space) := inferInstance
local instance linearSpace : NormedSpace ℝ (Plane →L[ℝ] Space) := inferInstance
public abbrev SecondTensor := Plane →L[ℝ] Plane →L[ℝ] Space
local instance evalNormed : NormedAddCommGroup ((Plane →L[ℝ] Space) →L[ℝ] Space) := inferInstance
local instance evalSpace : NormedSpace ℝ ((Plane →L[ℝ] Space) →L[ℝ] Space) := inferInstance
local instance evTensorNormed : NormedAddCommGroup (SecondTensor →L[ℝ] (Plane →L[ℝ] Space)) := inferInstance
local instance evTensorSpace : NormedSpace ℝ (SecondTensor →L[ℝ] (Plane →L[ℝ] Space)) := inferInstance
local instance tensorNormed : NormedAddCommGroup SecondTensor := inferInstance
local instance tensorSpace : NormedSpace ℝ SecondTensor := inferInstance
local instance operatorNormed : NormedAddCommGroup (SecondTensor →L[ℝ] Space) := inferInstance
local instance operatorSpace : NormedSpace ℝ (SecondTensor →L[ℝ] Space) := inferInstance
public def unitJetCutoff : ContDiffBump (0 : Plane) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩
public def quadraticCutoffOperator (x : Plane) : SecondTensor →L[ℝ] Space :=
  ((- (1/2 : ℝ)) * unitJetCutoff x) •
    ((ContinuousLinearMap.apply ℝ Space x).comp
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Space) x))
lemma quadraticCutoffOperator_apply (x : Plane) (B : SecondTensor) :
    quadraticCutoffOperator x B = cutoffQuadratic B 0 unitJetCutoff x := by
  simp [quadraticCutoffOperator,cutoffQuadratic,quadraticCorrection,smul_smul,mul_comm]
lemma quadraticCutoffOperator_smooth : ContDiff ℝ ∞ quadraticCutoffOperator := by
  let ev₁ : Plane →L[ℝ] ((Plane →L[ℝ] Space) →L[ℝ] Space) := ContinuousLinearMap.apply ℝ Space
  have h₁ : ContDiff ℝ ∞ (fun x : Plane =>
      (ContinuousLinearMap.apply ℝ Space x : (Plane →L[ℝ] Space) →L[ℝ] Space)) := by
    exact ev₁.contDiff
  let ev₂ : Plane →L[ℝ] (SecondTensor →L[ℝ] (Plane →L[ℝ] Space)) :=
    ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Space)
  have h₂ : ContDiff ℝ ∞ (fun x : Plane =>
      (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Space) x : SecondTensor →L[ℝ] (Plane →L[ℝ] Space))) := by
    exact ev₂.contDiff
  exact (contDiff_const.mul unitJetCutoff.contDiff).smul (h₁.clm_comp h₂)
lemma quadraticCutoffOperator_compact : HasCompactSupport quadraticCutoffOperator := by
  apply unitJetCutoff.hasCompactSupport.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support,not_not] at hx ⊢
  simp [quadraticCutoffOperator,hx]
theorem uniform_quadratic_cutoff_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : SecondTensor, ∀ j ≤ 2, ∀ x : Plane,
      ‖iteratedFDeriv ℝ j (cutoffQuadratic B 0 unitJetCutoff) x‖ ≤ C*‖B‖ := by
  have hb_ex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane,
      ‖iteratedFDeriv ℝ j quadraticCutoffOperator x‖ ≤ C := fun j => by
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ j quadraticCutoffOperator x‖) :=
      (quadraticCutoffOperator_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M, hM⟩ := quadraticCutoffOperator_compact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport quadraticCutoffOperator
    · have hm := hM x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j quadraticCutoffOperator x = 0 := by
        have he := (notMem_tsupport_iff_eventuallyEq.mp hx).iteratedFDeriv ℝ j
        exact he.eq_of_nhds.trans (by simp [iteratedFDeriv_zero])
      rw [hzero, norm_zero]; exact le_max_right _ _
  choose Cj hCj hbj using hb_ex
  have ⟨C, hC, hb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ 2, ∀ x : Plane,
      ‖iteratedFDeriv ℝ j quadraticCutoffOperator x‖ ≤ C :=
    ⟨∑ j ∈ Finset.range 3, Cj j, Finset.sum_nonneg (fun j _ => hCj j), fun j hj x =>
      (hbj j x).trans (Finset.single_le_sum (fun k _ => hCj k) (Finset.mem_range.mpr (by omega)))⟩
  refine ⟨C,hC,?_⟩
  intro B j hj x
  have he : cutoffQuadratic B 0 unitJetCutoff = fun y => quadraticCutoffOperator y B := by
    funext y
    exact (quadraticCutoffOperator_apply y B).symm
  rw [he]
  calc
    _ ≤ ‖B‖*‖iteratedFDeriv ℝ j quadraticCutoffOperator x‖ :=
      norm_iteratedFDeriv_clm_apply_const quadraticCutoffOperator_smooth.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ ≤ ‖B‖*C := mul_le_mul_of_nonneg_left (hb j hj x) (norm_nonneg _)
    _ = C*‖B‖ := mul_comm _ _
public def scaledQuadraticCutoff (B : SecondTensor) (p : Plane) (r : ℝ) (x : Plane) : Space :=
  r^2 • cutoffQuadratic B 0 unitJetCutoff (r⁻¹ • (x-p))
lemma scaledQuadraticCutoff_smooth (B : SecondTensor) (p : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (scaledQuadraticCutoff B p r) :=
  ((cutoffQuadratic_smooth B 0 unitJetCutoff).comp
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).const_smul (r^2)
lemma scaledQuadraticCutoff_germ (B : SecondTensor) (p : Plane) {r : ℝ} (hr : 0 < r) :
    scaledQuadraticCutoff B p r =ᶠ[𝓝 p] quadraticCorrection B p := by
  have hc : Continuous (fun x : Plane => r⁻¹ • (x-p)) := by fun_prop
  have ht : Tendsto (fun x : Plane => r⁻¹ • (x-p)) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,smul_zero] using hc.continuousAt.tendsto (x := p)
  have he := (cutoffQuadratic_germ B 0 unitJetCutoff).comp_tendsto ht
  filter_upwards [he] with x hx
  simp only [Function.comp_apply] at hx
  unfold scaledQuadraticCutoff
  rw [hx]
  simp only [quadraticCorrection,sub_zero,map_smul,smul_apply,smul_smul]
  congr 1
  field_simp [hr.ne']
lemma scaledQuadraticCutoff_tsupport (B : SecondTensor) (p : Plane) {r : ℝ} (hr : 0 < r) :
    tsupport (scaledQuadraticCutoff B p r) ⊆ closedBall p r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hball
  have hn : r ≤ ‖x-p‖ := (not_le.mp (by simpa only [mem_closedBall_iff_norm] using hball)).le
  have hd : 1 ≤ dist (r⁻¹ • (x-p)) 0 := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_inv_mul] using (one_le_div hr).mpr hn
  have hz := unitJetCutoff.zero_of_le_dist hd
  simp [scaledQuadraticCutoff,cutoffQuadratic,hz] at hx
lemma scaledQuadraticCutoff_norm_deriv (B : SecondTensor) (p : Plane) {r : ℝ}
    (hr : 0 < r) (j : ℕ) (x : Plane) :
    r^j * ‖iteratedFDeriv ℝ j (scaledQuadraticCutoff B p r) x‖ =
      r^2 * ‖iteratedFDeriv ℝ j (cutoffQuadratic B 0 unitJetCutoff)
        (r⁻¹ • (x-p))‖ := by
  have hs := cutoffQuadratic_smooth B 0 unitJetCutoff
  have hc : ContDiff ℝ ∞ (fun x : Plane =>
      cutoffQuadratic B 0 unitJetCutoff (r⁻¹ • (x-p))) :=
    hs.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  unfold scaledQuadraticCutoff
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rw [iteratedFDeriv_comp_sub (f := fun y => cutoffQuadratic B 0 unitJetCutoff (r⁻¹ • y)) j p x]
  rw [congrFun (iteratedFDeriv_comp_const_smul r⁻¹ (hs.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top))) (x-p)]
  rw [norm_smul,norm_smul]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),abs_pow,abs_inv,abs_of_pos hr,
    inv_pow]
  field_simp [hr.ne']
theorem uniform_scaled_quadratic_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : SecondTensor) (p : Plane) (r : ℝ), 0 < r → ∀ j ≤ 2, ∀ x : Plane,
      r^j * ‖iteratedFDeriv ℝ j (scaledQuadraticCutoff B p r) x‖ ≤ C*‖B‖*r^2 := by
  obtain ⟨C,hC,hb⟩ := uniform_quadratic_cutoff_bound
  refine ⟨C,hC,?_⟩
  intro B p r hr j hj x
  rw [scaledQuadraticCutoff_norm_deriv B p hr]
  nlinarith [hb B j hj (r⁻¹ • (x-p))]
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.SphericalJets
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem disjoint_sum_jet_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q : ι → E → V) (hq : ∀ i ∈ s, ContDiff ℝ ∞ (q i))
    (hdisj : (↑s : Set ι).Pairwise fun i j => Disjoint (tsupport (q i)) (tsupport (q j)))
    {C : ℝ} (hC : 0 ≤ C) (j : ℕ)
    (hb : ∀ i ∈ s, ∀ x, ‖iteratedFDeriv ℝ j (q i) x‖ ≤ C) (x : E) :
    ‖iteratedFDeriv ℝ j (fun x => ∑ i ∈ s, q i x) x‖ ≤ C := by
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((hq i hi).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  have hz (i : ι) (hx : x ∉ tsupport (q i)) : iteratedFDeriv ℝ j (q i) x = 0 := by
    by_contra hn
    exact hx (tsupport_iteratedFDeriv_subset j (subset_closure hn))
  by_cases hex : ∃ i ∈ s, x ∈ tsupport (q i)
  · obtain ⟨i,hi,hxi⟩ := hex
    have hzero : ∀ k ∈ s, k ≠ i → iteratedFDeriv ℝ j (q k) x = 0 := by
      intro k hk hki
      apply hz k
      exact fun hxk => Set.disjoint_left.mp (hdisj hk hi hki) hxk hxi
    rw [Finset.sum_eq_single i hzero (by simp [hi])]
    exact hb i hi x
  · have hzero : ∀ i ∈ s, iteratedFDeriv ℝ j (q i) x = 0 := by
      intro i hi
      exact hz i (fun hxi => hex ⟨i,hi,hxi⟩)
    rw [Finset.sum_eq_zero hzero,norm_zero]
    exact hC
theorem disjoint_sum_weighted_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q : ι → E → V) (hq : ∀ i ∈ s, ContDiff ℝ ∞ (q i))
    (hdisj : (↑s : Set ι).Pairwise fun i j => Disjoint (tsupport (q i)) (tsupport (q j)))
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (hb : ∀ i ∈ s, WeightedEstimates.WeightedBound univ 1 m C (q i)) :
    WeightedEstimates.WeightedBound univ 1 m C (fun x => ∑ i ∈ s, q i x) := by
  intro j hj x hx
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  apply disjoint_sum_jet_bound s q hq hdisj hC j
  intro i hi y
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hb i hi j hj y (mem_univ y)
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem disjoint_weighted_sum_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q : ι → M → Space) (hq : ∀ i ∈ s, ContMDiff planeModel spaceModel ∞ (q i))
    (hdisj : (↑s : Set ι).Pairwise fun i j => Disjoint (tsupport (q i)) (tsupport (q j)))
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (hb : ∀ i ∈ s, A.WeightedBound 1 m C (q i)) :
    A.WeightedBound 1 m C (∑ i ∈ s, q i) := by
  intro a
  rw [localize_sum]
  have hloc : (↑s : Set ι).Pairwise fun i j =>
      Disjoint (tsupport (localize (a : M) (A.weight a) (q i)))
        (tsupport (localize (a : M) (A.weight a) (q j))) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨p,⟨hp,hpi⟩,hpx⟩ := localize_tsupport_inter (a : M) (A.weight_support a) (q i) hxi
    obtain ⟨r,⟨hr,hrj⟩,hrx⟩ := localize_tsupport_inter (a : M) (A.weight_support a) (q j) hxj
    have hpr : p = r := (chart (a : M)).injOn (A.weight_support a hp)
      (A.weight_support a hr) (hpx.trans hrx.symm)
    exact Set.disjoint_left.mp (hdisj hi hj hij) hpi (hpr.symm ▸ hrj)
  exact SphericalJets.disjoint_sum_weighted_bound s
    (fun i => localize (a : M) (A.weight a) (q i))
    (fun i hi => localize_smooth (a : M) (A.weight_smooth a) (A.weight_support a) (hq i hi))
    hloc hC (fun i hi => hb i hi a)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
lemma radial_first_of_germ {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {p : Plane} (hunit : ∀ᶠ x in 𝓝 p, ‖F x‖ = 1) (v : Plane) :
    inner ℝ (F p) (fderiv ℝ F p v) = 0 := by
  have he : (fun y => inner ℝ (F y) (F y)) =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
    filter_upwards [hunit] with y hy
    rw [real_inner_self_eq_norm_sq,hy]
    norm_num
  have hh := congrArg (fun A : Plane →L[ℝ] ℝ => A v) he.fderiv_eq
  rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) p)
    (hF.differentiable (by simp) p)] at hh
  simp only [fderiv_const_apply,zero_apply,real_inner_comm (F p)] at hh
  linarith
lemma radial_second_of_germ {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {p : Plane} (hunit : ∀ᶠ x in 𝓝 p, ‖F x‖ = 1) (v w : Plane) :
    inner ℝ (F p) (fderiv ℝ (fderiv ℝ F) p v w) =
      -inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) := by
  have he : (fun y => inner ℝ (F y) (fderiv ℝ F y w)) =ᶠ[𝓝 p]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_eventually_nhds.mpr hunit] with y hy
    exact radial_first_of_germ hF hy w
  have hh := congrArg (fun A : Plane →L[ℝ] ℝ => A v) he.fderiv_eq
  have hD := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) p)
    (hD.clm_apply (differentiableAt_const w)),derivative_apply hF] at hh
  simp only [fderiv_const_apply,zero_apply] at hh
  linarith
lemma radial_normal_mem_of_germ {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {p : Plane} (hunit : ∀ᶠ x in 𝓝 p, ‖F x‖ = 1) :
    F p ∈ normalSpace F p := by
  rw [normalSpace,Submodule.mem_orthogonal]
  rintro _ ⟨v,rfl⟩
  change inner ℝ (fderiv ℝ F p v) (F p) = 0
  rw [real_inner_comm]
  exact radial_first_of_germ hF hunit v
lemma sphericalSecondForm_mem_of_germ {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {p : Plane} (hunit : ∀ᶠ x in 𝓝 p, ‖F x‖ = 1) (v w : Plane) :
    sphericalSecondForm F p v w ∈ normalSpace F p := by
  exact Submodule.add_mem _ (Submodule.starProjection_apply_mem _ _)
    (Submodule.smul_mem _ _ (radial_normal_mem_of_germ hF hunit))
lemma sphericalSecondForm_radial_orthogonal_of_germ {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) {p : Plane} (hunit : ∀ᶠ x in 𝓝 p, ‖F x‖ = 1)
    (v w : Plane) : inner ℝ (sphericalSecondForm F p v w) (F p) = 0 := by
  have hp : ‖F p‖ = 1 := Filter.EventuallyEq.eq_of_nhds hunit
  have hnorm : inner ℝ (F p) (F p) = 1 := by rw [real_inner_self_eq_norm_sq,hp]; norm_num
  rw [sphericalSecondForm,inner_add_left,real_inner_smul_left,hnorm,mul_one,
    secondForm,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (radial_normal_mem_of_germ hF hunit),
    real_inner_comm,radial_second_of_germ hF hunit]
  exact neg_add_cancel _
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
theorem normalized_spherical_flattening {F Q : Plane → Space}
    (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q) {p : Plane}
    (hunit : ∀ᶠ x in 𝓝 p, ‖F x‖ = 1)
    (hq0 : Q p = 0) (hq1 : fderiv ℝ Q p = 0)
    (hq2 : ∀ v w, fderiv ℝ (fderiv ℝ Q) p v w = -sphericalSecondForm F p v w) :
    let G := radialNormalize ∘ (F+Q)
    G p = F p ∧ fderiv ℝ G p = fderiv ℝ F p ∧
      ∀ v w, sphericalSecondForm G p v w = 0 := by
  let H := F+Q
  let G := radialNormalize ∘ H
  have hp : ‖F p‖ = 1 := Filter.EventuallyEq.eq_of_nhds hunit
  have hH : ContDiff ℝ ∞ H := hF.add hQ
  have hH0 : H p = F p := by change F p + Q p = F p; rw [hq0,add_zero]
  have hH1 : fderiv ℝ H p = fderiv ℝ F p := by
    rw [show H = F+Q from rfl, fderiv_add (hF.differentiable (by simp) p)
      (hQ.differentiable (by simp) p),hq1,add_zero]
  have hn : F p ≠ 0 := by intro hz; simp [hz] at hp
  have hG0 : G p = F p := by simp [G,Function.comp_apply,hH0,radialNormalize,hp]
  have hG1 : fderiv ℝ G p = fderiv ℝ F p := by
    apply ContinuousLinearMap.ext
    intro v
    rw [show G = radialNormalize ∘ H from rfl,
      fderiv_comp p ((radialNormalize_smoothAt (by rw [hH0]; exact hn)).differentiableAt
        (by simp)) (hH.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply,hH0,hH1,
      radialNormalize_fderiv_unit hp,radial_first_of_germ hF hunit,zero_smul,sub_zero]
  have hN : normalSpace G p = normalSpace F p := by unfold normalSpace; rw [hG1]
  have hrad : radialNormalize ∘ F =ᶠ[𝓝 p] F := by
    filter_upwards [hunit] with x hx
    simp [radialNormalize,Function.comp_apply,hx]
  have hG2 (v w : Plane) : fderiv ℝ (fderiv ℝ G) p v w =
      fderiv ℝ (fderiv ℝ F) p v w - sphericalSecondForm F p v w := by
    have hd := radialNormalize_second_jet_difference hF hH p v w hp hH0 hH1
    rw [hrad.fderiv.fderiv_eq,secondDerivative_add hF hQ,hq2] at hd
    have hc : fderiv ℝ (fderiv ℝ F) p v w + -sphericalSecondForm F p v w -
        fderiv ℝ (fderiv ℝ F) p v w = -sphericalSecondForm F p v w := by abel
    have ho : inner ℝ (F p) (sphericalSecondForm F p v w) = 0 := by
      rw [real_inner_comm]
      exact sphericalSecondForm_radial_orthogonal_of_germ hF hunit v w
    rw [hc,inner_neg_right,ho,neg_zero,zero_smul,sub_zero] at hd
    exact sub_eq_iff_eq_add.mp hd |>.trans (by abel)
  refine ⟨hG0,hG1,?_⟩
  intro v w
  change (normalSpace G p).starProjection (fderiv ℝ (fderiv ℝ G) p v w) +
    inner ℝ (fderiv ℝ G p v) (fderiv ℝ G p w) • G p = 0
  simp only [hN,hG2,map_sub,hG1,hG0]
  rw [Submodule.starProjection_eq_self_iff.mpr (sphericalSecondForm_mem_of_germ hF hunit v w)]
  change secondForm F p v w - sphericalSecondForm F p v w + _ = 0
  unfold sphericalSecondForm
  abel
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.SphericalJets
lemma finite_sum_germ_of_disjoint_supports {E V ι : Type*}
    [TopologicalSpace E] [AddCommMonoid V] [DecidableEq ι]
    (s : Finset ι) (q : ι → E → V) (K : ι → Set E)
    (hs : ∀ i ∈ s, tsupport (q i) ⊆ K i)
    (hdisj : (↑s : Set ι).Pairwise fun i j => Disjoint (K i) (K j))
    {i : ι} (hi : i ∈ s) {p : E} (hp : p ∈ K i) :
    (fun x => ∑ j ∈ s, q j x) =ᶠ[𝓝 p] q i := by
  have he : ∀ᶠ x in 𝓝 p, ∀ j ∈ s, j ≠ i → q j x = 0 := by
    apply (eventually_all_finset s).mpr
    intro j hj
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hji)
    · have hnot : p ∉ tsupport (q j) := by
        intro hq
        exact Set.disjoint_left.mp (hdisj hj hi hji) (hs j hj hq) hp
      exact (notMem_tsupport_iff_eventuallyEq.mp hnot).mono (fun _ hx _ => hx)
  filter_upwards [he] with x hx
  exact Finset.sum_eq_single i (fun j hj hji => hx j hj hji) (by simp [hi])
lemma scaledQuadraticCutoff_jets (B : SecondTensor) (hB : ∀ v w, B v w = B w v)
    (p : Plane) {r : ℝ} (hr : 0 < r) :
    scaledQuadraticCutoff B p r p = 0 ∧
      fderiv ℝ (scaledQuadraticCutoff B p r) p = 0 ∧
      ∀ v w, fderiv ℝ (fderiv ℝ (scaledQuadraticCutoff B p r)) p v w = -B v w := by
  have he := scaledQuadraticCutoff_germ B p hr
  refine ⟨?_,?_,?_⟩
  · rw [he.eq_of_nhds]
    simp [quadraticCorrection]
  · rw [he.fderiv_eq,quadraticCorrection_fderiv B hB]
    simp
  · intro v w
    rw [he.fderiv.fderiv_eq,quadraticCorrection_second B hB]
theorem finite_quadratic_flattening_jets (P : Finset Plane) (F : Plane → Space)
    (hF : ContDiff ℝ ∞ F) (hunit : ∀ p : P, ∀ᶠ x in 𝓝 (p : Plane), ‖F x‖ = 1)
    (r : P → ℝ) (hr : ∀ p, 0 < r p)
    (hdisj : Pairwise fun p q : P => Disjoint (closedBall (p : Plane) (r p))
      (closedBall (q : Plane) (r q))) :
    let Q := fun x => ∑ p : P, scaledQuadraticCutoff (sphericalSecondFormCLM F p) p (r p) x
    let G := radialNormalize ∘ (F+Q)
    ContDiff ℝ ∞ Q ∧ ∀ p : P, G p = F p ∧ fderiv ℝ G p = fderiv ℝ F p ∧
      ∀ v w, sphericalSecondForm G p v w = 0 := by
  classical
  let q (p : P) := scaledQuadraticCutoff (sphericalSecondFormCLM F p) p (r p)
  let Q := fun x => ∑ p : P, q p x
  have hQ : ContDiff ℝ ∞ Q := ContDiff.sum fun p _ => scaledQuadraticCutoff_smooth _ _ _
  refine ⟨hQ,?_⟩
  intro p
  have he : Q =ᶠ[𝓝 (p : Plane)] q p :=
    finite_sum_germ_of_disjoint_supports Finset.univ q
      (fun p => closedBall (p : Plane) (r p))
      (fun p _ => scaledQuadraticCutoff_tsupport _ _ (hr p))
      (fun p _ q _ hpq => hdisj hpq) (Finset.mem_univ p)
      (mem_closedBall_self (hr p).le)
  obtain ⟨hq0,hq1,hq2⟩ := scaledQuadraticCutoff_jets (sphericalSecondFormCLM F p)
    (fun v w => sphericalSecondForm_symmetric hF p v w) p (hr p)
  apply normalized_spherical_flattening hF hQ (hunit p)
  · exact he.eq_of_nhds.trans hq0
  · exact he.fderiv_eq.trans hq1
  · intro v w
    exact congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] Space => L v w)
      he.fderiv.fderiv_eq |>.trans (hq2 v w)
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.SphericalJets
lemma sphericalSecondForm_congr_germ {F G : Plane → Space} {p : Plane}
    (h : F =ᶠ[𝓝 p] G) (v w : Plane) :
    sphericalSecondForm F p v w = sphericalSecondForm G p v w := by
  simp only [sphericalSecondForm,secondForm,normalSpace,h.eq_of_nhds,h.fderiv_eq,
    h.fderiv.fderiv_eq]
end ClosedSurfaceR4.SphericalJets
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def finiteSurfaceQuadratic (P : Finset M) (c : P → A.centers) (r : P → ℝ)
    (F : M → Space) : M → Space := fun x => ∑ p : P,
  euclideanRestore (c p : M) (A.outer (c p))
    (scaledQuadraticCutoff (sphericalSecondFormCLM (A.euclideanChartRead (c p) F)
      (chartAt Plane (c p : M) p)) (chartAt Plane (c p : M) p) (r p)) x
omit [CompactSpace M] [T2Space M] in
lemma finiteSurfaceQuadratic_smooth (P : Finset M) (c : P → A.centers) (r : P → ℝ)
    (F : M → Space) :
    ContMDiff planeModel spaceModel ∞ (A.finiteSurfaceQuadratic P c r F) := by
  apply ContMDiff.sum
  intro p _
  exact euclideanRestore_smooth _ (A.outer_smooth _) (by simpa only [chart_source]
    using (A.outer_support (c p))) (scaledQuadraticCutoff_smooth _ _ _)
omit [CompactSpace M] in
lemma finiteSurfaceQuadratic_chart_germ (P : Finset M) (c : P → A.centers) (r : P → ℝ)
    (F : M → Space) (hc : ∀ p, A.weight (c p) p ≠ 0) (hr : ∀ p, 0 < r p)
    (hball : ∀ p, closedBall (chartAt Plane (c p : M) p) (r p) ⊆
      (chartAt Plane (c p : M)).target)
    (hdisj : Pairwise fun p q : P =>
      Disjoint ((chartAt Plane (c p : M)).symm '' closedBall (chartAt Plane (c p : M) p) (r p))
        ((chartAt Plane (c q : M)).symm '' closedBall (chartAt Plane (c q : M) q) (r q)))
    (p : P) :
    (fun y => A.finiteSurfaceQuadratic P c r F ((chartAt Plane (c p : M)).symm y))
      =ᶠ[𝓝 (chartAt Plane (c p : M) p)]
      scaledQuadraticCutoff (sphericalSecondFormCLM (A.euclideanChartRead (c p) F)
        (chartAt Plane (c p : M) p)) (chartAt Plane (c p : M) p) (r p) := by
  classical
  let q (p : P) := scaledQuadraticCutoff
    (sphericalSecondFormCLM (A.euclideanChartRead (c p) F) (chartAt Plane (c p : M) p))
    (chartAt Plane (c p : M) p) (r p)
  let Q (p : P) := euclideanRestore (c p : M) (A.outer (c p)) (q p)
  let K (p : P) := (chartAt Plane (c p : M)).symm ''
    closedBall (chartAt Plane (c p : M) p) (r p)
  have hps : (p : M) ∈ (chartAt Plane (c p : M)).source := by
    simpa only [chart_source] using A.weight_support (c p) (subset_tsupport _ (hc p))
  have hpt := (chartAt Plane (c p : M)).map_source hps
  have hpK : (p : M) ∈ K p := ⟨chartAt Plane (c p : M) p,
    mem_closedBall_self (hr p).le,(chartAt Plane (c p : M)).left_inv hps⟩
  have he : A.finiteSurfaceQuadratic P c r F =ᶠ[𝓝 (p : M)] Q p :=
    finite_sum_germ_of_disjoint_supports Finset.univ Q K
      (fun q _ => euclideanRestore_tsupport _ _ (isCompact_closedBall _ _) (hball q)
        (scaledQuadraticCutoff_tsupport _ _ (hr q)))
      (fun p _ q _ hpq => hdisj hpq) (Finset.mem_univ p) hpK
  have ht : Tendsto (chartAt Plane (c p : M)).symm (𝓝 (chartAt Plane (c p : M) p))
      (𝓝 (p : M)) := by
    have hh := ((chartAt Plane (c p : M)).continuousOn_symm _ hpt).continuousAt
      ((chartAt Plane (c p : M)).open_target.mem_nhds hpt)
    simpa only [(chartAt Plane (c p : M)).left_inv hps] using hh.tendsto
  exact (he.comp_tendsto ht).trans
    (euclideanRestore_chart_germ _ _ _ hpt (A.outer_one_chart_germ (c p) (hc p)))
theorem finiteSurfaceQuadratic_flattening (P : Finset M) (c : P → A.centers) (r : P → ℝ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (hunit : ∀ p, ‖F p‖ = 1) (hc : ∀ p, A.weight (c p) p ≠ 0) (hr : ∀ p, 0 < r p)
    (hball : ∀ p, closedBall (chartAt Plane (c p : M) p) (r p) ⊆
      (chartAt Plane (c p : M)).target)
    (hdisj : Pairwise fun p q : P =>
      Disjoint ((chartAt Plane (c p : M)).symm '' closedBall (chartAt Plane (c p : M) p) (r p))
        ((chartAt Plane (c q : M)).symm '' closedBall (chartAt Plane (c q : M) q) (r q))) :
    let G := radialNormalize ∘ (F + A.finiteSurfaceQuadratic P c r F)
    ∀ p : P, G p = F p ∧
      fderiv ℝ (G ∘ (chartAt Plane (c p : M)).symm) (chartAt Plane (c p : M) p) =
        fderiv ℝ (F ∘ (chartAt Plane (c p : M)).symm) (chartAt Plane (c p : M) p) ∧
      ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (c p : M)).symm)
        (chartAt Plane (c p : M) p) v w = 0 := by
  intro G p
  let x := chartAt Plane (c p : M) p
  let f := A.euclideanChartRead (c p) F
  let q := scaledQuadraticCutoff (sphericalSecondFormCLM f x) x (r p)
  have hf := A.euclideanChartRead_smooth (c p) hF
  have he := A.euclideanChartRead_germ (c p) F (hc p)
  have hu : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1 :=
    he.mono fun y hy => (congrArg norm hy).trans (hunit _)
  obtain ⟨hq0,hq1,hq2⟩ := scaledQuadraticCutoff_jets (sphericalSecondFormCLM f x)
    (fun v w => sphericalSecondForm_symmetric hf x v w) x (hr p)
  obtain ⟨hg0,hg1,hg2⟩ := normalized_spherical_flattening hf
    (scaledQuadraticCutoff_smooth _ _ _) hu hq0 hq1 hq2
  have hq := A.finiteSurfaceQuadratic_chart_germ P c r F hc hr hball hdisj p
  have hg : G ∘ (chartAt Plane (c p : M)).symm =ᶠ[𝓝 x] radialNormalize ∘ (f+q) := by
    filter_upwards [he,hq] with y hy hqy
    change radialNormalize (F ((chartAt Plane (c p : M)).symm y) +
      A.finiteSurfaceQuadratic P c r F ((chartAt Plane (c p : M)).symm y)) = _
    simp only [Function.comp_apply] at hy
    rw [← hy,hqy]
    rfl
  have hps : (p : M) ∈ (chartAt Plane (c p : M)).source := by
    simpa only [chart_source] using A.weight_support (c p) (subset_tsupport _ (hc p))
  refine ⟨?_,hg.fderiv_eq.trans (hg1.trans he.fderiv_eq),?_⟩
  · have hv := hg.eq_of_nhds.trans (hg0.trans he.eq_of_nhds)
    simpa only [Function.comp_apply,x,(chartAt Plane (c p : M)).left_inv hps] using hv
  · intro v w
    exact (sphericalSecondForm_congr_germ hg v w).trans (hg2 v w)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SphericalJets
theorem scaled_quadratic_C1_C2_budgets (K : ℝ) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (B : SecondTensor), ‖B‖ ≤ K →
      ∀ (p : Plane) (r : ℝ), 0 < r → r ≤ 1 →
        WeightedEstimates.WeightedBound univ 1 1 (D*r) (scaledQuadraticCutoff B p r) ∧
        WeightedEstimates.WeightedBound univ 1 2 D (scaledQuadraticCutoff B p r) := by
  obtain ⟨C,hC,hb⟩ := uniform_scaled_quadratic_bounds
  let D := C*K
  have hD : 0 ≤ D := mul_nonneg hC hK
  refine ⟨D,hD,?_⟩
  intro B hB p r hr hr1
  have hCK : C*‖B‖ ≤ D := mul_le_mul_of_nonneg_left hB hC
  have hbound (j : ℕ) (hj : j ≤ 2) (x : Plane) :
      r^j * ‖iteratedFDeriv ℝ j (scaledQuadraticCutoff B p r) x‖ ≤ D*r^2 := by
    exact (hb B p r hr j hj x).trans (mul_le_mul_of_nonneg_right hCK (sq_nonneg r))
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hrr : r^2 ≤ r := by nlinarith
  constructor
  · intro j hj x hx
    rw [iteratedFDerivWithin_univ]
    simp only [one_pow,one_mul]
    have hh := hbound j (by omega) x
    interval_cases j
    · simp only [pow_zero,one_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hrr hD)
    · simp only [pow_one] at hh
      nlinarith
  · intro j hj x hx
    rw [iteratedFDerivWithin_univ]
    simp only [one_pow,one_mul]
    have hh := hbound j hj x
    interval_cases j
    · simp only [pow_zero,one_mul] at hh
      exact hh.trans (by nlinarith [mul_nonneg hD (by nlinarith : 0 ≤ 1-r^2)])
    · simp only [pow_one] at hh
      nlinarith [mul_nonneg hD (by linarith : 0 ≤ 1-r)]
    · nlinarith
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem single_euclidean_restore_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : A.centers) (f : Plane → Space) (C : ℝ),
      0 ≤ C → ContDiff ℝ ∞ f → WeightedEstimates.WeightedBound univ 1 m C f →
      A.WeightedBound 1 m (D*C) (euclideanRestore (i : M) (A.outer i) f) := by
  classical
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let K : ℝ := max 1 ‖e‖ ^ m
  have hK : 0 ≤ K := pow_nonneg (le_max_of_le_left zero_le_one) _
  obtain ⟨D,hD,hd⟩ := A.restoration_bound (V := Space) m
  refine ⟨D*K,mul_nonneg hD hK,?_⟩
  intro i f C hC hf hb
  have he : WeightedEstimates.WeightedBound univ 1 m (K*C) (f ∘ e) := by
    intro j hj x hx
    rw [iteratedFDerivWithin_univ,e.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
    simp only [one_pow,one_mul]
    have hnorm := (iteratedFDeriv ℝ j f (e x)).norm_compContinuousLinearMap_le
      (fun _ => e)
    have hp : ‖e‖^j ≤ K := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖e‖) _).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖e‖) hj)
    have hv := hb j hj (e x) (mem_univ _)
    simp only [iteratedFDerivWithin_univ,one_pow,one_mul] at hv
    calc
      _ ≤ ‖iteratedFDeriv ℝ j f (e x)‖ * ∏ _ : Fin j, ‖e‖ := hnorm
      _ = ‖iteratedFDeriv ℝ j f (e x)‖ * ‖e‖^j := by simp
      _ ≤ C*K := mul_le_mul hv hp (pow_nonneg (norm_nonneg _) _) hC
      _ = K*C := mul_comm _ _
  have hr := hd (fun k => if k = i then f ∘ e else 0) 1 (K*C)
    zero_lt_one le_rfl (mul_nonneg hK hC)
    (fun k => by split_ifs; exact hf.comp e.contDiff; exact contDiff_const)
    (fun k => by split_ifs; exact he; exact (weightedBound_zero univ 1 m).mono_const (mul_nonneg hK hC))
  have heq : (∑ k : A.centers, restore (k : M) (A.outer k)
      (if k = i then f ∘ e else 0)) = euclideanRestore (i : M) (A.outer i) f := by
    funext p
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [euclideanRestore,e]
    · intro j _ hji
      simp [hji,restore]
    · simp
  rw [heq] at hr
  simpa only [mul_assoc] using hr
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem finite_surface_correction_budgets {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P : Finset M) (c : P → A.centers) (r : P → ℝ) (η : ℝ),
      0 < η → η ≤ 1 → (∀ p, A.weight (c p) p ≠ 0) →
      (∀ p, 0 < r p ∧ r p ≤ η) →
      (∀ p, closedBall (chartAt Plane (c p : M) p) (r p) ⊆ (chartAt Plane (c p : M)).target) →
      (Pairwise fun p q : P => Disjoint
        ((chartAt Plane (c p : M)).symm '' closedBall (chartAt Plane (c p : M) p) (r p))
        ((chartAt Plane (c q : M)).symm '' closedBall (chartAt Plane (c q : M) q) (r q))) →
      A.WeightedBound 1 1 (D*η) (A.finiteSurfaceQuadratic P c r F) ∧
      A.WeightedBound 1 2 D (A.finiteSurfaceQuadratic P c r F) := by
  classical
  obtain ⟨K,hK,hKB⟩ := A.uniform_spherical_correction_tensor hF hunit
  obtain ⟨C,hC,hCB⟩ := scaled_quadratic_C1_C2_budgets K hK
  obtain ⟨D₁,hD₁,h₁⟩ := A.single_euclidean_restore_bound 1
  obtain ⟨D₂,hD₂,h₂⟩ := A.single_euclidean_restore_bound 2
  refine ⟨(D₁+D₂)*C,by positivity,?_⟩
  intro P c r η hη hη1 hc hr ht hd
  let q (p : P) := scaledQuadraticCutoff
    (sphericalSecondFormCLM (A.euclideanChartRead (c p) F) (chartAt Plane (c p : M) p))
    (chartAt Plane (c p : M) p) (r p)
  let Q (p : P) := euclideanRestore (c p : M) (A.outer (c p)) (q p)
  have hQs (p : P) : ContMDiff planeModel spaceModel ∞ (Q p) :=
    euclideanRestore_smooth _ (A.outer_smooth _) (by simpa only [chart_source]
      using (A.outer_support (c p))) (scaledQuadraticCutoff_smooth _ _ _)
  have hQd : (↑(Finset.univ : Finset P) : Set P).Pairwise
      fun p q => Disjoint (tsupport (Q p)) (tsupport (Q q)) := by
    intro p _ q _ hpq
    exact (hd hpq).mono
      (euclideanRestore_tsupport _ _ (isCompact_closedBall _ _) (ht p)
        (scaledQuadraticCutoff_tsupport _ _ (hr p).1))
      (euclideanRestore_tsupport _ _ (isCompact_closedBall _ _) (ht q)
        (scaledQuadraticCutoff_tsupport _ _ (hr q).1))
  have hbud (p : P) := hCB _ (hKB (c p) p (hc p)) (chartAt Plane (c p : M) p) (r p) (hr p).1 ((hr p).2.trans hη1)
  have hsum : A.finiteSurfaceQuadratic P c r F = ∑ p : P, Q p := by
    funext x
    simp only [Finset.sum_apply]
    rfl
  rw [hsum]
  constructor
  · apply A.disjoint_weighted_sum_bound Finset.univ Q (fun p _ => hQs p) hQd
      (mul_nonneg (mul_nonneg (add_nonneg hD₁ hD₂) hC) hη.le)
    intro p _ i
    apply (h₁ (c p) (q p) (C*r p) (mul_nonneg hC (hr p).1.le)
      (scaledQuadraticCutoff_smooth _ _ _) (hbud p).1 i).mono_const
    calc
      D₁*(C*r p) ≤ D₁*(C*η) := by gcongr; exact (hr p).2
      _ ≤ ((D₁+D₂)*C)*η := by nlinarith [mul_nonneg hD₂ (mul_nonneg hC hη.le)]
  · apply A.disjoint_weighted_sum_bound Finset.univ Q (fun p _ => hQs p) hQd
      (mul_nonneg (add_nonneg hD₁ hD₂) hC)
    intro p _ i
    apply (h₂ (c p) (q p) C hC (scaledQuadraticCutoff_smooth _ _ _) (hbud p).2 i).mono_const
    nlinarith [mul_nonneg hD₂ hC]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem finite_spherical_preparation_correction {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (c : P → A.centers) (Q : M → Space),
        (∀ p, A.weight (c p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ Q ∧
        A.WeightedBound 1 1 ε Q ∧ A.WeightedBound 1 2 D Q ∧
        let G := radialNormalize ∘ (F+Q)
        ∀ p : P, G p = F p ∧
          fderiv ℝ (G ∘ (chartAt Plane (c p : M)).symm) (chartAt Plane (c p : M) p) =
            fderiv ℝ (F ∘ (chartAt Plane (c p : M)).symm) (chartAt Plane (c p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (c p : M)).symm)
            (chartAt Plane (c p : M) p) v w = 0 := by
  classical
  obtain ⟨D,hD,hbudget⟩ := A.finite_surface_correction_budgets hF hunit
  refine ⟨D,hD,?_⟩
  intro P ε hε
  choose c hc using fun p : P => A.mem_some_weightCore (p : M)
  have hcn (p : P) : A.weight (c p) p ≠ 0 := A.weightCore_nonzero (c p) (hc p)
  let U (p : P) : Set M := {x | A.weight (c p) x ≠ 0}
  have hU (p : P) : IsOpen (U p) := isOpen_ne_fun (A.weight_smooth (c p)).continuous continuous_const
  have hpU (p : P) : (p : M) ∈ U p := hcn p
  let η := min 1 (ε/(D+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hDη : D*η ≤ ε := by
    have hm := min_le_right (1 : ℝ) (ε/(D+1))
    have hh : (D+1)*η ≤ ε := by
      simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < D+1)).mp hm
    nlinarith
  obtain ⟨r,hr,hdisj⟩ := finite_point_chart_balls P
    (fun p => chartAt Plane (c p : M))
    (fun p => by simpa only [chart_source] using (A.weight_support (c p) (subset_tsupport _ (hcn p))))
    U hU hpU hη
  have ht (p : P) : closedBall (chartAt Plane (c p : M) p) (r p) ⊆
      (chartAt Plane (c p : M)).target := fun _ hx => (hr p).2.2 hx |>.1
  obtain ⟨hb1,hb2⟩ := hbudget P c r η hη hη1 hcn
    (fun p => ⟨(hr p).1,(hr p).2.1.le⟩) ht hdisj
  refine ⟨c,A.finiteSurfaceQuadratic P c r F,hcn,
    A.finiteSurfaceQuadratic_smooth P c r F,?_,hb2,?_⟩
  · exact fun i => (hb1 i).mono_const hDη
  · exact A.finiteSurfaceQuadratic_flattening P c r F hF hunit hcn
      (fun p => (hr p).1) ht hdisj
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem prepared_spherical_immersion {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (c : P → A.centers) (G : M → Space),
        (∀ p, A.weight (c p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ G ∧
        (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel G p)) ∧
        A.WeightedBound 1 1 ε (G-F) ∧ A.WeightedBound 1 2 D G ∧
        ∀ p : P, G p = F p ∧
          fderiv ℝ (G ∘ (chartAt Plane (c p : M)).symm) (chartAt Plane (c p : M) p) =
            fderiv ℝ (F ∘ (chartAt Plane (c p : M)).symm) (chartAt Plane (c p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (c p : M)).symm)
            (chartAt Plane (c p : M) p) v w = 0 := by
  obtain ⟨Dq,hDq,hprep⟩ := A.finite_spherical_preparation_correction hF hunit
  obtain ⟨Cf,hCf,hFb⟩ := A.exists_weighted_bound 2 hF
  let C := max 1 (Cf+Dq)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨D,hD,hDb⟩ := A.radial_normalization_C2_budget C hC
  obtain ⟨εi,hεi,hIi⟩ := A.weighted_immersion_tolerance hF hImm
  refine ⟨D,hD,?_⟩
  intro P ε hε
  obtain ⟨δ,hδ,hstable⟩ := A.radial_normalization_C1_stability hF hunit (lt_min hε hεi)
  obtain ⟨c,Q,hc,hQ,hQ1,hQ2,hjets⟩ := hprep P δ hδ
  obtain ⟨hnorm,hclose⟩ := hstable Q hQ hQ1
  let G := radialNormalize ∘ (F+Q)
  have hG : ContMDiff planeModel spaceModel ∞ G := radial_normalization_smooth (hF.add hQ) hnorm
  have hunitG (p : M) : ‖G p‖ = 1 := by
    have hn : F p+Q p ≠ 0 := by
      intro hz
      have := hnorm p
      norm_num [hz] at this
    change ‖‖F p+Q p‖⁻¹ • (F p+Q p)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hHbound : A.WeightedBound 1 2 C (F+Q) := by
    intro i
    have hb := (hFb i).add uniqueDiffOn_univ zero_le_one
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hQ).contDiffOn (hQ2 i)
    have he : (fun x => localize (i : M) (A.weight i) F x+localize (i : M) (A.weight i) Q x) =
        localize (i : M) (A.weight i) (F+Q) := (localize_add _ _ _ _).symm
    rw [he] at hb
    exact hb.mono_const (le_max_right _ _)
  refine ⟨c,G,hc,hG,hunitG,?_,?_,hDb (F+Q) (hF.add hQ) hnorm hHbound,hjets⟩
  · exact hIi G hG (fun i => (hclose i).mono_const (min_le_right _ _))
  · exact fun i => (hclose i).mono_const (min_le_left _ _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_prepared_spherical_immersion (g : SmoothMetric M) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hunit : ∀ p, ‖F p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel F p)) :
    ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧ ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (a : P → A.centers) (G : M → Space),
        (∀ p, A.weight (a p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ G ∧
        (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel G p)) ∧
        A.WeightedBound 1 1 ε (G-F) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ inducedForm G p v v) ∧
        ∀ p : P, G p = F p ∧
          fderiv ℝ (G ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) =
            fderiv ℝ (F ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (a p : M)).symm)
            (chartAt Plane (a p : M) p) v w = 0 := by
  obtain ⟨D,hD,hprep⟩ := A.prepared_spherical_immersion hF hunit hImm
  obtain ⟨δ,c,hδ,hc,hlower⟩ := A.uniform_background_metric_lower_bound g hF hImm
  refine ⟨D,c,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hI,hclose,hC,hflat⟩ := hprep P (min ε δ) (lt_min hε hδ)
  exact ⟨a,G,ha,hG,hu,hI,fun i => (hclose i).mono_const (min_le_left _ _),hC,
    hlower G hG (fun i => (hclose i).mono_const (min_le_right _ _)),hflat⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace Plane M] [IsManifold planeModel ∞ M]
theorem smooth_three_space_immersion_of_whitney
    (hW : PublishedInputs.WhitneySurfaceInput M) :
    ∃ f : M → PublishedInputs.ThreeSpace,
      ContMDiff planeModel 𝓘(ℝ,PublishedInputs.ThreeSpace) ∞ f ∧
      ∀ p, Function.Injective (mfderiv planeModel 𝓘(ℝ,PublishedInputs.ThreeSpace) f p) := by
  obtain ⟨f,hf,hI⟩ := hW
  obtain ⟨A⟩ := exists_smoothingAtlas (M := M)
  exact A.smooth_immersion_of_C1 hf hI
theorem metricPhaseData_of_whitney (g : SmoothMetric M)
    (hW : PublishedInputs.WhitneySurfaceInput M) :
    ∃ G : M → Space, ContMDiff planeModel spaceModel ∞ G ∧
      (∀ p, ‖G p‖ = 1) ∧
      (∀ p, Function.Injective (mfderiv planeModel spaceModel G p)) ∧
      Nonempty (MetricGoodPhaseData g G) := by
  obtain ⟨f,hf,hI⟩ := smooth_three_space_immersion_of_whitney hW
  exact metricPhaseData_of_three_space_immersion g hf hI
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def PreferredNormal.const_smul {F : M → Space} (n : PreferredNormal F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ) : PreferredNormal (r • F) where
  vector := n.vector
  smooth := n.smooth
  unit := n.unit
  normal p v := by
    have hd := const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) r
    change inner ℝ (show Space from mfderiv planeModel spaceModel (r • F) p v) (n.vector p) = 0
    rw [hd]
    change inner ℝ (r • (show Space from mfderiv planeModel spaceModel F p v)) (n.vector p) = 0
    rw [real_inner_smul_left,n.normal,mul_zero]
namespace FiniteOrderSmoothing
open SphericalJets
variable [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
theorem uniform_starting_family (g : SmoothMetric M)
    (hW : PublishedInputs.WhitneySurfaceInput M) :
    ∃ (I : M → Space) (A : SmoothingAtlas M) (r D c : ℝ),
      ContMDiff planeModel spaceModel ∞ I ∧ (∀ p, ‖I p‖ = 1) ∧
      0 < r ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (a : P → A.centers) (G : M → Space) (n : PreferredNormal (r • G)),
        (∀ p, A.weight (a p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ G ∧
        (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p)) ∧
        n.vector = (fun p => -G p) ∧
        A.WeightedBound 1 1 ε (G-I) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ inducedForm G p v v) ∧
        (∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
        ∀ p : P, G p = I p ∧
          fderiv ℝ (G ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) =
            fderiv ℝ (I ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (a p : M)).symm)
            (chartAt Plane (a p : M) p) v w = 0 := by
  obtain ⟨I,hI,hunit,hImm,⟨data⟩⟩ := metricPhaseData_of_whitney g hW
  let A := data.A
  obtain ⟨D,c,hD,hc,hprep⟩ := A.uniform_prepared_spherical_immersion g hI hunit hImm
  obtain ⟨r,hr,hshort⟩ := A.uniform_initial_short_scale g hD
  refine ⟨I,A,r,D,c,hI,hunit,hr,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩ := hprep P ε hε
  let n := (sphericalPreferredNormal hG hu).const_smul hG r
  have hscaled : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p) := by
    intro p v w h
    have hd := const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he := congrArg (fun z : Space => r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv planeModel spaceModel G p v)) =
      r⁻¹ • (r • (mfderiv planeModel spaceModel G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hbound,hlower,
    hshort G hG (fun i => (hbound i).mono_order (by omega)),hflat⟩
end FiniteOrderSmoothing
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4
open SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem spherical_initial_boundary_geometry {G : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (hunit : ∀ p, ‖G p‖ = 1)
    {r : ℝ} (hr : 0 < r)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p))
    (p : M) {v : SmallModes.Base} (hv : v ≠ 0) :
    0 < realSecondForm (coordinateMap (r • G) p) v v (coordinateCenter p) ⬝ᵥ
        spaceCoordinates (-G p) ∧
      realSecondForm (coordinateMap (r • G) p) v v (coordinateCenter p) ≠ 0 ∧
      normalize (realSecondForm (coordinateMap (r • G) p) v v (coordinateCenter p)) ≠
        -spaceCoordinates (-G p) := by
  have hs : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  have hR : ∀ y, coordinateMap (r • G) p y ⬝ᵥ coordinateMap (r • G) p y = r^2 := by
    intro y
    simp only [coordinateMap,Function.comp_apply,Pi.smul_apply,spaceCoordinates_dot]
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  have hn : r⁻¹ • (-coordinateMap (r • G) p (coordinateCenter p)) =
      spaceCoordinates (-G p) := by
    rw [coordinateMap_at_center,Pi.smul_apply,map_smul,map_neg,smul_neg,smul_smul,
      inv_mul_cancel₀ hr.ne',one_smul]
  have hh := constant_norm_boundary_geometry (coordinateDomain_open p)
    (coordinateMap_smoothOn hs p) hR hr (coordinateCenter_mem p)
    (coordinateMap_immersion_center hs p (hI p)) hv
  simpa only [hn] using hh
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance smallStartFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance smallStartFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance smallStartDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance smallStartDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance smallStartSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance smallStartSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_small_scaled_metric (g : SmoothMetric M) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ F : M → Space, ContMDiff planeModel spaceModel ∞ F →
        A.WeightedBound 1 2 C F →
        A.TensorWeightedBound 1 1 ε (inducedTensor (r • F)) ∧
        ∀ p v, inducedForm (r • F) p v v ≤ (1/2 : ℝ)*g.inner p v v := by
  obtain ⟨E,hE,hbound⟩ := A.uniform_induced_tensor_bound hC 1
  obtain ⟨D,hD,hupper⟩ := A.uniform_induced_metric_upper_bound g hC
  let a := min 1 (min (ε/(E+1)) (1/(2*(D+1))))
  have ha : 0 < a := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hr2 : r^2 = a := Real.sq_sqrt ha.le
  have hr1 : r ≤ 1 := by
    have : r^2 ≤ 1 := hr2 ▸ min_le_left _ _
    nlinarith
  have hsmall : r^2*E ≤ ε := by
    have hs : r^2 ≤ ε/(E+1) := hr2 ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < E+1)).mp hs
    nlinarith [sq_nonneg r]
  have hshort : r^2*D ≤ (1/2 : ℝ) := by
    have hs : r^2 ≤ 1/(2*(D+1)) := hr2 ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp hs
    nlinarith [sq_nonneg r]
  refine ⟨r,hr,hr1,?_⟩
  intro F hF hb
  constructor
  · rw [inducedTensor_const_smul hF]
    have hs := A.tensorWeightedBound_const_smul (A.inducedTensor_smooth hF)
      (hbound F hF hb) (r^2)
    intro i
    apply (hs i).mono_const
    simpa only [abs_of_nonneg (sq_nonneg r)] using hsmall
  · intro p v
    have he := congrArg (fun T : ∀ p : M, CovariantTwoTensor p => T p v v)
      (inducedTensor_const_smul hF r)
    change inducedForm (r • F) p v v = r^2*inducedForm F p v v at he
    rw [he]
    have hu := hupper F hF (fun i => (hb i).mono_order (by omega)) p v
    have hg : 0 ≤ g.inner p v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos p v hv).le
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg r)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hshort hg)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
theorem small_metric_starting_family (g : SmoothMetric M)
    (hW : PublishedInputs.WhitneySurfaceInput M) {η : ℝ} (hη : 0 < η) :
    ∃ (I : M → Space) (A : SmoothingAtlas M) (r D c : ℝ),
      ContMDiff planeModel spaceModel ∞ I ∧ (∀ p, ‖I p‖ = 1) ∧
      0 < r ∧ r ≤ 1 ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (a : P → A.centers) (G : M → Space) (n : PreferredNormal (r • G)),
        (∀ p, A.weight (a p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ G ∧
        (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p)) ∧
        n.vector = (fun p => -G p) ∧
        A.WeightedBound 1 1 ε (G-I) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ inducedForm G p v v) ∧
        A.TensorWeightedBound 1 1 η (inducedTensor (r • G)) ∧
        (∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
        ∀ p : P, G p = I p ∧
          fderiv ℝ (G ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) =
            fderiv ℝ (I ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (a p : M)).symm)
            (chartAt Plane (a p : M) p) v w = 0 := by
  obtain ⟨I,hI,hunit,hImm,⟨data⟩⟩ := metricPhaseData_of_whitney g hW
  let A := data.A
  obtain ⟨D,c,hD,hc,hprep⟩ := A.uniform_prepared_spherical_immersion g hI hunit hImm
  obtain ⟨r,hr,hr1,hsmall⟩ := A.uniform_small_scaled_metric g hD hη
  refine ⟨I,A,r,D,c,hI,hunit,hr,hr1,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩ := hprep P ε hε
  let n := (sphericalPreferredNormal hG hu).const_smul hG r
  have hscaled : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p) := by
    intro p v w h
    have hd := const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he := congrArg (fun z : Space => r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv planeModel spaceModel G p v)) =
      r⁻¹ • (r • (mfderiv planeModel spaceModel G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hbound,hlower,
    (hsmall G hG hbound).1,(hsmall G hG hbound).2,hflat⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem small_metric_prepared_family (g : SmoothMetric M) {I : M → Space}
    (hI : ContMDiff planeModel spaceModel ∞ I) (hunit : ∀ p, ‖I p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel I p))
    {η : ℝ} (hη : 0 < η) :
    ∃ r D c : ℝ,
      0 < r ∧ r ≤ 1 ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (a : P → A.centers) (G : M → Space) (n : PreferredNormal (r • G)),
        (∀ p, A.weight (a p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ G ∧
        (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p)) ∧
        n.vector = (fun p => -G p) ∧
        A.WeightedBound 1 1 ε (G-I) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ inducedForm G p v v) ∧
        A.TensorWeightedBound 1 1 η (inducedTensor (r • G)) ∧
        (∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
        ∀ p : P, G p = I p ∧
          fderiv ℝ (G ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) =
            fderiv ℝ (I ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (a p : M)).symm)
            (chartAt Plane (a p : M) p) v w = 0 := by
  obtain ⟨D,c,hD,hc,hprep⟩ := A.uniform_prepared_spherical_immersion g hI hunit hImm
  obtain ⟨r,hr,hr1,hsmall⟩ := A.uniform_small_scaled_metric g hD hη
  refine ⟨r,D,c,hr,hr1,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩ := hprep P ε hε
  let n := (sphericalPreferredNormal hG hu).const_smul hG r
  have hscaled : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p) := by
    intro p v w h
    have hd := const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he := congrArg (fun z : Space => r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv planeModel spaceModel G p v)) =
      r⁻¹ • (r • (mfderiv planeModel spaceModel G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hbound,hlower,
    (hsmall G hG hbound).1,(hsmall G hG hbound).2,hflat⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem prepared_point_radial_form {G : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) {r : ℝ} (hr : r ≠ 0)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p))
    (i : A.centers) {p : M} (hp : A.weight i p ≠ 0)
    (hflat : ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (i : M)).symm)
      (chartAt Plane (i : M) p) v w = 0) (v w : SmallModes.Base) :
    realSecondForm (coordinateMap (r • G) (i : M)) v w (coordinateChart (i : M) p) =
      (r⁻¹*(coordDeriv v (coordinateMap (r • G) (i : M)) (coordinateChart (i : M) p) ⬝ᵥ
        coordDeriv w (coordinateMap (r • G) (i : M)) (coordinateChart (i : M) p))) •
          spaceCoordinates (-G p) := by
  let F := A.euclideanChartRead i G
  let x := coordinateChart (i : M) p
  have hx : planeCoordinates.symm x = chartAt Plane (i : M) p := by
    simp [x,coordinateChart_apply,chartCoordinates]
  have he := A.euclideanChartRead_germ i G hp
  have hf : ContDiff ℝ ∞ F := A.euclideanChartRead_smooth i hG
  have hflatF : ∀ a b, sphericalSecondForm F (planeCoordinates.symm x) a b = 0 := by
    intro a b
    rw [hx]
    exact (sphericalSecondForm_congr_germ he a b).trans (hflat a b)
  have hs : scaledSphereCoordinates F r =ᶠ[𝓝 x] coordinateMap (r • G) (i : M) := by
    have ht : Tendsto planeCoordinates.symm (𝓝 x) (𝓝 (chartAt Plane (i : M) p)) := by
      rw [← hx]
      exact planeCoordinates.symm.continuous.continuousAt.tendsto
    filter_upwards [he.comp_tendsto ht] with y hy
    simp only [scaledSphereCoordinates,coordinateMap,Function.comp_apply,Pi.smul_apply]
    change F (planeCoordinates.symm y) = _ at hy
    dsimp only [F]
    dsimp only [F] at hy
    rw [hy]
    rfl
  have hscaled : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  have hps : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hD := gramDet_ne_zero_of_injective _
    (coordinateMap_injective_of_immersion hscaled hI (i : M)
      (by rw [← coordinateChart_target]; exact (coordinateChart (i : M)).map_source hps))
  have hD' : NormalFrame.gramDet (coordDeriv dx (scaledSphereCoordinates F r) x)
      (coordDeriv dy (scaledSphereCoordinates F r) x) ≠ 0 := by
    rw [(coordDeriv_eventuallyEq hs dx).eq_of_nhds,(coordDeriv_eventuallyEq hs dy).eq_of_nhds]
    exact hD
  have hvalue : F (planeCoordinates.symm x) = G p := by
    dsimp only [F]
    rw [hx,he.eq_of_nhds]
    exact congrArg G ((chartAt Plane (i : M)).left_inv (by simpa only [coordinateChart_source] using hps))
  have hh := scaled_flat_spherical_secondForm hf hr x hflatF hD' v w
  rw [(realSecondForm_eventuallyEq hs v w).eq_of_nhds,
    (coordDeriv_eventuallyEq hs v).eq_of_nhds,
    (coordDeriv_eventuallyEq hs w).eq_of_nhds,hvalue] at hh
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma radial_form_coordinate_transfer {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (q p a : M) (haq : a ∈ (coordinateChart q).source)
    (hap : a ∈ (coordinateChart p).source)
    (hD : NormalFrame.gramDet (coordDeriv dx (coordinateMap F q) (coordinateChart q a))
      (coordDeriv dy (coordinateMap F q) (coordinateChart q a)) ≠ 0)
    (n : RVec 4) (r : ℝ)
    (hB : ∀ v w, realSecondForm (coordinateMap F q) v w (coordinateChart q a) =
      (r⁻¹*(coordDeriv v (coordinateMap F q) (coordinateChart q a) ⬝ᵥ
        coordDeriv w (coordinateMap F q) (coordinateChart q a))) • n)
    (v w : Base) :
    realSecondForm (coordinateMap F p) v w (coordinateChart p a) =
      (r⁻¹*(coordDeriv v (coordinateMap F p) (coordinateChart p a) ⬝ᵥ
        coordDeriv w (coordinateMap F p) (coordinateChart p a))) • n := by
  have hx := coordinateTransition_mem_chart q p hap haq
  have he := coordinateTransition_apply_chart q p hap
  have ht : coordinateTransition q p (coordinateChart p a) ∈ coordinateDomain q := by
    rw [he,← coordinateChart_target]
    exact (coordinateChart q).map_source haq
  have hb := pure_radial_comp_on (coordinateTransition q p).open_source
    (coordinateDomain_open q) (coordinateMap_smoothOn hF q)
    (coordinateTransition_smoothOn q p) hx ht
    (by simpa only [he] using hD) (coordinateTransition_det_ne q p hx) n r
    (by simpa only [he] using hB) v w
  have hg := coordinateMap_transition_eventuallyEq F q p hx
  rw [(realSecondForm_eventuallyEq hg v w).eq_of_nhds,
    (coordDeriv_eventuallyEq hg v).eq_of_nhds,
    (coordDeriv_eventuallyEq hg w).eq_of_nhds] at hb
  exact hb
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes SphericalJets VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem prepared_point_crossings {G : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (hunit : ∀ p, ‖G p‖ = 1)
    {r : ℝ} (hr : 0 < r)
    (hI : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p))
    (i : A.centers) {p : M} (hp : A.weight i p ≠ 0)
    (hflat : ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (i : M)).symm)
      (chartAt Plane (i : M) p) v w = 0)
    (q : M) (hq : p ∈ (coordinateChart q).source) :
    (∀ v w, realSecondForm (coordinateMap (r • G) q) v w (coordinateChart q p) =
      (r⁻¹*(coordDeriv v (coordinateMap (r • G) q) (coordinateChart q p) ⬝ᵥ
        coordDeriv w (coordinateMap (r • G) q) (coordinateChart q p))) • spaceCoordinates (-G p)) ∧
    coordinateGaussianCurvature (realMetric (coordinateMap (r • G) q) dx dx)
      (realMetric (coordinateMap (r • G) q) dx dy)
      (realMetric (coordinateMap (r • G) q) dy dy) (coordinateChart q p) = (r⁻¹)^2 ∧
    ∀ v w : Base, v ≠ 0 → w ≠ 0 →
      0 < orderedCrossing (coordinateMap (r • G) q) v w (coordinateChart q p)
        (coordinateGaussianCurvature (realMetric (coordinateMap (r • G) q) dx dx)
          (realMetric (coordinateMap (r • G) q) dx dy)
          (realMetric (coordinateMap (r • G) q) dy dy) (coordinateChart q p)) := by
  have hs : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  have hi : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hdi := coordinateMap_injective_of_immersion hs hI (i : M)
    (by rw [← coordinateChart_target]; exact (coordinateChart (i : M)).map_source hi)
  have hrad := A.prepared_point_radial_form hG hr.ne' hI i hp hflat
  have hB := radial_form_coordinate_transfer hs (i : M) q p hi hq
    (gramDet_ne_zero_of_injective _ hdi) (spaceCoordinates (-G p)) r hrad
  have hdom : coordinateChart q p ∈ coordinateDomain q := by
    rw [← coordinateChart_target]
    exact (coordinateChart q).map_source hq
  have hImm := coordinateMap_injective_of_immersion hs hI q hdom
  have hD := gramDet_ne_zero_of_injective _ hImm
  have hn : spaceCoordinates (-G p) ⬝ᵥ spaceCoordinates (-G p) = 1 := by
    rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  refine ⟨hB,coordinateGaussianCurvature_pure_radial_on (coordinateDomain_open q)
    (coordinateMap_smoothOn hs q) hdom _ hn hD hB,?_⟩
  intro v w hv hw
  apply orderedCrossing_intrinsic_pure_radial_on (coordinateDomain_open q)
    (coordinateMap_smoothOn hs q) hdom v w _ hr hn hD hB
  · intro hz
    exact hv (hImm (by simpa only [coordDeriv,map_zero] using hz))
  · intro hz
    exact hw (hImm (by simpa only [coordDeriv,map_zero] using hz))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold Matrix
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes SphericalJets VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem small_metric_boundary_family (g : SmoothMetric M) {I : M → Space}
    (hI : ContMDiff planeModel spaceModel ∞ I) (hunit : ∀ p, ‖I p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel I p))
    {η : ℝ} (hη : 0 < η) :
    ∃ r D c : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ D ∧ 0 < c ∧
      ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (G : M → Space) (n : PreferredNormal (r • G)),
        ContMDiff planeModel spaceModel ∞ G ∧ (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p)) ∧
        n.vector = (fun p => -G p) ∧
        A.WeightedBound 1 1 ε (G-I) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ inducedForm G p v v) ∧
        A.TensorWeightedBound 1 1 η (inducedTensor (r • G)) ∧
        (∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
        (∀ p (v : Base), v ≠ 0 →
          0 < realSecondForm (coordinateMap (r • G) p) v v (coordinateCenter p) ⬝ᵥ
            spaceCoordinates (n.vector p) ∧
          realSecondForm (coordinateMap (r • G) p) v v (coordinateCenter p) ≠ 0 ∧
          normalize (realSecondForm (coordinateMap (r • G) p) v v (coordinateCenter p)) ≠
            -spaceCoordinates (n.vector p)) ∧
        ∀ p : P, G p = I p ∧ ∀ q : M, (p : M) ∈ (coordinateChart q).source →
          coordinateGaussianCurvature (realMetric (coordinateMap (r • G) q) dx dx)
            (realMetric (coordinateMap (r • G) q) dx dy)
            (realMetric (coordinateMap (r • G) q) dy dy) (coordinateChart q p) = (r⁻¹)^2 ∧
          ∀ v w : Base, v ≠ 0 → w ≠ 0 →
            0 < orderedCrossing (coordinateMap (r • G) q) v w (coordinateChart q p)
              (coordinateGaussianCurvature (realMetric (coordinateMap (r • G) q) dx dx)
                (realMetric (coordinateMap (r • G) q) dx dy)
                (realMetric (coordinateMap (r • G) q) dy dy) (coordinateChart q p)) := by
  obtain ⟨r,D,c,hr,hr1,hD,hc,hprep⟩ := A.small_metric_prepared_family g hI hunit hImm hη
  refine ⟨r,D,c,hr,hr1,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,n,ha,hG,hu,hGI,hn,hclose,hbound,hlower,hmetric,hshort,hflat⟩ := hprep P ε hε
  refine ⟨G,n,hG,hu,hGI,hn,hclose,hbound,hlower,hmetric,hshort,?_,?_⟩
  · intro p v hv
    rw [hn]
    exact spherical_initial_boundary_geometry hG hu hr hGI p hv
  · intro p
    refine ⟨(hflat p).1,?_⟩
    intro q hq
    exact (A.prepared_point_crossings hG hu hr hGI (a p) (ha p) (hflat p).2.2 q hq).2
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem reference_small_metric_prepared_family (g : SmoothMetric M) {I : M → Space}
    (hI : ContMDiff planeModel spaceModel ∞ I) (hunit : ∀ p, ‖I p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel I p))
    {η : ℝ} (hη : 0 < η) :
    ∃ r D c : ℝ,
      0 < r ∧ r ≤ 1 ∧ 0 ≤ D ∧ 0 < c ∧
      A.WeightedBound 1 2 D I ∧
      A.TensorWeightedBound 1 1 η (inducedTensor (r • I)) ∧
      (∀ p v, inducedForm (r • I) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
      ∀ (P : Finset M) (ε : ℝ), 0 < ε →
      ∃ (a : P → A.centers) (G : M → Space) (n : PreferredNormal (r • G)),
        (∀ p, A.weight (a p) p ≠ 0) ∧ ContMDiff planeModel spaceModel ∞ G ∧
        (∀ p, ‖G p‖ = 1) ∧
        (∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p)) ∧
        n.vector = (fun p => -G p) ∧
        A.WeightedBound 1 1 ε (G-I) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ inducedForm G p v v) ∧
        A.TensorWeightedBound 1 1 η (inducedTensor (r • G)) ∧
        (∀ p v, inducedForm (r • G) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
        ∀ p : P, G p = I p ∧
          fderiv ℝ (G ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) =
            fderiv ℝ (I ∘ (chartAt Plane (a p : M)).symm) (chartAt Plane (a p : M) p) ∧
          ∀ v w, sphericalSecondForm (G ∘ (chartAt Plane (a p : M)).symm)
            (chartAt Plane (a p : M) p) v w = 0 := by
  obtain ⟨D,c,hD,hc,hprep⟩ := A.uniform_prepared_spherical_immersion g hI hunit hImm
  obtain ⟨D₀,hD₀,hIbound⟩ := A.exists_weighted_bound 2 hI
  let E := D+D₀
  have hE : 0 ≤ E := add_nonneg hD hD₀
  have hIb : A.WeightedBound 1 2 E I := fun i => (hIbound i).mono_const (by dsimp [E]; linarith)
  obtain ⟨r,hr,hr1,hsmall⟩ := A.uniform_small_scaled_metric g hE hη
  have href := hsmall I hI hIb
  refine ⟨r,E,c,hr,hr1,hE,hc,hIb,href.1,href.2,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩ := hprep P ε hε
  have hGb : A.WeightedBound 1 2 E G := fun i => (hbound i).mono_const (by dsimp [E]; linarith)
  let n := (sphericalPreferredNormal hG hu).const_smul hG r
  have hscaled : ∀ p, Function.Injective (mfderiv planeModel spaceModel (r • G) p) := by
    intro p v w h
    have hd := const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he := congrArg (fun z : Space => r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv planeModel spaceModel G p v)) =
      r⁻¹ • (r • (mfderiv planeModel spaceModel G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hGb,hlower,
    (hsmall G hG hGb).1,(hsmall G hG hGb).2,hflat⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates RealModes SmallModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace PhaseBoundaryCurve
variable {B : SmoothingAtlas M} (c d : PhaseBoundaryCurve B)
lemma crossing_pos_of_coordinate_crossings {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) {p : M}
    (hc : p ∈ c.carrier) (hd : p ∈ d.carrier)
    (hpos : ∀ v w : Base, v ≠ 0 → w ≠ 0 →
      0 < orderedCrossing (coordinateMap F (c.index : M)) v w (coordinateChart (c.index : M) p)
        (coordinateGaussianCurvature (realMetric (coordinateMap F (c.index : M)) dx dx)
          (realMetric (coordinateMap F (c.index : M)) dx dy)
          (realMetric (coordinateMap F (c.index : M)) dy dy) (coordinateChart (c.index : M) p))) :
    0 < c.crossing d F p := by
  let e := OpenPartialHomeomorph.refl JetPolynomial.Base
  have he : ContDiff ℝ ∞ e := contDiff_id
  have hi : ContDiff ℝ ∞ e.symm := contDiff_id
  have hpc : p ∈ (surfacePhaseChart (c.index : M) c.phase).source := c.source hc
  have hpd : p ∈ (surfacePhaseChart (d.index : M) d.phase).source := d.source hd
  have hpi : p ∈ (surfacePhaseChart (c.index : M) e).source := by
    rw [surfacePhaseChart_refl_source]
    rw [coordinateChart_source,← chart_source]
    exact (c.source hc).1
  have hx := surfacePhaseTransition_source (c.index : M) (c.index : M) c.phase e hpc hpi
  let w := d.directionIn c p
  have hdy : (dy : Base) ≠ 0 := by simp [dy]
  have hw : w ≠ 0 := by
    intro hz
    have hinj := surfacePhaseTransition_fderiv_injective (d.index : M) (c.index : M)
      d.phase c.phase d.smooth d.inverse_smooth c.smooth c.inverse_smooth hpd hpc
    change Function.Injective (fderiv ℝ (surfacePhaseTransition (d.index : M) d.phase (c.index : M) c.phase) (d.coordinate p)) at hinj
    exact hdy (hinj (by simpa only [w,directionIn,map_zero] using hz))
  have hI := surfacePhaseTransition_fderiv_injective (c.index : M) (c.index : M)
    c.phase e c.smooth c.inverse_smooth he hi hpc hpi
  change Function.Injective (fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (c.index : M) e) (c.coordinate p)) at hI
  have hIv : fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (c.index : M) e)
      (c.coordinate p) dy ≠ 0 := fun hz => hdy (hI (by simpa only [map_zero] using hz))
  have hIw : fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (c.index : M) e)
      (c.coordinate p) w ≠ 0 := fun hz => hw (hI (by simpa only [map_zero] using hz))
  have ht := B.phase_intrinsic_crossing_transition B c.index c.index c.phase e
    c.smooth c.inverse_smooth he hi hF hx
    (by rw [(surfacePhaseChart (c.index : M) c.phase).left_inv hpc]; exact c.active p hc) (by rw [(surfacePhaseChart (c.index : M) c.phase).left_inv hpc]; exact c.active p hc) dy w
  have htp : surfacePhaseTransition (c.index : M) c.phase (c.index : M) e (c.coordinate p) =
      coordinateChart (c.index : M) p :=
    surfacePhaseTransition_apply (c.index : M) (c.index : M) c.phase e hpc
  have hg := B.phaseRealChartMap_surface_germ c.index e F
    ((surfacePhaseChart (c.index : M) e).map_source hpi)
    (by rw [(surfacePhaseChart (c.index : M) e).left_inv hpi]; exact c.active p hc)
  rw [surfacePhaseMap_refl] at hg
  have hh := orderedCrossing_intrinsic_germ hg
    (fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (c.index : M) e) (c.coordinate p) dy)
    (fderiv ℝ (surfacePhaseTransition (c.index : M) c.phase (c.index : M) e) (c.coordinate p) w)
  dsimp only at ht
  change c.crossing d F p = _ at ht
  rw [show surfacePhaseChart (c.index : M) c.phase p = c.coordinate p from rfl] at ht
  rw [surfacePhaseChart_refl_apply] at hh
  rw [ht,htp]
  rw [hh]
  exact hpos _ _ hIv hIw
end PhaseBoundaryCurve
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem reference_circular_starting_family (g : SmoothMetric M) {I : M → Space}
    (hI : ContMDiff planeModel spaceModel ∞ I) (hunit : ∀ p, ‖I p‖ = 1)
    (hImm : ∀ p, Function.Injective (mfderiv planeModel spaceModel I p))
    {η : ℝ} (hη : 0 < η) :
    ∃ r D c : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ D ∧ 0 < c ∧
      A.WeightedBound 1 2 D I ∧
      A.TensorWeightedBound 1 1 η (inducedTensor (r • I)) ∧
      (∀ p v, inducedForm (r • I) p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
      ∀ (n : ℕ) (B : SmoothingAtlas M) (d : CircularFamilyGeometry B (Fin n))
        (ε : ℝ), 0 < ε →
      ∃ (G : M → Space) (g₀ : SmoothMetric M) (normal : PreferredNormal (r • G)),
        ContMDiff planeModel spaceModel ∞ G ∧ (∀ p, ‖G p‖ = 1) ∧
        IsSmoothIsometricImmersion M g₀ (r • G) ∧
        g₀.inner = inducedTensor (r • G) ∧ Nonempty (MetricGoodPhaseData g₀ (r • G)) ∧
        normal.vector = (fun p => -G p) ∧
        A.WeightedBound 1 1 ε (G-I) ∧ A.WeightedBound 1 2 D G ∧
        (∀ p v, c*g.inner p v v ≤ g₀.inner p v v) ∧
        A.TensorWeightedBound 1 1 η g₀.inner ∧
        (∀ p v, g₀.inner p v v ≤ (1/2 : ℝ)*g.inner p v v) ∧
        FiniteBoundaryGeometry d.curves (boundaryCrossingSet d.curves univ) (r • G) normal := by
  obtain ⟨r,D,c,hr,hr1,hD,hc,hIbound,hImetric,hIshort,hprep⟩ :=
    A.reference_small_metric_prepared_family g hI hunit hImm hη
  refine ⟨r,D,r^2*c,hr,hr1,hD,mul_pos (sq_pos_of_pos hr) hc,
    hIbound,hImetric,hIshort,?_⟩
  intro n B d ε hε
  let E := (boundaryCrossingSet_finite d.curves univ d.pair_finite).toFinset
  obtain ⟨a,G,normal,ha,hG,hu,hGI,hn,hclose,hbound,hlower,hmetric,hshort,hflat⟩ := hprep E ε hε
  have hbase (p : M) (v : Base) (hv : v ≠ 0) :=
    spherical_initial_boundary_geometry hG hu hr hGI p hv
  have hs : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  let g₀ := A.immersionMetric hs hGI
  have hF : IsSmoothIsometricImmersion M g₀ (r • G) := ⟨hs,fun _ _ _ => rfl⟩
  have hdata : Nonempty (MetricGoodPhaseData g₀ (r • G)) :=
    MetricGoodPhaseData.nonempty g₀ hs hGI (fun p => ⟨dy,dy,
      (hbase p dy (by simp [dy])).2.1⟩)
  have hscaled (p : M) (v : TangentSpace planeModel p) :
      (r^2*c)*g.inner p v v ≤ g₀.inner p v v := by
    change (r^2*c)*g.inner p v v ≤ inducedTensor (r • G) p v v
    rw [inducedTensor_const_smul hG r]
    change (r^2*c)*g.inner p v v ≤ r^2*inducedForm G p v v
    calc
      _ = r^2*(c*g.inner p v v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower p v) (sq_nonneg r)
  refine ⟨G,g₀,normal,hG,hu,hF,rfl,hdata,hn,hclose,hbound,hscaled,hmetric,hshort,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j p hp
    exact ((d.curves j).spherical_second_positive hr hu hF hp).2.1
  · intro j p hp
    rw [hn]
    exact ((d.curves j).spherical_second_positive hr hu hF hp).2.2
  · intro j k _ p _ hp _
    rw [hn]
    exact ((d.curves j).spherical_second_positive hr hu hF hp).1
  · intro j k _ p hp hj hk
    apply (d.curves j).crossing_pos_of_coordinate_crossings (d.curves k) hF hj hk
    have hsource : p ∈ (coordinateChart ((d.curves j).index : M)).source := by
      rw [coordinateChart_source,← chart_source]
      exact ((d.curves j).source hj).1
    have hpE : p ∈ E := by simpa only [E,Set.Finite.mem_toFinset] using hp
    exact (A.prepared_point_crossings hG hu hr hGI (a ⟨p,hpE⟩)
      (ha ⟨p,hpE⟩) (hflat ⟨p,hpE⟩).2.2 ((d.curves j).index : M) hsource).2.2
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance coefficientReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coefficientReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance coefficientReadDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coefficientReadDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coefficientReadDerivativeNormed : NormedAddCommGroup
    (JetPolynomial.Base →L[ℝ] TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coefficientReadDerivativeSpace : NormedSpace ℝ
    (JetPolynomial.Base →L[ℝ] TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coefficientReadPairNormed : NormedAddCommGroup
    ((TensorFiber →L[ℝ] ℝ) × (JetPolynomial.Base →L[ℝ] TensorFiber →L[ℝ] ℝ)) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance coefficientReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coefficientReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coefficientReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance coefficientReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def coefficientFrameRead (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) (a : B.centers × Fin 3) (y : JetPolynomial.Base) : TensorFiber →L[ℝ] ℝ :=
  B.coefficientFrame P i a ((chart (i : M)).symm y)
omit [CompactSpace M] in
lemma coefficientFrame_smoothAt
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) (a : B.centers × Fin 3) {p : M}
    (hi : p ∈ (chart (i : M)).source) (ha : p ∈ (chart (a.1 : M)).source)
    (hQ : ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p)) :
    ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] ℝ) ∞ (B.coefficientFrame P i a) p := by
  have hq := hQ.contMDiffAt.comp p
    ((chart_smooth (a.1 : M) p ha).contMDiffAt ((chart (a.1 : M)).open_source.mem_nhds ha))
  have hT := (contMDiffOn_coordChangeL (IB := planeModel) (n := ∞)
    (B.tensorTriv i) (B.tensorTriv a.1)).contMDiffAt
    ((B.tensorTriv i).open_baseSet.inter (B.tensorTriv a.1).open_baseSet |>.mem_nhds
      ⟨B.tensorTriv_domain i hi,B.tensorTriv_domain a.1 ha⟩)
  have hconst : ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] PhaseMean.Tensor) ∞
      (fun _ : M => fiberToThree) p := contMDiffAt_const
  apply (hq.clm_comp (hconst.clm_comp hT)).congr_of_eventuallyEq
  filter_upwards [((chart (i : M)).open_source.inter (chart (a.1 : M)).open_source).mem_nhds
    ⟨hi,ha⟩] with q hq
  exact B.coefficientFrame_coordChange P i a hq.1 hq.2
omit [CompactSpace M] in
lemma coefficientFrameRead_smoothAt
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) (a : B.centers × Fin 3) {p : M}
    (hi : p ∈ (chart (i : M)).source) (ha : p ∈ (chart (a.1 : M)).source)
    (hQ : ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p)) :
    ContDiffAt ℝ ∞ (B.coefficientFrameRead P i a) (chart (i : M) p) := by
  have hx := (chart (i : M)).map_source hi
  have hsym := ((chart_symm_smooth (i : M)) _ hx).contMDiffAt
    ((chart (i : M)).open_target.mem_nhds hx)
  have hout : ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] ℝ) ∞
      (B.coefficientFrame P i a) ((chart (i : M)).symm (chart (i : M) p)) := by
    rw [(chart (i : M)).left_inv hi]
    exact B.coefficientFrame_smoothAt P i a hi ha hQ
  have h := hout.comp (chart (i : M) p) hsym
  exact h.contDiffAt
 theorem coefficientFrameRead_C1_bound
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (hQ : ∀ (a : B.centers × Fin 3) p, p ∈ tsupport (B.weight a.1) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i a p,
      p ∈ tsupport (B.weight i) → p ∈ tsupport (B.weight a.1) →
      ‖B.coefficientFrameRead P i a (chart (i : M) p)‖ ≤ D ∧
      ‖fderiv ℝ (B.coefficientFrameRead P i a) (chart (i : M) p)‖ ≤ D := by
  have hb (i : B.centers) (a : B.centers × Fin 3) : ∃ D : ℝ, 1 ≤ D ∧
      ∀ p ∈ tsupport (B.weight i) ∩ tsupport (B.weight a.1),
        ‖B.coefficientFrameRead P i a (chart (i : M) p)‖ ≤ D ∧
        ‖fderiv ℝ (B.coefficientFrameRead P i a) (chart (i : M) p)‖ ≤ D := by
    let K := (chart (i : M)) '' (tsupport (B.weight i) ∩ tsupport (B.weight a.1))
    have hK : IsCompact K := ((isClosed_tsupport (B.weight i)).inter
      (isClosed_tsupport (B.weight a.1))).isCompact.image_of_continuousOn
        ((chart (i : M)).continuousOn.mono (fun _ hp => B.weight_support i hp.1))
    have hc : ContinuousOn (fun y => (B.coefficientFrameRead P i a y,
        fderiv ℝ (B.coefficientFrameRead P i a) y)) K := by
      rintro y ⟨p,hp,rfl⟩
      have hs := B.coefficientFrameRead_smoothAt P i a (B.weight_support i hp.1)
        (B.weight_support a.1 hp.2) (hQ a p hp.2)
      exact (hs.continuousAt.prodMk (hs.continuousAt_fderiv (by simp))).continuousWithinAt
    obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max 1 D,le_max_left _ _,?_⟩
    intro p hp
    have hh := (hD _ ⟨p,hp,rfl⟩).trans (le_max_right 1 D)
    exact ⟨(norm_fst_le _).trans hh,(norm_snd_le _).trans hh⟩
  choose D hD hb using fun k : B.centers × (B.centers × Fin 3) => hb k.1 k.2
  refine ⟨1+∑ k, D k,?_,?_⟩
  · have := Finset.sum_nonneg (s := Finset.univ) (fun k _ => zero_le_one.trans (hD k))
    linarith
  · intro i a p hi ha
    have hle : D (i,a) ≤ 1+∑ k, D k := by
      have := Finset.single_le_sum (fun k _ => zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
      linarith
    exact ⟨((hb (i,a) p ⟨hi,ha⟩).1).trans hle,((hb (i,a) p ⟨hi,ha⟩).2).trans hle⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
theorem coordinate_C1_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ F : M → V, ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      B.WeightedBound 1 1 D F → ∀ i p, p ∈ tsupport (B.weight i) →
        ‖F p‖ ≤ E ∧ ‖fderiv ℝ (F ∘ (chart (i : M)).symm) (chart (i : M) p)‖ ≤ E := by
  classical
  choose R hR hread using fun i : B.centers => B.vectorChartRead_bound (V := V) i 1
  let E := 1+(∑ i, R i)*D
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hR i)
  have hE : 1 ≤ E := by
    dsimp only [E]
    linarith [mul_nonneg hsum hD]
  refine ⟨E,hE,?_⟩
  intro F hF hb i p hp
  have h := hread i F 1 D zero_lt_one le_rfl hD hF hb
  have hi : R i*D ≤ E := by
    have hh := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)) hD
    dsimp only [E]
    linarith
  have hv := (h.norm_le (mem_univ (chart (i : M) p))).trans hi
  rw [B.vectorChartRead_on_support i F ⟨p,hp,rfl⟩,
    (chart (i : M)).left_inv (B.weight_support i hp)] at hv
  refine ⟨hv,?_⟩
  have hd := h.deriv_le zero_lt_one le_rfl (mem_univ (chart (i : M) p))
  simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hd
  rw [B.vectorChartRead_fderiv i hF ⟨p,hp,rfl⟩] at hd
  exact hd.trans hi
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
lemma covectorFrame_mfderiv (phi : M → ℝ) (hphi : ContMDiff planeModel 𝓘(ℝ) ∞ phi)
    (i : B.centers) {p : M} (hp : p ∈ (chart (i : M)).source) :
    B.covectorFrame i p (mfderiv planeModel 𝓘(ℝ) phi p) =
      (fderiv ℝ (phi ∘ (chart (i : M)).symm) (chart (i : M) p)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap := by
  let f := phi ∘ (chart (i : M)).symm
  have hf : ContDiffOn ℝ ∞ f (chart (i : M)).target :=
    (hphi.comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  have hx := (chart (i : M)).map_source hp
  have hfa := hf.contDiffAt ((chart (i : M)).open_target.mem_nhds hx)
  have hc := ((chart_smooth (i : M)) p hp).contMDiffAt
    ((chart (i : M)).open_source.mem_nhds hp)
  have he : phi =ᶠ[𝓝 p] (f ∘ chart (i : M)) := by
    filter_upwards [(chart (i : M)).open_source.mem_nhds hp] with q hq
    exact congrArg phi ((chart (i : M)).left_inv hq).symm
  have hd := he.mfderiv_eq (I := planeModel) (I' := 𝓘(ℝ))
  erw [mfderiv_comp p (hfa.contMDiffAt.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,B.jetChart_tangentCoordinates i hp] at hd
  have ht : p ∈ (trivializationAt Plane (TangentSpace planeModel) (i : M)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv planeModel 𝓘(ℝ) phi p)
    ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p v) = _
  rw [hd]
  change fderiv ℝ f (chart (i : M) p)
      ((EuclideanSpace.equiv (Fin 2) ℝ)
        ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p
          ((trivializationAt Plane (TangentSpace planeModel) (i : M)).symmL ℝ p v))) = _
  rw [(trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt_symmL ht]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {P X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem compact_parameter_C1 {A : Set P} {K : Set X} (hA : IsCompact A) (hK : IsCompact K)
    {F : P × X → V} (hF : ∀ z ∈ A ×ˢ K, ContDiffAt ℝ ∞ F z) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a ∈ A, ∀ x ∈ K,
      ‖F (a,x)‖ ≤ D ∧ ‖fderiv ℝ (fun y => F (a,y)) x‖ ≤ D := by
  have hc : ContinuousOn (fun z => (F z,fderiv ℝ F z)) (A ×ˢ K) := by
    intro z hz
    exact ((hF z hz).continuousAt.prodMk ((hF z hz).continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨C,hC⟩ := (hA.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro a ha x hx
  have hb := (hC (a,x) ⟨ha,hx⟩).trans (le_max_right 1 C)
  have hv := (norm_fst_le (F (a,x),fderiv ℝ F (a,x))).trans hb
  have hd := (norm_snd_le (F (a,x),fderiv ℝ F (a,x))).trans hb
  refine ⟨hv,?_⟩
  have hpair : HasFDerivAt (fun y : X => (a,y)) (ContinuousLinearMap.inr ℝ P X) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have he := ((hF (a,x) ⟨ha,hx⟩).differentiableAt (by simp)).hasFDerivAt.comp x hpair
  change ‖fderiv ℝ (F ∘ Prod.mk a) x‖ ≤ max 1 C
  rw [he.fderiv]
  calc
    _ ≤ ‖fderiv ℝ F (a,x)‖*‖ContinuousLinearMap.inr ℝ P X‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ F (a,x)‖*1 := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_inr_le_one ℝ P X) (norm_nonneg _)
    _ ≤ max 1 C := by simpa only [mul_one] using hd
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def phaseCovectorRead (i : B.centers) (phi : M → ℝ) (y : JetPolynomial.Base) : Plane →L[ℝ] ℝ :=
  (fderiv ℝ (phi ∘ (chart (i : M)).symm) y).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
omit [CompactSpace M] [T2Space M] in
lemma phaseCovectorRead_smoothOn (i : B.centers) (phi : M → ℝ)
    (hphi : ContMDiff planeModel 𝓘(ℝ) ∞ phi) :
    ContDiffOn ℝ ∞ (B.phaseCovectorRead i phi) (chart (i : M)).target := by
  have h := (hphi.comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  exact (h.fderiv_of_isOpen (chart (i : M)).open_target (m := ∞) (by simp)).clm_comp contDiffOn_const
public def circularCovectorJoint (i j : B.centers) (L : ℝ) (z : Base × JetPolynomial.Base) : Plane →L[ℝ] ℝ :=
  B.phaseCovectorRead j (B.circularPhase i 0 L) z.2+
    z.1.1 • B.phaseCovectorRead j (B.circularPhase i (1,0) 0) z.2+
    z.1.2 • B.phaseCovectorRead j (B.circularPhase i (0,1) 0) z.2
omit [CompactSpace M] [T2Space M] in
lemma circularCovectorJoint_smoothOn (i j : B.centers) (L : ℝ) :
    ContDiffOn ℝ ∞ (B.circularCovectorJoint i j L)
      (univ ×ˢ (chart (j : M)).target) := by
  have h0 := (B.phaseCovectorRead_smoothOn j _ (B.circularPhase_smooth i 0 L)).comp
    (contDiffOn_snd : ContDiffOn ℝ ∞ (fun z : Base × JetPolynomial.Base => z.2)
      (univ ×ˢ (chart (j : M)).target))
    (fun (_ : Base × JetPolynomial.Base) (hz : _ ∈ univ ×ˢ (chart (j : M)).target) => hz.2)
  have h1 := (B.phaseCovectorRead_smoothOn j _ (B.circularPhase_smooth i (1,0) 0)).comp
    (contDiffOn_snd : ContDiffOn ℝ ∞ (fun z : Base × JetPolynomial.Base => z.2)
      (univ ×ˢ (chart (j : M)).target))
    (fun (_ : Base × JetPolynomial.Base) (hz : _ ∈ univ ×ˢ (chart (j : M)).target) => hz.2)
  have h2 := (B.phaseCovectorRead_smoothOn j _ (B.circularPhase_smooth i (0,1) 0)).comp
    (contDiffOn_snd : ContDiffOn ℝ ∞ (fun z : Base × JetPolynomial.Base => z.2)
      (univ ×ˢ (chart (j : M)).target))
    (fun (_ : Base × JetPolynomial.Base) (hz : _ ∈ univ ×ˢ (chart (j : M)).target) => hz.2)
  have he1 : ContDiff ℝ ∞ (fun z : Base × JetPolynomial.Base => z.1.1) := contDiff_fst.fst
  have he2 : ContDiff ℝ ∞ (fun z : Base × JetPolynomial.Base => z.1.2) := contDiff_fst.snd
  exact (h0.add (he1.contDiffOn.smul h1)).add (he2.contDiffOn.smul h2)
omit [CompactSpace M] [T2Space M] in
lemma circularCovectorJoint_eq (i j : B.centers) (ell : Base) (L : ℝ)
    {y : JetPolynomial.Base} (hy : y ∈ (chart (j : M)).target) :
    B.phaseCovectorRead j (B.circularPhase i ell L) y = B.circularCovectorJoint i j L (ell,y) := by
  let p := (chart (j : M)).symm y
  have hp : p ∈ (chart (j : M)).source := (chart (j : M)).map_target hy
  have hpy : chart (j : M) p = y := (chart (j : M)).right_inv hy
  have h := B.circularPhase_mfderiv_sub i ell 0 L p
  have hh := congrArg (fun v : Plane →L[ℝ] ℝ => B.covectorFrame j p v) h
  unfold covectorFrame at hh
  erw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp] at hh
  change B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i ell L) p)-
      B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i 0 L) p) =
    (ell.1-0) • B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (1,0) 0) p)+
    (ell.2-0) • B.covectorFrame j p (mfderiv planeModel 𝓘(ℝ) (B.circularPhase i (0,1) 0) p) at hh
  rw [B.covectorFrame_mfderiv _ (B.circularPhase_smooth i ell L) j hp,
    B.covectorFrame_mfderiv _ (B.circularPhase_smooth i 0 L) j hp,
    B.covectorFrame_mfderiv _ (B.circularPhase_smooth i (1,0) 0) j hp,
    B.covectorFrame_mfderiv _ (B.circularPhase_smooth i (0,1) 0) j hp,hpy] at hh
  change B.phaseCovectorRead j (B.circularPhase i ell L) y-
      B.phaseCovectorRead j (B.circularPhase i 0 L) y =
    (ell.1-0) • B.phaseCovectorRead j (B.circularPhase i (1,0) 0) y+
    (ell.2-0) • B.phaseCovectorRead j (B.circularPhase i (0,1) 0) y at hh
  simp only [sub_zero] at hh
  have hh' := congrArg (fun v => v+B.phaseCovectorRead j (B.circularPhase i 0 L) y) hh
  rw [sub_add_cancel] at hh'
  rw [hh']
  unfold circularCovectorJoint
  abel
omit [T2Space M] in
theorem circular_covector_parameter_bound (i j : B.centers) (L : ℝ)
    {P : Set Base} (hP : IsCompact P) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ell ∈ P, ∀ y ∈ (B.chartWeightCompact j : Set JetPolynomial.Base),
      ‖B.phaseCovectorRead j (B.circularPhase i ell L) y‖ ≤ D ∧
      ‖fderiv ℝ (B.phaseCovectorRead j (B.circularPhase i ell L)) y‖ ≤ D := by
  have hK := (B.chartWeightCompact j).isCompact
  have hsub : (B.chartWeightCompact j : Set JetPolynomial.Base) ⊆ (chart (j : M)).target := by
    rintro y ⟨p,hp,rfl⟩
    exact (chart (j : M)).map_source (B.weight_support j hp)
  have hj := B.circularCovectorJoint_smoothOn i j L
  obtain ⟨D,hD,hbound⟩ := compact_parameter_C1 hP hK
    (fun z hz => hj.contDiffAt ((isOpen_univ.prod (chart (j : M)).open_target).mem_nhds
      ⟨mem_univ _,hsub hz.2⟩))
  refine ⟨D,hD,?_⟩
  intro ell hell y hy
  have he : B.phaseCovectorRead j (B.circularPhase i ell L) =ᶠ[𝓝 y]
      (fun x => B.circularCovectorJoint i j L (ell,x)) := by
    filter_upwards [(chart (j : M)).open_target.mem_nhds (hsub hy)] with x hx
    exact B.circularCovectorJoint_eq i j ell L hx
  rw [he.self_of_nhds,he.fderiv_eq]
  exact hbound ell hell y hy
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem perturbed_phase_C1_bound : ∃ D : ℝ, 1 ≤ D ∧
    ∀ ell : d.B.centers → Fin 3 → SmallModes.Base,
      (∀ i j, ‖ell i j-(d.P i).ξ j‖ ≤ 1) →
      ∀ (i : d.B.centers) (a : d.B.centers × Fin 3) p,
      p ∈ tsupport (d.B.weight i) →
        ‖d.B.phaseCovectorRead i (d.perturbedPhases ell a) (chart (i : M) p)‖ ≤ D ∧
        ‖fderiv ℝ (d.B.phaseCovectorRead i (d.perturbedPhases ell a)) (chart (i : M) p)‖ ≤ D := by
  classical
  choose D hD hbound using fun k : d.B.centers × (d.B.centers × Fin 3) =>
    d.B.circular_covector_parameter_bound k.2.1 k.1 (d.L k.2.1)
      (isCompact_closedBall ((d.P k.2.1).ξ k.2.2) 1)
  let E := 1+∑ k, D k
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun k _ => zero_le_one.trans (hD k))
  refine ⟨E,by dsimp only [E]; linarith,?_⟩
  intro ell hell i a p hp
  have he : ell a.1 a.2 ∈ Metric.closedBall ((d.P a.1).ξ a.2) 1 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hell a.1 a.2
  have h := hbound (i,a) (ell a.1 a.2) he (chart (i : M) p) ⟨p,hp,rfl⟩
  have hle : D (i,a) ≤ E := by
    have hh := Finset.single_le_sum (fun k _ => zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
    dsimp only [E]; linarith
  exact ⟨h.1.trans hle,h.2.trans hle⟩
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance lowerFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance lowerFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance lowerDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance lowerDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem coefficient_lower : ∃ k : ℝ, 0 < k ∧
    ∀ (a : d.B.centers × Fin 3) p, p ∈ tsupport (d.B.weight a.1) →
      k ≤ d.B.primitiveCoefficientField d.basis a p (gref.inner p) := by
  have hlocal (a : d.B.centers × Fin 3) : ∃ k : ℝ, 0 < k ∧
      ∀ y ∈ (d.B.chartWeightCompact a.1 : Set JetPolynomial.Base),
        k ≤ d.chartCoefficient a.1 a.2 y (d.chartReference a.1 y) := by
    apply (d.B.chartWeightCompact a.1).isCompact.exists_forall_le'
    · exact (d.chartCoefficient_smoothOn a.1 a.2).continuousOn.clm_apply
        (d.chartReference_smooth a.1).continuous.continuousOn
    · exact fun y hy => d.chartCoefficient_positive a.1 a.2 hy
  choose k hk hb using hlocal
  obtain ⟨K,hK,hle⟩ := finite_positive_lower hk
  refine ⟨K,hK,?_⟩
  intro a p hp
  have h := hb a (chart (a.1 : M) p) ⟨p,hp,rfl⟩
  change k a ≤ (d.basis a.1 (chart (a.1 : M) p)).Q a.2
    (fiberToThree (fiberFromThree (d.B.tensorChartRead a.1 gref.inner (chart (a.1 : M) p)))) at h
  rw [fiberToThree_fromThree,d.B.tensorChartRead_on_weight a.1 gref.inner hp] at h
  exact (hle a).trans h
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance amplitudeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance amplitudeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance amplitudeFiberComplete : CompleteSpace TensorFiber := inferInstance
local instance amplitudeDualAdd : ContinuousAdd (Plane →L[ℝ] ℝ) := inferInstance
local instance amplitudeDualSmul : ContinuousSMul ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance amplitudeFiberGroup : AddCommGroup TensorFiber := amplitudeFiberNormed.toAddCommGroup
variable {ι : Type*} [Fintype ι]
public abbrev PrimitiveAmplitudeData (ι : Type*) := PrimitiveOperatorData ι × TensorFiber
public def primitiveParameterInverse (z : PrimitiveAmplitudeData ι) : TensorFiber →L[ℝ] TensorFiber :=
  (primitiveDataOperator z.1).inverse
public def primitiveParameterCoefficient (i : ι) (z : PrimitiveAmplitudeData ι) : ℝ :=
  z.1.1.1 i (primitiveParameterInverse z z.2)
public def primitiveParameterAmplitude (i : ι) (z : PrimitiveAmplitudeData ι) : ℝ :=
  z.1.1.2 i * Real.sqrt (primitiveParameterCoefficient i z)
lemma primitiveParameterInverse_smoothAt {z : PrimitiveAmplitudeData ι}
    (hz : (primitiveDataOperator z.1).IsInvertible) :
    ContDiffAt ℝ ∞ primitiveParameterInverse z :=
  hz.contDiffAt_map_inverse.comp z
    (primitiveDataOperator_smooth.contDiffAt.comp z contDiffAt_fst)
lemma primitiveParameterCoefficient_smoothAt (i : ι) {z : PrimitiveAmplitudeData ι}
    (hz : (primitiveDataOperator z.1).IsInvertible) :
    ContDiffAt ℝ ∞ (primitiveParameterCoefficient i) z := by
  have hq : ContDiff ℝ ∞ (fun w : PrimitiveAmplitudeData ι => w.1.1.1 i) := by
    exact (contDiff_apply ℝ (TensorFiber →L[ℝ] ℝ) i).comp
      (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  exact hq.contDiffAt.clm_apply
    ((primitiveParameterInverse_smoothAt hz).clm_apply contDiffAt_snd)
lemma primitiveParameterAmplitude_smoothAt (i : ι) {z : PrimitiveAmplitudeData ι}
    (hz : (primitiveDataOperator z.1).IsInvertible)
    (hp : 0 < primitiveParameterCoefficient i z) :
    ContDiffAt ℝ ∞ (primitiveParameterAmplitude i) z := by
  have hw : ContDiff ℝ ∞ (fun w : PrimitiveAmplitudeData ι => w.1.1.2 i) := by
    exact (contDiff_apply ℝ ℝ i).comp
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  exact hw.contDiffAt.mul ((Real.contDiffAt_sqrt hp.ne').comp z
    (primitiveParameterCoefficient_smoothAt i hz))
private def parameterNormData (i : ι) (z : PrimitiveAmplitudeData ι) :=
  (primitiveParameterInverse z,
    (fderiv ℝ primitiveParameterInverse z,
      (primitiveParameterAmplitude i z, fderiv ℝ (primitiveParameterAmplitude i) z)))
private lemma parameterNormData_continuousAt (i : ι) {z : PrimitiveAmplitudeData ι}
    (hz : (primitiveDataOperator z.1).IsInvertible)
    (hp : 0 < primitiveParameterCoefficient i z) :
    ContinuousAt (parameterNormData i) z := by
  have hi := primitiveParameterInverse_smoothAt hz
  have ha := primitiveParameterAmplitude_smoothAt i hz hp
  exact hi.continuousAt.prodMk
    ((hi.continuousAt_fderiv (by simp)).prodMk
      (ha.continuousAt.prodMk (ha.continuousAt_fderiv (by simp))))
theorem compact_primitive_amplitude_C1 (i : ι) {K : Set (PrimitiveAmplitudeData ι)}
    (hK : IsCompact K)
    (hgood : ∀ z ∈ K, (primitiveDataOperator z.1).IsInvertible ∧
      0 < primitiveParameterCoefficient i z) :
    ∃ eps C : ℝ, 0 < eps ∧ 1 ≤ C ∧
      ∀ z ∈ K, ∀ z' : PrimitiveAmplitudeData ι, ‖z'-z‖ < eps →
        (primitiveDataOperator z'.1).IsInvertible ∧
        0 < primitiveParameterCoefficient i z' ∧
        ‖primitiveParameterInverse z'‖ ≤ C ∧
        ‖fderiv ℝ primitiveParameterInverse z'‖ ≤ C ∧
        |primitiveParameterAmplitude i z'| ≤ C ∧
        ‖fderiv ℝ (primitiveParameterAmplitude i) z'‖ ≤ C := by
  have hc : ContinuousOn (parameterNormData i) K := fun z hz =>
    (parameterNormData_continuousAt i (hgood z hz).1 (hgood z hz).2).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := parameterNormData i) hc
  let C : ℝ := max 1 (B+1)
  let O : Set (PrimitiveAmplitudeData ι) := {z |
    (primitiveDataOperator z.1).IsInvertible ∧
    0 < primitiveParameterCoefficient i z ∧ ‖parameterNormData i z‖ < C}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hg : ∀ᶠ w in 𝓝 z,
        (primitiveDataOperator w.1).IsInvertible ∧
          0 < primitiveParameterCoefficient i w :=
      (isOpen_primitiveDataPositive i).eventually_mem ⟨hz.1,hz.2.1⟩
    have hnorm : ContinuousAt (fun w => ‖parameterNormData i w‖) z :=
      ContinuousAt.norm (f := parameterNormData i)
        (parameterNormData_continuousAt i hz.1 hz.2.1)
    have hn : ∀ᶠ w in 𝓝 z, ‖parameterNormData i w‖ < C :=
      hnorm.eventually (gt_mem_nhds hz.2.2)
    exact (hg.and hn).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  have hKO : K ⊆ O := by
    intro z hz
    refine ⟨(hgood z hz).1,(hgood z hz).2,?_⟩
    exact (hB z hz).trans_lt ((lt_add_one B).trans_le (le_max_right _ _))
  obtain ⟨eps,heps,hnear⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨eps,C,heps,le_max_left _ _,?_⟩
  intro z hz z' hdist
  have hmem : z' ∈ O := hnear (Metric.mem_thickening_iff.mpr
    ⟨z,hz,by simpa only [dist_eq_norm] using hdist⟩)
  have hb : ‖parameterNormData i z'‖ ≤ C := hmem.2.2.le
  have hinv := (norm_fst_le (parameterNormData i z')).trans hb
  have hder := (norm_fst_le (parameterNormData i z').2).trans
    ((norm_snd_le (parameterNormData i z')).trans hb)
  have ha := (norm_fst_le (parameterNormData i z').2.2).trans
    ((norm_snd_le (parameterNormData i z').2).trans
      ((norm_snd_le (parameterNormData i z')).trans hb))
  have had := (norm_snd_le (parameterNormData i z').2.2).trans
    ((norm_snd_le (parameterNormData i z').2).trans
      ((norm_snd_le (parameterNormData i z')).trans hb))
  change ‖primitiveParameterAmplitude i z'‖ ≤ C at ha
  exact ⟨hmem.1,hmem.2.1,hinv,hder,by simpa only [Real.norm_eq_abs] using ha,had⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance coordinateDataFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coordinateDataFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance coordinateDataDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordinateDataDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordinateDataSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance coordinateDataSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def primitiveCoordinateData
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (u : ∀ p : M, CovariantTwoTensor p) (i : B.centers)
    (S : Set (B.centers × Fin 3)) (y : JetPolynomial.Base) :
    PrimitiveAmplitudeData (B.centers × Fin 3) := by
  classical
  exact (((fun a => if a ∈ S then B.coefficientFrameRead P i a y else 0,
    fun a => psi a ((chart (i : M)).symm y)),
    fun a => if a ∈ S then B.phaseCovectorRead i (phi a) y else 0),
    (B.tensorTriv i).continuousLinearMapAt ℝ ((chart (i : M)).symm y)
      (u ((chart (i : M)).symm y)))
omit [CompactSpace M] in
lemma primitiveCoordinateData_operator
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (u : ∀ p : M, CovariantTwoTensor p) (i : B.centers)
    (S : Set (B.centers × Fin 3)) {p : M} (hp : p ∈ (chart (i : M)).source)
    (hz : ∀ a ∉ S, psi a p = 0) :
    primitiveDataOperator (B.primitiveCoordinateData P psi phi u i S (chart (i : M) p)).1 =
      B.tensorOperatorFrame i p (B.primitiveFullOperator P psi phi p) := by
  classical
  rw [B.primitiveFullOperator_frame P psi phi i hp,
    completedPrimitiveOperator_mask _ _ _ (fun _ => 0) S hz]
  unfold primitiveCoordinateData primitiveDataOperator
  rw [(chart (i : M)).left_inv hp]
  simp only [coefficientFrameRead,(chart (i : M)).left_inv hp]
  congr 1
  funext a
  split_ifs with ha
  · exact (B.covectorFrame_mfderiv (phi a) (hphi a) i hp).symm
  · rfl
omit [CompactSpace M] in
lemma coefficientFrame_inverse
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) (a : B.centers × Fin 3) {p : M}
    (hp : p ∈ (chart (i : M)).source)
    (T : CovariantTwoTensor p →L[ℝ] CovariantTwoTensor p) (H : CovariantTwoTensor p) :
    B.coefficientFrame P i a p
      ((B.tensorOperatorFrame i p T).inverse ((B.tensorTriv i).continuousLinearMapAt ℝ p H)) =
      B.primitiveCoefficientField P a p (T.inverse H) := by
  rw [B.tensorOperatorFrame_inverse_apply i hp T H]
  change B.primitiveCoefficientField P a p
    ((B.tensorTriv i).symmL ℝ p ((B.tensorTriv i).continuousLinearMapAt ℝ p (T.inverse H))) = _
  erw [(B.tensorTriv i).symmL_continuousLinearMapAt (B.tensorTriv_domain i hp)]
omit [CompactSpace M] in
lemma primitiveCoordinateData_amplitude
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (u : ∀ p : M, CovariantTwoTensor p) (i : B.centers)
    (S : Set (B.centers × Fin 3)) (a : B.centers × Fin 3) (ha : a ∈ S)
    {p : M} (hp : p ∈ (chart (i : M)).source) (hz : ∀ b ∉ S, psi b p = 0) :
    primitiveParameterAmplitude a (B.primitiveCoordinateData P psi phi u i S (chart (i : M) p)) =
      B.correctedPrimitiveAmplitude P psi phi u a p := by
  classical
  unfold primitiveParameterAmplitude primitiveParameterCoefficient primitiveParameterInverse
  rw [B.primitiveCoordinateData_operator P psi phi hphi u i S hp hz]
  change psi a ((chart (i : M)).symm (chart (i : M) p)) *
    Real.sqrt ((if a ∈ S then B.coefficientFrameRead P i a (chart (i : M) p) else 0)
      ((B.tensorOperatorFrame i p (B.primitiveFullOperator P psi phi p)).inverse
        ((B.tensorTriv i).continuousLinearMapAt ℝ ((chart (i : M)).symm (chart (i : M) p))
          (u ((chart (i : M)).symm (chart (i : M) p)))))) = _
  rw [if_pos ha,(chart (i : M)).left_inv hp]
  unfold coefficientFrameRead
  rw [(chart (i : M)).left_inv hp,B.coefficientFrame_inverse P i a hp]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance refDataFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance refDataFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance refDataDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance refDataDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance refDataDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance refDataDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance refDataSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance refDataSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
public def coordinateReference (i : d.B.centers) (p : M) : PrimitiveAmplitudeData (d.B.centers × Fin 3) :=
  d.B.primitiveCoordinateData d.basis (fun a => d.B.weight a.1) d.globalPhases gref.inner i
    {a | p ∈ tsupport (d.B.weight a.1)} (chart (i : M) p)
omit [CompactSpace M] in
lemma coordinateReference_identity (i : d.B.centers) {p : M}
    (hp : p ∈ tsupport (d.B.weight i)) :
    primitiveDataOperator (d.coordinateReference i p).1 = ContinuousLinearMap.id ℝ TensorFiber := by
  classical
  unfold coordinateReference
  rw [d.B.primitiveCoordinateData_operator d.basis (fun a => d.B.weight a.1) d.globalPhases
    (fun a => d.B.curvedAtlasPhase_smooth d.localPhases
      (fun _ _ => PhaseGeometry.centeredConvexPhase_smooth _ _ _) a)
    gref.inner i {a | p ∈ tsupport (d.B.weight a.1)} (d.B.weight_support i hp)
    (fun a ha => image_eq_zero_of_notMem_tsupport ha),d.operator_identity]
  apply ContinuousLinearMap.ext
  intro H
  change (d.B.tensorTriv i).continuousLinearMapAt ℝ p ((d.B.tensorTriv i).symmL ℝ p H) = H
  exact (d.B.tensorTriv i).continuousLinearMapAt_symmL (R := ℝ)
    (d.B.tensorTriv_domain i (d.B.weight_support i hp)) H
omit [CompactSpace M] [T2Space M] in
lemma coordinateReference_coefficient (i : d.B.centers) (a : d.B.centers × Fin 3)
    {p : M} (hi : p ∈ tsupport (d.B.weight i)) (ha : p ∈ tsupport (d.B.weight a.1)) :
    (d.coordinateReference i p).1.1.1 a (d.coordinateReference i p).2 =
      d.B.primitiveCoefficientField d.basis a p (gref.inner p) := by
  classical
  unfold coordinateReference SmoothingAtlas.primitiveCoordinateData
  simp only [Set.mem_ofPred_eq,if_pos ha]
  unfold SmoothingAtlas.coefficientFrameRead SmoothingAtlas.coefficientFrame
  rw [(chart (i : M)).left_inv (d.B.weight_support i hi)]
  change d.B.primitiveCoefficientField d.basis a p
    ((d.B.tensorTriv i).symmL ℝ p ((d.B.tensorTriv i).continuousLinearMapAt ℝ p (gref.inner p))) = _
  erw [(d.B.tensorTriv i).symmL_continuousLinearMapAt (d.B.tensorTriv_domain i (d.B.weight_support i hi))]
lemma coordinateReference_bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ i p,
    p ∈ tsupport (d.B.weight i) → ‖d.coordinateReference i p‖ ≤ D := by
  classical
  obtain ⟨Dq,hDq,hq⟩ := d.B.coefficientFrame_bound d.basis
    (fun a _p hp => d.basis_smooth a.1 hp a.2)
  choose Dv hDv hv using fun a => d.B.covectorFrame_bound (d.globalPhases a)
    (d.B.curvedAtlasPhase_smooth d.localPhases (fun _ _ => PhaseGeometry.centeredConvexPhase_smooth _ _ _) a)
  choose H hH using fun i => (d.B.chartWeightCompact i).isCompact.exists_bound_of_continuousOn
    (d.chartReference_smooth i).continuous.continuousOn
  let D := 1+Dq+(∑ a, Dv a)+(∑ i, |H i|)
  have hsumv := Finset.sum_nonneg (s := Finset.univ) (fun a _ => zero_le_one.trans (hDv a))
  have hsumH := Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (H i))
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hqD : Dq ≤ D := by dsimp only [D]; linarith
  have hvD (a : d.B.centers × Fin 3) : Dv a ≤ D := by
    have hh := Finset.single_le_sum (fun a _ => zero_le_one.trans (hDv a)) (Finset.mem_univ a)
    dsimp only [D]; linarith
  have hHD (i : d.B.centers) : H i ≤ D := by
    have hh := Finset.single_le_sum (fun i _ => abs_nonneg (H i)) (Finset.mem_univ i)
    have := le_abs_self (H i)
    dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro i p hp
  have hs := d.B.weight_support i hp
  have hn : 0 ≤ D := zero_le_one.trans hD
  unfold coordinateReference SmoothingAtlas.primitiveCoordinateData
  simp only [(chart (i : M)).left_inv hs]
  apply max_le
  · apply max_le
    · apply max_le
      · apply (pi_norm_le_iff_of_nonneg hn).mpr
        intro a
        change ‖if p ∈ tsupport (d.B.weight a.1) then
          d.B.coefficientFrameRead d.basis i a (chart (i : M) p) else 0‖ ≤ D
        split_ifs with ha
        · change ‖d.B.coefficientFrame d.basis i a ((chart (i : M)).symm (chart (i : M) p))‖ ≤ D
          rw [(chart (i : M)).left_inv hs]
          exact (hq i a p hp ha).trans hqD
        · simpa only [norm_zero] using hn
      · apply (pi_norm_le_iff_of_nonneg hn).mpr
        intro a
        have hh := Finset.single_le_sum (fun b _ => sq_nonneg (d.B.weight b p)) (Finset.mem_univ a.1)
        rw [d.B.partition p] at hh
        have hab : |d.B.weight a.1 p| ≤ 1 := by nlinarith [sq_abs (d.B.weight a.1 p),abs_nonneg (d.B.weight a.1 p)]
        exact (show ‖d.B.weight a.1 p‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hab).trans hD
    · apply (pi_norm_le_iff_of_nonneg hn).mpr
      intro a
      change ‖if p ∈ tsupport (d.B.weight a.1) then
        d.B.phaseCovectorRead i (d.globalPhases a) (chart (i : M) p) else 0‖ ≤ D
      split_ifs with ha
      · have he := d.B.covectorFrame_mfderiv (d.globalPhases a)
          (d.B.curvedAtlasPhase_smooth d.localPhases (fun _ _ => PhaseGeometry.centeredConvexPhase_smooth _ _ _) a) i hs
        unfold SmoothingAtlas.phaseCovectorRead
        rw [← he]
        exact (hv a i p hp).trans (hvD a)
      · simpa only [norm_zero] using hn
  · change ‖(d.B.tensorTriv i).continuousLinearMapAt ℝ
      ((chart (i : M)).symm (chart (i : M) p))
      (gref.inner ((chart (i : M)).symm (chart (i : M) p)))‖ ≤ D
    rw [(chart (i : M)).left_inv hs,d.B.tensor_frame_read i gref.inner gref.symm hp]
    exact (hH i (chart (i : M) p) ⟨p,hp,rfl⟩).trans (hHD i)
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance boundedAmplitudeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance boundedAmplitudeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance boundedAmplitudeDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance boundedAmplitudeDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance boundedAmplitudeGroup : AddCommGroup TensorFiber := boundedAmplitudeFiberNormed.toAddCommGroup
local instance boundedAmplitudeComplete : CompleteSpace TensorFiber := inferInstance
local instance boundedFiberFinite : FiniteDimensional ℝ TensorFiber := inferInstance
local instance boundedDualFinite : FiniteDimensional ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance boundedCovectorFinite : FiniteDimensional ℝ (Plane →L[ℝ] ℝ) := inferInstance
variable {ι : Type*} [Fintype ι]
local instance boundedDualFamilyFinite : FiniteDimensional ℝ (ι → TensorFiber →L[ℝ] ℝ) := inferInstance
local instance boundedCovectorFamilyFinite : FiniteDimensional ℝ (ι → Plane →L[ℝ] ℝ) := inferInstance
local instance boundedOperatorDataFinite : FiniteDimensional ℝ (PrimitiveOperatorData ι) := inferInstance
local instance boundedDataFinite : FiniteDimensional ℝ (PrimitiveAmplitudeData ι) := inferInstance
local instance boundedDataProper : ProperSpace (PrimitiveAmplitudeData ι) :=
  FiniteDimensional.proper ℝ (PrimitiveAmplitudeData ι)
local instance boundedDataNormed : NormedAddCommGroup (PrimitiveAmplitudeData ι) := inferInstance
local instance boundedDataSpace : NormedSpace ℝ (PrimitiveAmplitudeData ι) := inferInstance
public def boundedPrimitiveReference (i : ι) (D k : ℝ) : Set (PrimitiveAmplitudeData ι) :=
  {z | ‖z‖ ≤ D ∧ primitiveDataOperator z.1 = ContinuousLinearMap.id ℝ TensorFiber ∧
      k ≤ z.1.1.1 i z.2}
lemma boundedPrimitiveReference_compact (i : ι) (D k : ℝ) :
    IsCompact (boundedPrimitiveReference i D k) := by
  have hq : Continuous (fun z : PrimitiveAmplitudeData ι => z.1.1.1 i z.2) := by
    have h : Continuous (fun z : PrimitiveAmplitudeData ι => z.1.1.1 i) := by fun_prop
    exact h.clm_apply continuous_snd
  have hclosed : IsClosed (boundedPrimitiveReference i D k) :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (primitiveDataOperator_smooth.continuous.comp continuous_fst) continuous_const).inter
        (isClosed_le continuous_const hq))
  exact (isCompact_closedBall (0 : PrimitiveAmplitudeData ι) D).of_isClosed_subset
    hclosed (fun z hz => by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1)
lemma boundedPrimitiveReference_good (i : ι) (D : ℝ) {k : ℝ} (hk : 0 < k)
    {z : PrimitiveAmplitudeData ι} (hz : z ∈ boundedPrimitiveReference i D k) :
    (primitiveDataOperator z.1).IsInvertible ∧ 0 < primitiveParameterCoefficient i z := by
  change (primitiveDataOperator z.1).IsInvertible ∧
    0 < z.1.1.1 i ((primitiveDataOperator z.1).inverse z.2)
  rw [hz.2.1,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]
  exact ⟨⟨ContinuousLinearEquiv.refl ℝ TensorFiber,rfl⟩,hk.trans_le hz.2.2⟩
theorem bounded_primitive_amplitude_C1 (i : ι) (D : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ eps C : ℝ, 0 < eps ∧ 1 ≤ C ∧
      ∀ z : PrimitiveAmplitudeData ι, ‖z‖ ≤ D →
      primitiveDataOperator z.1 = ContinuousLinearMap.id ℝ TensorFiber →
      k ≤ z.1.1.1 i z.2 → ∀ z' : PrimitiveAmplitudeData ι, ‖z'-z‖ < eps →
        (primitiveDataOperator z'.1).IsInvertible ∧
        0 < primitiveParameterCoefficient i z' ∧
        ‖primitiveParameterInverse z'‖ ≤ C ∧
        ‖fderiv ℝ primitiveParameterInverse z'‖ ≤ C ∧
        |primitiveParameterAmplitude i z'| ≤ C ∧
        ‖fderiv ℝ (primitiveParameterAmplitude i) z'‖ ≤ C := by
  obtain ⟨eps,C,heps,hC,hbound⟩ := compact_primitive_amplitude_C1 i
    (boundedPrimitiveReference_compact i D k)
    (fun _ hz => boundedPrimitiveReference_good i D hk hz)
  exact ⟨eps,C,heps,hC,fun z hn hi hp z' hd => hbound z ⟨hn,hi,hp⟩ z' hd⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance amplitudeMarginFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance amplitudeMarginFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem amplitude_parameter_margin : ∃ eps R : ℝ, 0 < eps ∧ 1 ≤ R ∧
    ∀ i p, p ∈ tsupport (d.B.weight i) → ∀ a : d.B.centers × Fin 3,
      p ∈ tsupport (d.B.weight a.1) → ∀ z : PrimitiveAmplitudeData (d.B.centers × Fin 3),
      ‖z-d.coordinateReference i p‖ < eps →
        (primitiveDataOperator z.1).IsInvertible ∧
        0 < primitiveParameterCoefficient a z ∧
        |primitiveParameterAmplitude a z| ≤ R ∧
        ‖fderiv ℝ (primitiveParameterAmplitude a) z‖ ≤ R := by
  classical
  obtain ⟨D,hD,hbound⟩ := d.coordinateReference_bound
  obtain ⟨k,hk,hlower⟩ := d.coefficient_lower
  choose eps R heps hR hnear using fun a : d.B.centers × Fin 3 =>
    bounded_primitive_amplitude_C1 a D hk
  obtain ⟨eta,heta,hle⟩ := finite_positive_lower heps
  let Q : ℝ := 1+∑ a, R a
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun a _ => zero_le_one.trans (hR a))
  refine ⟨eta,Q,heta,by dsimp only [Q]; linarith,?_⟩
  intro i p hp a ha z hz
  have hcoeff : k ≤ (d.coordinateReference i p).1.1.1 a (d.coordinateReference i p).2 := by
    rw [d.coordinateReference_coefficient i a hp ha]
    exact hlower a p ha
  obtain ⟨hi,hpos,_,_,hv,hd⟩ := hnear a (d.coordinateReference i p) (hbound i p hp)
    (d.coordinateReference_identity i hp) hcoeff z (hz.trans_le (hle a))
  have hRQ : R a ≤ Q := by
    have hh := Finset.single_le_sum (fun b _ => zero_le_one.trans (hR b)) (Finset.mem_univ a)
    dsimp only [Q]; linarith
  exact ⟨hi,hpos,hv.trans hRQ,hd.trans hRQ⟩
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance coordToleranceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coordToleranceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance coordToleranceDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordToleranceDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordToleranceSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance coordToleranceSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
lemma primitiveCoordinateData_sub_lt
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi psi0 phi phi0 : (B.centers × Fin 3) → M → ℝ)
    (u u0 : ∀ p : M, CovariantTwoTensor p) (i : B.centers)
    (S : Set (B.centers × Fin 3)) {p : M} (hp : p ∈ (chart (i : M)).source)
    {eps : ℝ} (heps : 0 < eps)
    (hw : ∀ a, |psi a p-psi0 a p| < eps)
    (hv : ∀ a ∈ S, ‖B.phaseCovectorRead i (phi a) (chart (i : M) p)-
      B.phaseCovectorRead i (phi0 a) (chart (i : M) p)‖ < eps)
    (hH : ‖(B.tensorTriv i).continuousLinearMapAt ℝ p (u p)-
      (B.tensorTriv i).continuousLinearMapAt ℝ p (u0 p)‖ < eps) :
    ‖B.primitiveCoordinateData P psi phi u i S (chart (i : M) p)-
      B.primitiveCoordinateData P psi0 phi0 u0 i S (chart (i : M) p)‖ < eps := by
  classical
  let q := fun a => if a ∈ S then B.coefficientFrameRead P i a (chart (i : M) p) else 0
  let v := fun a => if a ∈ S then B.phaseCovectorRead i (phi a) (chart (i : M) p) else 0
  let v0 := fun a => if a ∈ S then B.phaseCovectorRead i (phi0 a) (chart (i : M) p) else 0
  unfold primitiveCoordinateData
  rw [(chart (i : M)).left_inv hp]
  change max (max (max ‖q-q‖ ‖(fun a => psi a p)-(fun a => psi0 a p)‖) ‖v-v0‖)
    ‖(B.tensorTriv i).continuousLinearMapAt ℝ p (u p)-
      (B.tensorTriv i).continuousLinearMapAt ℝ p (u0 p)‖ < eps
  rw [sub_self,norm_zero]
  refine max_lt (max_lt (max_lt heps ?_) ?_) hH
  · apply (pi_norm_lt_iff heps).mpr
    intro a
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hw a
  · apply (pi_norm_lt_iff heps).mpr
    intro a
    dsimp only [v,v0,Pi.sub_apply]
    split_ifs with ha
    · exact hv a ha
    · simpa only [sub_self,norm_zero] using heps
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance actualParamFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance actualParamFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance actualParamDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance actualParamDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance actualParamSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance actualParamSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem actual_amplitude_parameter_bound {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F)) :
    ∃ pt wt mt R : ℝ, 0 < pt ∧ 0 < wt ∧ 0 < mt ∧ 1 ≤ R ∧
      ∀ (ell : d.B.centers → Fin 3 → SmallModes.Base) (psi : (d.B.centers × Fin 3) → M → ℝ),
      (∀ i j, ‖ell i j-(d.P i).ξ j‖ < pt) →
      (∀ a p, |psi a p-d.B.weight a.1 p| < wt) →
      ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 1 mt (G-F) →
      ∀ i p, p ∈ tsupport (d.B.weight i) → ∀ a : d.B.centers × Fin 3,
      p ∈ tsupport (d.B.weight a.1) →
      let z := d.B.primitiveCoordinateData d.basis psi (d.perturbedPhases ell)
        (g.inner-inducedTensor (r • G)) i {b | p ∈ tsupport (d.B.weight b.1)} (chart (i : M) p)
      (primitiveDataOperator z.1).IsInvertible ∧ 0 < primitiveParameterCoefficient a z ∧
        |primitiveParameterAmplitude a z| ≤ R ∧
        ‖fderiv ℝ (primitiveParameterAmplitude a) z‖ ≤ R := by
  obtain ⟨eps,R,heps,hR,hmargin⟩ := d.amplitude_parameter_margin
  obtain ⟨D,hD,hphase⟩ := d.B.circularPhase_frame_bound
  obtain ⟨mt,hmt,hmetric⟩ := d.metric_frame_tolerance hF r href heps
  have hDp : 0 < D+1 := by linarith
  refine ⟨eps/(D+1),eps,mt,R,div_pos heps hDp,heps,hmt,hR,?_⟩
  intro ell psi hell hw G hG hnear i p hp a ha
  apply hmargin i p hp a ha
  apply d.B.primitiveCoordinateData_sub_lt d.basis psi (fun b => d.B.weight b.1)
    (d.perturbedPhases ell) d.globalPhases (g.inner-inducedTensor (r • G)) gref.inner i
    {b | p ∈ tsupport (d.B.weight b.1)} (d.B.weight_support i hp) heps (fun b => hw b p)
  · intro b _hb
    have hs := d.B.weight_support i hp
    have he := (d.B.covectorFrame_mfderiv (d.B.circularPhase b.1 (ell b.1 b.2) (d.L b.1))
      (d.B.circularPhase_smooth _ _ _) i hs)
    have he0 := (d.B.covectorFrame_mfderiv (d.B.circularPhase b.1 ((d.P b.1).ξ b.2) (d.L b.1))
      (d.B.circularPhase_smooth _ _ _) i hs)
    change ‖d.B.phaseCovectorRead i (d.B.circularPhase b.1 (ell b.1 b.2) (d.L b.1)) (chart (i : M) p)-
      d.B.phaseCovectorRead i (d.B.circularPhase b.1 ((d.P b.1).ξ b.2) (d.L b.1)) (chart (i : M) p)‖ < eps
    simp only [SmoothingAtlas.phaseCovectorRead]
    rw [← he,← he0]
    have hb := hphase b.1 i p hp (ell b.1 b.2) ((d.P b.1).ξ b.2) (d.L b.1)
    have ht := (lt_div_iff₀ hDp).mp (hell b.1 b.2)
    have hn := norm_nonneg (ell b.1 b.2-(d.P b.1).ξ b.2)
    exact hb.trans_lt (by nlinarith)
  · have h := hmetric G hG hnear i p hp
    rw [d.B.tensor_frame_read i gref.inner gref.symm hp]
    exact h
end ReferenceCircularAtlas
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
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
lemma correctedAmplitude_zero_coordinate
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (u : ∀ p : M, CovariantTwoTensor p)
    (hs : ∀ a, tsupport (psi a) ⊆ tsupport (B.weight a.1))
    (i : B.centers) (a : B.centers × Fin 3) {p : M}
    (hi : p ∈ (chart (i : M)).source) (ha : p ∉ tsupport (B.weight a.1)) :
    B.correctedPrimitiveAmplitude P psi phi u a p = 0 ∧
      fderiv ℝ (B.correctedPrimitiveAmplitude P psi phi u a ∘ (chart (i : M)).symm)
        (chart (i : M) p) = 0 := by
  have hn : p ∉ tsupport (B.correctedPrimitiveAmplitude P psi phi u a) := by
    intro hp
    exact ha (hs a (tsupport_mul_subset_left hp))
  have hz := notMem_tsupport_iff_eventuallyEq.mp hn
  have hc : Tendsto (chart (i : M)).symm (𝓝 (chart (i : M) p)) (𝓝 p) := by
    have h := ((chart (i : M)).continuousOn_symm _ ((chart (i : M)).map_source hi)).continuousAt
      ((chart (i : M)).open_target.mem_nhds ((chart (i : M)).map_source hi))
    simpa only [(chart (i : M)).left_inv hi] using h.tendsto
  have he : (B.correctedPrimitiveAmplitude P psi phi u a ∘ (chart (i : M)).symm) =ᶠ[𝓝 (chart (i : M) p)]
      (fun _ => 0) := hz.comp_tendsto hc
  exact ⟨hz.self_of_nhds,(he.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply _)⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance ampChainFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance ampChainFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance ampChainTensorDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance ampChainTensorDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance ampChainPlaneDualNormed : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance ampChainPlaneDualSpace : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance ampChainFiberT2 : T2Space TensorFiber := inferInstance
local instance ampChainTensorDualT2 : T2Space (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance ampChainPlaneDualT2 : T2Space (Plane →L[ℝ] ℝ) := inferInstance
variable {ι : Type*} [Fintype ι]
local instance ampChainDataNormed : NormedAddCommGroup (PrimitiveAmplitudeData ι) := inferInstance
local instance ampChainDataSpace : NormedSpace ℝ (PrimitiveAmplitudeData ι) := inferInstance
local instance ampChainDataDualNormed : NormedAddCommGroup (PrimitiveAmplitudeData ι →L[ℝ] ℝ) := inferInstance
local instance ampChainDataDualSpace : NormedSpace ℝ (PrimitiveAmplitudeData ι →L[ℝ] ℝ) := inferInstance
local instance ampChainDataT2 : T2Space (PrimitiveAmplitudeData ι) := inferInstance
theorem primitive_amplitude_chain_bound (a : ι)
    (F : JetPolynomial.Base → PrimitiveAmplitudeData ι) (x : JetPolynomial.Base)
    (hF : ContDiffAt ℝ ∞ F x) (hi : (primitiveDataOperator (F x).1).IsInvertible)
    (hp : 0 < primitiveParameterCoefficient a (F x))
    {R D : ℝ} (hR : ‖fderiv ℝ (primitiveParameterAmplitude a) (F x)‖ ≤ R)
    (hD : ‖fderiv ℝ F x‖ ≤ D) :
    ‖fderiv ℝ (primitiveParameterAmplitude a ∘ F) x‖ ≤ R*D := by
  have ho := primitiveParameterAmplitude_smoothAt a hi hp
  have hRp : 0 ≤ R := (norm_nonneg (fderiv ℝ (primitiveParameterAmplitude a) (F x))).trans hR
  rw [fderiv_comp x (ho.differentiableAt (by simp)) (hF.differentiableAt (by simp))]
  calc
    _ ≤ ‖fderiv ℝ (primitiveParameterAmplitude a) (F x)‖*‖fderiv ℝ F x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ R*D := mul_le_mul hR hD (norm_nonneg _) hRp
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance tensorReadBoundsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance tensorReadBoundsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance tensorReadBoundsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance tensorReadBoundsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance tensorReadBoundsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance tensorReadBoundsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
public def tensorFrameRead (i : B.centers) (u : ∀ p : M, CovariantTwoTensor p)
    (y : JetPolynomial.Base) : TensorFiber :=
  (B.tensorTriv i).continuousLinearMapAt ℝ ((chart (i : M)).symm y)
    (u ((chart (i : M)).symm y))
omit [CompactSpace M] in
lemma tensorFrameRead_smoothOn (i : B.centers) (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    ContDiffOn ℝ ∞ (B.tensorFrameRead i u) (chart (i : M)).target := by
  have h := (B.bundleComponent_smooth_on B.tensorTriv B.tensorTriv_domain i hu).comp
    (chart_symm_smooth (i : M)) (fun _ hx => (chart (i : M)).map_target hx)
  exact h.contDiffOn
lemma tensorFrameRead_jets (i : B.centers) (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hsym : ∀ p v w, u p v w = u p w v) (m : ℕ)
    {y : JetPolynomial.Base} (hy : y ∈ (B.chartWeightCompact i : Set JetPolynomial.Base)) :
    iteratedFDeriv ℝ m (fiberFromThree ∘ B.tensorChartRead i u) y =
      iteratedFDeriv ℝ m (B.tensorFrameRead i u) y := by
  have hK : tsupport (B.chartWeight i) ⊆ (chart (i : M)).target := by
    rw [B.chartWeight_tsupport]
    rintro _ ⟨p,hp,rfl⟩
    exact (chart (i : M)).map_source (B.weight_support i hp)
  apply iteratedFDeriv_eq_on_tsupport (B.chartWeight_smooth i).continuous
    (chart (i : M)).open_target hK
    (fiberFromThree.contDiff.comp (B.tensorChartRead_smooth i hu)).contDiffOn
    (B.tensorFrameRead_smoothOn i u hu) ?_ m
  · rwa [B.chartWeight_tsupport]
  · intro y hy
    rw [B.chartWeight_tsupport] at hy
    obtain ⟨p,hp,rfl⟩ := hy
    change fiberFromThree (B.tensorChartRead i u (chart (i : M) p)) =
      (B.tensorTriv i).continuousLinearMapAt ℝ ((chart (i : M)).symm (chart (i : M) p))
        (u ((chart (i : M)).symm (chart (i : M) p)))
    rw [(chart (i : M)).left_inv (B.weight_support i hp)]
    exact (B.tensor_frame_read i u hsym hp).symm
theorem tensorFrameRead_C1_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ u : ∀ p : M, CovariantTwoTensor p,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (u p)) →
      (∀ p v w, u p v w = u p w v) → B.TensorWeightedBound 1 1 D u →
      ∀ i p, p ∈ tsupport (B.weight i) →
        ‖B.tensorFrameRead i u (chart (i : M) p)‖ ≤ E ∧
        ‖fderiv ℝ (B.tensorFrameRead i u) (chart (i : M) p)‖ ≤ E := by
  classical
  choose R hR hread using fun i : B.centers => B.tensorChartRead_bound i 1
  let E := 1+‖fiberFromThree‖*(∑ i, R i)*D
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hR i)
  have hE : 1 ≤ E := by
    dsimp only [E]
    linarith [mul_nonneg (mul_nonneg (norm_nonneg fiberFromThree) hsum) hD]
  refine ⟨E,hE,?_⟩
  intro u hu hsym hb i p hp
  have h := hread i u 1 D zero_lt_one le_rfl hD hu hb
  have hh := h.linear uniqueDiffOn_univ (by norm_num : (0 : ℝ) ≤ 1)
    (B.tensorChartRead_smooth i hu).contDiffOn fiberFromThree
  have hi : ‖fiberFromThree‖*(R i*D) ≤ E := by
    have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)) hD) (norm_nonneg fiberFromThree)
    dsimp only [E]
    nlinarith
  have hj := congrArg norm (B.tensorFrameRead_jets i u hu hsym 0 ⟨p,hp,rfl⟩)
  simp only [norm_iteratedFDeriv_zero] at hj
  have hv := (hh.norm_le (mem_univ (chart (i : M) p))).trans hi
  refine ⟨hj ▸ hv,?_⟩
  have hd := hh.deriv_le zero_lt_one le_rfl (mem_univ (chart (i : M) p))
  simp only [iteratedFDerivWithin_univ,one_pow,div_one] at hd
  rw [B.tensorFrameRead_jets i u hu hsym 1 ⟨p,hp,rfl⟩,
    norm_iteratedFDeriv_one] at hd
  exact hd.trans hi
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance coordinateGermFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coordinateGermFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance coordinateGermDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coordinateGermDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance coordinateGermDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordinateGermDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordinateGermSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance coordinateGermSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
lemma primitiveCoordinateData_germ
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hs : ∀ a, tsupport (psi a) ⊆ tsupport (B.weight a.1))
    (u : ∀ p : M, CovariantTwoTensor p) (i : B.centers) {p : M}
    (hp : p ∈ (chart (i : M)).source) (a : B.centers × Fin 3)
    (ha : p ∈ tsupport (B.weight a.1)) :
    let S : Set (B.centers × Fin 3) := {b | p ∈ tsupport (B.weight b.1)}
    (fun y => primitiveParameterAmplitude a (B.primitiveCoordinateData P psi phi u i S y)) =ᶠ[𝓝 (chart (i : M) p)]
      (B.correctedPrimitiveAmplitude P psi phi u a ∘ (chart (i : M)).symm) := by
  classical
  dsimp only
  have hz : ∀ᶠ q in 𝓝 p, ∀ b : B.centers × Fin 3,
      p ∉ tsupport (B.weight b.1) → psi b q = 0 := by
    apply Filter.eventually_all.mpr
    intro b
    by_cases hb : p ∈ tsupport (B.weight b.1)
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hb))
    · exact (notMem_tsupport_iff_eventuallyEq.mp (fun h => hb (hs b h))).mono (fun _ h _ => h)
  have hc : ContinuousAt (chart (i : M)).symm (chart (i : M) p) :=
    ((chart (i : M)).continuousOn_symm _ ((chart (i : M)).map_source hp)).continuousAt
      ((chart (i : M)).open_target.mem_nhds ((chart (i : M)).map_source hp))
  have hc' : Tendsto (chart (i : M)).symm (𝓝 (chart (i : M) p)) (𝓝 p) := by
    simpa only [(chart (i : M)).left_inv hp] using hc.tendsto
  filter_upwards [hc'.eventually hz,
    (chart (i : M)).open_target.mem_nhds ((chart (i : M)).map_source hp)] with y hy hyT
  have hq := (chart (i : M)).map_target hyT
  have he := B.primitiveCoordinateData_amplitude P psi phi hphi u i
    {b | p ∈ tsupport (B.weight b.1)} a ha hq hy
  simpa only [(chart (i : M)).right_inv hyT,Function.comp_apply] using he
lemma primitiveCoordinateData_smoothAt
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hQ : ∀ (a : B.centers × Fin 3) (p : M), p ∈ tsupport (B.weight a.1) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (i : B.centers) {p : M} (hp : p ∈ tsupport (B.weight i)) :
    let S : Set (B.centers × Fin 3) := {b | p ∈ tsupport (B.weight b.1)}
    ContDiffAt ℝ ∞ (B.primitiveCoordinateData P psi phi u i S) (chart (i : M) p) := by
  classical
  dsimp only
  have hsource := B.weight_support i hp
  have htarget := (chart (i : M)).map_source hsource
  have hq (a : B.centers × Fin 3) : ContDiffAt ℝ ∞
      (fun y => if p ∈ tsupport (B.weight a.1) then B.coefficientFrameRead P i a y else 0)
      (chart (i : M) p) := by
    by_cases ha : p ∈ tsupport (B.weight a.1)
    · simp only [if_pos ha]
      exact B.coefficientFrameRead_smoothAt P i a hsource (B.weight_support a.1 ha) (hQ a p ha)
    · simpa only [if_neg ha] using (contDiffAt_const : ContDiffAt ℝ ∞
        (fun _ : JetPolynomial.Base => (0 : TensorFiber →L[ℝ] ℝ)) (chart (i : M) p))
  have hw (a : B.centers × Fin 3) : ContDiffAt ℝ ∞
      (psi a ∘ (chart (i : M)).symm) (chart (i : M) p) :=
    ((hpsi a).comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn.contDiffAt
      ((chart (i : M)).open_target.mem_nhds htarget)
  have hv (a : B.centers × Fin 3) : ContDiffAt ℝ ∞
      (fun y => if p ∈ tsupport (B.weight a.1) then B.phaseCovectorRead i (phi a) y else 0)
      (chart (i : M) p) := by
    by_cases ha : p ∈ tsupport (B.weight a.1)
    · simp only [if_pos ha]
      exact (B.phaseCovectorRead_smoothOn i (phi a) (hphi a)).contDiffAt
        ((chart (i : M)).open_target.mem_nhds htarget)
    · simpa only [if_neg ha] using (contDiffAt_const : ContDiffAt ℝ ∞
        (fun _ : JetPolynomial.Base => (0 : Plane →L[ℝ] ℝ)) (chart (i : M) p))
  have hH := (B.tensorFrameRead_smoothOn i u hu).contDiffAt
    ((chart (i : M)).open_target.mem_nhds htarget)
  exact (((contDiffAt_pi.mpr hq).prodMk (contDiffAt_pi.mpr hw)).prodMk
    (contDiffAt_pi.mpr hv)).prodMk hH
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance finiteDataFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance finiteDataFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance finiteDataDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance finiteDataDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance finiteDataCovectorNormed : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance finiteDataCovectorSpace : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance finiteDataFiberT2 : T2Space TensorFiber := inferInstance
local instance finiteDataDualT2 : T2Space (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance finiteDataCovectorT2 : T2Space (Plane →L[ℝ] ℝ) := inferInstance
variable {ι : Type*} [Fintype ι]
local instance finiteDataNormed : NormedAddCommGroup (PrimitiveAmplitudeData ι) := inferInstance
local instance finiteDataSpace : NormedSpace ℝ (PrimitiveAmplitudeData ι) := inferInstance
local instance finiteDataT2 : T2Space (PrimitiveAmplitudeData ι) := inferInstance
theorem primitive_data_fderiv_bound
    (q : ι → JetPolynomial.Base → TensorFiber →L[ℝ] ℝ)
    (w : ι → JetPolynomial.Base → ℝ)
    (v : ι → JetPolynomial.Base → Plane →L[ℝ] ℝ)
    (H : JetPolynomial.Base → TensorFiber) (x : JetPolynomial.Base)
    (hq : ∀ a, DifferentiableAt ℝ (q a) x)
    (hw : ∀ a, DifferentiableAt ℝ (w a) x)
    (hv : ∀ a, DifferentiableAt ℝ (v a) x) (hH : DifferentiableAt ℝ H x)
    {D : ℝ} (hD : 0 ≤ D)
    (hbq : ∀ a, ‖fderiv ℝ (q a) x‖ ≤ D)
    (hbw : ∀ a, ‖fderiv ℝ (w a) x‖ ≤ D)
    (hbv : ∀ a, ‖fderiv ℝ (v a) x‖ ≤ D) (hbH : ‖fderiv ℝ H x‖ ≤ D) :
    ‖fderiv ℝ (fun y => (((((fun a => q a y),fun a => w a y),fun a => v a y),H y) :
      PrimitiveAmplitudeData ι)) x‖ ≤ D := by
  have hq' := hasFDerivAt_pi.mpr (fun a => (hq a).hasFDerivAt)
  have hw' := hasFDerivAt_pi.mpr (fun a => (hw a).hasFDerivAt)
  have hv' := hasFDerivAt_pi.mpr (fun a => (hv a).hasFDerivAt)
  have he := ((hq'.prodMk hw').prodMk hv').prodMk hH.hasFDerivAt
  change ‖fderiv ℝ (fun y => ((((fun a => q a y),fun a => w a y),fun a => v a y),H y)) x‖ ≤ D
  rw [he.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro y
  have hqy : ‖fun a => fderiv ℝ (q a) x y‖ ≤ D*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg y))).mpr
      (fun a => ((fderiv ℝ (q a) x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hbq a) (norm_nonneg y)))
  have hwy : ‖fun a => fderiv ℝ (w a) x y‖ ≤ D*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg y))).mpr
      (fun a => ((fderiv ℝ (w a) x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hbw a) (norm_nonneg y)))
  have hvy : ‖fun a => fderiv ℝ (v a) x y‖ ≤ D*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg y))).mpr
      (fun a => ((fderiv ℝ (v a) x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hbv a) (norm_nonneg y)))
  have hHy := ((fderiv ℝ H x).le_opNorm y).trans (mul_le_mul_of_nonneg_right hbH (norm_nonneg y))
  exact max_le (max_le (max_le hqy hwy) hvy) hHy
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance coordDerivFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coordDerivFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance coordDerivDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coordDerivDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coordDerivCovectorNormed : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance coordDerivCovectorSpace : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance coordDerivFiberT2 : T2Space TensorFiber := inferInstance
local instance coordDerivDualT2 : T2Space (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance coordDerivCovectorT2 : T2Space (Plane →L[ℝ] ℝ) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance coordDerivDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordDerivDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance coordDerivSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance coordDerivSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
local instance coordDerivDataNormed : NormedAddCommGroup (PrimitiveAmplitudeData (B.centers × Fin 3)) := inferInstance
local instance coordDerivDataSpace : NormedSpace ℝ (PrimitiveAmplitudeData (B.centers × Fin 3)) := inferInstance
local instance coordDerivDataT2 : T2Space (PrimitiveAmplitudeData (B.centers × Fin 3)) := inferInstance
local instance coordDerivDataDualNormed : NormedAddCommGroup (PrimitiveAmplitudeData (B.centers × Fin 3) →L[ℝ] ℝ) := inferInstance
local instance coordDerivDataDualSpace : NormedSpace ℝ (PrimitiveAmplitudeData (B.centers × Fin 3) →L[ℝ] ℝ) := inferInstance
theorem primitiveCoordinateData_fderiv_bound
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hQ : ∀ (a : B.centers × Fin 3) (p : M), p ∈ tsupport (B.weight a.1) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (i : B.centers) {p : M} (hp : p ∈ tsupport (B.weight i))
    {D : ℝ} (hD : 0 ≤ D)
    (hbq : ∀ a, p ∈ tsupport (B.weight a.1) →
      ‖fderiv ℝ (B.coefficientFrameRead P i a) (chart (i : M) p)‖ ≤ D)
    (hbw : ∀ a, ‖fderiv ℝ (psi a ∘ (chart (i : M)).symm) (chart (i : M) p)‖ ≤ D)
    (hbv : ∀ a, p ∈ tsupport (B.weight a.1) →
      ‖fderiv ℝ (B.phaseCovectorRead i (phi a)) (chart (i : M) p)‖ ≤ D)
    (hbH : ‖fderiv ℝ (B.tensorFrameRead i u) (chart (i : M) p)‖ ≤ D) :
    ‖fderiv ℝ (B.primitiveCoordinateData P psi phi u i
      {a | p ∈ tsupport (B.weight a.1)}) (chart (i : M) p)‖ ≤ D := by
  classical
  let x := chart (i : M) p
  let q := fun (a : B.centers × Fin 3) (y : JetPolynomial.Base) => if p ∈ tsupport (B.weight a.1) then B.coefficientFrameRead P i a y else 0
  let w := fun a => psi a ∘ (chart (i : M)).symm
  let v := fun (a : B.centers × Fin 3) (y : JetPolynomial.Base) => if p ∈ tsupport (B.weight a.1) then B.phaseCovectorRead i (phi a) y else 0
  have hs := B.weight_support i hp
  have ht := (chart (i : M)).map_source hs
  have hq (a : B.centers × Fin 3) : DifferentiableAt ℝ (q a) x := by
    dsimp only [q]
    split_ifs with ha
    · exact (B.coefficientFrameRead_smoothAt P i a hs (B.weight_support a.1 ha)
        (hQ a p ha)).differentiableAt (by simp)
    · exact differentiableAt_const _
  have hw (a : B.centers × Fin 3) : DifferentiableAt ℝ (w a) x :=
    (((hpsi a).comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn.contDiffAt
      ((chart (i : M)).open_target.mem_nhds ht)).differentiableAt (by simp)
  have hv (a : B.centers × Fin 3) : DifferentiableAt ℝ (v a) x := by
    dsimp only [v]
    split_ifs with ha
    · exact ((B.phaseCovectorRead_smoothOn i (phi a) (hphi a)).contDiffAt
        ((chart (i : M)).open_target.mem_nhds ht)).differentiableAt (by simp)
    · exact differentiableAt_const _
  have hH := ((B.tensorFrameRead_smoothOn i u hu).contDiffAt
    ((chart (i : M)).open_target.mem_nhds ht)).differentiableAt (by simp)
  apply primitive_data_fderiv_bound q w v (B.tensorFrameRead i u) x hq hw hv hH hD
  · intro a
    dsimp only [q]
    split_ifs with ha
    · exact hbq a ha
    · simpa only [fderiv_const_apply,norm_zero] using hD
  · exact hbw
  · intro a
    dsimp only [v]
    split_ifs with ha
    · exact hbv a ha
    · simpa only [fderiv_const_apply,norm_zero] using hD
  · exact hbH
theorem correctedAmplitude_coordinate_bound
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (psi phi : (B.centers × Fin 3) → M → ℝ)
    (hpsi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a))
    (hphi : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi a))
    (hQ : ∀ (a : B.centers × Fin 3) (p : M), p ∈ tsupport (B.weight a.1) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (hs : ∀ a, tsupport (psi a) ⊆ tsupport (B.weight a.1))
    (u : ∀ p : M, CovariantTwoTensor p)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (i : B.centers) {p : M} (hp : p ∈ tsupport (B.weight i))
    (a : B.centers × Fin 3) (ha : p ∈ tsupport (B.weight a.1))
    (R D : ℝ)
    (hdata : ‖fderiv ℝ (B.primitiveCoordinateData P psi phi u i
      {b | p ∈ tsupport (B.weight b.1)}) (chart (i : M) p)‖ ≤ D)
    (hparam : let z : PrimitiveAmplitudeData (B.centers × Fin 3) :=
        B.primitiveCoordinateData P psi phi u i {b | p ∈ tsupport (B.weight b.1)} (chart (i : M) p);
      (primitiveDataOperator z.1).IsInvertible ∧ 0 < primitiveParameterCoefficient a z ∧
        |primitiveParameterAmplitude a z| ≤ R ∧
        ‖fderiv ℝ (primitiveParameterAmplitude a) z‖ ≤ R) :
    |B.correctedPrimitiveAmplitude P psi phi u a p| ≤ R ∧
      ‖fderiv ℝ (B.correctedPrimitiveAmplitude P psi phi u a ∘ (chart (i : M)).symm)
        (chart (i : M) p)‖ ≤ R*D := by
  let F := B.primitiveCoordinateData P psi phi u i {b | p ∈ tsupport (B.weight b.1)}
  have hg := B.primitiveCoordinateData_germ P psi phi hphi hs u i (B.weight_support i hp) a ha
  have hv := hg.self_of_nhds
  simp only [Function.comp_apply,(chart (i : M)).left_inv (B.weight_support i hp)] at hv
  refine ⟨hv ▸ hparam.2.2.1,?_⟩
  have he := hg.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (primitiveParameterAmplitude a ∘ F) (chart (i : M) p) = _ at he
  rw [← he]
  exact primitive_amplitude_chain_bound a F (chart (i : M) p)
    (B.primitiveCoordinateData_smoothAt P psi phi hpsi hphi hQ u hu i hp)
    hparam.1 hparam.2.1 hparam.2.2.2 hdata
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance actualC1FiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance actualC1FiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance actualC1FiberAdd : AddCommGroup TensorFiber := actualC1FiberNormed.toAddCommGroup
local instance actualC1TensorDualNormed : NormedAddCommGroup (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance actualC1TensorDualSpace : NormedSpace ℝ (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance actualC1CovectorNormed : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance actualC1CovectorSpace : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance actualC1FiberT2 : T2Space TensorFiber := inferInstance
local instance actualC1TensorDualT2 : T2Space (TensorFiber →L[ℝ] ℝ) := inferInstance
local instance actualC1CovectorT2 : T2Space (Plane →L[ℝ] ℝ) := inferInstance
local instance actualC1DataNormed (ι : Type*) [Fintype ι] : NormedAddCommGroup (PrimitiveAmplitudeData ι) := inferInstance
local instance actualC1DataSpace (ι : Type*) [Fintype ι] : NormedSpace ℝ (PrimitiveAmplitudeData ι) := inferInstance
local instance actualC1DataT2 (ι : Type*) [Fintype ι] : T2Space (PrimitiveAmplitudeData ι) := inferInstance
local instance actualC1DataDualNormed (ι : Type*) [Fintype ι] : NormedAddCommGroup (PrimitiveAmplitudeData ι →L[ℝ] ℝ) := inferInstance
local instance actualC1DataDualSpace (ι : Type*) [Fintype ι] : NormedSpace ℝ (PrimitiveAmplitudeData ι →L[ℝ] ℝ) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance actualC1DualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance actualC1DualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance actualC1SectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance actualC1SectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace ReferenceCircularAtlas
variable {A : SmoothingAtlas M} {gref g : SmoothMetric M} {c C : ℝ}
  (d : ReferenceCircularAtlas A gref g c C)
theorem uniform_actual_amplitude_C1 {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ)
    (href : gref.inner = g.inner-inducedTensor (r • F)) :
    ∃ pt wt mt : ℝ, 0 < pt ∧ 0 < wt ∧ 0 < mt ∧
      ∀ Dw Du : ℝ, 0 ≤ Dw → 0 ≤ Du → ∃ E : ℝ, 1 ≤ E ∧
      ∀ (ell : d.B.centers → Fin 3 → SmallModes.Base) (psi : (d.B.centers × Fin 3) → M → ℝ),
      (∀ i j, ‖ell i j-(d.P i).ξ j‖ < pt) →
      (∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (psi a)) →
      (∀ a, tsupport (psi a) ⊆ tsupport (d.B.weight a.1)) →
      (∀ a p, |psi a p-d.B.weight a.1 p| < wt) →
      (∀ a, d.B.WeightedBound 1 1 Dw (psi a)) →
      ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 1 mt (G-F) →
      d.B.TensorWeightedBound 1 1 Du (g.inner-inducedTensor (r • G)) →
      ∀ i a p, p ∈ tsupport (d.B.weight i) →
      let amp := d.B.correctedPrimitiveAmplitude d.basis psi (d.perturbedPhases ell)
        (g.inner-inducedTensor (r • G)) a
      |amp p| ≤ E ∧ ‖fderiv ℝ (amp ∘ (chart (i : M)).symm) (chart (i : M) p)‖ ≤ E := by
  obtain ⟨pt,wt,mt,R,hpt,hwt,hmt,hR,hparam⟩ := d.actual_amplitude_parameter_bound hF r href
  refine ⟨min pt 1,wt,mt,lt_min hpt zero_lt_one,hwt,hmt,?_⟩
  intro Dw Du hDw hDu
  obtain ⟨Dq,hDq,hq⟩ := d.B.coefficientFrameRead_C1_bound d.basis
    (fun a _p hp => d.basis_smooth a.1 hp a.2)
  obtain ⟨W,hW,hw⟩ := d.B.coordinate_C1_bound (V := ℝ) hDw
  obtain ⟨V,hV,hv⟩ := d.perturbed_phase_C1_bound
  obtain ⟨H,hH,hHbound⟩ := d.B.tensorFrameRead_C1_bound hDu
  let D := Dq+W+V+H
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hqD : Dq ≤ D := by dsimp only [D]; linarith
  have hWD : W ≤ D := by dsimp only [D]; linarith
  have hVD : V ≤ D := by dsimp only [D]; linarith
  have hHD : H ≤ D := by dsimp only [D]; linarith
  let E := R*(1+D)
  have hRE : R ≤ E := by dsimp only [E]; nlinarith
  have hDE : R*D ≤ E := by dsimp only [E]; nlinarith
  refine ⟨E,hR.trans hRE,?_⟩
  intro ell psi hell hpsi hs hclose hbpsi G hG hnear hbu i a p hp
  let u := g.inner-inducedTensor (r • G)
  let phi := d.perturbedPhases ell
  have hphi (b : d.B.centers × Fin 3) : ContMDiff planeModel 𝓘(ℝ) ∞ (phi b) :=
    d.B.curvedAtlasPhase_smooth (d.B.centeredPhaseFamily ell d.L)
      (fun _ _ => PhaseGeometry.centeredConvexPhase_smooth _ _ _) b
  have hscaled : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  have hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)) :=
    g.contMDiff.sub_section (A.inducedTensor_smooth hscaled)
  have hsym : ∀ p v w, u p v w = u p w v := by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv planeModel spaceModel (r • G) p v)
      (mfderiv planeModel spaceModel (r • G) p w) =
      g.inner p w v-inner ℝ (mfderiv planeModel spaceModel (r • G) p w)
      (mfderiv planeModel spaceModel (r • G) p v)
    rw [g.symm,real_inner_comm]
  have hell1 : ∀ i j, ‖ell i j-(d.P i).ξ j‖ ≤ 1 :=
    fun i j => (hell i j).le.trans (min_le_right _ _)
  by_cases ha : p ∈ tsupport (d.B.weight a.1)
  · have hd : ‖fderiv ℝ (d.B.primitiveCoordinateData d.basis psi phi u i
        {b | p ∈ tsupport (d.B.weight b.1)}) (chart (i : M) p)‖ ≤ D := by
      apply d.B.primitiveCoordinateData_fderiv_bound d.basis psi phi hpsi hphi
        (fun b _p hb => d.basis_smooth b.1 hb b.2) u hu i hp hD
      · intro b hb
        exact (hq i b p hp hb).2.trans hqD
      · intro b
        exact (hw (psi b) (hpsi b) (hbpsi b) i p hp).2.trans hWD
      · intro b _hb
        exact (hv ell hell1 i b p hp).2.trans hVD
      · exact (hHbound u hu hsym hbu i p hp).2.trans hHD
    have hpa := hparam ell psi (fun i j => (hell i j).trans_le (min_le_left _ _))
      hclose G hG hnear i p hp a ha
    have hh := d.B.correctedAmplitude_coordinate_bound d.basis psi phi hpsi hphi
      (fun b _p hb => d.basis_smooth b.1 hb b.2) hs u hu i hp a ha R D hd hpa
    exact ⟨hh.1.trans hRE,hh.2.trans hDE⟩
  · have hz := d.B.correctedAmplitude_zero_coordinate d.basis psi phi u hs i a
      (d.B.weight_support i hp) ha
    change |d.B.correctedPrimitiveAmplitude d.basis psi phi u a p| ≤ E ∧ _
    rw [hz.1,hz.2,abs_zero,norm_zero]
    exact ⟨zero_le_one.trans (hR.trans hRE),zero_le_one.trans (hR.trans hRE)⟩
end ReferenceCircularAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance remainderBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance remainderBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance remainderBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance remainderBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance remainderBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance remainderBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem uniform_remainder_C1_bound (g : SmoothMetric M) (r : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      A.WeightedBound 1 2 D G → B.TensorWeightedBound 1 1 U (g.inner-inducedTensor (r • G)) := by
  obtain ⟨U,hU,hinduced⟩ := A.uniform_induced_tensor_bound (mul_nonneg (abs_nonneg r) hD) 1
  obtain ⟨E,hE,hmetric⟩ := A.exists_tensorWeighted_bound 1 g.contMDiff
  obtain ⟨T,hT,hchange⟩ := A.tensorWeightedBound_change_atlas B 1
  refine ⟨T*(E+U),mul_nonneg hT (add_nonneg hE hU),?_⟩
  intro G hG hbound
  have hscaled := space_smul_contMDiff hG r
  have hmap := A.weightedBound_const_smul hG hbound r
  have hi := hinduced (r • G) hscaled hmap
  have hsmooth := A.inducedTensor_smooth hscaled
  have hneg : A.TensorWeightedBound 1 1 U (-inducedTensor (r • G)) := by
    simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using
      A.tensorWeightedBound_const_smul hsmooth hi (-1)
  have hsum := A.tensorWeightedBound_add g.contMDiff hsmooth.neg_section zero_le_one hmetric hneg
  apply hchange (g.inner-inducedTensor (r • G)) 1 (E+U) zero_lt_one le_rfl
    (add_nonneg hE hU) (g.contMDiff.sub_section hsmooth)
  simpa only [sub_eq_add_neg] using hsum
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m17 : Prop := ∀ {M : Type} [TopologicalSpace M] [ChartedSpace OAI.ClosedSurfaceR4.Plane M] [IsManifold OAI.ClosedSurfaceR4.planeModel ∞ M] [CompactSpace M] [T2Space M] {A : OAI.ClosedSurfaceR4.FiniteOrderSmoothing.SmoothingAtlas M} {gref g : OAI.ClosedSurfaceR4.SmoothMetric M} {c C : ℝ} (d : OAI.ClosedSurfaceR4.FiniteOrderSmoothing.ReferenceCircularAtlas A gref g c C), ∃ k, 0 < k ∧ ∀ (a : ↥d.B.centers × Fin 3), ∀ p ∈ tsupport (d.B.weight a.1), k ≤ (d.B.primitiveCoefficientField d.basis a p) (gref.inner p)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m17
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → OAI.SM.m14 → OAI.SM.m15 → OAI.SM.m16 → OAI.SM.m17 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
