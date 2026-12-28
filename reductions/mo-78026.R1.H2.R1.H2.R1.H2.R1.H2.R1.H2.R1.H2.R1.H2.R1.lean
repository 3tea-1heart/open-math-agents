import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance frameBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance frameBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
local instance frameBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance frameBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance frameBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance frameBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
omit [CompactSpace M] [T2Space M] in
lemma coefficientFrame_coordChange
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (i : B.centers) (a : B.centers × Fin 3) {p : M}
    (hi : p ∈ (chart (i : M)).source) (ha : p ∈ (chart (a.1 : M)).source) :
    B.coefficientFrame P i a p =
      ((P a.1 (chart (a.1 : M) p)).Q a.2).comp (fiberToThree.comp
        ((B.tensorTriv i).coordChangeL ℝ (B.tensorTriv a.1) p : TensorFiber →L[ℝ] TensorFiber)) := by
  apply ContinuousLinearMap.ext
  intro H
  change (P a.1 (chart (a.1 : M) p)).Q a.2
      (fiberToThree ((B.tensorTriv a.1).continuousLinearMapAt ℝ p
        ((B.tensorTriv i).symmL ℝ p H))) = _
  rw [(B.tensorTriv a.1).continuousLinearMapAt_apply_of_mem ℝ (B.tensorTriv_domain a.1 ha),
    (B.tensorTriv i).symmL_apply (R := ℝ) (B.tensorTriv_domain i hi),
    ← (B.tensorTriv i).coordChangeL_apply (R := ℝ) (B.tensorTriv a.1)
      ⟨B.tensorTriv_domain i hi,B.tensorTriv_domain a.1 ha⟩]
  rfl
omit [T2Space M] in
 theorem coefficientFrame_bound
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (hQ : ∀ (a : B.centers × Fin 3) p, p ∈ tsupport (B.weight a.1) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i a p,
      p ∈ tsupport (B.weight i) → p ∈ tsupport (B.weight a.1) →
      ‖B.coefficientFrame P i a p‖ ≤ D := by
  have hbound (i : B.centers) (a : B.centers × Fin 3) :
      ∃ D : ℝ, 1 ≤ D ∧ ∀ p ∈ tsupport (B.weight i) ∩ tsupport (B.weight a.1),
        ‖B.coefficientFrame P i a p‖ ≤ D := by
    let K := tsupport (B.weight i) ∩ tsupport (B.weight a.1)
    have hc : ContinuousOn (B.coefficientFrame P i a) K := by
      intro p hp
      have hi := B.weight_support i hp.1
      have ha := B.weight_support a.1 hp.2
      have hq := (hQ a p hp.2).contMDiffAt.comp p
        ((chart_smooth (a.1 : M) p ha).contMDiffAt ((chart (a.1 : M)).open_source.mem_nhds ha))
      have hT := (contMDiffOn_coordChangeL (IB := planeModel) (n := ∞) (B.tensorTriv i) (B.tensorTriv a.1)).contMDiffAt
        ((B.tensorTriv i).open_baseSet.inter (B.tensorTriv a.1).open_baseSet |>.mem_nhds
          ⟨B.tensorTriv_domain i hi,B.tensorTriv_domain a.1 ha⟩)
      have hconst : ContMDiffAt planeModel 𝓘(ℝ,TensorFiber →L[ℝ] PhaseMean.Tensor) ∞
          (fun _ : M => fiberToThree) p := contMDiffAt_const
      have hs : ContinuousWithinAt (fun q =>
          ((P a.1 (chart (a.1 : M) q)).Q a.2).comp (fiberToThree.comp
            ((B.tensorTriv i).coordChangeL ℝ (B.tensorTriv a.1) q : TensorFiber →L[ℝ] TensorFiber))) K p :=
        (hq.clm_comp (hconst.clm_comp hT)).continuousAt.continuousWithinAt
      apply hs.congr
      · intro q hq
        exact (B.coefficientFrame_coordChange P i a (B.weight_support i hq.1)
          (B.weight_support a.1 hq.2))
      · exact (B.coefficientFrame_coordChange P i a hi ha)
    obtain ⟨D,hD⟩ := ((isClosed_tsupport (B.weight i)).inter
      (isClosed_tsupport (B.weight a.1))).isCompact.exists_bound_of_continuousOn hc
    exact ⟨max 1 D,le_max_left _ _,fun p hp => (hD p hp).trans (le_max_right _ _)⟩
  choose D hD hb using fun k : B.centers × (B.centers × Fin 3) => hbound k.1 k.2
  refine ⟨1+∑ k, D k,?_,?_⟩
  · have := Finset.sum_nonneg (s := Finset.univ) (fun k _ => (zero_le_one.trans (hD k)))
    linarith
  · intro i a p hi ha
    exact (hb (i,a) p ⟨hi,ha⟩).trans (by
      have := Finset.single_le_sum (fun k _ => zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
      linarith)
omit [CompactSpace M] [T2Space M] in
lemma covectorFrame_norm_sq (i : B.centers) {p : M} (hp : p ∈ (chart (i : M)).source)
    (v : Plane →L[ℝ] ℝ) :
    ‖B.covectorFrame i p v‖^2 = ‖(B.tensorTriv i).continuousLinearMapAt ℝ p (v.smulRight v)‖ := by
  rw [B.tensor_frame_square i hp,ContinuousLinearMap.norm_smulRight_apply,pow_two]
omit [T2Space M] in
 theorem covectorFrame_bound_at (phi : M → ℝ) (hphi : ContMDiff planeModel 𝓘(ℝ) ∞ phi)
    (i : B.centers) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p ∈ tsupport (B.weight i),
      ‖B.covectorFrame i p (mfderiv planeModel 𝓘(ℝ) phi p)‖ ≤ D := by
  have hsec := B.phaseDifferentialSquare_smooth phi hphi
  have hc := (B.bundleComponent_smooth_on B.tensorTriv B.tensorTriv_domain i hsec).continuousOn.mono
    (B.weight_support i)
  obtain ⟨C,hC⟩ := (isClosed_tsupport (B.weight i)).isCompact.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by linarith [abs_nonneg C],?_⟩
  intro p hp
  have hh := hC p hp
  let v : Plane →L[ℝ] ℝ := mfderiv planeModel 𝓘(ℝ) phi p
  have he := B.covectorFrame_norm_sq i (B.weight_support i hp) v
  change ‖(B.tensorTriv i).continuousLinearMapAt ℝ p (v.smulRight v)‖ ≤ C at hh
  rw [← he] at hh
  change ‖B.covectorFrame i p v‖ ≤ |C|+1
  nlinarith [norm_nonneg (B.covectorFrame i p v),le_abs_self C,abs_nonneg C]
omit [T2Space M] in
 theorem covectorFrame_bound (phi : M → ℝ) (hphi : ContMDiff planeModel 𝓘(ℝ) ∞ phi) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i p, p ∈ tsupport (B.weight i) →
      ‖B.covectorFrame i p (mfderiv planeModel 𝓘(ℝ) phi p)‖ ≤ D := by
  choose D hD hb using B.covectorFrame_bound_at phi hphi
  refine ⟨1+∑ i, D i,?_,?_⟩
  · have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => zero_le_one.trans (hD i)); linarith
  · intro i p hp
    exact (hb i p hp).trans (by
      have := Finset.single_le_sum (fun i _ => zero_le_one.trans (hD i)) (Finset.mem_univ i)
      linarith)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance maskFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance maskFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {ι : Type*} [Fintype ι]
lemma completedPrimitiveOperator_mask
    (q : ι → TensorFiber →L[ℝ] ℝ) (w : ι → ℝ)
    (v v₀ : ι → Plane →L[ℝ] ℝ) (S : Set ι) [DecidablePred (· ∈ S)]
    (hz : ∀ a, a ∉ S → w a = 0) :
    completedPrimitiveOperator q w v =
      completedPrimitiveOperator (fun a => if a ∈ S then q a else 0) w
        (fun a => if a ∈ S then v a else v₀ a) := by
  apply ContinuousLinearMap.ext
  intro H
  simp only [completedPrimitiveOperator_apply,finitePrimitiveOperator_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S
  · simp only [ha,ite_true]
  · simp only [ha,ite_false,hz a ha,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_smul]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance actualToleranceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance actualToleranceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance actualToleranceDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance actualToleranceDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance actualToleranceSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance actualToleranceSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (B : SmoothingAtlas M)
theorem primitive_operator_tolerance
    (P : B.centers → JetPolynomial.Base → PhaseGeometry.PhaseBasis)
    (hQ : ∀ (a : B.centers × Fin 3) p, p ∈ tsupport (B.weight a.1) →
      ContDiffAt ℝ ∞ (fun y => (P a.1 y).Q a.2) (chart (a.1 : M) p))
    (phi₀ : (B.centers × Fin 3) → M → ℝ)
    (hphi₀ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (phi₀ a))
    {eta : ℝ} (heta : 0 < eta) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ psi phi : (B.centers × Fin 3) → M → ℝ,
      (∀ a, tsupport (psi a) ⊆ tsupport (B.weight a.1)) →
      (∀ a p, |psi a p-B.weight a.1 p| < eps) →
      (∀ (i : B.centers) (a : B.centers × Fin 3) p, p ∈ tsupport (B.weight i) → p ∈ tsupport (B.weight a.1) →
        ‖B.covectorFrame i p (B.primitivePhaseCovector phi a p)-
          B.covectorFrame i p (B.primitivePhaseCovector phi₀ a p)‖ < eps) →
      ∀ i p, p ∈ tsupport (B.weight i) →
        ‖B.tensorOperatorFrame i p (B.primitiveFullOperator P psi phi p)-
          B.tensorOperatorFrame i p
            (B.primitiveFullOperator P (fun a => B.weight a.1) phi₀ p)‖ < eta := by
  classical
  obtain ⟨Dq,hDq,hq⟩ := B.coefficientFrame_bound P hQ
  choose Dv hDv hv using fun a => B.covectorFrame_bound (phi₀ a) (hphi₀ a)
  let D : ℝ := Dq+1+∑ a, Dv a
  have hDqD : Dq ≤ D := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun a _ => zero_le_one.trans (hDv a)); dsimp only [D]; linarith
  have hD1 : 1 ≤ D := by linarith
  have hDvD (a : B.centers × Fin 3) : Dv a ≤ D := by
    have := Finset.single_le_sum (fun a _ => zero_le_one.trans (hDv a)) (Finset.mem_univ a)
    dsimp only [D]; linarith
  obtain ⟨eps,heps,_,hnear⟩ := finite_primitive_operator_tolerance (ι := B.centers × Fin 3) D heta
  refine ⟨eps,heps,?_⟩
  intro psi phi hs hw hd i p hp
  let S : Set (B.centers × Fin 3) := {a | p ∈ tsupport (B.weight a.1)}
  let q := fun a => if a ∈ S then B.coefficientFrame P i a p else 0
  let v₀ := fun a => B.covectorFrame i p (B.primitivePhaseCovector phi₀ a p)
  let v := fun a => if a ∈ S then B.covectorFrame i p (B.primitivePhaseCovector phi a p) else v₀ a
  let z₀ : PrimitiveOperatorData (B.centers × Fin 3) := ((q,fun a => B.weight a.1 p),v₀)
  let z : PrimitiveOperatorData (B.centers × Fin 3) := ((q,fun a => psi a p),v)
  have hqD : ‖q‖ ≤ D := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    dsimp [q]
    split_ifs with ha
    · exact (hq i a p hp ha).trans hDqD
    · simpa only [norm_zero] using zero_le_one.trans hD1
  have hwD : ‖fun a : B.centers × Fin 3 => B.weight a.1 p‖ ≤ D := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    have hh := Finset.single_le_sum (fun b _ => sq_nonneg (B.weight b p)) (Finset.mem_univ a.1)
    rw [B.partition p] at hh
    have hh' : |B.weight a.1 p| ≤ 1 := by nlinarith [sq_abs (B.weight a.1 p),abs_nonneg (B.weight a.1 p)]
    exact (show ‖B.weight a.1 p‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hh').trans hD1
  have hvD : ‖v₀‖ ≤ D := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    exact (hv a i p hp).trans (hDvD a)
  have hz₀ : ‖z₀‖ ≤ D := by
    exact max_le (max_le hqD hwD) hvD
  have hdist : ‖z-z₀‖ < eps := by
    change max (max ‖q-q‖ ‖(fun a => psi a p)-(fun a => B.weight a.1 p)‖) ‖v-v₀‖ < eps
    rw [sub_self,norm_zero]
    apply max_lt
    · apply max_lt heps
      apply (pi_norm_lt_iff heps).mpr
      intro a
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using hw a p
    · apply (pi_norm_lt_iff heps).mpr
      intro a
      dsimp [v]
      split_ifs with ha
      · exact hd i a p hp ha
      · simpa only [sub_self,norm_zero] using heps
  have hz := hnear z₀ z hz₀ hdist
  have hzero (a : B.centers × Fin 3) (ha : a ∉ S) : psi a p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => ha (hs a hh))
  have hzero₀ (a : B.centers × Fin 3) (ha : a ∉ S) : B.weight a.1 p = 0 :=
    image_eq_zero_of_notMem_tsupport ha
  rw [B.primitiveFullOperator_frame P psi phi i (B.weight_support i hp),
    B.primitiveFullOperator_frame P (fun a => B.weight a.1) phi₀ i (B.weight_support i hp)]
  rw [completedPrimitiveOperator_mask _ _ _ v₀ S hzero,
    completedPrimitiveOperator_mask _ _ _ v₀ S hzero₀]
  simpa only [primitiveDataOperator,z,z₀,v₀,v,q,ite_self] using hz
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.SphericalJets
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public abbrev Space := EuclideanSpace ℝ (Fin 4)
theorem radial_first {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x v : Plane) :
    inner ℝ (F x) (fderiv ℝ F x v) = 0 := by
  have he : (fun y => inner ℝ (F y) (F y)) = fun _ => (1 : ℝ) := by
    funext y
    rw [real_inner_self_eq_norm_sq, hunit y]
    norm_num
  have hd := hF.differentiable (by simp) x
  have hh := congrArg (fun A : Plane →L[ℝ] ℝ => A v)
    (congrArg (fun f : Plane → ℝ => fderiv ℝ f x) he)
  rw [fderiv_inner_apply ℝ hd hd] at hh
  simp only [fderiv_const_apply, zero_apply, real_inner_comm (F x)] at hh
  linarith
lemma derivative_apply {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (x v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ F y w) x v =
      fderiv ℝ (fderiv ℝ F) x v w := by
  have hDF := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hDF (differentiableAt_const w)]
  simp
theorem radial_second {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x v w : Plane) :
    inner ℝ (F x) (fderiv ℝ (fderiv ℝ F) x v w) =
      -inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have he : (fun y => inner ℝ (F y) (fderiv ℝ F y w)) = fun _ => (0 : ℝ) := by
    funext y
    exact radial_first hF hunit y w
  have hh := congrArg (fun A : Plane →L[ℝ] ℝ => A v)
    (congrArg (fun f : Plane → ℝ => fderiv ℝ f x) he)
  have hd := hF.differentiable (by simp) x
  have hDF := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_inner_apply ℝ hd (hDF.clm_apply (differentiableAt_const w)),
    derivative_apply hF] at hh
  simp only [fderiv_const_apply, zero_apply] at hh
  linarith
theorem raw_second_inward_pairing {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x v w : Plane) :
    inner ℝ (fderiv ℝ (fderiv ℝ F) x v w) (-F x) =
      inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  rw [inner_neg_right, real_inner_comm, radial_second hF hunit, neg_neg]
public def normalSpace (F : Plane → Space) (x : Plane) : Submodule ℝ Space :=
  (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ
public def secondForm (F : Plane → Space) (x v w : Plane) : Space :=
  (normalSpace F x).starProjection (fderiv ℝ (fderiv ℝ F) x v w)
theorem inward_normal_mem {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x : Plane) : -F x ∈ normalSpace F x := by
  rw [normalSpace, Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  change inner ℝ (fderiv ℝ F x v) (-F x) = 0
  rw [inner_neg_right, real_inner_comm, radial_first hF hunit, neg_zero]
theorem secondForm_inward_pairing {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x v w : Plane) :
    inner ℝ (secondForm F x v w) (-F x) =
      inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  rw [secondForm, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (inward_normal_mem hF hunit x)]
  exact raw_second_inward_pairing hF hunit x v w
theorem secondForm_inward_pos {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x v : Plane)
    (hImm : Function.Injective (fderiv ℝ F x)) (hv : v ≠ 0) :
    0 < inner ℝ (secondForm F x v v) (-F x) := by
  rw [secondForm_inward_pairing hF hunit]
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  exact hImm (by simpa only [map_zero] using h)
theorem secondForm_ne_zero {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ x, ‖F x‖ = 1) (x v : Plane)
    (hImm : Function.Injective (fderiv ℝ F x)) (hv : v ≠ 0) :
    secondForm F x v v ≠ 0 := by
  have hp := secondForm_inward_pos hF hunit x v hImm hv
  intro h
  rw [h, inner_zero_left] at hp
  exact lt_irrefl 0 hp
public def sphericalSecondForm (F : Plane → Space) (x v w : Plane) : Space :=
  secondForm F x v w +
    (inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w)) • F x
theorem sphericalSecondForm_radial_orthogonal {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) (hunit : ∀ x, ‖F x‖ = 1) (x v w : Plane) :
    inner ℝ (sphericalSecondForm F x v w) (F x) = 0 := by
  have hp := secondForm_inward_pairing hF hunit x v w
  rw [inner_neg_right] at hp
  have hnorm : inner ℝ (F x) (F x) = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit x]
    norm_num
  simp only [sphericalSecondForm, inner_add_left, real_inner_smul_left, hnorm, mul_one]
  linarith
theorem radial_secondForm_decomposition (F : Plane → Space) (x v w : Plane) :
    secondForm F x v w = sphericalSecondForm F x v w +
      (inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w)) • (-F x) := by
  simp only [sphericalSecondForm, smul_neg, add_neg_cancel_right]
lemma firstDerivative_scale {F : Plane → Space} (hF : ContDiff ℝ ∞ F) (r : ℝ) (x : Plane) :
    fderiv ℝ (fun y => r • F y) x = r • fderiv ℝ F x :=
  fderiv_const_smul (hF.differentiable (by simp) x) r
lemma secondDerivative_scale {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    (r : ℝ) (x v w : Plane) :
    fderiv ℝ (fderiv ℝ (fun y => r • F y)) x v w =
      r • fderiv ℝ (fderiv ℝ F) x v w := by
  have he : fderiv ℝ (fun y => r • F y) = fun y => r • fderiv ℝ F y := by
    funext y
    exact firstDerivative_scale hF r y
  rw [he]
  change fderiv ℝ (r • fderiv ℝ F) x v w = _
  rw [fderiv_const_smul
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x) r]
  rfl
lemma normalSpace_scale {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {r : ℝ} (hr : r ≠ 0) (x : Plane) :
    normalSpace (fun y => r • F y) x = normalSpace F x := by
  unfold normalSpace
  rw [firstDerivative_scale hF r x]
  change (LinearMap.range (r • (fderiv ℝ F x).toLinearMap))ᗮ = _
  rw [LinearMap.range_smul _ _ hr]
theorem secondForm_scale {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {r : ℝ} (hr : r ≠ 0) (x v w : Plane) :
    secondForm (fun y => r • F y) x v w = r • secondForm F x v w := by
  unfold secondForm
  simp only [normalSpace_scale hF hr, secondDerivative_scale hF, map_smul]
theorem scaled_spherical_radial_form {F : Plane → Space} (hF : ContDiff ℝ ∞ F)
    {r : ℝ} (hr : r ≠ 0) (x v w : Plane) :
    secondForm (fun y => r • F y) x v w = r • sphericalSecondForm F x v w +
      (r⁻¹ * inner ℝ (fderiv ℝ (fun y => r • F y) x v)
        (fderiv ℝ (fun y => r • F y) x w)) • (-F x) := by
  rw [secondForm_scale hF hr, radial_secondForm_decomposition F,
    firstDerivative_scale hF r x]
  simp only [smul_apply, real_inner_smul_left,
    real_inner_smul_right, smul_add, smul_smul]
  congr 1
  congr 1
  field_simp
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
public def radialNormalize (x : Space) : Space := ‖x‖⁻¹ • x
lemma radialNormalize_smoothAt {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ radialNormalize x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
lemma radialNormalize_fderiv_unit {x : Space} (hx : ‖x‖ = 1) (v : Space) :
    fderiv ℝ radialNormalize x v = v - inner ℝ x v • x := by
  have hs := (hasFDerivAt_id x).norm_sq.sqrt (by simp [hx] : ‖x‖^2 ≠ 0)
  have hi := (hasDerivAt_inv (by simp [hx] : Real.sqrt (‖x‖^2) ≠ 0)).comp_hasFDerivAt x hs
  have hd := hi.smul (hasFDerivAt_id x)
  have he : (fun y : Space => (Real.sqrt (‖y‖^2))⁻¹ • y) = radialNormalize := by
    funext y
    simp [radialNormalize]
  change HasFDerivAt (fun y : Space => (Real.sqrt (‖y‖^2))⁻¹ • y) _ x at hd
  rw [he] at hd
  rw [hd.fderiv]
  simp [hx,ContinuousLinearMap.smulRight_apply,sub_eq_add_neg,neg_smul]
lemma secondDerivative_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} {p : E}
    (hf : ContDiffAt ℝ ∞ f p) (v w : E) :
    fderiv ℝ (fun q => fderiv ℝ f q w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const w)]
  simp
lemma secondDerivative_comp {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → H} {g : H → Z} {U : Set H} (hf : ContDiff ℝ ∞ f)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {p : E} (hp : f p ∈ U) (v w : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w =
      fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) +
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w) := by
  have hgp := hg.contDiffAt (hU.mem_nhds hp)
  have hDg := hgp.fderiv_right (m := ∞) (by simp)
  have hD1 := (hDg.differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiable (by simp) p).hasFDerivAt
  have hD2 := (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (show ContDiff ℝ ∞ (fun _ : E => w) from contDiff_const)).differentiable (by simp) p).hasFDerivAt
  have hd := hD1.clm_apply hD2
  have he : (fun q => fderiv ℝ g (f q) (fderiv ℝ f q w)) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ (g ∘ f) q w) := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
    rw [fderiv_comp q ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      (hf.differentiable (by simp) q)]
    rfl
  have hev := congrArg (fun L : E →L[ℝ] Z => L v) (he.fderiv_eq.symm.trans hd.fderiv)
  rw [secondDerivative_apply (hgp.comp p hf.contDiffAt)] at hev
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply] at hev
  rw [secondDerivative_apply hf.contDiffAt] at hev
  simpa only [add_comm] using hev
theorem radialNormalize_second_jet_difference {F G : Plane → Space}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (p v w : Plane)
    (hFp : ‖F p‖ = 1) (hvalue : G p = F p)
    (hfirst : fderiv ℝ G p = fderiv ℝ F p) :
    fderiv ℝ (fderiv ℝ (radialNormalize ∘ G)) p v w -
      fderiv ℝ (fderiv ℝ (radialNormalize ∘ F)) p v w =
    (fderiv ℝ (fderiv ℝ G) p v w - fderiv ℝ (fderiv ℝ F) p v w) -
      inner ℝ (F p) (fderiv ℝ (fderiv ℝ G) p v w - fderiv ℝ (fderiv ℝ F) p v w) • F p := by
  have hne : F p ≠ 0 := by intro hz; simp [hz] at hFp
  have hU : IsOpen ({x : Space | x ≠ 0}) := isOpen_ne_fun continuous_id continuous_const
  have hn : ContDiffOn ℝ ∞ radialNormalize {x : Space | x ≠ 0} :=
    fun x hx => (radialNormalize_smoothAt hx).contDiffWithinAt
  rw [secondDerivative_comp hG hU hn (by change G p ≠ 0; rw [hvalue]; exact hne),
    secondDerivative_comp hF hU hn hne,hvalue,hfirst]
  have he : ∀ a b c : Space, (a+b)-(a+c) = b-c := fun a b c => by abel
  rw [he,← map_sub,radialNormalize_fderiv_unit hFp]
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.SphericalJets
public def normalizationCutoff : ContDiffBump (0 : Space) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public def safeRadialNormalize (x : Space) : Space :=
  (1-normalizationCutoff x) • radialNormalize x
lemma safeRadialNormalize_eq {x : Space} (hx : (1/2 : ℝ) ≤ ‖x‖) :
    safeRadialNormalize x = radialNormalize x := by
  have hz : normalizationCutoff x = 0 := normalizationCutoff.zero_of_le_dist
    (by simpa only [normalizationCutoff,dist_zero_right] using hx)
  simp [safeRadialNormalize,hz]
lemma safeRadialNormalize_smooth : ContDiff ℝ ∞ safeRadialNormalize := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : ContDiffAt ℝ ∞ (fun _ : Space => (0 : Space)) 0 := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    have he : normalizationCutoff =ᶠ[𝓝 (0 : Space)] (fun _ => (1 : ℝ)) :=
      normalizationCutoff.eventuallyEq_one
    filter_upwards [he] with y hy
    simp [safeRadialNormalize,hy]
  · exact (contDiffAt_const.sub normalizationCutoff.contDiff.contDiffAt).smul
      (radialNormalize_smoothAt hx)
end ClosedSurfaceR4.SphericalJets
end
end

section
noncomputable section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SphericalJets WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma normalized_localization_eq (i : A.centers) (H : M → Space)
    (hH : ∀ p, (1/2 : ℝ) ≤ ‖H p‖) :
    localize (i : M) (A.weight i) (radialNormalize ∘ H) =
      fun x => (A.chartWeight i x)^2 • safeRadialNormalize (A.vectorChartRead i H x) := by
  funext x
  by_cases hx : x ∈ (chart (i : M)).target
  · by_cases hw : A.weight i ((chart (i : M)).symm x) = 0
    · simp [localize,chartWeight,hx,hw]
    · have hp := subset_tsupport (A.weight i) hw
      have ho := A.outer_one i _ hp
      simp only [vectorChartRead,localize,chartWeight,indicator_of_mem hx,ho,one_pow,one_smul,
        Function.comp_apply]
      rw [safeRadialNormalize_eq (hH _)]
  · simp [localize,chartWeight,hx]
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma radial_normalization_smooth {H : M → Space}
    (hH : ContMDiff planeModel spaceModel ∞ H) (hb : ∀ p, (1/2 : ℝ) ≤ ‖H p‖) :
    ContMDiff planeModel spaceModel ∞ (radialNormalize ∘ H) := by
  have he : radialNormalize ∘ H = safeRadialNormalize ∘ H := by
    funext p
    exact (safeRadialNormalize_eq (hb p)).symm
  rw [he]
  exact safeRadialNormalize_smooth.contMDiff.comp hH
lemma chartWeight_square_compact (i : A.centers) :
    HasCompactSupport (fun x => (A.chartWeight i x)^2) := by
  have hw : HasCompactSupport (A.chartWeight i) :=
    (A.chartWeightCompact i).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (A.supportedChartWeight i).tsupport_subset
  apply hw.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx hz
  exact hx (by simp [hz])
lemma exists_weighted_bound (m : ℕ) {H : M → Space}
    (hH : ContMDiff planeModel spaceModel ∞ H) :
    ∃ C : ℝ, 0 ≤ C ∧ A.WeightedBound 1 m C H := by
  classical
  choose C hC hb using fun i : A.centers => compact_smooth_bound
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hH)
    (localize_compact (i : M) (A.weight_support i) H) m
  exact ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun i =>
    (hb i).mono_const (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))⟩
theorem radial_normalization_C2_budget (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H : M → Space,
      ContMDiff planeModel spaceModel ∞ H → (∀ p, (1/2 : ℝ) ≤ ‖H p‖) →
      A.WeightedBound 1 2 C H → A.WeightedBound 1 2 D (radialNormalize ∘ H) := by
  classical
  have hlocal (i : A.centers) : ∃ D : ℝ, 0 ≤ D ∧ ∀ H : M → Space,
      ContMDiff planeModel spaceModel ∞ H → (∀ p, (1/2 : ℝ) ≤ ‖H p‖) →
      A.WeightedBound 1 2 C H → WeightedEstimates.WeightedBound univ 1 2 D
        (localize (i : M) (A.weight i) (radialNormalize ∘ H)) := by
    obtain ⟨R,hR,hr⟩ := A.vectorChartRead_bound (V := Space) i 2
    let E := max 1 (R*C)
    have hE : 1 ≤ E := le_max_left _ _
    obtain ⟨B,hB,hb⟩ := compact_coefficient_bound uniqueDiffOn_univ
      (isCompact_closedBall (0 : Space) E) (subset_univ _)
      safeRadialNormalize_smooth.contDiffOn 2
    obtain ⟨W,hW,hw⟩ := compact_smooth_bound ((A.chartWeight_smooth i).pow 2)
      (A.chartWeight_square_compact i) 2
    refine ⟨4*W*(2*B*E^2),by positivity,?_⟩
    intro H hH hnorm hHC
    have hread : WeightedEstimates.WeightedBound univ 1 2 E (A.vectorChartRead i H) :=
      (hr H 1 C zero_lt_one le_rfl (zero_le_one.trans hC) hH hHC).mono_const (le_max_right _ _)
    have hcomp := hread.comp uniqueDiffOn_univ uniqueDiffOn_univ zero_lt_one hE
      (zero_le_one.trans hB) (A.vectorChartRead_smooth i hH).contDiffOn
      safeRadialNormalize_smooth.contDiffOn (fun _ _ => mem_univ _) (by
        intro j hj x hx
        apply hb j hj (A.vectorChartRead i H x)
        simpa only [mem_closedBall,dist_zero_right] using hread.norm_le (mem_univ x))
    rw [A.normalized_localization_eq i H hnorm]
    convert hw.smul_real uniqueDiffOn_univ zero_le_one hW (by positivity)
      ((A.chartWeight_smooth i).pow 2).contDiffOn
      (safeRadialNormalize_smooth.comp (A.vectorChartRead_smooth i hH)).contDiffOn hcomp using 1 <;> norm_num
  choose D hD hd using hlocal
  refine ⟨∑ i, D i,Finset.sum_nonneg (fun i _ => hD i),?_⟩
  intro H hH hnorm hb i
  exact (hd i H hH hnorm hb).mono_const
    (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def transitionScalar (i j : A.centers) (x : Base) : ℝ :=
  (A.outer j ((chart (i : M)).symm x)) ^ 2
lemma transitionScalar_smoothOn (i j : A.centers) :
    ContDiffOn ℝ ∞ (A.transitionScalar i j) (chart (i : M)).target := by
  exact ((A.outer_smooth j).comp_contMDiffOn
    (chart_symm_smooth (i : M))).contDiffOn.pow 2
lemma outer_eventually_one_of_weight_ne_zero (i : A.centers) {p : M}
    (hp : A.weight i p ≠ 0) :
    A.outer i =ᶠ[𝓝 p] (fun _ => 1) := by
  have hn : ∀ᶠ q in 𝓝 p, A.weight i q ≠ 0 :=
    (isOpen_ne.preimage (A.weight_smooth i).continuous).mem_nhds hp
  filter_upwards [hn] with q hq
  exact A.outer_one i q (subset_tsupport (A.weight i) hq)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma vectorChartRead_transition (i j : A.centers) (G : M → V)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    A.vectorChartRead j G (transition (i : M) (j : M) x) =
      A.transitionScalar i j x • A.vectorChartRead i G x := by
  have hi : x ∈ (chart (i : M)).target := hx.1
  have hj : transition (i : M) (j : M) x ∈ (chart (j : M)).target :=
    (chart (j : M)).map_source hx.2
  have he : (chart (j : M)).symm (transition (i : M) (j : M) x) =
      (chart (i : M)).symm x :=
    (chart (j : M)).left_inv hx.2
  simp only [vectorChartRead, localize, indicator_of_mem hi, indicator_of_mem hj,
    he, ho, one_pow, one_smul, transitionScalar]
lemma vectorChartRead_transition_eventually (i j : A.centers) (G : M → V)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (hw : A.weight i ((chart (i : M)).symm x) ≠ 0) :
    (fun y => A.vectorChartRead j G (transition (i : M) (j : M) y)) =ᶠ[𝓝 x]
      (fun y => A.transitionScalar i j y • A.vectorChartRead i G y) := by
  have ho := (A.outer_eventually_one_of_weight_ne_zero i hw).comp_tendsto
    ((chart (i : M)).continuousAt_symm hx.1)
  filter_upwards [(transition (i : M) (j : M)).open_source.mem_nhds hx,ho]
    with y hy hoy
  exact A.vectorChartRead_transition i j G hy hoy
lemma jetChartMap_transition (i j : A.centers) (G : M → Space)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    A.jetChartMap j G (transition (i : M) (j : M) x) =
      A.transitionScalar i j x • A.jetChartMap i G x := by
  change spaceCoordinates (A.vectorChartRead j G (transition (i : M) (j : M) x)) = _
  rw [A.vectorChartRead_transition i j G hx ho]
  exact map_smul spaceCoordinates _ _
lemma jetChartMap_transition_eventually (i j : A.centers) (G : M → Space)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (hw : A.weight i ((chart (i : M)).symm x) ≠ 0) :
    (fun y => A.jetChartMap j G (transition (i : M) (j : M) y)) =ᶠ[𝓝 x]
      (fun y => A.transitionScalar i j y • A.jetChartMap i G y) := by
  filter_upwards [A.vectorChartRead_transition_eventually i j G hx hw] with y hy
  change spaceCoordinates (A.vectorChartRead j G (transition (i : M) (j : M) y)) = _
  rw [hy]
  exact map_smul spaceCoordinates _ _
lemma weighted_jetChartMap_transition (i j : A.centers) (G : M → Space)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source) :
    (A.weight i ((chart (i : M)).symm x)) ^ 2 •
        A.jetChartMap j G (transition (i : M) (j : M) x) =
      (A.weight i ((chart (i : M)).symm x)) ^ 2 •
        (A.transitionScalar i j x • A.jetChartMap i G x) := by
  by_cases hw : A.weight i ((chart (i : M)).symm x) = 0
  · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul]
  · rw [A.jetChartMap_transition i j G hx
      (A.outer_one i _ (subset_tsupport (A.weight i) hw))]
theorem compact_jetChartMap_transition (i j : A.centers) {K : Set Base}
    (hK : IsCompact K) (hKe : K ⊆ (transition (i : M) (j : M)).source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ a : Base → ℝ, ContDiff ℝ ∞ a ∧ EqOn a (A.transitionScalar i j) U ∧
        (∀ (G : M → Space) (x : Base), x ∈ U →
          (A.weight i ((chart (i : M)).symm x)) ^ 2 •
              A.jetChartMap j G (transition (i : M) (j : M) x) =
            (A.weight i ((chart (i : M)).symm x)) ^ 2 • (a x • A.jetChartMap i G x)) ∧
        (∀ (G : M → Space) (x : Base), x ∈ U →
          A.weight i ((chart (i : M)).symm x) ≠ 0 →
            (fun y => A.jetChartMap j G (transition (i : M) (j : M) y)) =ᶠ[𝓝 x]
              (fun y => a y • A.jetChartMap i G y)) := by
  obtain ⟨U,hU,hKU,hUe,a,ha,he⟩ := CollarVelocity.compact_smooth_extension hK
    (transition (i : M) (j : M)).open_source hKe
    ((A.transitionScalar_smoothOn i j).mono (fun _ hx => hx.1))
  refine ⟨U,hU,hKU,hUe,a,ha,he,?_,?_⟩
  · intro G x hx
    rw [he hx]
    exact A.weighted_jetChartMap_transition i j G (hUe hx)
  · intro G x hx hw
    filter_upwards [A.jetChartMap_transition_eventually i j G (hUe hx) hw,
      hU.mem_nhds hx] with y hy hyU
    rw [he hyU]
    exact hy
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
open PhaseMean
local instance transitionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance transitionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance transitionDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance transitionDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance transitionSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance transitionSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorChartRead_bundleRestore_transition (i j : A.centers) (f : Base → TensorFiber)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    A.tensorChartRead i (A.bundleRestore A.tensorTriv j f) x =
      A.outer j ((chart (i : M)).symm x) •
        fiberToThree (A.bundleTransition A.tensorTriv i j x
          (f (transition (i : M) (j : M) x))) := by
  have hi : x ∈ (chart (i : M)).target := hx.1
  have hread := congrFun
    (A.bundleCutoff_restore A.tensorTriv A.tensorTriv_domain i j (A.outer i) f) x
  have hcut : localize (i : M) (A.outer i) (A.outer j) x =
      A.outer j ((chart (i : M)).symm x) := by
    simp only [localize,indicator_of_mem hi,ho,one_pow,one_smul]
  change fiberToThree (A.bundleCutoff A.tensorTriv i (A.outer i)
    (A.bundleRestore A.tensorTriv j f) x) = _
  rw [hread,hcut,map_smul]
lemma tensorChartRead_bundleRestore_of_weight_ne_zero (i j : A.centers)
    (f : Base → TensorFiber) {x : Base}
    (hx : x ∈ (transition (i : M) (j : M)).source)
    (hw : A.weight i ((chart (i : M)).symm x) ≠ 0) :
    A.tensorChartRead i (A.bundleRestore A.tensorTriv j f) x =
      A.outer j ((chart (i : M)).symm x) •
        fiberToThree (A.bundleTransition A.tensorTriv i j x
          (f (transition (i : M) (j : M) x))) :=
  A.tensorChartRead_bundleRestore_transition i j f hx
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
lemma tensorChartRead_bundleRestore_eventually (i j : A.centers)
    (f : Base → TensorFiber) {x : Base}
    (hx : x ∈ (transition (i : M) (j : M)).source)
    (hw : A.weight i ((chart (i : M)).symm x) ≠ 0) :
    A.tensorChartRead i (A.bundleRestore A.tensorTriv j f) =ᶠ[𝓝 x]
      (fun y => A.outer j ((chart (i : M)).symm y) •
        fiberToThree (A.bundleTransition A.tensorTriv i j y
          (f (transition (i : M) (j : M) y)))) := by
  have ho := (A.outer_eventually_one_of_weight_ne_zero i hw).comp_tendsto
    ((chart (i : M)).continuousAt_symm hx.1)
  filter_upwards [(transition (i : M) (j : M)).open_source.mem_nhds hx,ho]
    with y hy hoy
  exact A.tensorChartRead_bundleRestore_transition i j f hy hoy
public def tensorRestoreTransition (i j : A.centers) (x : Base) : Tensor →L[ℝ] Tensor :=
  A.outer j ((chart (i : M)).symm x) •
    fiberToThree.comp ((A.bundleTransition A.tensorTriv i j x).comp fiberFromThree)
lemma tensorRestoreTransition_smoothOn (i j : A.centers) :
    ContDiffOn ℝ ∞ (A.tensorRestoreTransition i j)
      (transition (i : M) (j : M)).source := by
  have hB := A.bundleTransition_smooth A.tensorTriv A.tensorTriv_domain i j
  have hleft : ContDiffOn ℝ ∞ (fun _ : Base => fiberToThree)
      (transition (i : M) (j : M)).source := contDiffOn_const
  have hright : ContDiffOn ℝ ∞ (fun _ : Base => fiberFromThree)
      (transition (i : M) (j : M)).source := contDiffOn_const
  have ha : ContDiffOn ℝ ∞ (fun x : Base => A.outer j ((chart (i : M)).symm x))
      (chart (i : M)).target :=
    ((A.outer_smooth j).comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  exact (ha.mono (fun _ hx => hx.1)).smul (hleft.clm_comp (hB.clm_comp hright))
lemma tensorChartRead_restoreThree (i j : A.centers) (f : Base → Tensor)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    A.tensorChartRead i
        (A.bundleRestore A.tensorTriv j (fun y => fiberFromThree (f y))) x =
      A.tensorRestoreTransition i j x (f (transition (i : M) (j : M) x)) := by
  rw [A.tensorChartRead_bundleRestore_transition i j _ hx ho]
  rfl
lemma weighted_tensorChartRead_restoreThree (i j : A.centers) (f : Base → Tensor)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source) :
    (A.weight i ((chart (i : M)).symm x)) ^ 2 •
        A.tensorChartRead i
          (A.bundleRestore A.tensorTriv j (fun y => fiberFromThree (f y))) x =
      (A.weight i ((chart (i : M)).symm x)) ^ 2 •
        A.tensorRestoreTransition i j x (f (transition (i : M) (j : M) x)) := by
  by_cases hw : A.weight i ((chart (i : M)).symm x) = 0
  · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul]
  · rw [A.tensorChartRead_restoreThree i j f hx
      (A.outer_one i _ (subset_tsupport (A.weight i) hw))]
theorem compact_tensorRestoreTransition (i j : A.centers) {K : Set Base}
    (hK : IsCompact K) (hKe : K ⊆ (transition (i : M) (j : M)).source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ L : Base → Tensor →L[ℝ] Tensor, ContDiff ℝ ∞ L ∧
        EqOn L (A.tensorRestoreTransition i j) U ∧
        (∀ (f : Base → Tensor) (x : Base), x ∈ U →
          (A.weight i ((chart (i : M)).symm x)) ^ 2 •
              A.tensorChartRead i
                (A.bundleRestore A.tensorTriv j (fun y => fiberFromThree (f y))) x =
            (A.weight i ((chart (i : M)).symm x)) ^ 2 •
              L x (f (transition (i : M) (j : M) x))) := by
  obtain ⟨U,hU,hKU,hUe,L,hL,he⟩ := CollarVelocity.compact_smooth_extension hK
    (transition (i : M) (j : M)).open_source hKe
    (A.tensorRestoreTransition_smoothOn i j)
  refine ⟨U,hU,hKU,hUe,L,hL,he,?_⟩
  intro f x hx
  rw [he hx]
  exact A.weighted_tensorChartRead_restoreThree i j f (hUe hx)
variable [CompactSpace M]
theorem pair_tensorRestoreTransition (i j : A.centers) :
    ∃ U : Set Base, IsOpen U ∧ A.pairSupport i j ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ L : Base → Tensor →L[ℝ] Tensor, ContDiff ℝ ∞ L ∧
        EqOn L (A.tensorRestoreTransition i j) U ∧
        (∀ (f : Base → Tensor) (x : Base), x ∈ U →
          (A.weight i ((chart (i : M)).symm x)) ^ 2 •
              A.tensorChartRead i
                (A.bundleRestore A.tensorTriv j (fun y => fiberFromThree (f y))) x =
            (A.weight i ((chart (i : M)).symm x)) ^ 2 •
              L x (f (transition (i : M) (j : M) x))) :=
  A.compact_tensorRestoreTransition i j (A.pairSupport_compact i j)
    (A.pairSupport_transition i j)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
public def cross_transitionScalar (i : A.centers) (j : B.centers) (x : Base) : ℝ :=
  (B.outer j ((chart (i : M)).symm x)) ^ 2
lemma cross_transitionScalar_smoothOn (i : A.centers) (j : B.centers) :
    ContDiffOn ℝ ∞ (A.cross_transitionScalar B i j) (chart (i : M)).target := by
  exact ((B.outer_smooth j).comp_contMDiffOn
    (chart_symm_smooth (i : M))).contDiffOn.pow 2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma cross_vectorChartRead_transition (i : A.centers) (j : B.centers) (G : M → V)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    B.vectorChartRead j G (transition (i : M) (j : M) x) =
      A.cross_transitionScalar B i j x • A.vectorChartRead i G x := by
  have hi : x ∈ (chart (i : M)).target := hx.1
  have hj : transition (i : M) (j : M) x ∈ (chart (j : M)).target :=
    (chart (j : M)).map_source hx.2
  have he : (chart (j : M)).symm (transition (i : M) (j : M) x) =
      (chart (i : M)).symm x :=
    (chart (j : M)).left_inv hx.2
  simp only [vectorChartRead, localize, indicator_of_mem hi, indicator_of_mem hj,
    he, ho, one_pow, one_smul, cross_transitionScalar]
lemma cross_vectorChartRead_transition_eventually (i : A.centers) (j : B.centers) (G : M → V)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (hw : A.weight i ((chart (i : M)).symm x) ≠ 0) :
    (fun y => B.vectorChartRead j G (transition (i : M) (j : M) y)) =ᶠ[𝓝 x]
      (fun y => A.cross_transitionScalar B i j y • A.vectorChartRead i G y) := by
  have ho := (A.outer_eventually_one_of_weight_ne_zero i hw).comp_tendsto
    ((chart (i : M)).continuousAt_symm hx.1)
  filter_upwards [(transition (i : M) (j : M)).open_source.mem_nhds hx,ho]
    with y hy hoy
  exact A.cross_vectorChartRead_transition B i j G hy hoy
lemma cross_jetChartMap_transition (i : A.centers) (j : B.centers) (G : M → Space)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    B.jetChartMap j G (transition (i : M) (j : M) x) =
      A.cross_transitionScalar B i j x • A.jetChartMap i G x := by
  change spaceCoordinates (B.vectorChartRead j G (transition (i : M) (j : M) x)) = _
  rw [A.cross_vectorChartRead_transition B i j G hx ho]
  exact map_smul spaceCoordinates _ _
lemma cross_jetChartMap_transition_eventually (i : A.centers) (j : B.centers) (G : M → Space)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (hw : A.weight i ((chart (i : M)).symm x) ≠ 0) :
    (fun y => B.jetChartMap j G (transition (i : M) (j : M) y)) =ᶠ[𝓝 x]
      (fun y => A.cross_transitionScalar B i j y • A.jetChartMap i G y) := by
  filter_upwards [A.cross_vectorChartRead_transition_eventually B i j G hx hw] with y hy
  change spaceCoordinates (B.vectorChartRead j G (transition (i : M) (j : M) y)) = _
  rw [hy]
  exact map_smul spaceCoordinates _ _
lemma cross_weighted_jetChartMap_transition (i : A.centers) (j : B.centers) (G : M → Space)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source) :
    (A.weight i ((chart (i : M)).symm x)) ^ 2 •
        B.jetChartMap j G (transition (i : M) (j : M) x) =
      (A.weight i ((chart (i : M)).symm x)) ^ 2 •
        (A.cross_transitionScalar B i j x • A.jetChartMap i G x) := by
  by_cases hw : A.weight i ((chart (i : M)).symm x) = 0
  · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul]
  · rw [A.cross_jetChartMap_transition B i j G hx
      (A.outer_one i _ (subset_tsupport (A.weight i) hw))]
theorem cross_compact_jetChartMap_transition (i : A.centers) (j : B.centers) {K : Set Base}
    (hK : IsCompact K) (hKe : K ⊆ (transition (i : M) (j : M)).source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ a : Base → ℝ, ContDiff ℝ ∞ a ∧ EqOn a (A.cross_transitionScalar B i j) U ∧
        (∀ (G : M → Space) (x : Base), x ∈ U →
          (A.weight i ((chart (i : M)).symm x)) ^ 2 •
              B.jetChartMap j G (transition (i : M) (j : M) x) =
            (A.weight i ((chart (i : M)).symm x)) ^ 2 • (a x • A.jetChartMap i G x)) ∧
        (∀ (G : M → Space) (x : Base), x ∈ U →
          A.weight i ((chart (i : M)).symm x) ≠ 0 →
            (fun y => B.jetChartMap j G (transition (i : M) (j : M) y)) =ᶠ[𝓝 x]
              (fun y => a y • A.jetChartMap i G y)) := by
  obtain ⟨U,hU,hKU,hUe,a,ha,he⟩ := CollarVelocity.compact_smooth_extension hK
    (transition (i : M) (j : M)).open_source hKe
    ((A.cross_transitionScalar_smoothOn B i j).mono (fun _ hx => hx.1))
  refine ⟨U,hU,hKU,hUe,a,ha,he,?_,?_⟩
  · intro G x hx
    rw [he hx]
    exact A.cross_weighted_jetChartMap_transition B i j G (hUe hx)
  · intro G x hx hw
    filter_upwards [A.cross_jetChartMap_transition_eventually B i j G (hUe hx) hw,
      hU.mem_nhds hx] with y hy hyU
    rw [he hyU]
    exact hy
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
open PhaseMean
local instance crossTransitionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance crossTransitionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance crossTransitionDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance crossTransitionDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance crossTransitionSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance crossTransitionSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
public def cross_tensorRestoreTransition (i : A.centers) (j : B.centers) (x : Base) : Tensor →L[ℝ] Tensor :=
  B.outer j ((chart (i : M)).symm x) •
    fiberToThree.comp ((((B.tensorTriv j).coordChangeL ℝ (A.tensorTriv i)
      ((chart (i : M)).symm x)) : TensorFiber →L[ℝ] TensorFiber).comp fiberFromThree)
lemma cross_tensorRestoreTransition_smoothOn (i : A.centers) (j : B.centers) :
    ContDiffOn ℝ ∞ (A.cross_tensorRestoreTransition B i j)
      (transition (i : M) (j : M)).source := by
  have hB : ContDiffOn ℝ ∞
      (fun x => ((B.tensorTriv j).coordChangeL ℝ (A.tensorTriv i) ((chart (i : M)).symm x) : TensorFiber →L[ℝ] TensorFiber))
      (transition (i : M) (j : M)).source := by
    apply ContMDiffOn.contDiffOn
    apply (contMDiffOn_coordChangeL (B.tensorTriv j) (A.tensorTriv i)).comp
      ((chart_symm_smooth (i : M)).mono (fun _ hx => hx.1))
    intro x hx
    exact ⟨B.tensorTriv_domain j hx.2,A.tensorTriv_domain i ((chart (i : M)).map_target hx.1)⟩
  have ha : ContDiffOn ℝ ∞ (fun x : Base => B.outer j ((chart (i : M)).symm x))
      (chart (i : M)).target :=
    ((B.outer_smooth j).comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  have hl : ContDiffOn ℝ ∞ (fun _ : Base => fiberToThree)
      (transition (i : M) (j : M)).source := contDiffOn_const
  have hr : ContDiffOn ℝ ∞ (fun _ : Base => fiberFromThree)
      (transition (i : M) (j : M)).source := contDiffOn_const
  exact (ha.mono (fun _ hx => hx.1)).smul (hl.clm_comp (hB.clm_comp hr))
lemma cross_tensorChartRead_restoreThree (i : A.centers) (j : B.centers) (f : Base → Tensor)
    {x : Base} (hx : x ∈ (transition (i : M) (j : M)).source)
    (ho : A.outer i ((chart (i : M)).symm x) = 1) :
    A.tensorChartRead i (B.bundleRestore B.tensorTriv j (fun y => fiberFromThree (f y))) x =
      A.cross_tensorRestoreTransition B i j x (f (transition (i : M) (j : M) x)) := by
  have hxt : x ∈ (chart (i : M)).target := hx.1
  have hbi := A.tensorTriv_domain i ((chart (i : M)).map_target hx.1)
  have hj : (chart (i : M)).symm x ∈ (chart (j : M)).source := hx.2
  have hbj := B.tensorTriv_domain j hj
  simp only [tensorChartRead,Function.comp_apply,bundleCutoff,bundleComponent,localize,
    indicator_of_mem hxt,bundleRestore,map_smul,ho,one_pow,one_smul]
  rw [(A.tensorTriv i).continuousLinearMapAt_apply_of_mem ℝ hbi,
    (B.tensorTriv j).symmL_apply (R := ℝ) hbj,
    ← (B.tensorTriv j).coordChangeL_apply (R := ℝ) (A.tensorTriv i) ⟨hbj,hbi⟩]
  rfl
lemma cross_tensorChartRead_restore_zero (i : A.centers) (j : B.centers) (f : Base → TensorFiber)
    {x : Base} (hx : x ∈ (chart (i : M)).target)
    (hz : B.outer j ((chart (i : M)).symm x) = 0) :
    A.tensorChartRead i (B.bundleRestore B.tensorTriv j f) x = 0 := by
  simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
    indicator_of_mem hx,bundleComponent,bundleRestore,hz,zero_smul,map_zero,smul_zero]
theorem cross_compact_tensorRestoreTransition (i : A.centers) (j : B.centers) {K : Set Base}
    (hK : IsCompact K) (hKe : K ⊆ (transition (i : M) (j : M)).source) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (transition (i : M) (j : M)).source ∧
      ∃ L : Base → Tensor →L[ℝ] Tensor, ContDiff ℝ ∞ L ∧
        EqOn L (A.cross_tensorRestoreTransition B i j) U :=
  CollarVelocity.compact_smooth_extension hK (transition (i : M) (j : M)).open_source hKe
    (A.cross_tensorRestoreTransition_smoothOn B i j)
public def cross_pairSupport (i : A.centers) (j : B.centers) : Set Base :=
  (chart (i : M)) '' (tsupport (A.weight i) ∩ tsupport (B.outer j))
variable [CompactSpace M]
lemma cross_pairSupport_compact (i : A.centers) (j : B.centers) :
    IsCompact (A.cross_pairSupport B i j) :=
  ((isClosed_tsupport (A.weight i)).inter (isClosed_tsupport (B.outer j))).isCompact.image_of_continuousOn
    ((chart (i : M)).continuousOn.mono (fun _ hx => A.weight_support i hx.1))
omit [CompactSpace M] in
lemma cross_pairSupport_transition (i : A.centers) (j : B.centers) :
    A.cross_pairSupport B i j ⊆ (transition (i : M) (j : M)).source := by
  rintro x ⟨p,⟨hp,hq⟩,rfl⟩
  have hp' := A.weight_support i hp
  refine ⟨(chart (i : M)).map_source hp',?_⟩
  change (chart (i : M)).symm (chart (i : M) p) ∈ (chart (j : M)).source
  rw [(chart (i : M)).left_inv hp']
  exact B.outer_support j hq
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression)
open JetPolynomial.Perturbation
local instance crossTensorBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance crossTensorBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance crossTensorBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance crossTensorBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance crossTensorBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance crossTensorBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
lemma cross_tensor_localize_restore_bound (i : B.centers) (j : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : Base → TensorFiber) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ h →
      WeightedEstimates.WeightedBound univ s m C h →
      WeightedEstimates.WeightedBound univ s m (D*C)
        (B.bundleLocalize B.tensorTriv i (A.bundleRestore A.tensorTriv j h)) := by
  let L : Base → TensorFiber →L[ℝ] TensorFiber := fun x =>
    (A.tensorTriv j).coordChangeL ℝ (B.tensorTriv i) ((chart (i : M)).symm x)
  have hL : ContDiffOn ℝ ∞ L (transition (i : M) (j : M)).source := by
    apply ContMDiffOn.contDiffOn
    apply (contMDiffOn_coordChangeL (A.tensorTriv j) (B.tensorTriv i)).comp
      ((chart_symm_smooth (i : M)).mono (fun _ hx => hx.1))
    intro x hx
    have hj : (chart (i : M)).symm x ∈ (chart (j : M)).source := hx.2
    exact ⟨A.tensorTriv_domain j hj,B.tensorTriv_domain i ((chart (i : M)).map_target hx.1)⟩
  have heq (h : Base → TensorFiber) :
      B.bundleLocalize B.tensorTriv i (A.bundleRestore A.tensorTriv j h) =
        fun x => localize (i : M) (B.weight i) (A.outer j) x •
          L x (h (transition (i : M) (j : M) x)) := by
    funext x
    by_cases hi : x ∈ (chart (i : M)).target
    · by_cases hj : (chart (i : M)).symm x ∈ (chart (j : M)).source
      · have hbi := B.tensorTriv_domain i ((chart (i : M)).map_target hi)
        have hbj := A.tensorTriv_domain j hj
        simp only [bundleLocalize,bundleComponent,localize,indicator_of_mem hi,
          bundleRestore,map_smul]
        rw [(B.tensorTriv i).continuousLinearMapAt_apply_of_mem ℝ hbi,
          (A.tensorTriv j).symmL_apply (R := ℝ) hbj,
          ← (A.tensorTriv j).coordChangeL_apply (R := ℝ) (B.tensorTriv i) ⟨hbj,hbi⟩,smul_smul]
        rfl
      · have hz : A.outer j ((chart (i : M)).symm x) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hh => hj (A.outer_support j hh))
        simp only [bundleLocalize,bundleComponent,localize,indicator_of_mem hi,
          bundleRestore,hz,zero_smul,map_zero,smul_zero]
    · simp only [bundleLocalize,localize,indicator_of_notMem hi,zero_smul]
  obtain ⟨D,hD,hd⟩ := compact_localized_clm_composition_bound
    (transition (i : M) (j : M)).open_source (B.cross_pairSupport_compact A i j)
    (B.cross_pairSupport_transition A i j)
    (localize_smooth (i : M) (B.weight_smooth i) (B.weight_support i) (A.outer_smooth j))
    (localize_tsupport_inter (i : M) (B.weight_support i) (A.outer j))
    hL (transition_smooth (i : M) (j : M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hb
  rw [heq]
  exact hd h s C hs hs1 hC hh hb
theorem tensorWeightedBound_change_atlas (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : ∀ p : M, CovariantTwoTensor p) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (u p)) →
      A.TensorWeightedBound s m C u → B.TensorWeightedBound s m (D*C) u := by
  classical
  choose D hD hd using fun (i : B.centers) (j : A.centers) =>
    A.cross_tensor_localize_restore_bound B i j m
  refine ⟨∑ i : B.centers,∑ j : A.centers,D i j,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD i j)),?_⟩
  intro u s C hs hs1 hC hu hb i
  have hsum := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ : Finset A.centers) (fun j => D i j*C)
    (fun j => B.bundleLocalize B.tensorTriv i
      (A.bundleRestore A.tensorTriv j (A.bundleLocalize A.tensorTriv j u)))
    (fun j _ => (B.bundleLocalize_smooth B.tensorTriv B.tensorTriv_domain i
      (A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain j
        (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain j hu))).contDiffOn)
    (fun j _ => hd i j _ s C hs hs1 hC
      (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain j hu) (hb j))
  have he : B.bundleLocalize B.tensorTriv i u = fun x => ∑ j : A.centers,
      B.bundleLocalize B.tensorTriv i
        (A.bundleRestore A.tensorTriv j (A.bundleLocalize A.tensorTriv j u)) x := by
    have hu' : u = (fun p => ∑ j : A.centers,
        A.bundleRestore A.tensorTriv j (A.bundleLocalize A.tensorTriv j u) p) :=
      (funext (A.bundle_sum_restore_localize A.tensorTriv A.tensorTriv_domain u)).symm
    conv_lhs => rw [hu']
    exact B.bundleLocalize_sum B.tensorTriv Finset.univ i _
  change WeightedEstimates.WeightedBound univ s m _ (B.bundleLocalize B.tensorTriv i u)
  rw [he]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance readToleranceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance readToleranceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance readToleranceDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance readToleranceDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) := fun _ => inferInstance
local instance readToleranceSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance readToleranceSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem tensor_read_tolerance {eta : ℝ} (heta : 0 < eta) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ u : ∀ p : M, CovariantTwoTensor p,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (u p)) →
      A.TensorWeightedBound 1 0 eps u →
      ∀ (i : B.centers) (y : JetPolynomial.Base), ‖B.tensorChartRead i u y‖ < eta := by
  obtain ⟨D,hD,hchange⟩ := A.tensorWeightedBound_change_atlas B 0
  choose E hE hread using fun i : B.centers => B.tensorChartRead_bound i 0
  obtain ⟨eps,heps,hle⟩ := finite_positive_lower (fun i : B.centers =>
    (show 0 < eta/(2*(E i*D+1)) by have := hE i; positivity))
  refine ⟨eps,heps,?_⟩
  intro u hu hb i y
  have hB := hchange u 1 eps zero_lt_one le_rfl heps.le hu hb
  have hh := (hread i u 1 (D*eps) zero_lt_one le_rfl (mul_nonneg hD heps.le) hu hB).norm_le
    (mem_univ y)
  have hEi := hE i
  have hd := (le_div_iff₀ (show 0 < 2*(E i*D+1) by positivity)).mp (hle i)
  have he : 0 ≤ E i*D := mul_nonneg (hE i) hD
  have hstrict : E i*(D*eps) < eta := by nlinarith
  exact hh.trans_lt hstrict
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance linearBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance linearBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance linearBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance linearBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance linearBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance linearBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem global_linear_metric_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (τ a b : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ a → 0 ≤ b →
      ∀ (U V : M → Space), ContMDiff planeModel spaceModel ∞ U →
      ContMDiff planeModel spaceModel ∞ V →
      A.WeightedBound τ (m+1) a U → A.WeightedBound τ (m+1) b V →
      A.TensorWeightedBound τ m (D*(a*b/τ^2)) (linearMetricTensor U V) := by
  classical
  choose E hE he using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i (m+1)
  choose Q hQ hq using fun i : A.centers => A.planeWeight_square_bound i m
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  let C := fun i : A.centers => L*E i
  let B := fun i : A.centers => 8*2^m*(C i)^2
  let K := fun i : A.centers => 2^m*Q i*B i
  have hC (i) : 0 ≤ C i := mul_nonneg (norm_nonneg _) (hE i)
  have hB (i) : 0 ≤ B i := by dsimp [B]; positivity
  have hK (i) : 0 ≤ K i := by
    have hbi := hB i
    have hqi := hQ i
    dsimp [K]
    positivity
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hK i)
  refine ⟨D*∑ i, K i,mul_nonneg hD hsum,?_⟩
  intro τ a b hτ hτ1 ha hb U V hU hV hbU hbV
  have hread (X : M → Space) (hX : ContMDiff planeModel spaceModel ∞ X)
      (c : ℝ) (hc : 0 ≤ c) (hx : A.WeightedBound τ (m+1) c X) (i : A.centers) :
      WeightedEstimates.WeightedBound univ τ (m+1) (C i*c) (spaceCoordinates ∘ A.vectorPlaneRead i X) := by
    have hh := (he i X τ c hτ hτ1 hc hX hx).linear uniqueDiffOn_univ hτ.le
      (A.vectorPlaneRead_smooth i hX).contDiffOn spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T := fun i => RealModes.realLinearizedTensor
    (spaceCoordinates ∘ A.vectorPlaneRead i U) (spaceCoordinates ∘ A.vectorPlaneRead i V)
  have hT (i) : ContDiff ℝ ∞ (T i) := contDiffOn_univ.mp
    (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)).contDiffOn
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)).contDiffOn)
  have hbT (i) : WeightedEstimates.WeightedBound univ τ m (B i*(a*b/τ^2)) (T i) := by
    have hh := RealModes.weighted_realLinearizedTensor isOpen_univ hτ
      (mul_nonneg (hC i) ha) (mul_nonneg (hC i) hb)
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)).contDiffOn
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)).contDiffOn
      (hread U hU a ha hbU i) (hread V hV b hb hbV i)
    have heq : 2*((4:ℕ):ℝ)*(2^m*(C i*a/τ)*(C i*b/τ)) = B i*(a*b/τ^2) := by
      dsimp [B]
      field_simp
      ring
    rw [heq] at hh
    exact hh
  have hprod (i) : WeightedEstimates.WeightedBound univ τ m
      ((∑ j, K j)*(a*b/τ^2)) (fun x => (A.planeWeight i x)^2 • T i x) := by
    have hh := (hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB i) (by positivity))
      ((A.planeWeight_smooth i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(a*b/τ^2)) = K i*(a*b/τ^2) := by dsimp [K]; ring
      _ ≤ (∑ j, K j)*(a*b/τ^2) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) (by positivity)
  have hout := hd (fun i x => (A.planeWeight i x)^2 • T i x) τ
    ((∑ i, K i)*(a*b/τ^2)) hτ hτ1 (by positivity)
    (fun i => ((A.planeWeight_smooth i).pow 2).smul (hT i)) hprod
  have heq : A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • T i x) = linearMetricTensor U V :=
    A.linearMetric_from_chart_reads hU hV
  rw [heq] at hout
  convert hout using 1
  ring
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
lemma inducedTensor_sub_eq_half_linear {F G : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hG : ContMDiff planeModel spaceModel ∞ G) :
    inducedTensor G-inducedTensor F = (1/2 : ℝ) • linearMetricTensor (G+F) (G-F) := by
  funext p
  ext v w
  have ha := mfderiv_add ((hG p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
  have hs := mfderiv_sub ((hG p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
  change inducedForm G p v w-inducedForm F p v w = (1/2 : ℝ)*linearMetricForm (G+F) (G-F) p v w
  simp only [inducedForm,linearMetricForm,surfaceDifferential,ha,hs]
  let DG : TangentSpace planeModel p →L[ℝ] Space := mfderiv planeModel spaceModel G p
  let DF : TangentSpace planeModel p →L[ℝ] Space := mfderiv planeModel spaceModel F p
  change inner ℝ (DG v) (DG w) -
      inner ℝ (DF v) (DF w) =
    (1/2 : ℝ)*(inner ℝ
      (DG v+DF v)
      (DG w-DF w) +
      inner ℝ (DG v-DF v)
      (DG w+DF w))
  rw [inner_add_left,inner_sub_right,inner_sub_right,inner_sub_left,inner_add_right,inner_add_right]
  ring
variable [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem induced_metric_difference_bound (m : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (D eps : ℝ), 0 ≤ D → 0 ≤ eps →
      ∀ F G : M → Space, ContMDiff planeModel spaceModel ∞ F →
        ContMDiff planeModel spaceModel ∞ G →
        A.WeightedBound 1 (m+1) D F → A.WeightedBound 1 (m+1) D G →
        A.WeightedBound 1 (m+1) eps (G-F) →
        A.TensorWeightedBound 1 m (E*D*eps) (inducedTensor G-inducedTensor F) := by
  obtain ⟨E,hE,hbound⟩ := A.global_linear_metric_bound m
  refine ⟨E,hE,?_⟩
  intro D eps hD heps F G hF hG hbF hbG hbDiff
  have hbSum := A.weightedBound_add hG hF zero_le_one hbG hbF
  have hb := hbound 1 (D+D) eps zero_lt_one le_rfl (add_nonneg hD hD) heps
    (G+F) (G-F) (hG.add hF) (hG.sub hF) hbSum hbDiff
  rw [inducedTensor_sub_eq_half_linear hF hG]
  have hs : A.TensorWeightedBound 1 m (|(1/2 : ℝ)| * (E * ((D + D) * eps / 1 ^ 2)))
      ((1/2 : ℝ) • linearMetricTensor (G + F) (G - F)) :=
    A.tensorWeightedBound_const_smul (A.linearMetricTensor_smooth (hG.add hF) (hG.sub hF))
      hb (1/2 : ℝ)
  convert hs using 1
  norm_num
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance metricStepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricStepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance metricStepDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricStepDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricStepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricStepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
lemma linearMetricTensor_sub_left {F G : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hG : ContMDiff planeModel spaceModel ∞ G)
    (U : M → Space) : linearMetricTensor (F-G) U = linearMetricTensor F U - linearMetricTensor G U := by
  funext p
  ext v w
  change linearMetricForm (F-G) U p v w = linearMetricForm F U p v w - linearMetricForm G U p v w
  have hd : surfaceDifferential (F-G) p = surfaceDifferential F p - surfaceDifferential G p :=
    mfderiv_sub ((hF p).mdifferentiableAt (by simp)) ((hG p).mdifferentiableAt (by simp))
  simp only [linearMetricForm,hd,sub_apply,inner_sub_left,inner_sub_right]
  ring
lemma metric_increment_difference {F G U : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hG : ContMDiff planeModel spaceModel ∞ G)
    (hU : ContMDiff planeModel spaceModel ∞ U) :
    (inducedTensor (F+U)-inducedTensor F) - (inducedTensor (G+U)-inducedTensor G) =
      linearMetricTensor (F-G) U := by
  rw [inducedTensor_add hF hU,inducedTensor_add hG hU,linearMetricTensor_sub_left hF hG]
  abel
public def normalizedTensorDefect (target : ∀ p : M, CovariantTwoTensor p) (δ : ℝ) (F : M → Space) :
    ∀ p : M, CovariantTwoTensor p := (δ^2)⁻¹ • (target - inducedTensor F)
public def realizedTensorError (target Hs : ∀ p : M, CovariantTwoTensor p)
    (δ δ' : ℝ) (G U : M → Space) : ∀ p : M, CovariantTwoTensor p :=
  inducedTensor (G+U)-inducedTensor G-(δ^2 • Hs-δ'^2 • target)
lemma square_smul_normalizedTensorDefect (target : ∀ p : M, CovariantTwoTensor p)
    {δ : ℝ} (hδ : δ ≠ 0) (F : M → Space) :
    δ^2 • normalizedTensorDefect target δ F = target - inducedTensor F := by
  rw [normalizedTensorDefect,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hδ),one_smul]
theorem global_normalized_defect_identity
    (target Hs : ∀ p : M, CovariantTwoTensor p) {δ δ' : ℝ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    {F G U : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hG : ContMDiff planeModel spaceModel ∞ G) (hU : ContMDiff planeModel spaceModel ∞ U) :
    δ'^2 • (normalizedTensorDefect target δ' (F+U)-target) =
      δ^2 • (normalizedTensorDefect target δ F-Hs) - realizedTensorError target Hs δ δ' G U -
        linearMetricTensor (F-G) U := by
  rw [smul_sub,smul_sub,square_smul_normalizedTensorDefect target hδ',
    square_smul_normalizedTensorDefect target hδ]
  rw [← metric_increment_difference hF hG hU]
  unfold realizedTensorError
  abel
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance stepBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance stepBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance stepBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance stepBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance stepBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance stepBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorWeightedBound_sub {T S : ∀ p : M, CovariantTwoTensor p}
    (hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (T p)))
    (hS : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (S p)))
    {s C D : ℝ} {m : ℕ} (hs : 0 ≤ s)
    (hbT : A.TensorWeightedBound s m C T) (hbS : A.TensorWeightedBound s m D S) :
    A.TensorWeightedBound s m (C+D) (T-S) := by
  intro i
  have he : A.bundleLocalize A.tensorTriv i (T-S) =
      A.bundleLocalize A.tensorTriv i T - A.bundleLocalize A.tensorTriv i S := by
    funext x
    by_cases hx : x ∈ (chart (i : M)).target <;>
      simp [bundleLocalize,localize,bundleComponent,hx,smul_sub]
  change WeightedEstimates.WeightedBound univ s m (C+D) (A.bundleLocalize A.tensorTriv i (T-S))
  rw [he]
  exact (hbT i).sub uniqueDiffOn_univ hs
    (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hT).contDiffOn
    (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hS).contDiffOn (hbS i)
include A in
lemma normalizedTensorDefect_smooth {target : ∀ p : M, CovariantTwoTensor p}
    (ht : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (target p)))
    (δ : ℝ) {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (normalizedTensorDefect target δ F p)) :=
  (ht.sub_section (A.inducedTensor_smooth hF)).const_smul_section
include A in
lemma realizedTensorError_smooth {target Hs : ∀ p : M, CovariantTwoTensor p}
    (ht : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (target p)))
    (hs : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (Hs p)))
    (δ δ' : ℝ) {G U : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (hU : ContMDiff planeModel spaceModel ∞ U) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (realizedTensorError target Hs δ δ' G U p)) :=
  ((A.inducedTensor_smooth (hG.add hU)).sub_section (A.inducedTensor_smooth hG)).sub_section
    (hs.const_smul_section.sub_section ht.const_smul_section)
theorem global_normalized_metric_step_bound {target Hs : ∀ p : M, CovariantTwoTensor p}
    (ht : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (target p)))
    (hs : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (Hs p)))
    {δ δ' τ BH BE BC : ℝ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0) (hτ : 0 ≤ τ) (m : ℕ)
    {F G U : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hG : ContMDiff planeModel spaceModel ∞ G) (hU : ContMDiff planeModel spaceModel ∞ U)
    (hbH : A.TensorWeightedBound τ m BH (normalizedTensorDefect target δ F-Hs))
    (hbE : A.TensorWeightedBound τ m BE (realizedTensorError target Hs δ δ' G U))
    (hbC : A.TensorWeightedBound τ m BC (linearMetricTensor (F-G) U)) :
    A.TensorWeightedBound τ m ((δ'^2)⁻¹*(δ^2*BH+BE+BC))
      (normalizedTensorDefect target δ' (F+U)-target) := by
  have hHs := (A.normalizedTensorDefect_smooth ht δ hF).sub_section hs
  have hEs := A.realizedTensorError_smooth ht hs δ δ' hG hU
  have hCs := A.linearMetricTensor_smooth (hF.sub hG) hU
  have h₁ := A.tensorWeightedBound_const_smul hHs hbH (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at h₁
  have h₂ := A.tensorWeightedBound_sub hHs.const_smul_section hEs hτ h₁ hbE
  have h₃ := A.tensorWeightedBound_sub (hHs.const_smul_section.sub_section hEs) hCs hτ h₂ hbC
  have h₄ := A.tensorWeightedBound_const_smul
    ((hHs.const_smul_section.sub_section hEs).sub_section hCs) h₃ ((δ'^2)⁻¹)
  rw [abs_inv,abs_of_nonneg (sq_nonneg δ')] at h₄
  have heq : normalizedTensorDefect target δ' (F+U)-target = (δ'^2)⁻¹ •
      (δ^2 • (normalizedTensorDefect target δ F-Hs) - realizedTensorError target Hs δ δ' G U -
        linearMetricTensor (F-G) U) := by
    rw [← global_normalized_defect_identity target Hs hδ hδ' hF hG hU,
      smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hδ'),one_smul]
  rw [heq]
  exact h₄
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance initialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance initialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance initialDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance initialDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance initialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance initialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
lemma inducedTensor_const_smul {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (a : ℝ) :
    inducedTensor (a • F) = a^2 • inducedTensor F := by
  funext p
  ext v w
  have hd : (mfderiv planeModel spaceModel (a • F) p : Plane →L[ℝ] Space) =
      a • (mfderiv planeModel spaceModel F p : Plane →L[ℝ] Space) :=
    const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) a
  change inner ℝ ((mfderiv planeModel spaceModel (a • F) p : Plane →L[ℝ] Space) v)
    ((mfderiv planeModel spaceModel (a • F) p : Plane →L[ℝ] Space) w) =
    a^2*inner ℝ (mfderiv planeModel spaceModel F p v) (mfderiv planeModel spaceModel F p w)
  have hv := congrArg (fun L : Plane →L[ℝ] Space => L (show Plane from v)) hd
  have hw := congrArg (fun L : Plane →L[ℝ] Space => L (show Plane from w)) hd
  change (mfderiv planeModel spaceModel (a • F) p v : Space) =
    a • (mfderiv planeModel spaceModel F p v : Space) at hv
  change (mfderiv planeModel spaceModel (a • F) p w : Space) =
    a • (mfderiv planeModel spaceModel F p w : Space) at hw
  calc
    _ = inner ℝ (a • (mfderiv planeModel spaceModel F p v : Space))
        (a • (mfderiv planeModel spaceModel F p w : Space)) :=
      congrArg₂ (fun x y : Space => inner ℝ x y) hv hw
    _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]; ring
theorem normalizedTensorDefect_initial {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (target : ∀ p : M, CovariantTwoTensor p) {δ : ℝ} (hδ : δ ≠ 0) (hδ1 : δ^2 ≤ 1) :
    normalizedTensorDefect target δ (Real.sqrt (1-δ^2) • F) =
      target+(1-(δ^2)⁻¹) • (inducedTensor F-target) := by
  rw [normalizedTensorDefect,inducedTensor_const_smul hF,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
  funext p
  ext v w
  change (δ^2)⁻¹*(target p v w-(1-δ^2)*inducedTensor F p v w) =
    target p v w+(1-(δ^2)⁻¹)*(inducedTensor F p v w-target p v w)
  field_simp
  ring
lemma initial_contraction_displacement {δ : ℝ} (hδ1 : δ^2 ≤ 1) :
    |Real.sqrt (1-δ^2)-1| ≤ δ^2 := by
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hδ1)
  have hn := Real.sqrt_nonneg (1-δ^2)
  have hu : Real.sqrt (1-δ^2) ≤ 1 := by nlinarith [sq_nonneg δ]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  nlinarith
lemma initial_normalized_coefficient_bound {δ C : ℝ} (hδ : δ ≠ 0)
    (hδ1 : δ^2 ≤ 1) (hC : 0 ≤ C) :
    |1-(δ^2)⁻¹| * (δ^2*C) ≤ C := by
  have hinv : 1 ≤ (δ^2)⁻¹ := (one_le_inv₀ (sq_pos_of_ne_zero hδ)).mpr hδ1
  rw [abs_of_nonpos (sub_nonpos.mpr hinv)]
  have he : -(1-(δ^2)⁻¹)*(δ^2*C) = (1-δ^2)*C := by
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg δ]
variable [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
theorem normalized_initial_error_bound (A : SmoothingAtlas M)
    {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    {target : ∀ p : M, CovariantTwoTensor p}
    (htarget : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (target p)))
    {δ C s : ℝ} {m : ℕ} (hδ : δ ≠ 0) (hδ1 : δ^2 ≤ 1) (hC : 0 ≤ C)
    (hb : A.TensorWeightedBound s m (δ^2*C) (inducedTensor F-target)) :
    A.TensorWeightedBound s m C
      (normalizedTensorDefect target δ (Real.sqrt (1-δ^2) • F)-target) := by
  have he : normalizedTensorDefect target δ (Real.sqrt (1-δ^2) • F)-target =
      (1-(δ^2)⁻¹) • (inducedTensor F-target) := by
    rw [normalizedTensorDefect_initial hF target hδ hδ1]
    abel
  rw [he]
  have hh := A.tensorWeightedBound_const_smul
    ((A.inducedTensor_smooth hF).sub_section htarget) hb (1-(δ^2)⁻¹)
  intro i
  exact (hh i).mono_const (initial_normalized_coefficient_bound hδ hδ1 hC)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B : SmoothingAtlas M)
theorem induced_metric_read_tolerance {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (r : ℝ) {eta : ℝ} (heta : 0 < eta) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ G : M → Space,
      ContMDiff planeModel spaceModel ∞ G → A.WeightedBound 1 1 eps (G-F) →
      ∀ (i : B.centers) (y : JetPolynomial.Base),
        ‖B.tensorChartRead i (inducedTensor (r • G)-inducedTensor (r • F)) y‖ < eta := by
  obtain ⟨C,hC,hFb⟩ := A.exists_weighted_bound 1 hF
  obtain ⟨E,hE,hmetric⟩ := A.induced_metric_difference_bound 0
  obtain ⟨delta,hdelta,hread⟩ := A.tensor_read_tolerance B heta
  let K := r^2*E*(C+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let eps := min 1 (delta/(K+1))
  have heps : 0 < eps := lt_min zero_lt_one (div_pos hdelta (by linarith))
  have hKe : K*eps ≤ delta := by
    have hh := (le_div_iff₀ (by linarith : 0 < K+1)).mp (min_le_right 1 (delta/(K+1)))
    nlinarith
  refine ⟨eps,heps,?_⟩
  intro G hG hclose i y
  have hGb : A.WeightedBound 1 1 (C+1) G := by
    have hh := A.weightedBound_add hF (hG.sub hF) zero_le_one hFb hclose
    have heq : F+(G-F) = G := by abel
    change A.WeightedBound 1 1 (C+eps) (F+(G-F)) at hh
    rw [heq] at hh
    exact fun i => (hh i).mono_const (by have hh : eps ≤ 1 := min_le_left _ _; linarith)
  have hFb' : A.WeightedBound 1 1 (C+1) F := fun i => (hFb i).mono_const (by linarith)
  have hb := hmetric (C+1) eps (by linarith) heps.le F G hF hG hFb' hGb hclose
  have hs := A.tensorWeightedBound_const_smul
    ((A.inducedTensor_smooth hG).sub_section (A.inducedTensor_smooth hF)) hb (r^2)
  have heq : inducedTensor (r • G)-inducedTensor (r • F) =
      r^2 • (inducedTensor G-inducedTensor F) := by
    rw [inducedTensor_const_smul hG r,inducedTensor_const_smul hF r]
    funext p
    ext v w
    change r^2*inducedTensor G p v w-r^2*inducedTensor F p v w =
      r^2*(inducedTensor G p v w-inducedTensor F p v w)
    ring
  have hb' : A.TensorWeightedBound 1 0 delta (inducedTensor (r • G)-inducedTensor (r • F)) := by
    rw [heq]
    intro a
    apply (hs a).mono_const
    rw [abs_of_nonneg (sq_nonneg r)]
    calc
      r^2*(E*(C+1)*eps) = K*eps := by dsimp [K]; ring
      _ ≤ delta := hKe
  have hGs : ContMDiff planeModel spaceModel ∞ (r • G) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hG
  have hFs : ContMDiff planeModel spaceModel ∞ (r • F) :=
    (show ContMDiff planeModel 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul hF
  exact hread _ ((A.inducedTensor_smooth hGs).sub_section (A.inducedTensor_smooth hFs)) hb' i y
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
theorem norm_realSecondTensor_comp_on {F : RField 4} {φ : Base → Base}
    {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U)
    {p : Base} (hp : p ∈ U) (hφp : φ p ∈ V)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) :
    ‖realSecondTensor (F ∘ φ) p‖ ≤ 4*‖realSecondTensor F (φ p)‖*‖fderiv ℝ φ p‖^2 := by
  obtain ⟨G,hG,_,_,heG⟩ := smooth_extension_near hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩ := smooth_extension_near hU hφ.contMDiffOn hp
  have ep := heΦ.eq_of_nhds
  have eD := heΦ.fderiv_eq (𝕜 := ℝ)
  have hc : ContinuousAt φ p := (hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp : G ∘ Φ =ᶠ[𝓝 p] F ∘ φ := by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG : NormalFrame.gramDet (coordDeriv dx G (Φ p)) (coordDeriv dy G (Φ p)) ≠ 0 := by
    rw [ep,(coordDeriv_eventuallyEq heG dx).eq_of_nhds,
      (coordDeriv_eventuallyEq heG dy).eq_of_nhds]
    exact hD
  have hh := norm_realSecondTensor_comp_smooth hG.contDiff hΦ.contDiff p hDG
    (by simpa only [eD] using hdet)
  rw [(realSecondTensor_eventuallyEq hecomp).eq_of_nhds,eD,ep,
    (realSecondTensor_eventuallyEq heG).eq_of_nhds] at hh
  exact hh
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4
open SmallModes RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem compact_overlap_secondTensor_bound {K : Set M} (hK : IsCompact K) (q p : M)
    (hKp : K ⊆ (coordinateChart p).source) (hKq : K ⊆ (coordinateChart q).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ a ∈ K, Function.Injective (fderiv ℝ (coordinateMap F q) (coordinateChart q a)) →
      ‖realSecondTensor (coordinateMap F p) (coordinateChart p a)‖ ≤
        C*‖realSecondTensor (coordinateMap F q) (coordinateChart q a)‖ := by
  obtain ⟨d,C,hd,hC,hbound⟩ := coordinateTransition_compact_bounds q p
    (coordinateChart_compact_image hK p hKp) (coordinateChart_image_overlap q p hKp hKq)
  refine ⟨4 * C ^ 2,by positivity,?_⟩
  intro F hF a ha hI
  have hx := coordinateTransition_mem_chart q p (hKp ha) (hKq ha)
  have hy := coordinateTransition_apply_chart q p (hKp ha)
  have hb := hbound (coordinateChart p a) (mem_image_of_mem _ ha)
  have hdet : coordDet (fderiv ℝ (coordinateTransition q p) (coordinateChart p a)) ≠ 0 :=
    abs_pos.mp (hd.trans_le hb.1)
  have htarget : coordinateTransition q p (coordinateChart p a) ∈ coordinateDomain q := by
    rw [hy,← coordinateChart_target]
    exact (coordinateChart q).map_source (hKq ha)
  have hh := norm_realSecondTensor_comp_on (coordinateTransition q p).open_source
    (coordinateDomain_open q) (coordinateMap_smoothOn hF q) (coordinateTransition_smoothOn q p)
    hx htarget (by simpa only [hy,coordDeriv] using gramDet_ne_zero_of_injective _ hI) hdet
  rw [(realSecondTensor_eventuallyEq (coordinateMap_transition_eventuallyEq F q p hx)).eq_of_nhds,
    hy] at hh
  calc
    _ ≤ 4*‖realSecondTensor (coordinateMap F q) (coordinateChart q a)‖*
        ‖fderiv ℝ (coordinateTransition q p) (coordinateChart p a)‖^2 := hh
    _ ≤ 4*‖realSecondTensor (coordinateMap F q) (coordinateChart q a)‖ * C ^ 2 := by gcongr; exact hb.2
    _ = _ := by ring
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped Matrix
namespace ClosedSurfaceR4
open RealModes SmallModes
lemma realNormalPart_starProjection (L : SmallModes.Base →L[ℝ] Space) (W : Space)
    (hD : NormalFrame.gramDet (spaceCoordinates (L dx)) (spaceCoordinates (L dy)) ≠ 0) :
    realNormalPart (spaceCoordinates (L dx)) (spaceCoordinates (L dy)) (spaceCoordinates W) =
      spaceCoordinates ((LinearMap.range L.toLinearMap)ᗮ.starProjection W) := by
  let X := spaceCoordinates (L dx)
  let Y := spaceCoordinates (L dy)
  let Z := spaceCoordinates W
  let a := ((Y ⬝ᵥ Y)*(X ⬝ᵥ Z)-(X ⬝ᵥ Y)*(Y ⬝ᵥ Z))/NormalFrame.gramDet X Y
  let b := ((X ⬝ᵥ X)*(Y ⬝ᵥ Z)-(X ⬝ᵥ Y)*(X ⬝ᵥ Z))/NormalFrame.gramDet X Y
  let V := W-a • L dx-b • L dy
  have hV : spaceCoordinates V = realNormalPart X Y Z := by
    simp only [V,map_sub,map_smul,realNormalPart]
    rfl
  have hperp := realNormalPart_perp X Y Z hD
  have hinnerx : inner ℝ (L dx) V = 0 := by
    rw [← spaceCoordinates_dot,hV]
    exact hperp.1
  have hinnery : inner ℝ (L dy) V = 0 := by
    rw [← spaceCoordinates_dot,hV]
    exact hperp.2
  have hm : V ∈ (LinearMap.range L.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v,rfl⟩
    change inner ℝ (L v) V = 0
    rw [base_eq_basis v,map_add,map_smul,map_smul,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,hinnerx,hinnery]
    ring
  have ht : W-V ∈ LinearMap.range L.toLinearMap := by
    refine ⟨a • dx+b • dy,?_⟩
    change L (a • dx+b • dy) = W-V
    simp only [map_add,map_smul,V]
    module
  have hp : W-V ∈ ((LinearMap.range L.toLinearMap)ᗮ)ᗮ :=
    (LinearMap.range L.toLinearMap).le_orthogonal_orthogonal ht
  have he := Submodule.eq_starProjection_of_mem_orthogonal hm hp
  exact hV.symm.trans (congrArg spaceCoordinates he.symm)
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4
open RealModes SmallModes
lemma spherical_secondForm_coordinates {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) (x v w : SmallModes.Base)
    (hD : NormalFrame.gramDet
      (spaceCoordinates (fderiv ℝ F (planeCoordinates.symm x) (planeCoordinates.symm dx)))
      (spaceCoordinates (fderiv ℝ F (planeCoordinates.symm x) (planeCoordinates.symm dy))) ≠ 0) :
    realSecondForm (spaceCoordinates ∘ F ∘ planeCoordinates.symm) v w x =
      spaceCoordinates (SphericalJets.secondForm F (planeCoordinates.symm x)
        (planeCoordinates.symm v) (planeCoordinates.symm w)) := by
  let e := planeCoordinates.symm.toContinuousLinearMap
  let L := (fderiv ℝ F (e x)).comp e
  have hfirst (z u : SmallModes.Base) :
      coordDeriv u (spaceCoordinates ∘ F ∘ planeCoordinates.symm) z =
        spaceCoordinates (fderiv ℝ F (e z) (e u)) := by
    simp only [coordDeriv,fderiv_comp z spaceCoordinates.differentiableAt
      ((hF.differentiable (by simp) _).comp _ planeCoordinates.symm.differentiableAt),
      spaceCoordinates.fderiv,fderiv_comp z (hF.differentiable (by simp) _)
        planeCoordinates.symm.differentiableAt,planeCoordinates.symm.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hsecond : coordDeriv v (coordDeriv w (spaceCoordinates ∘ F ∘ planeCoordinates.symm)) x =
      spaceCoordinates (fderiv ℝ (fderiv ℝ F) (e x) (e v) (e w)) := by
    have he : coordDeriv w (spaceCoordinates ∘ F ∘ planeCoordinates.symm) =
        spaceCoordinates ∘ (fun z => fderiv ℝ F z (e w)) ∘ planeCoordinates.symm := by
      funext z
      exact hfirst z w
    rw [he]
    have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (e x))
    rw [coordDeriv,fderiv_comp x spaceCoordinates.differentiableAt,
      spaceCoordinates.fderiv]
    · have hcomp : fderiv ℝ ((fun z => fderiv ℝ F z (e w)) ∘ planeCoordinates.symm) x =
          (fderiv ℝ (fun z => fderiv ℝ F z (e w)) (e x)).comp e :=
        ((hd.clm_apply (differentiableAt_const (e w))).hasFDerivAt.comp x e.hasFDerivAt).fderiv
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply]
      rw [SphericalJets.derivative_apply hF]
      rfl
    · exact (hd.clm_apply (differentiableAt_const (e w))).comp x planeCoordinates.symm.differentiableAt
  have hr : LinearMap.range L.toLinearMap = LinearMap.range (fderiv ℝ F (e x)).toLinearMap := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨planeCoordinates u,?_⟩
      change fderiv ℝ F (e x) (planeCoordinates.symm (planeCoordinates u)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
  rw [realSecondForm,hfirst x dx,hfirst x dy,hsecond]
  have hp := realNormalPart_starProjection L
    (fderiv ℝ (fderiv ℝ F) (e x) (e v) (e w)) hD
  simp only [hr] at hp
  exact hp
end ClosedSurfaceR4
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes SmallModes
public def orderedCrossing (F : RField 4) (v w p : Base) (κ : ℝ) : ℝ :=
  (realSecondForm F v w p ⬝ᵥ normalize (realSecondForm F v v p)) ^ 2 +
    κ * gramDet (coordDeriv v F p) (coordDeriv w F p)
theorem orderedCrossing_dy {F : RField 4} (hF : ContDiff ℝ ∞ F) (p : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : realSecondForm F dy dy p ≠ 0) (b c κ : ℝ) :
    orderedCrossing F dy (b, c) p κ =
      (b * (coordDeriv dy (coordDeriv dx F) p ⬝ᵥ normalize (realSecondForm F dy dy p)) +
        c * Real.sqrt (realSecondForm F dy dy p ⬝ᵥ realSecondForm F dy dy p)) ^ 2 +
      (κ * gramDet (coordDeriv dx F p) (coordDeriv dy F p)) * b ^ 2 := by
  let B := realSecondForm F dy dy p
  let n := normalize B
  have hp := realNormalPart_perp (coordDeriv dx F p) (coordDeriv dy F p)
    (coordDeriv dy (coordDeriv dy F) p) hD
  have hXn : n ⬝ᵥ coordDeriv dx F p = 0 :=
    (dotProduct_comm _ _).trans (dot_normalize_zero hp.1)
  have hYn : n ⬝ᵥ coordDeriv dy F p = 0 :=
    (dotProduct_comm _ _).trans (dot_normalize_zero hp.2)
  have hm : realSecondForm F dx dy p ⬝ᵥ n = coordDeriv dy (coordDeriv dx F) p ⬝ᵥ n := by
    rw [realSecondForm, dotProduct_comm, dot_normalPart_eq hXn hYn, dotProduct_comm,
      real_second_coordDeriv_comm hF p dx dy]
  have hs : B ⬝ᵥ n = Real.sqrt (B ⬝ᵥ B) := dot_normalize_self hB
  have hBvw : realSecondForm F dy (b, c) p = b • realSecondForm F dx dy p + c • B := by
    rw [realSecondForm_bilinear hF]
    simp [dy, realSecondTensor, B]
  have hW : coordDeriv (b, c) F p = b • coordDeriv dx F p + c • coordDeriv dy F p :=
    coordDeriv_eq_basis F (b, c) p
  have hg : gramDet (coordDeriv dy F p) (coordDeriv (b, c) F p) =
      b ^ 2 * gramDet (coordDeriv dx F p) (coordDeriv dy F p) := by
    rw [hW]
    convert gramDet_change_basis (coordDeriv dx F p) (coordDeriv dy F p) 0 1 b c using 1 <;>
      simp
  change (realSecondForm F dy (b, c) p ⬝ᵥ n) ^ 2 + _ = _
  rw [hBvw, add_dotProduct, smul_dotProduct, smul_dotProduct, hm, hs, hg]
  change (b * _ + c * _) ^ 2 + _ = _
  ring
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.VelocityFrame
open RealModes SmallModes NormalFrame
lemma normalize_positive_smul {n : Vec} (hn : n ⬝ᵥ n = 1) {c : ℝ} (hc : 0 < c) :
    normalize (c • n) = n := by
  have hs : Real.sqrt (c*c) = c := by
    nlinarith [Real.sq_sqrt (show 0 ≤ c*c by positivity),Real.sqrt_nonneg (c*c)]
  simp only [normalize,smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one,hs,smul_smul,
    inv_mul_cancel₀ hc.ne',one_smul]
lemma orderedCrossing_pure_radial {F : RField 4} (p v w : Base) (n : Vec)
    {r : ℝ} (hr : 0 < r) (hn : n ⬝ᵥ n = 1)
    (hv : coordDeriv v F p ≠ 0) (hw : coordDeriv w F p ≠ 0)
    (hvv : realSecondForm F v v p =
      (r⁻¹*(coordDeriv v F p ⬝ᵥ coordDeriv v F p)) • n)
    (hvw : realSecondForm F v w p =
      (r⁻¹*(coordDeriv v F p ⬝ᵥ coordDeriv w F p)) • n) :
    orderedCrossing F v w p ((r⁻¹)^2) =
      (r⁻¹)^2*(coordDeriv v F p ⬝ᵥ coordDeriv v F p)*
        (coordDeriv w F p ⬝ᵥ coordDeriv w F p) ∧
      0 < orderedCrossing F v w p ((r⁻¹)^2) := by
  have hpos : 0 < r⁻¹*(coordDeriv v F p ⬝ᵥ coordDeriv v F p) :=
    mul_pos (inv_pos.mpr hr) (dot_self_pos hv)
  have he : orderedCrossing F v w p ((r⁻¹)^2) =
      (r⁻¹)^2*(coordDeriv v F p ⬝ᵥ coordDeriv v F p)*
        (coordDeriv w F p ⬝ᵥ coordDeriv w F p) := by
    simp only [orderedCrossing,hvv,hvw,normalize_positive_smul hn hpos,smul_dotProduct,
      smul_eq_mul,hn,mul_one,NormalFrame.gramDet]
    ring
  exact ⟨he,he.symm ▸ mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr hr))
    (dot_self_pos hv)) (dot_self_pos hw)⟩
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4
open RealModes SmallModes SphericalJets
public def scaledSphereCoordinates (F : Plane → Space) (r : ℝ) : RField 4 :=
  spaceCoordinates ∘ (fun y => r • F y) ∘ planeCoordinates.symm
lemma sphereCoordinates_firstDerivative {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) (x v : SmallModes.Base) :
    coordDeriv v (spaceCoordinates ∘ F ∘ planeCoordinates.symm) x =
      spaceCoordinates (fderiv ℝ F (planeCoordinates.symm x) (planeCoordinates.symm v)) := by
  simp only [coordDeriv,fderiv_comp x spaceCoordinates.differentiableAt
    ((hF.differentiable (by simp) _).comp _ planeCoordinates.symm.differentiableAt),
    spaceCoordinates.fderiv,fderiv_comp x (hF.differentiable (by simp) _)
      planeCoordinates.symm.differentiableAt,planeCoordinates.symm.fderiv,
    ContinuousLinearMap.comp_apply]
  rfl
lemma scaled_flat_spherical_secondForm {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) {r : ℝ} (hr : r ≠ 0) (x : SmallModes.Base)
    (hflat : ∀ v w, sphericalSecondForm F (planeCoordinates.symm x) v w = 0)
    (hD : NormalFrame.gramDet (coordDeriv dx (scaledSphereCoordinates F r) x)
      (coordDeriv dy (scaledSphereCoordinates F r) x) ≠ 0) (v w : SmallModes.Base) :
    realSecondForm (scaledSphereCoordinates F r) v w x =
      (r⁻¹*(coordDeriv v (scaledSphereCoordinates F r) x ⬝ᵥ
        coordDeriv w (scaledSphereCoordinates F r) x)) •
          spaceCoordinates (-F (planeCoordinates.symm x)) := by
  have hs : ContDiff ℝ ∞ (fun y => r • F y) := hF.const_smul r
  have hd : ∀ u, coordDeriv u (scaledSphereCoordinates F r) x =
      spaceCoordinates (fderiv ℝ (fun y => r • F y) (planeCoordinates.symm x) (planeCoordinates.symm u)) :=
    fun u => sphereCoordinates_firstDerivative hs x u
  have hD' := hD
  rw [hd dx,hd dy] at hD'
  change realSecondForm (spaceCoordinates ∘ (fun y => r • F y) ∘ planeCoordinates.symm) v w x = _
  rw [spherical_secondForm_coordinates hs x v w hD',scaled_spherical_radial_form hF hr,
    hflat,smul_zero,zero_add,map_smul,hd v,hd w,spaceCoordinates_dot]
lemma scaled_flat_spherical_crossing {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r) (x : SmallModes.Base)
    (hunit : ‖F (planeCoordinates.symm x)‖ = 1)
    (hflat : ∀ v w, sphericalSecondForm F (planeCoordinates.symm x) v w = 0)
    (hI : Function.Injective (fderiv ℝ (scaledSphereCoordinates F r) x))
    {v w : SmallModes.Base} (hv : v ≠ 0) (hw : w ≠ 0) :
    0 < VelocityFrame.orderedCrossing (scaledSphereCoordinates F r) v w x ((r⁻¹)^2) := by
  have hn : spaceCoordinates (-F (planeCoordinates.symm x)) ⬝ᵥ
      spaceCoordinates (-F (planeCoordinates.symm x)) = 1 := by
    rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  have hD := gramDet_ne_zero_of_injective _ hI
  have hnv : coordDeriv v (scaledSphereCoordinates F r) x ≠ 0 := by
    intro hz
    exact hv (hI (by simpa only [coordDeriv,map_zero] using hz))
  have hnw : coordDeriv w (scaledSphereCoordinates F r) x ≠ 0 := by
    intro hz
    exact hw (hI (by simpa only [coordDeriv,map_zero] using hz))
  exact (VelocityFrame.orderedCrossing_pure_radial x v w _ hr hn hnv hnw
    (scaled_flat_spherical_secondForm hF hr.ne' x hflat hD v v)
    (scaled_flat_spherical_secondForm hF hr.ne' x hflat hD v w)).2
end ClosedSurfaceR4
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame VelocityFrame
public def coordinateGaussianCurvature (E F G : Base → ℝ) (p : Base) : ℝ :=
  coordinateGauss E F G p/(E p*G p-(F p)^2)
lemma coordinateGauss_pure_radial {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : Base) (n : RVec 4) {r : ℝ}
    (hn : n ⬝ᵥ n = 1)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : ∀ v w, realSecondForm F v w p =
      (r⁻¹*(coordDeriv v F p ⬝ᵥ coordDeriv w F p)) • n) :
    coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p =
      (r⁻¹)^2*gramDet (coordDeriv dx F p) (coordDeriv dy F p) := by
  rw [← gauss_metric_identity hF p hD,hB dx dx,hB dy dy,hB dx dy]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one,NormalFrame.gramDet]
  ring
lemma coordinateGaussianCurvature_pure_radial {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : Base) (n : RVec 4) {r : ℝ} (hn : n ⬝ᵥ n = 1)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : ∀ v w, realSecondForm F v w p =
      (r⁻¹*(coordDeriv v F p ⬝ᵥ coordDeriv w F p)) • n) :
    coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p =
      (r⁻¹)^2 := by
  rw [coordinateGaussianCurvature,coordinateGauss_pure_radial hF p n hn hD hB]
  change (r⁻¹)^2*gramDet (coordDeriv dx F p) (coordDeriv dy F p)/
    gramDet (coordDeriv dx F p) (coordDeriv dy F p) = _
  exact mul_div_cancel_right₀ _ hD
theorem orderedCrossing_intrinsic_pure_radial {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) (n : RVec 4) {r : ℝ} (hr : 0 < r) (hn : n ⬝ᵥ n = 1)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : ∀ a b, realSecondForm F a b p =
      (r⁻¹*(coordDeriv a F p ⬝ᵥ coordDeriv b F p)) • n)
    (hv : coordDeriv v F p ≠ 0) (hw : coordDeriv w F p ≠ 0) :
    0 < orderedCrossing F v w p
      (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p) := by
  rw [coordinateGaussianCurvature_pure_radial hF p n hn hD hB]
  exact (orderedCrossing_pure_radial p v w n hr hn hv hw (hB v v) (hB v w)).2
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4
open RealModes SmallModes SphericalJets
theorem scaled_flat_spherical_intrinsic_crossing {F : Plane → Space}
    (hF : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r) (x : SmallModes.Base)
    (hunit : ‖F (planeCoordinates.symm x)‖ = 1)
    (hflat : ∀ v w, sphericalSecondForm F (planeCoordinates.symm x) v w = 0)
    (hI : Function.Injective (fderiv ℝ (scaledSphereCoordinates F r) x))
    {v w : SmallModes.Base} (hv : v ≠ 0) (hw : w ≠ 0) :
    0 < VelocityFrame.orderedCrossing (scaledSphereCoordinates F r) v w x
      (coordinateGaussianCurvature (realMetric (scaledSphereCoordinates F r) dx dx)
        (realMetric (scaledSphereCoordinates F r) dx dy)
        (realMetric (scaledSphereCoordinates F r) dy dy) x) := by
  have hn : spaceCoordinates (-F (planeCoordinates.symm x)) ⬝ᵥ
      spaceCoordinates (-F (planeCoordinates.symm x)) = 1 := by
    rw [spaceCoordinates_dot,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  have hs : ContDiff ℝ ∞ (scaledSphereCoordinates F r) :=
    spaceCoordinates.contDiff.comp ((hF.const_smul r).comp planeCoordinates.symm.contDiff)
  apply orderedCrossing_intrinsic_pure_radial hs x v w _ hr hn
    (gramDet_ne_zero_of_injective _ hI)
    (scaled_flat_spherical_secondForm hF hr.ne' x hflat (gramDet_ne_zero_of_injective _ hI))
  · intro hz
    exact hv (hI (by simpa only [coordDeriv,map_zero] using hz))
  · intro hz
    exact hw (hI (by simpa only [coordDeriv,map_zero] using hz))
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
lemma pure_radial_comp_on {F : RField 4} {φ : Base → Base}
    {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U)
    {p : Base} (hp : p ∈ U) (hφp : φ p ∈ V)
    (hD : NormalFrame.gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) (n : RVec 4) (r : ℝ)
    (hB : ∀ v w, realSecondForm F v w (φ p) =
      (r⁻¹*(coordDeriv v F (φ p) ⬝ᵥ coordDeriv w F (φ p))) • n)
    (v w : Base) :
    realSecondForm (F ∘ φ) v w p =
      (r⁻¹*(coordDeriv v (F ∘ φ) p ⬝ᵥ coordDeriv w (F ∘ φ) p)) • n := by
  rw [realSecondForm_comp_on hU hV hF hφ hp hφp v w hD hdet,hB]
  have hf := ((hF _ hφp).contDiffAt (hV.mem_nhds hφp)).differentiableAt (by simp)
  have hg := ((hφ _ hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  simp only [coordDeriv,fderiv_comp p hf hg,ContinuousLinearMap.comp_apply]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame VelocityFrame PhaseGeometry
lemma realMetric_eventuallyEq {F G : RField 4} {p : Base} (h : F =ᶠ[𝓝 p] G)
    (v w : Base) : realMetric F v w =ᶠ[𝓝 p] realMetric G v w := by
  filter_upwards [coordDeriv_eventuallyEq h v,coordDeriv_eventuallyEq h w] with x hv hw
  simp only [realMetric,hv,hw]
private lemma scalarDeriv_eventuallyEq {f g : Base → ℝ} {p : Base}
    (h : f =ᶠ[𝓝 p] g) (v : Base) : coordDeriv v f =ᶠ[𝓝 p] coordDeriv v g :=
  h.fderiv.mono fun _ hx => congrArg (fun D : Base →L[ℝ] ℝ => D v) hx
lemma coordinateGauss_congr_germ {E F G E' F' G' : Base → ℝ} {p : Base}
    (hE : E =ᶠ[𝓝 p] E') (hF : F =ᶠ[𝓝 p] F') (hG : G =ᶠ[𝓝 p] G') :
    coordinateGauss E F G p = coordinateGauss E' F' G' p := by
  simp only [coordinateGauss,hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds,
    (scalarDeriv_eventuallyEq hE dx).eq_of_nhds,
    (scalarDeriv_eventuallyEq hE dy).eq_of_nhds,
    (scalarDeriv_eventuallyEq hF dx).eq_of_nhds,
    (scalarDeriv_eventuallyEq hF dy).eq_of_nhds,
    (scalarDeriv_eventuallyEq hG dx).eq_of_nhds,
    (scalarDeriv_eventuallyEq hG dy).eq_of_nhds,
    (scalarDeriv_eventuallyEq (scalarDeriv_eventuallyEq hF dy) dx).eq_of_nhds,
    (scalarDeriv_eventuallyEq (scalarDeriv_eventuallyEq hE dy) dy).eq_of_nhds,
    (scalarDeriv_eventuallyEq (scalarDeriv_eventuallyEq hG dx) dx).eq_of_nhds]
lemma inducedCurvature_congr_germ {F G : RField 4} {p : Base} (h : F =ᶠ[𝓝 p] G) :
    coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p =
    coordinateGaussianCurvature (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p := by
  have hE := realMetric_eventuallyEq h dx dx
  have hF := realMetric_eventuallyEq h dx dy
  have hG := realMetric_eventuallyEq h dy dy
  simp only [coordinateGaussianCurvature,coordinateGauss_congr_germ hE hF hG,
    hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds]
lemma coordinateGaussianCurvature_pure_radial_on {F : RField 4} {U : Set Base}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : Base} (hp : p ∈ U)
    (n : RVec 4) {r : ℝ} (hn : n ⬝ᵥ n = 1)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : ∀ v w, realSecondForm F v w p =
      (r⁻¹*(coordDeriv v F p ⬝ᵥ coordDeriv w F p)) • n) :
    coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p =
      (r⁻¹)^2 := by
  obtain ⟨G,hG,_,_,he⟩ := smooth_extension_near hU hF.contMDiffOn hp
  have hd : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0 := by
    simpa only [(coordDeriv_eventuallyEq he dx).eq_of_nhds,
      (coordDeriv_eventuallyEq he dy).eq_of_nhds] using hD
  have hb : ∀ v w, realSecondForm G v w p =
      (r⁻¹*(coordDeriv v G p ⬝ᵥ coordDeriv w G p)) • n := by
    intro v w
    simpa only [(realSecondForm_eventuallyEq he v w).eq_of_nhds,
      (coordDeriv_eventuallyEq he v).eq_of_nhds,
      (coordDeriv_eventuallyEq he w).eq_of_nhds] using hB v w
  rw [← inducedCurvature_congr_germ he]
  exact coordinateGaussianCurvature_pure_radial hG.contDiff p n hn hd hb
lemma orderedCrossing_intrinsic_pure_radial_on {F : RField 4} {U : Set Base}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : Base} (hp : p ∈ U)
    (v w : Base) (n : RVec 4) {r : ℝ} (hr : 0 < r) (hn : n ⬝ᵥ n = 1)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : ∀ a b, realSecondForm F a b p =
      (r⁻¹*(coordDeriv a F p ⬝ᵥ coordDeriv b F p)) • n)
    (hv : coordDeriv v F p ≠ 0) (hw : coordDeriv w F p ≠ 0) :
    0 < orderedCrossing F v w p
      (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p) := by
  rw [coordinateGaussianCurvature_pure_radial_on hU hF hp n hn hD hB]
  exact (orderedCrossing_pure_radial p v w n hr hn hv hw (hB v v) (hB v w)).2
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
public def realBoundaryProfile (F : RField 4) (z : ℝ) (p : Base) : BoundaryProfile :=
  ![coordDeriv dx F p,coordDeriv dy F p,coordDeriv dy (coordDeriv dy F) p,
    coordDeriv dx (coordDeriv dy F) p,z • coordDeriv dx (coordDeriv dx F) p]
lemma realNormalPart_dot_of_normal (X Y W n : Vec)
    (hX : X ⬝ᵥ n = 0) (hY : Y ⬝ᵥ n = 0) :
    realNormalPart X Y W ⬝ᵥ n = W ⬝ᵥ n := by
  simp only [realNormalPart,sub_dotProduct,smul_dotProduct,hX,hY,
    smul_eq_mul,mul_zero,sub_zero]
lemma realBoundaryProfile_regular {F : RField 4} {p : Base} (z : ℝ)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : realSecondForm F dy dy p ≠ 0) :
    realBoundaryProfile F z p ∈ regularBoundaryProfiles := by
  exact ⟨hD,hB⟩
theorem exists_profile_secondFormFrame {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (z : ℝ) (p : Base) (hJ : realBoundaryProfile F z p ∈ regularBoundaryProfiles) :
    ∃ d : SecondFormFrame F p
      (coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p),
      d.n = profilePreferred (realBoundaryProfile F z p) ∧
      d.m = profileComplement (realBoundaryProfile F z p) ∧
      profileCoefficients (realBoundaryProfile F z p) = ![d.S,d.D,d.N,z*d.L] := by
  obtain ⟨d,hn,hm,hS,hD,hN,hL⟩ := exists_secondFormFrame_with_coordinates hF p hJ.1 hJ.2
  have hn' : d.n = profilePreferred (realBoundaryProfile F z p) := hn
  have hm' : d.m = profileComplement (realBoundaryProfile F z p) := by
    simpa only [profileComplement,realBoundaryProfile,Matrix.cons_val_zero,
      Matrix.cons_val_one,hn'] using hm
  refine ⟨d,hn',hm',?_⟩
  have hdn := realNormalPart_dot_of_normal (coordDeriv dx F p) (coordDeriv dy F p)
    (coordDeriv dx (coordDeriv dy F) p) d.n d.tangent_n.1 d.tangent_n.2
  have hnm := realNormalPart_dot_of_normal (coordDeriv dx F p) (coordDeriv dy F p)
    (coordDeriv dx (coordDeriv dy F) p) d.m d.tangent_m.1 d.tangent_m.2
  have hlm := realNormalPart_dot_of_normal (coordDeriv dx F p) (coordDeriv dy F p)
    (coordDeriv dx (coordDeriv dx F) p) d.m d.tangent_m.1 d.tangent_m.2
  ext j
  fin_cases j
  · exact hS.symm
  · change coordDeriv dx (coordDeriv dy F) p ⬝ᵥ
      profilePreferred (realBoundaryProfile F z p) = d.D
    rw [← hn',hD]
    exact hdn.symm
  · change coordDeriv dx (coordDeriv dy F) p ⬝ᵥ
      profileComplement (realBoundaryProfile F z p) = d.N
    rw [← hm',hN]
    exact hnm.symm
  · change (z • coordDeriv dx (coordDeriv dx F) p) ⬝ᵥ
      profileComplement (realBoundaryProfile F z p) = z*d.L
    rw [← hm',hL,smul_dotProduct]
    exact congrArg (fun a => z*a) hlm.symm
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector SmoothPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Family
public def fastValue (U : Family A E) (ℓ : A →L[ℝ] ℝ) (z : ℝ) (p : A) : E :=
  U.val p ((ℓ p / z : ℝ) : Period)
lemma fastValue_smooth (U : Family A E) (ℓ : A →L[ℝ] ℝ) (z : ℝ) :
    ContDiff ℝ ∞ (U.fastValue ℓ z) :=
  U.smooth.comp (contDiff_id.prodMk (ℓ.contDiff.div_const z))
lemma fastValue_fderiv (U : Family A E) (ℓ : A →L[ℝ] ℝ) (z : ℝ) (p v : A) :
    fderiv ℝ (U.fastValue ℓ z) p v =
      (U.slow v).val p ((ℓ p / z : ℝ) : Period) +
        (ℓ v / z) • U.angle.val p ((ℓ p / z : ℝ) : Period) := by
  let T : A →L[ℝ] A × ℝ := (ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT (p : A) : T p = (p, ℓ p / z) := by
    simp [T, div_eq_mul_inv, mul_comm]
  have hEq : U.fastValue ℓ z =
      (fun w : A × ℝ => U.val w.1 (w.2 : Period)) ∘ T := by
    funext p
    simp only [Function.comp_apply, hT, fastValue]
  rw [hEq, fderiv_comp p (U.smooth.differentiable (by simp) (T p)) T.differentiableAt]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hT]
  change fderiv ℝ (fun w : A × ℝ => U.val w.1 (w.2 : Period)) (p, ℓ p / z) (v, ℓ v / z) = _
  have hv : (v, ℓ v / z) = (v, 0) + (ℓ v / z) • ((0 : A), (1 : ℝ)) := by
    simp
  rw [hv, map_add, map_smul]
  rfl
end Family
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.PeriodicExpansion.Family
open CovarianceCorrector WeightedEstimates
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma compact_lift_derivative_bound (U : Family A E) {Q : Set A}
    (hQ : IsCompact Q) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ p ∈ Q, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun y : A × ℝ => U.val y.1 (y.2 : Period)) (p,t)‖ ≤ C := by
  let H : A × ℝ → E := fun y => U.val y.1 (y.2 : Period)
  obtain ⟨C,hC,hb⟩ := compact_coefficient_bound uniqueDiffOn_univ
    (hQ.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))) (subset_univ _)
    U.smooth.contDiffOn m
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro j hj p hp t
  let a : ℝ := AddCircle.equivIco 1 0 (t : Period)
  have ha : a ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (t : Period)).property
  have hca : (a : Period) = (t : Period) := AddCircle.coe_equivIco
  let c : ℝ := t-a
  have hcz : (c : Period) = 0 := by
    rw [show c = t-a from rfl,AddCircle.coe_sub,hca,sub_self]
  have he : (fun y : A × ℝ => H (y+(0,c))) = H := by
    funext y
    simp only [H,Prod.fst_add,Prod.snd_add,add_zero,AddCircle.coe_add,hcz]
  have hd := congrArg (fun f : A × ℝ → E => iteratedFDeriv ℝ j f (p,a)) he
  rw [iteratedFDeriv_comp_add_right] at hd
  have hpoint : (p,a)+(0,c) = (p,t) := by
    ext
    · simp
    · dsimp [c]
      ring
  rw [hpoint] at hd
  change ‖iteratedFDeriv ℝ j H (p,t)‖ ≤ C
  rw [hd]
  simpa only [iteratedFDerivWithin_univ] using hb j hj (p,a) ⟨hp,ha.1,ha.2.le⟩
lemma compact_fast_derivative_bound (U : Family A E) {Q : Set A}
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ j ≤ m, ∀ p ∈ Q,
      z^j*‖iteratedFDeriv ℝ j (U.fastValue ℓ z) p‖ ≤ C := by
  obtain ⟨D,hD,hb⟩ := U.compact_lift_derivative_bound hQ m
  refine ⟨D*(1+‖ℓ‖)^m,by positivity,?_⟩
  intro z hz hz1 j hj p hp
  let T : A →L[ℝ] A × ℝ := (ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT : T p = (p,ℓ p/z) := by simp [T,div_eq_mul_inv,mul_comm]
  have hTnorm : ‖T‖ ≤ (1+‖ℓ‖)/z := by
    calc
      ‖T‖ = max ‖ContinuousLinearMap.id ℝ A‖ ‖z⁻¹ • ℓ‖ := by
        simp only [T,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
      _ ≤ 1+‖z⁻¹ • ℓ‖ := max_le
        (ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg (z⁻¹ • ℓ)]))
        (by linarith)
      _ = 1+‖ℓ‖/z := by
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hz]
        ring
      _ ≤ (1+‖ℓ‖)/z := by
        apply (le_div_iff₀ hz).mpr
        field_simp
        linarith
  have he : U.fastValue ℓ z = (fun y : A × ℝ => U.val y.1 (y.2 : Period)) ∘ T := by
    funext x
    simp [fastValue,T,div_eq_mul_inv,mul_comm]
  rw [he,T.iteratedFDeriv_comp_right U.smooth p (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
  have hn := (iteratedFDeriv ℝ j
    (fun y : A × ℝ => U.val y.1 (y.2 : Period)) (T p)).norm_compContinuousLinearMap_le
      (fun _ : Fin j => T)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
  calc
    z^j*‖(iteratedFDeriv ℝ j (fun y : A × ℝ => U.val y.1 (y.2 : Period)) (T p)).compContinuousLinearMap
        (fun _ => T)‖ ≤ z^j*(D*‖T‖^j) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
      exact hn.trans (mul_le_mul_of_nonneg_right (by simpa only [hT] using hb j hj p hp (ℓ p/z))
        (pow_nonneg (norm_nonneg T) _))
    _ ≤ z^j*(D*((1+‖ℓ‖)/z)^j) := by
      gcongr
    _ = D*(1+‖ℓ‖)^j := by
      rw [div_pow]
      calc
        z^j*(D*((1+‖ℓ‖)^j/z^j)) = D*(1+‖ℓ‖)^j*(z^j/z^j) := by ring
        _ = D*(1+‖ℓ‖)^j := by rw [div_self (pow_ne_zero j (ne_of_gt hz)),mul_one]
    _ ≤ D*(1+‖ℓ‖)^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg ℓ]) hj) hD
end ClosedSurfaceR4.PeriodicExpansion.Family
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector WeightedEstimates
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : TopologicalSpace.Opens A}
theorem compact_finiteAnsatz_bounds {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family O E) {K Q : Set A} (hK : IsClosed K) (hKO : K ⊆ O)
    (hzU : ∀ i p, p ∈ O → p ∉ K → (U i).val p = 0)
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (L : ℕ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 →
        ContDiff ℝ ∞ (finiteAnsatz F U ℓ L z) ∧
        ∀ m p, p ∈ Q → z^m*‖iteratedFDeriv ℝ m (finiteAnsatz F U ℓ L z) p‖ ≤ C m := by
  let hcoeff (i : ℕ) := (U i).global hK hKO (hzU i)
  choose D hD hb using fun m i : ℕ =>
    (hcoeff i).compact_fast_derivative_bound hQ ℓ m
  choose B hB hFbound using fun m => compact_coefficient_bound uniqueDiffOn_univ
    hQ (subset_univ _) hF.contDiffOn m
  refine ⟨fun m => B m+∑ i ∈ Finset.range L, D m i,
    (fun m => add_nonneg (zero_le_one.trans (hB m)) (Finset.sum_nonneg (fun i _ => hD m i))),?_⟩
  intro z hz hz1
  have hs := finiteAnsatz_smooth_global hF U hK hKO hzU ℓ L z
  refine ⟨hs,?_⟩
  intro m p hp
  have hfast (i : ℕ) : (hcoeff i).fastValue ℓ z = (U i).fastValue ℓ z := by
    funext x
    rfl
  have hsU (i : ℕ) : ContDiff ℝ ∞ ((U i).fastValue ℓ z) := by
    rw [← hfast i]
    exact (hcoeff i).fastValue_smooth ℓ z
  have hsTerm (i : ℕ) :
      ContDiff ℝ ∞ (fun x : A => z^(i+1) • (U i).fastValue ℓ z x) :=
    contDiff_const.smul (hsU i)
  have hsSum : ContDiff ℝ ∞
      (fun x : A => ∑ i ∈ Finset.range L, z^(i+1) • (U i).fastValue ℓ z x) :=
    ContDiff.sum (fun i _ => hsTerm i)
  have hterm (i : ℕ) : z^m*‖iteratedFDeriv ℝ m
      (fun x => z^(i+1) • (U i).fastValue ℓ z x) p‖ ≤ D m i := by
    rw [iteratedFDeriv_const_smul_apply'
      ((hsU i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.le _)]
    have hbi := hb m i z hz hz1 m le_rfl p hp
    rw [hfast i] at hbi
    calc
      z^m*(z^(i+1)*‖iteratedFDeriv ℝ m ((U i).fastValue ℓ z) p‖) =
          z^(i+1)*(z^m*‖iteratedFDeriv ℝ m ((U i).fastValue ℓ z) p‖) := by ring
      _ ≤ 1*D m i := mul_le_mul
        (pow_le_one₀ hz.le hz1) hbi
        (mul_nonneg (pow_nonneg hz.le _) (norm_nonneg _)) zero_le_one
      _ = D m i := one_mul _
  change z^m*‖iteratedFDeriv ℝ m
    (F+(fun x => ∑ i ∈ Finset.range L, z^(i+1) • (U i).fastValue ℓ z x)) p‖ ≤ _
  rw [iteratedFDeriv_add_apply
    (f := F) (g := fun x : A => ∑ i ∈ Finset.range L, z^(i+1) • (U i).fastValue ℓ z x)
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hsSum.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    iteratedFDeriv_fun_sum_apply
      (f := fun i (x : A) => z^(i+1) • (U i).fastValue ℓ z x)
      (u := Finset.range L) (fun i _ =>
        ((hsTerm i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    z^m*‖iteratedFDeriv ℝ m F p+∑ i ∈ Finset.range L,
        iteratedFDeriv ℝ m (fun x => z^(i+1) • (U i).fastValue ℓ z x) p‖
        ≤ z^m*(‖iteratedFDeriv ℝ m F p‖+∑ i ∈ Finset.range L,
          ‖iteratedFDeriv ℝ m (fun x => z^(i+1) • (U i).fastValue ℓ z x) p‖) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ = z^m*‖iteratedFDeriv ℝ m F p‖+∑ i ∈ Finset.range L,
        z^m*‖iteratedFDeriv ℝ m (fun x => z^(i+1) • (U i).fastValue ℓ z x) p‖ := by
      rw [mul_add,Finset.mul_sum]
    _ ≤ B m+∑ i ∈ Finset.range L, D m i := by
      apply add_le_add _ (Finset.sum_le_sum (fun i _ => hterm i))
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hz.le hz1) (norm_nonneg _)).trans
        (by simpa only [one_mul,iteratedFDerivWithin_univ] using hFbound m m le_rfl p hp)
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def finiteAnsatz (F : A → E) (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ)
    (L : ℕ) (z : ℝ) (p : A) : E :=
  F p + ∑ i ∈ Finset.range L, z ^ (i + 1) • (U i).fastValue ℓ z p
lemma finiteAnsatz_smooth {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    ContDiff ℝ ∞ (finiteAnsatz F U ℓ L z) :=
  hF.add (ContDiff.sum fun i _ => contDiff_const.smul ((U i).fastValue_smooth ℓ z))
lemma finiteAnsatz_fderiv {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) (p v : A) :
    fderiv ℝ (finiteAnsatz F U ℓ L z) p v = fderiv ℝ F p v +
      ∑ i ∈ Finset.range L, z ^ (i + 1) •
        (((U i).slow v).val p ((ℓ p / z : ℝ) : Period) +
          (ℓ v / z) • (U i).angle.val p ((ℓ p / z : ℝ) : Period)) := by
  have hd (i : ℕ) : DifferentiableAt ℝ ((U i).fastValue ℓ z) p :=
    ((U i).fastValue_smooth ℓ z).differentiable (by simp) p
  have hterm (i : ℕ) : DifferentiableAt ℝ
      (fun q => z ^ (i + 1) • (U i).fastValue ℓ z q) p := (hd i).const_smul _
  have hsum : DifferentiableAt ℝ
      (fun q => ∑ i ∈ Finset.range L, z ^ (i + 1) • (U i).fastValue ℓ z q) p :=
    DifferentiableAt.fun_sum (fun i _ => hterm i)
  unfold finiteAnsatz
  rw [fderiv_fun_add (hF.differentiable (by simp) p) hsum]
  rw [fderiv_fun_sum (fun i _ => hterm i)]
  simp only [add_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_fun_const_smul (hd i), smul_apply,
    Family.fastValue_fderiv]
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector WeightedEstimates
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def phaseSum (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ)
    (L : ℕ) (z : ℝ) (p : A) : E :=
  ∑ i ∈ Finset.range L, z^i • (U i).fastValue ℓ z p
lemma phaseSum_smooth (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ)
    (L : ℕ) (z : ℝ) : ContDiff ℝ ∞ (phaseSum U ℓ L z) :=
  ContDiff.sum fun i _ => contDiff_const.smul ((U i).fastValue_smooth ℓ z)
lemma phaseSum_fderiv (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ)
    (L : ℕ) (z : ℝ) (p v : A) :
    fderiv ℝ (phaseSum U ℓ L z) p v =
      phaseSum (fun i => (U i).slow v) ℓ L z p +
        (ℓ v/z) • phaseSum (fun i => (U i).angle) ℓ L z p := by
  have hd (i : ℕ) := ((U i).fastValue_smooth ℓ z).differentiable (by simp) p
  change (fderiv ℝ (fun q : A => ∑ i ∈ Finset.range L,
    z^i • (U i).fastValue ℓ z q) p) v = _
  rw [fderiv_fun_sum (A := fun i (q : A) => z^i • (U i).fastValue ℓ z q)
    (u := Finset.range L) (fun i _ => (hd i).const_smul (z^i))]
  have hterm (i : ℕ) :
      fderiv ℝ (fun q : A => z^i • (U i).fastValue ℓ z q) p v =
        z^i • (((U i).slow v).fastValue ℓ z p+
          (ℓ v/z) • (U i).angle.fastValue ℓ z p) := by
    rw [fderiv_fun_const_smul (f := (U i).fastValue ℓ z) (hd i) (z^i),
      smul_apply,Family.fastValue_fderiv]
    simp only [Family.fastValue]
  simp only [sum_apply,hterm,smul_add,Finset.sum_add_distrib]
  congr 1
  rw [phaseSum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change z^i • ((ℓ v/z) • (U i).angle.fastValue ℓ z p) =
    (ℓ v/z) • (z^i • (U i).angle.fastValue ℓ z p)
  exact smul_comm _ _ _
lemma finiteAnsatz_eq_phaseSum (F : A → E) (U : ℕ → Family A E)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    finiteAnsatz F U ℓ L z = fun p => F p+z • phaseSum U ℓ L z p := by
  funext p
  simp only [finiteAnsatz,phaseSum,Finset.smul_sum,pow_succ,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
public def directionalMap (F : A → E) (v : A) : A → E := fun p => fderiv ℝ F p v
lemma directionalMap_smooth {F : A → E} (hF : ContDiff ℝ ∞ F) (v : A) :
    ContDiff ℝ ∞ (directionalMap F v) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma finiteAnsatz_directional {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (L : ℕ)
    {z : ℝ} (hz : z ≠ 0) (v : A) :
    directionalMap (finiteAnsatz F U ℓ L z) v = fun p =>
      directionalMap F v p + z • phaseSum (fun i => (U i).slow v) ℓ L z p +
        ℓ v • phaseSum (fun i => (U i).angle) ℓ L z p := by
  funext p
  have hS := (phaseSum_smooth U ℓ L z).differentiable (by simp) p
  have hderiv : fderiv ℝ (fun q : A => F q+z • phaseSum U ℓ L z q) p =
      fderiv ℝ F p+z • fderiv ℝ (phaseSum U ℓ L z) p := by
    rw [fderiv_fun_add (f := F) (g := fun q : A => z • phaseSum U ℓ L z q)
      (hF.differentiable (by simp) p) (hS.const_smul z),
      fderiv_fun_const_smul (f := phaseSum U ℓ L z) hS z]
  rw [directionalMap,finiteAnsatz_eq_phaseSum,hderiv]
  simp only [add_apply,smul_apply,phaseSum_fderiv,smul_add,smul_smul]
  rw [show z*(ℓ v/z) = ℓ v by field_simp]
  simp only [directionalMap,add_assoc]
lemma directional_phaseSum_transverse (U : ℕ → Family A E)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) {v : A} (hv : ℓ v = 0) :
    directionalMap (phaseSum U ℓ L z) v =
      phaseSum (fun i => (U i).slow v) ℓ L z := by
  funext p
  simp only [directionalMap,phaseSum_fderiv,hv,zero_div,zero_smul,add_zero]
private lemma phaseSum_scale_derivative (U : ℕ → Family A E)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) {z : ℝ} (hz : z ≠ 0) (v p : A) :
    z • directionalMap (phaseSum U ℓ L z) v p =
      z • phaseSum (fun i => (U i).slow v) ℓ L z p +
        ℓ v • phaseSum (fun i => (U i).angle) ℓ L z p := by
  simp only [directionalMap,phaseSum_fderiv,smul_add,smul_smul]
  rw [show z*(ℓ v/z) = ℓ v by field_simp]
private lemma directionalMap_add {F G : A → E}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (v : A) :
    directionalMap (fun p => F p+G p) v =
      fun p => directionalMap F v p+directionalMap G v p := by
  funext p
  simp only [directionalMap,fderiv_fun_add
    (hF.differentiable (by simp) p) (hG.differentiable (by simp) p),add_apply]
private lemma directionalMap_smul {F : A → E}
    (hF : ContDiff ℝ ∞ F) (c : ℝ) (v : A) :
    directionalMap (fun p => c • F p) v =
      fun p => c • directionalMap F v p := by
  funext p
  simp only [directionalMap,fderiv_fun_const_smul
    (hF.differentiable (by simp) p),smul_apply]
private lemma directionalMap_three {F G H : A → E}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (c d : ℝ) (v : A) :
    directionalMap (fun p => F p+c • G p+d • H p) v =
      fun p => directionalMap F v p+c • directionalMap G v p+
        d • directionalMap H v p := by
  have hc : ContDiff ℝ ∞ (fun p : A => c • G p) := contDiff_const.smul hG
  have hd : ContDiff ℝ ∞ (fun p : A => d • H p) := contDiff_const.smul hH
  rw [directionalMap_add (F := fun p : A => F p+c • G p)
    (G := fun p : A => d • H p) (hF.add hc) hd,
    directionalMap_add (F := F) (G := fun p : A => c • G p) hF hc,
    directionalMap_smul hG c v,directionalMap_smul hH d v]
lemma finiteAnsatz_second_transverse {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (L : ℕ)
    {z : ℝ} (hz : z ≠ 0) (v : A) {w : A} (hw : ℓ w = 0) :
    directionalMap (directionalMap (finiteAnsatz F U ℓ L z) v) w = fun p =>
      directionalMap (directionalMap F v) w p +
        z • phaseSum (fun i => ((U i).slow v).slow w) ℓ L z p +
        ℓ v • phaseSum (fun i => (U i).angle.slow w) ℓ L z p := by
  rw [finiteAnsatz_directional hF U ℓ L hz v,
    directionalMap_three (directionalMap_smooth hF v)
      (phaseSum_smooth (fun i => (U i).slow v) ℓ L z)
      (phaseSum_smooth (fun i => (U i).angle) ℓ L z) z (ℓ v) w,
    directional_phaseSum_transverse _ ℓ L z hw,
    directional_phaseSum_transverse _ ℓ L z hw]
lemma finiteAnsatz_second_longitudinal {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (L : ℕ)
    {z : ℝ} (hz : z ≠ 0) {v : A} (hv : ℓ v = 1) (p : A) :
    z • directionalMap (directionalMap (finiteAnsatz F U ℓ L z) v) v p =
      z • (directionalMap (directionalMap F v) v p +
        z • phaseSum (fun i => ((U i).slow v).slow v) ℓ L z p +
        phaseSum (fun i => ((U i).slow v).angle) ℓ L z p +
        phaseSum (fun i => (U i).angle.slow v) ℓ L z p) +
        phaseSum (fun i => (U i).angle.angle) ℓ L z p := by
  rw [finiteAnsatz_directional hF U ℓ L hz v,
    directionalMap_three (directionalMap_smooth hF v)
      (phaseSum_smooth (fun i => (U i).slow v) ℓ L z)
      (phaseSum_smooth (fun i => (U i).angle) ℓ L z) z (ℓ v) v]
  simp only [hv,one_smul,smul_add]
  rw [phaseSum_scale_derivative _ ℓ L hz v p,
    phaseSum_scale_derivative _ ℓ L hz v p,hv,one_smul]
  module
lemma phaseSum_leading (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ)
    (n : ℕ) (z : ℝ) (p : A) :
    phaseSum U ℓ (n+1) z p =
      (U 0).fastValue ℓ z p+z • phaseSum (fun i => U (i+1)) ℓ n z p := by
  rw [phaseSum,Finset.sum_range_succ']
  simp only [pow_zero,one_smul,phaseSum,Finset.smul_sum,pow_succ,smul_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
lemma compact_phaseSum_bound (U : ℕ → Family A E) {Q : Set A}
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ p ∈ Q,
      ‖phaseSum U ℓ L z p‖ ≤ C := by
  choose D hD hb using fun i => (U i).compact_lift_derivative_bound hQ 0
  refine ⟨∑ i ∈ Finset.range L, D i,
    Finset.sum_nonneg (fun i _ => hD i),?_⟩
  intro z hz hz1 p hp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
  have hi : ‖(U i).fastValue ℓ z p‖ ≤ D i := by
    simpa only [norm_iteratedFDeriv_zero,Family.fastValue] using hb i 0 le_rfl p hp (ℓ p/z)
  exact (mul_le_mul_of_nonneg_left hi (pow_nonneg hz _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_one₀ hz hz1) (hD i)).trans_eq (one_mul _))
lemma compact_phaseSum_tail_bound (U : ℕ → Family A E) {Q : Set A}
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ p ∈ Q,
      ‖phaseSum U ℓ (n+1) z p-(U 0).fastValue ℓ z p‖ ≤ C*z := by
  obtain ⟨C,hC,hb⟩ := compact_phaseSum_bound (fun i => U (i+1)) hQ ℓ n
  refine ⟨C,hC,?_⟩
  intro z hz hz1 p hp
  rw [phaseSum_leading,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hb z hz hz1 p hp) hz
private lemma compact_directional_bound {F : A → E} (hF : ContDiff ℝ ∞ F)
    {Q : Set A} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Q, ‖F p‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := compact_coefficient_bound uniqueDiffOn_univ hQ
    (subset_univ _) hF.contDiffOn 0
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro p hp
  simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_zero] using hb 0 le_rfl p hp
private lemma compact_scaled_sum_tail_bound (U V : ℕ → Family A E)
    {Q : Set A} (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ p ∈ Q,
      ‖z • phaseSum U ℓ (n+1) z p +
        (phaseSum V ℓ (n+1) z p-(V 0).fastValue ℓ z p)‖ ≤ C*z := by
  obtain ⟨C,hC,hb⟩ := compact_phaseSum_bound U hQ ℓ (n+1)
  obtain ⟨D,hD,hd⟩ := compact_phaseSum_tail_bound V hQ ℓ n
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro z hz hz1 p hp
  calc
    _ ≤ ‖z • phaseSum U ℓ (n+1) z p‖+
        ‖phaseSum V ℓ (n+1) z p-(V 0).fastValue ℓ z p‖ := norm_add_le _ _
    _ ≤ z*C+D*z := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb z hz hz1 p hp) hz)
        (hd z hz hz1 p hp)
    _ = (C+D)*z := by ring
theorem compact_finiteAnsatz_transverse_asymptotics {F : A → E}
    (hF : ContDiff ℝ ∞ F) (U : ℕ → Family A E) {Q : Set A}
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (L : ℕ)
    {dy : A} (hy : ℓ dy = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ p ∈ Q,
      ‖directionalMap (finiteAnsatz F U ℓ L z) dy p-directionalMap F dy p‖ ≤ C*z ∧
      ‖directionalMap (directionalMap (finiteAnsatz F U ℓ L z) dy) dy p-
        directionalMap (directionalMap F dy) dy p‖ ≤ C*z := by
  obtain ⟨C,hC,hc⟩ := compact_phaseSum_bound (fun i => (U i).slow dy) hQ ℓ L
  obtain ⟨D,hD,hd⟩ := compact_phaseSum_bound (fun i => ((U i).slow dy).slow dy) hQ ℓ L
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro z hz hz1 p hp
  constructor
  · rw [finiteAnsatz_directional hF U ℓ L (ne_of_gt hz) dy]
    simp only [hy,zero_smul,
      add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    calc
      _ ≤ z*C := mul_le_mul_of_nonneg_left (hc z hz.le hz1 p hp) hz.le
      _ ≤ (C+D)*z := by nlinarith
  · rw [finiteAnsatz_second_transverse hF U ℓ L (ne_of_gt hz) dy hy]
    simp only [
      hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hz]
    calc
      _ ≤ z*D := mul_le_mul_of_nonneg_left (hd z hz.le hz1 p hp) hz.le
      _ ≤ (C+D)*z := by nlinarith
theorem compact_finiteAnsatz_longitudinal_asymptotics {F : A → E}
    (hF : ContDiff ℝ ∞ F) (U : ℕ → Family A E) {Q : Set A}
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (n : ℕ)
    {dx dy : A} (hx : ℓ dx = 1) (hy : ℓ dy = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ p ∈ Q,
      ‖directionalMap (finiteAnsatz F U ℓ (n+1) z) dx p-
        (directionalMap F dx p+(U 0).angle.fastValue ℓ z p)‖ ≤ C*z ∧
      ‖directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dy p-
        (directionalMap (directionalMap F dx) dy p+
          ((U 0).angle.slow dy).fastValue ℓ z p)‖ ≤ C*z := by
  obtain ⟨C,hC,hc⟩ := compact_scaled_sum_tail_bound
    (fun i => (U i).slow dx) (fun i => (U i).angle) hQ ℓ n
  obtain ⟨D,hD,hd⟩ := compact_scaled_sum_tail_bound
    (fun i => ((U i).slow dx).slow dy) (fun i => (U i).angle.slow dy) hQ ℓ n
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro z hz hz1 p hp
  constructor
  · have he : directionalMap (finiteAnsatz F U ℓ (n+1) z) dx p-
        (directionalMap F dx p+(U 0).angle.fastValue ℓ z p) =
        z • phaseSum (fun i => (U i).slow dx) ℓ (n+1) z p+
          (phaseSum (fun i => (U i).angle) ℓ (n+1) z p-
            (U 0).angle.fastValue ℓ z p) := by
      rw [finiteAnsatz_directional hF U ℓ (n+1) (ne_of_gt hz) dx]
      simp only [hx,one_smul]
      abel
    rw [he]
    exact (hc z hz.le hz1 p hp).trans (by nlinarith)
  · have he : directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dy p-
        (directionalMap (directionalMap F dx) dy p+
          ((U 0).angle.slow dy).fastValue ℓ z p) =
        z • phaseSum (fun i => ((U i).slow dx).slow dy) ℓ (n+1) z p+
          (phaseSum (fun i => (U i).angle.slow dy) ℓ (n+1) z p-
            ((U 0).angle.slow dy).fastValue ℓ z p) := by
      rw [finiteAnsatz_second_transverse hF U ℓ (n+1) (ne_of_gt hz) dx hy]
      simp only [hx,one_smul]
      abel
    rw [he]
    exact (hd z hz.le hz1 p hp).trans (by nlinarith)
theorem compact_finiteAnsatz_second_longitudinal_asymptotics {F : A → E}
    (hF : ContDiff ℝ ∞ F) (U : ℕ → Family A E) {Q : Set A}
    (hQ : IsCompact Q) (ℓ : A →L[ℝ] ℝ) (n : ℕ)
    {dx : A} (hx : ℓ dx = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ p ∈ Q,
      ‖z • directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dx p-
        (U 0).angle.angle.fastValue ℓ z p‖ ≤ C*z := by
  obtain ⟨B,hB,hb⟩ := compact_directional_bound
    (directionalMap_smooth (directionalMap_smooth hF dx) dx) hQ
  obtain ⟨C,hC,hc⟩ := compact_phaseSum_bound
    (fun i => ((U i).slow dx).slow dx) hQ ℓ (n+1)
  obtain ⟨D,hD,hd⟩ := compact_phaseSum_bound
    (fun i => ((U i).slow dx).angle) hQ ℓ (n+1)
  obtain ⟨E,hE,he⟩ := compact_phaseSum_bound
    (fun i => (U i).angle.slow dx) hQ ℓ (n+1)
  obtain ⟨T,hT,ht⟩ := compact_phaseSum_tail_bound
    (fun i => (U i).angle.angle) hQ ℓ n
  refine ⟨B+C+D+E+T,by positivity,?_⟩
  intro z hz hz1 p hp
  have hscaled : ‖z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p‖ ≤ C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (hc z hz.le hz1 p hp) hz.le).trans
      ((mul_le_mul_of_nonneg_right hz1 hC).trans_eq (one_mul _))
  have hinside : ‖directionalMap (directionalMap F dx) dx p+
      z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p+
      phaseSum (fun i => ((U i).slow dx).angle) ℓ (n+1) z p+
      phaseSum (fun i => (U i).angle.slow dx) ℓ (n+1) z p‖ ≤ B+C+D+E := by
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hb p hp) hscaled)) (hd z hz.le hz1 p hp)))
      (he z hz.le hz1 p hp))
  have heq : z • directionalMap (directionalMap (finiteAnsatz F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.fastValue ℓ z p =
      z • (directionalMap (directionalMap F dx) dx p+
        z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p+
        phaseSum (fun i => ((U i).slow dx).angle) ℓ (n+1) z p+
        phaseSum (fun i => (U i).angle.slow dx) ℓ (n+1) z p)+
      (phaseSum (fun i => (U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.fastValue ℓ z p) := by
    rw [finiteAnsatz_second_longitudinal hF U ℓ (n+1) (ne_of_gt hz) hx]
    abel
  rw [heq]
  calc
    _ ≤ ‖z • (directionalMap (directionalMap F dx) dx p+
        z • phaseSum (fun i => ((U i).slow dx).slow dx) ℓ (n+1) z p+
        phaseSum (fun i => ((U i).slow dx).angle) ℓ (n+1) z p+
        phaseSum (fun i => (U i).angle.slow dx) ℓ (n+1) z p)‖+
      ‖phaseSum (fun i => (U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.fastValue ℓ z p‖ := norm_add_le _ _
    _ ≤ z*(B+C+D+E)+T*z := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hinside hz.le) (ht z hz.le hz1 p hp)
    _ = (B+C+D+E+T)*z := by ring
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.PeriodicExpansion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def vectorPolynomialValue (n : ℕ) (a : ℕ → E) (z : ℝ) : E :=
  ∑ i ∈ Finset.range (n + 1), z ^ i • a i
public def metricPolynomial (n : ℕ) (a b : ℕ → E) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    Polynomial.monomial (i + j) (inner ℝ (a i) (b j))
lemma metricPolynomial_eval (n : ℕ) (a b : ℕ → E) (z : ℝ) :
    (metricPolynomial n a b).eval z =
      inner ℝ (vectorPolynomialValue n a z) (vectorPolynomialValue n b z) := by
  simp only [metricPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    vectorPolynomialValue, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring
lemma metricPolynomial_coeff {n r : ℕ} (hr : r ≤ n) (a b : ℕ → E) :
    (metricPolynomial n a b).coeff r =
      ∑ i ∈ Finset.range (r + 1), inner ℝ (a i) (b (r - i)) := by
  simp only [metricPolynomial, Polynomial.finsetSum_coeff]
  have hrow (i : ℕ) :
      (∑ j ∈ Finset.range (n + 1), (Polynomial.monomial (i + j) (inner ℝ (a i) (b j))).coeff r) =
        if i ≤ r then inner ℝ (a i) (b (r - i)) else 0 := by
    by_cases hi : i ≤ r
    · rw [if_pos hi]
      have hc : (Polynomial.monomial (i + (r - i))
          (inner ℝ (a i) (b (r - i)))).coeff r = inner ℝ (a i) (b (r - i)) := by
        simp [Nat.add_sub_of_le hi]
      rw [← hc]
      apply Finset.sum_eq_single (r - i)
      · intro j hj hne
        rw [Polynomial.coeff_monomial]
        split_ifs with he
        · omega
        · rfl
      · intro hn
        exfalso
        apply hn
        exact Finset.mem_range.mpr (by omega)
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Polynomial.coeff_monomial]
      split_ifs with he
      · omega
      · rfl
  simp_rw [hrow]
  have hsub : Finset.range (r + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  calc
    _ = ∑ i ∈ Finset.range (r + 1),
        if i ≤ r then inner ℝ (a i) (b (r - i)) else 0 := by
      symm
      apply Finset.sum_subset hsub
      intro i hin hir
      exact if_neg (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hir)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
lemma metricPolynomial_coeff_pos {n r : ℕ} (hr : r ≤ n) (hpos : 0 < r)
    (a b : ℕ → E) :
    (metricPolynomial n a b).coeff r = inner ℝ (a 0) (b r) + inner ℝ (a r) (b 0) +
      ∑ i ∈ Finset.Ico 1 r, inner ℝ (a i) (b (r - i)) := by
  rw [metricPolynomial_coeff hr, Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico (fun i => inner ℝ (a i) (b (r - i))) hpos]
  simp only [Finset.sum_range_one, Nat.sub_zero, Nat.sub_self]
  ring
lemma metricPolynomial_degree (n : ℕ) (a b : ℕ → E) :
    (metricPolynomial n a b).natDegree ≤ 2 * n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  simp only [metricPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hi hj
  rw [Polynomial.coeff_monomial]
  exact if_neg (by omega)
lemma metricPolynomial_expansion (n k : ℕ) (hk : k ≤ 2 * n + 1)
    (a b : ℕ → E) (z : ℝ) :
    inner ℝ (vectorPolynomialValue n a z) (vectorPolynomialValue n b z) =
      (∑ i ∈ Finset.range k, (metricPolynomial n a b).coeff i * z ^ i) +
      ∑ i ∈ Finset.Ico k (2 * n + 1), (metricPolynomial n a b).coeff i * z ^ i := by
  rw [← metricPolynomial_eval]
  conv_lhs => rw [(metricPolynomial n a b).as_sum_range' (2 * n + 1)
    (by have h := metricPolynomial_degree n a b; omega)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact (Finset.sum_range_add_sum_Ico _ hk).symm
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.PeriodicExpansion
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma shifted_derivative_sum (z : ℝ) (a b : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (z ^ (i + 1) • a i + z ^ i • b i)) =
      b 0 + (∑ i ∈ Finset.Ico 1 (n + 1), z ^ i • (a (i - 1) + b i)) +
        z ^ (n + 1) • a n := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    simp only [Nat.add_sub_cancel, smul_add]
    abel
lemma weighted_sum_split_zero (z : ℝ) (a : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), z ^ i • a i) =
      a 0 + ∑ i ∈ Finset.Ico 1 (n + 1), z ^ i • a i := by
  rw [← Finset.sum_range_add_sum_Ico (fun i => z ^ i • a i) (by omega : 1 ≤ n + 1)]
  simp
lemma weighted_sum_split_endpoints (z : ℝ) (a : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 2), z ^ i • a i) =
      a 0 + (∑ i ∈ Finset.Ico 1 (n + 1), z ^ i • a i) + z ^ (n + 1) • a (n + 1) := by
  rw [Finset.sum_range_succ, weighted_sum_split_zero]
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open ClosedSurfaceR4.PeriodicExpansion (metricPolynomial metricPolynomial_coeff_pos
  metricPolynomial_coeff metricPolynomial_expansion vectorPolynomialValue
  weighted_sum_split_endpoints weighted_sum_split_zero shifted_derivative_sum)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
public def xTangent (dx : A) (U : ℕ → Family O E) (L i : ℕ) : Family O E :=
  if i = 0 then g.longitudinal else
  if i = L then (U (i - 1)).slow dx else xCoefficient dx U i
public def yTangent (U : ℕ → Family O E) (i : ℕ) : Family O E :=
  if i = 0 then g.transverse else yCoefficient dy U i
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma xTangent_zero (dx : A) (U : ℕ → Family O E) (L : ℕ) :
    g.xTangent dx U L 0 = g.longitudinal := by simp [xTangent]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma yTangent_zero (U : ℕ → Family O E) : g.yTangent U 0 = g.transverse := by
  simp [yTangent]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xTangent_interior (dx : A) (U : ℕ → Family O E) {L i : ℕ}
    (hi : 0 < i) (hL : i < L) : g.xTangent dx U L i = xCoefficient dx U i := by
  simp only [xTangent, ne_of_gt hi, ne_of_lt hL, ite_false]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yTangent_pos (U : ℕ → Family O E) {i : ℕ} (hi : 0 < i) :
    g.yTangent U i = yCoefficient dy U i := by
  simp only [yTangent, ne_of_gt hi, ite_false]
public def xxPolynomial (dx : A) (U : ℕ → Family O E) (L : ℕ) (p : A) (t : Period) : Polynomial ℝ :=
  metricPolynomial L (fun i => (g.xTangent dx U L i).val p t)
    (fun i => (g.xTangent dx U L i).val p t)
public def xyPolynomial (dx : A) (U : ℕ → Family O E) (L : ℕ) (p : A) (t : Period) : Polynomial ℝ :=
  metricPolynomial L (fun i => (g.xTangent dx U L i).val p t)
    (fun i => (g.yTangent U i).val p t)
public def yyPolynomial (U : ℕ → Family O E) (L : ℕ) (p : A) (t : Period) : Polynomial ℝ :=
  metricPolynomial L (fun i => (g.yTangent U i).val p t)
    (fun i => (g.yTangent U i).val p t)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xxPolynomial_coeff (dx : A) (U : ℕ → Family O E) {L r : ℕ}
    (hr : 0 < r) (hL : r < L) (p : A) (t : Period) :
    (g.xxPolynomial dx U L p t).coeff r = (g.xxCoefficient dx U r).val p t := by
  unfold xxPolynomial
  rw [metricPolynomial_coeff_pos (Nat.le_of_lt hL) hr,
    g.xTangent_zero, g.xTangent_interior dx U hr hL]
  have hs : (∑ i ∈ Finset.Ico 1 r,
      inner ℝ ((g.xTangent dx U L i).val p t) ((g.xTangent dx U L (r - i)).val p t)) =
      (xxQuadratic dx U r).val p t := by
    simp only [xxQuadratic, Family.sum_apply, Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
    rw [g.xTangent_interior dx U (by omega) (by omega),
      g.xTangent_interior dx U (by omega) (by omega)]
  rw [hs]
  simp only [xxCoefficient, Family.add_apply, Family.smul_apply, Family.inner_apply, smul_eq_mul]
  rw [real_inner_comm ((xCoefficient dx U r).val p t) (g.longitudinal.val p t)]
  ring
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xyPolynomial_coeff (dx : A) (U : ℕ → Family O E) {L r : ℕ}
    (hr : 0 < r) (hL : r < L) (p : A) (t : Period) :
    (g.xyPolynomial dx U L p t).coeff r = (g.xyCoefficient dx U r).val p t := by
  unfold xyPolynomial
  rw [metricPolynomial_coeff_pos (Nat.le_of_lt hL) hr,
    g.xTangent_zero, g.xTangent_interior dx U hr hL, g.yTangent_zero, g.yTangent_pos U hr]
  have hs : (∑ i ∈ Finset.Ico 1 r,
      inner ℝ ((g.xTangent dx U L i).val p t) ((g.yTangent U (r - i)).val p t)) =
      (xyQuadratic dx dy U r).val p t := by
    simp only [xyQuadratic, Family.sum_apply, Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
    rw [g.xTangent_interior dx U (by omega) (by omega), g.yTangent_pos U (by omega)]
  rw [hs]
  simp only [xyCoefficient, Family.add_apply, Family.inner_apply]
  rw [real_inner_comm ((xCoefficient dx U r).val p t) (g.transverse.val p t)]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yyPolynomial_coeff (U : ℕ → Family O E) {L r : ℕ}
    (hr : 0 < r) (hL : r ≤ L) (p : A) (t : Period) :
    (g.yyPolynomial U L p t).coeff r = (g.yyCoefficient U r).val p t := by
  unfold yyPolynomial
  rw [metricPolynomial_coeff_pos hL hr, g.yTangent_zero, g.yTangent_pos U hr]
  have hs : (∑ i ∈ Finset.Ico 1 r,
      inner ℝ ((g.yTangent U i).val p t) ((g.yTangent U (r - i)).val p t)) =
      (yyQuadratic dy U r).val p t := by
    simp only [yyQuadratic, Family.sum_apply, Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
    rw [g.yTangent_pos U (by omega), g.yTangent_pos U (by omega)]
  rw [hs]
  simp only [yyCoefficient, Family.add_apply, Family.smul_apply, Family.inner_apply, smul_eq_mul]
  rw [real_inner_comm ((yCoefficient dy U r).val p t) (g.transverse.val p t)]
  ring
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators ContDiff
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open ClosedSurfaceR4.PeriodicExpansion (metricPolynomial metricPolynomial_coeff_pos
  metricPolynomial_coeff metricPolynomial_expansion vectorPolynomialValue
  weighted_sum_split_endpoints weighted_sum_split_zero shifted_derivative_sum)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma xTangent_value (dx : A) (U : ℕ → Family O E) (n : ℕ) (p : A) (t : Period) (z : ℝ) :
    vectorPolynomialValue (n + 1) (fun i => (g.xTangent dx U (n + 1) i).val p t) z =
      g.longitudinal.val p t +
        (∑ i ∈ Finset.Ico 1 (n + 1), z ^ i • (xCoefficient dx U i).val p t) +
          z ^ (n + 1) • ((U n).slow dx).val p t := by
  rw [vectorPolynomialValue, weighted_sum_split_endpoints, g.xTangent_zero]
  have he : (∑ i ∈ Finset.Ico 1 (n + 1), z ^ i • (g.xTangent dx U (n + 1) i).val p t) =
      ∑ i ∈ Finset.Ico 1 (n + 1), z ^ i • (xCoefficient dx U i).val p t := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi, hil⟩ := Finset.mem_Ico.mp hi
    rw [g.xTangent_interior dx U (by omega) hil]
  rw [he]
  simp only [xTangent, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
    ite_true, Nat.add_sub_cancel]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma yTangent_value (U : ℕ → Family O E) (L : ℕ) (p : A) (t : Period) (z : ℝ) :
    vectorPolynomialValue L (fun i => (g.yTangent U i).val p t) z =
      g.transverse.val p t + ∑ i ∈ Finset.range L, z ^ (i + 1) • ((U i).slow dy).val p t := by
  rw [vectorPolynomialValue, weighted_sum_split_zero, g.yTangent_zero]
  congr 1
  have he := Finset.sum_Ico_add' (fun i => z ^ i • (g.yTangent U i).val p t) 0 L 1
  simp only [zero_add, Nat.Ico_zero_eq_range] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [g.yTangent_pos U (by omega)]
  simp only [yCoefficient, Nat.add_sub_cancel]
omit [FiniteDimensional ℝ E] in
lemma finiteAnsatz_x {F : A → E} (hF : ContDiffOn ℝ ∞ F O)
    (U : ℕ → Family O E) (hinit : U 0 = g.initial)
    (ℓ : A →L[ℝ] ℝ) (dx : A) (hℓ : ℓ dx = 1)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p + average (g.V.val p))
    (n : ℕ) (z : ℝ) (hz : z ≠ 0) {p : A} (hp : p ∈ O) :
    fderiv ℝ (finiteAnsatz F U ℓ (n + 1) z) p dx =
      vectorPolynomialValue (n + 1)
        (fun i => (g.xTangent dx U (n + 1) i).val p ((ℓ p / z : ℝ) : Period)) z := by
  let t : Period := ((ℓ p / z : ℝ) : Period)
  have hs : (∑ i ∈ Finset.range (n + 1), z ^ (i + 1) •
      (((U i).slow dx).val p t + (ℓ dx / z) • (U i).angle.val p t)) =
      ∑ i ∈ Finset.range (n + 1),
        (z ^ (i + 1) • ((U i).slow dx).val p t + z ^ i • (U i).angle.val p t) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_add, smul_smul, hℓ]
    congr 1
    congr 1
    field_simp
    ring
  rw [finiteAnsatz_fderiv hF U ℓ _ _ hp, hs,
    shifted_derivative_sum z (fun i => ((U i).slow dx).val p t)
      (fun i => (U i).angle.val p t) n, g.xTangent_value]
  have hlead : fderiv ℝ F p dx + (U 0).angle.val p t = g.longitudinal.val p t := by
    rw [hinit, g.initial_angle, hX p hp]
    simp only [Family.sub_apply, Family.vectorMean_apply, longitudinal,
      Family.add_apply, Family.constant_apply _ _ hp]
    abel
  simp only [← add_assoc, hlead]
  rfl
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma finiteAnsatz_y {F : A → E} (hF : ContDiffOn ℝ ∞ F O)
    (U : ℕ → Family O E) (ℓ : A →L[ℝ] ℝ) (hℓ : ℓ dy = 0)
    (hY : ∀ p ∈ O, fderiv ℝ F p dy = g.Y p) (L : ℕ) (z : ℝ) {p : A} (hp : p ∈ O) :
    fderiv ℝ (finiteAnsatz F U ℓ L z) p dy =
      vectorPolynomialValue L
        (fun i => (g.yTangent U i).val p ((ℓ p / z : ℝ) : Period)) z := by
  rw [finiteAnsatz_fderiv hF U ℓ _ _ hp, g.yTangent_value, hY p hp]
  simp only [hℓ, zero_div, zero_smul, add_zero, transverse, Family.constant_apply _ _ hp]
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open PeriodicExpansion (directionalMap)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : TopologicalSpace.Opens A}
public def globalCoefficients (U : ℕ → Family O E)
    (hU : ∀ i, ContDiff ℝ ∞ (fun y : A × ℝ => (U i).val y.1 (y.2 : Period))) :
    ℕ → PeriodicExpansion.Family A E := fun i => ⟨(U i).val,hU i⟩
lemma globalCoefficients_finiteAnsatz (F : A → E) (U : ℕ → Family O E)
    (hU : ∀ i, ContDiff ℝ ∞ (fun y : A × ℝ => (U i).val y.1 (y.2 : Period)))
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) (z : ℝ) :
    PeriodicExpansion.finiteAnsatz F (globalCoefficients U hU) ℓ L z =
      finiteAnsatz F U ℓ L z := rfl
lemma global_angle_eq_local (W : PeriodicExpansion.Family A E) (U : Family O E)
    (hW : W.val = U.val) {p : A} (hp : p ∈ O) (t : Period) :
    W.angle.val p t = U.angle.val p t := by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [PeriodicExpansion.Family.angle_apply,Family.angle_apply U hp,hW]
namespace Geometry
variable [FiniteDimensional ℝ A] [CompleteSpace E]
  {dy : A} (g : Geometry (E := E) O dy)
lemma initial_global_angle (W : PeriodicExpansion.Family A E)
    (hW : W.val = g.initial.val) {p : A} (hp : p ∈ O) (t : Period) :
    W.angle.val p t = g.V.val p t-average (g.V.val p) := by
  rw [global_angle_eq_local W g.initial hW hp,g.initial_angle]
  simp only [Family.sub_apply,Family.vectorMean_apply]
lemma initial_global_longitudinal {F : A → E} (W : PeriodicExpansion.Family A E)
    (hW : W.val = g.initial.val) (dx : A)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p+average (g.V.val p))
    {p : A} (hp : p ∈ O) (t : Period) :
    directionalMap F dx p+W.angle.val p t = g.longitudinal.val p t := by
  rw [g.initial_global_angle W hW hp]
  change fderiv ℝ F p dx+(g.V.val p t-average (g.V.val p)) = _
  rw [hX p hp]
  simp only [longitudinal,Family.add_apply,Family.constant_apply _ _ hp]
  abel
lemma initial_global_angle_angle (W : PeriodicExpansion.Family A E)
    (hW : W.val = g.initial.val) {p : A} (hp : p ∈ O) (t : Period) :
    W.angle.angle.val p t = g.V.angle.val p t := by
  refine Quotient.inductionOn' t ?_
  intro s
  have hd := SmoothPeriodicCalculus.derivativeFamily_hasDerivAt
    W.angle.val W.angle.smooth p s
  change HasDerivAt (fun r : ℝ => W.angle.val p (r : Period))
    (W.angle.angle.val p (s : Period)) s at hd
  have he : (fun r : ℝ => W.angle.val p (r : Period)) =
      fun r : ℝ => g.V.val p (r : Period)-average (g.V.val p) :=
    funext (fun r => g.initial_global_angle W hW hp (r : Period))
  rw [he] at hd
  exact hd.unique ((g.V.angle_hasDerivAt hp s).sub_const _)
lemma initial_global_longitudinal_slow {F : A → E} (hF : ContDiff ℝ ∞ F)
    (W : PeriodicExpansion.Family A E) (hW : W.val = g.initial.val) (dx : A)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p+average (g.V.val p))
    {p : A} (hp : p ∈ O) (s : ℝ) :
    directionalMap (directionalMap F dx) dy p+
      (W.angle.slow dy).val p (s : Period) =
        (g.longitudinal.slow dy).val p (s : Period) := by
  have he : (fun q : A => directionalMap F dx q+W.angle.val q (s : Period)) =ᶠ[𝓝 p]
      fun q : A => g.longitudinal.val q (s : Period) := by
    filter_upwards [O.isOpen.mem_nhds hp] with q hq
    exact g.initial_global_longitudinal W hW dx hX hq _
  have hd := congrArg (fun L : A →L[ℝ] E => L dy) he.fderiv_eq
  have hs : ContDiff ℝ ∞ (fun q : A => W.angle.val q (s : Period)) :=
    W.angle.smooth.comp (contDiff_id.prodMk contDiff_const)
  rw [fderiv_fun_add (f := directionalMap F dx)
    (g := fun q : A => W.angle.val q (s : Period))
    ((PeriodicExpansion.directionalMap_smooth hF dx).differentiable (by simp) p)
    (hs.differentiable (by simp) p)] at hd
  simp only [add_apply] at hd
  rw [PeriodicExpansion.Family.slow_apply,Family.slow_apply _ _ hp,
    ← SmoothPeriodicCalculus.fderiv_slice W.angle.smooth,
    ← LocalPeriodicCalculus.fderiv_slice O.isOpen g.longitudinal.smooth hp]
  exact hd
theorem compact_initial_ansatz_profiles {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family O E)
    (hU : ∀ i, ContDiff ℝ ∞ (fun y : A × ℝ => (U i).val y.1 (y.2 : Period)))
    (hinit : U 0 = g.initial) {Q : Set A} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (ℓ : A →L[ℝ] ℝ) (dx : A) (hx : ℓ dx = 1) (hy : ℓ dy = 0)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p+average (g.V.val p))
    (hY : ∀ p ∈ O, fderiv ℝ F p dy = g.Y p) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ p ∈ Q,
      let f := finiteAnsatz F U ℓ (n+1) z
      let t : Period := ((ℓ p/z : ℝ) : Period)
      ‖directionalMap f dy p-g.Y p‖ ≤ C*z ∧
      ‖directionalMap (directionalMap f dy) dy p-g.C p‖ ≤ C*z ∧
      ‖directionalMap f dx p-g.longitudinal.val p t‖ ≤ C*z ∧
      ‖directionalMap (directionalMap f dx) dy p-(g.longitudinal.slow dy).val p t‖ ≤ C*z ∧
      ‖z • directionalMap (directionalMap f dx) dx p-g.V.angle.val p t‖ ≤ C*z := by
  let W := globalCoefficients U hU
  have hW : (W 0).val = g.initial.val := by
    change (U 0).val = g.initial.val
    rw [hinit]
  obtain ⟨B,hB,hb⟩ := PeriodicExpansion.compact_finiteAnsatz_transverse_asymptotics
    hF W hQ ℓ (n+1) hy
  obtain ⟨C,hC,hc⟩ := PeriodicExpansion.compact_finiteAnsatz_longitudinal_asymptotics
    hF W hQ ℓ n hx hy
  obtain ⟨D,hD,hd⟩ := PeriodicExpansion.compact_finiteAnsatz_second_longitudinal_asymptotics
    hF W hQ ℓ n hx
  refine ⟨B+C+D,by positivity,?_⟩
  intro z hz hz1 p hp
  dsimp only
  have hpO := hQO hp
  have hb' := hb z hz hz1 p hp
  have hc' := hc z hz hz1 p hp
  have hd' := hd z hz hz1 p hp
  have hf : PeriodicExpansion.finiteAnsatz F W ℓ (n+1) z =
      finiteAnsatz F U ℓ (n+1) z := globalCoefficients_finiteAnsatz F U hU ℓ _ z
  rw [hf] at hb' hc' hd'
  have hY' : directionalMap F dy p = g.Y p := hY p hpO
  have hYY : directionalMap (directionalMap F dy) dy p = g.C p := by
    have he : directionalMap F dy =ᶠ[𝓝 p] g.Y := by
      filter_upwards [O.isOpen.mem_nhds hpO] with q hq
      exact hY q hq
    exact (congrArg (fun L : A →L[ℝ] E => L dy) he.fderiv_eq).trans (g.derivativeY p hpO)
  rw [hY',hYY] at hb'
  have hX' := g.initial_global_longitudinal (W 0) hW dx hX hpO ((ℓ p/z : ℝ) : Period)
  have hXY := g.initial_global_longitudinal_slow hF (W 0) hW dx hX hpO (ℓ p/z)
  have hXX := g.initial_global_angle_angle (W 0) hW hpO ((ℓ p/z : ℝ) : Period)
  simp only [PeriodicExpansion.Family.fastValue,hX',hXY] at hc'
  simp only [PeriodicExpansion.Family.fastValue,hXX] at hd'
  have hB' : B*z ≤ (B+C+D)*z := by nlinarith
  have hC' : C*z ≤ (B+C+D)*z := by nlinarith
  have hD' : D*z ≤ (B+C+D)*z := by nlinarith
  exact ⟨hb'.1.trans hB',hb'.2.trans hB',hc'.1.trans hC',hc'.2.trans hC',hd'.trans hD'⟩
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.VelocityFrame
open NormalFrame RealModes CovarianceCorrector
variable {A : Type} [TopologicalSpace A]
theorem periodic_leading_normal_stability {K : Set A} (hK : IsCompact K)
    {X Y C : A → Vec} (hX : Continuous X) (hY : Continuous Y) (hC : Continuous C)
    (V : A → C(Period, Vec))
    (hVs : Continuous (fun p : A × ℝ => V p.1 (p.2 : Period)))
    (hD : ∀ p ∈ K, gramDet (Y p) (C p) ≠ 0)
    (hYV : ∀ p ∈ K, ∀ θ : Period, Y p ⬝ᵥ V p θ = 0)
    (hCV : ∀ p ∈ K, ∀ θ : Period, C p ⬝ᵥ V p θ = 0)
    (hV0 : ∀ p ∈ K, ∀ θ : Period, V p θ ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ p ∈ K, ∀ t : ℝ, ∀ H : NormalTriple,
      ‖H-![leadingTangent (X p) (Y p) (C p) (V p (t : Period)),Y p,C p]‖ < ε →
      gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖realNormalPart (H 0) (H 1) (H 2)‖ := by
  obtain ⟨ε,c,hε,hc,hh⟩ := compact_leading_normal_stability
    (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
    (hX.comp continuous_fst).continuousOn (hY.comp continuous_fst).continuousOn
    (hC.comp continuous_fst).continuousOn hVs.continuousOn
    (fun p hp => hD p.1 hp.1) (fun p hp => hYV p.1 hp.1 (p.2 : Period))
    (fun p hp => hCV p.1 hp.1 (p.2 : Period))
    (fun p hp => hV0 p.1 hp.1 (p.2 : Period))
  refine ⟨ε,c,hε,hc,?_⟩
  intro p hp t H hH
  let a : ℝ := AddCircle.equivIco 1 0 (t : Period)
  have ha : a ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (t : Period)).property
  have he : (a : Period) = (t : Period) := AddCircle.coe_equivIco
  apply hh (p,a) ⟨hp,ha.1,ha.2.le⟩ H
  simpa only [he,Function.comp_apply] using hH
theorem periodic_normal_stability_of_linear_error {K : Set A} (hK : IsCompact K)
    {X Y C : A → Vec} (hX : Continuous X) (hY : Continuous Y) (hC : Continuous C)
    (V : A → C(Period, Vec))
    (hVs : Continuous (fun p : A × ℝ => V p.1 (p.2 : Period)))
    (hD : ∀ p ∈ K, gramDet (Y p) (C p) ≠ 0)
    (hYV : ∀ p ∈ K, ∀ θ : Period, Y p ⬝ᵥ V p θ = 0)
    (hCV : ∀ p ∈ K, ∀ θ : Period, C p ⬝ᵥ V p θ = 0)
    (hV0 : ∀ p ∈ K, ∀ θ : Period, V p θ ≠ 0)
    (D : ℝ) (hD0 : 0 ≤ D) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ z : ℝ, 0 < z → z < η →
      ∀ p ∈ K, ∀ t : ℝ, ∀ x y b : Vec,
      ‖x-leadingTangent (X p) (Y p) (C p) (V p (t : Period))‖ ≤ D*z →
      ‖y-Y p‖ ≤ D*z → ‖b-C p‖ ≤ D*z →
      gramDet x y ≠ 0 ∧ c < ‖realNormalPart x y b‖ := by
  obtain ⟨ε,c,hε,hc,hh⟩ := periodic_leading_normal_stability hK hX hY hC V hVs hD hYV hCV hV0
  refine ⟨ε/(D+1),c,div_pos hε (by linarith),hc,?_⟩
  intro z hz hzη p hp t x y b hx hy hb
  have hsmall : D*z < ε := by
    have hh := (lt_div_iff₀ (show 0 < D+1 by linarith)).mp hzη
    nlinarith
  apply hh p hp t ![x,y,b]
  apply lt_of_le_of_lt _ hsmall
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD0 hz.le)).mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hb
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates CovarianceCorrector NormalFrame
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem compact_normal_margin {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ J ∈ Q, ∀ t : ℝ, ∀ H : VelocityFrame.NormalTriple,
      ‖H-![VelocityFrame.leadingTangent (slot 1 J) (slot 2 J) (slot 6 J)
        (l.velocity (J,t)),slot 2 J,slot 6 J]‖ < ε →
      gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖realNormalPart (H 0) (H 1) (H 2)‖ := by
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let X : Q → NormalFrame.Vec := fun J => slot 1 J
  let Y : Q → NormalFrame.Vec := fun J => slot 2 J
  let C : Q → NormalFrame.Vec := fun J => slot 6 J
  let V : Q → C(Period,NormalFrame.Vec) := fun J =>
    ⟨fun t => spaceCoordinates (l.euclideanVelocity J t),
      spaceCoordinates.continuous.comp (l.euclideanVelocity J).continuous⟩
  have hX : Continuous X := (slot_smooth 1).continuous.comp continuous_subtype_val
  have hY : Continuous Y := (slot_smooth 2).continuous.comp continuous_subtype_val
  have hC : Continuous C := (slot_smooth 6).continuous.comp continuous_subtype_val
  have hV : Continuous (fun p : Q × ℝ => V p.1 (p.2 : Period)) := by
    have hi : Continuous (fun p : Q × ℝ => ((p.1 : LowJet),p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact spaceCoordinates.continuous.comp
      (l.euclideanVelocity_smooth.continuousOn.comp_continuous hi
        (fun p => ⟨hQO p.1.property,mem_univ _⟩))
  have hVeq (J : Q) (t : ℝ) : V J (t : Period) = l.velocity (J,t) := by
    change spaceCoordinates (l.euclideanVelocity J (t : Period)) = _
    rw [l.euclideanVelocity_apply (hQO J.property)]
    exact spaceCoordinates.apply_symm_apply _
  have hYV : ∀ J ∈ (univ : Set Q), ∀ t : Period, Y J ⬝ᵥ V J t = 0 := by
    intro J _ t
    refine Quotient.inductionOn' t ?_
    intro t
    rw [hVeq]
    exact l.perpY J (hQO J.property) t
  have hCV : ∀ J ∈ (univ : Set Q), ∀ t : Period, C J ⬝ᵥ V J t = 0 := by
    intro J _ t
    refine Quotient.inductionOn' t ?_
    intro t
    rw [hVeq]
    exact l.perpC J (hQO J.property) t
  have hV0 : ∀ J ∈ (univ : Set Q), ∀ t : Period, V J t ≠ 0 := by
    intro J _ t ht
    change spaceCoordinates (l.euclideanVelocity J t) = 0 at ht
    have he : l.euclideanVelocity J t = 0 := spaceCoordinates.injective
      (by simpa only [map_zero] using ht)
    have hh := l.euclideanVelocity_length (hQO J.property) t
    rw [he,inner_zero_left] at hh
    exact (ne_of_gt (l.q_pos (hQO J.property))) hh.symm
  obtain ⟨ε,c,hε,hc,hh⟩ := VelocityFrame.periodic_leading_normal_stability
    (isCompact_univ : IsCompact (univ : Set Q)) hX hY hC V hV
    (fun J _ => l.gram_ne J (hQO J.property)) hYV hCV hV0
  refine ⟨ε,c,hε,hc,?_⟩
  intro J hJ t H hH
  apply hh ⟨J,hJ⟩ (mem_univ _) t H
  simpa only [X,Y,C,hVeq] using hH
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates CovarianceCorrector
open LocalPeriodicExpansion
lemma first_slot {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (i : Fin 2) (p : JetPolynomial.Base) :
    slot (![1, 2] i) (lowJet G p) = fderiv ℝ G p (coordinateVector i) := by
  funext a
  have he := congrArg (fun L : JetPolynomial.Base →L[ℝ] ℝ => L (coordinateVector i))
    (fderiv_apply (hG.differentiable (by simp) p) a)
  calc
    _ = fderiv ℝ (fun q => G q a) p (coordinateVector i) := by fin_cases i <;> rfl
    _ = _ := he
lemma euclidean_first_derivative {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (i : Fin 2) (p : JetPolynomial.Base) :
    fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p (coordinateVector i) =
      JetVelocityCoordinates.toEuclidean (slot (![1, 2] i) (lowJet G p)) := by
  have hd := (JetVelocityCoordinates.toEuclidean.hasFDerivAt.comp p
    (hG.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _ = JetVelocityCoordinates.toEuclidean (fderiv ℝ G p (coordinateVector i)) :=
      congrArg (fun L : JetPolynomial.Base →L[ℝ] Euclidean => L (coordinateVector i)) hd
    _ = _ := congrArg JetVelocityCoordinates.toEuclidean (first_slot hG i p).symm
namespace Loop
variable {O : TopologicalSpace.Opens LowJet} (l : Loop O)
lemma leading_xx {J : LowJet} (hJ : J ∈ O) :
    inner ℝ (JetVelocityCoordinates.toEuclidean (tangent J)) (JetVelocityCoordinates.toEuclidean (tangent J)) + l.q J =
      inner ℝ (JetVelocityCoordinates.toEuclidean (slot 1 J)) (JetVelocityCoordinates.toEuclidean (slot 1 J)) + l.amplitude J ^ 2 := by
  have hp := realNormalPart_perp (slot 2 J) (slot 6 J) (slot 1 J) (l.gram_ne J hJ)
  have ht : tangent J ⬝ᵥ normal J = 0 := tangential_part_perp _ _ _ _ hp.1 hp.2
  have hx : slot 1 J = tangent J + normal J := by dsimp [tangent]; abel
  simp only [inner_toEuclidean, q]
  conv_rhs => rw [hx]
  simp only [add_dotProduct, dotProduct_add, ht, dotProduct_comm (normal J) (tangent J)]
  ring
include l in
lemma leading_xy {J : LowJet} (hJ : J ∈ O) :
    inner ℝ (JetVelocityCoordinates.toEuclidean (tangent J)) (JetVelocityCoordinates.toEuclidean (slot 2 J)) =
      inner ℝ (JetVelocityCoordinates.toEuclidean (slot 1 J)) (JetVelocityCoordinates.toEuclidean (slot 2 J)) := by
  have hp := realNormalPart_perp (slot 2 J) (slot 6 J) (slot 1 J) (l.gram_ne J hJ)
  simp only [inner_toEuclidean, tangent, sub_dotProduct]
  rw [dotProduct_comm (normal J) (slot 2 J), show slot 2 J ⬝ᵥ normal J = 0 from hp.1, sub_zero]
variable {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O)
lemma geometry_velocity {p : JetPolynomial.Base} (hp : p ∈ S) :
    (l.geometry G hG hGO).V.val p = l.euclideanVelocity (lowJet G p) := by
  apply ContinuousMap.ext
  intro t
  change (Family.ofLocal (fun q => l.euclideanVelocity (lowJet G q)) _).val p t = _
  exact Family.ofLocal_apply _ _ hp t
lemma geometry_mean {p : JetPolynomial.Base} (hp : p ∈ S) :
    average ((l.geometry G hG hGO).V.val p) = JetVelocityCoordinates.toEuclidean (normal (lowJet G p)) := by
  rw [l.geometry_velocity hG hGO hp]
  exact l.euclideanVelocity_mean (hGO hp)
lemma geometry_dx {p : JetPolynomial.Base} (hp : p ∈ S) :
    fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p (coordinateVector 0) =
      (l.geometry G hG hGO).X₀ p + average ((l.geometry G hG hGO).V.val p) := by
  rw [euclidean_first_derivative hG, l.geometry_mean hG hGO hp]
  change JetVelocityCoordinates.toEuclidean (slot 1 (lowJet G p)) = JetVelocityCoordinates.toEuclidean (tangent (lowJet G p)) + JetVelocityCoordinates.toEuclidean (normal (lowJet G p))
  rw [← map_add]
  congr 1
  dsimp [tangent]
  abel
lemma geometry_dy (p : JetPolynomial.Base) :
    fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p (coordinateVector 1) = (l.geometry G hG hGO).Y p :=
  euclidean_first_derivative hG 1 p
lemma geometry_initial_zero {p : JetPolynomial.Base} (hp : p ∈ S)
    (hz : ∀ t, l.velocity (lowJet G p, t) = normal (lowJet G p)) :
    (l.geometry G hG hGO).initial.val p = 0 := by
  apply Family.primitive_zero_at _ _ hp
  apply ContinuousMap.ext
  intro t
  rw [Family.sub_apply, Family.vectorMean_apply, l.geometry_mean hG hGO hp,
    l.geometry_velocity hG hGO hp]
  refine Quotient.inductionOn' t ?_
  intro t
  rw [l.euclideanVelocity_apply (hGO hp), hz, sub_self]
  rfl
end Loop
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
public def cutoffCoeffs (e : Expression) (χ : LowJet → ℝ) : Expression :=
  e.mapCoeff (fun c z => χ z.1 * c z)
lemma cutoffCoeffs_smooth {e : Expression} {O : Set LowJet} (hO : IsOpen O)
    (he : e.SmoothCoeffs O) {χ : LowJet → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ O) : (e.cutoffCoeffs χ).SmoothCoeffs Set.univ := by
  induction e with
  | coeff c =>
    have hc := SmoothParameterIntegral.contDiff_supported_smul hO he hχ hs
    change ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => χ z.1 * c z) (Set.univ ×ˢ Set.univ)
    exact hc.contDiffOn
  | atom w a e ih => exact ih he
  | add e f ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
lemma cutoffCoeffs_eval (e : Expression) (χ : LowJet → ℝ) (G : Base → Space) (z : Base × ℝ) :
    (e.cutoffCoeffs χ).eval G z = χ (lowJet G z.1) * e.eval G z :=
  e.eval_mapCoeff_mul G (fun x => χ x.1) z
theorem exists_global_extension {e : Expression} {O Q : Set LowJet}
    (hO : IsOpen O) (he : e.SmoothCoeffs O) (hQ : IsCompact Q) (hQO : Q ⊆ O) :
    ∃ e' : Expression, e'.SmoothCoeffs Set.univ ∧ e'.order = e.order ∧ e'.loss = e.loss ∧
      ∀ (G : Base → Space) (z : Base × ℝ), lowJet G z.1 ∈ Q → e'.eval G z = e.eval G z := by
  obtain ⟨χ, hχ, _, _, hs, hχone⟩ := CollarVelocity.compact_cutoff hQ hO hQO
  refine ⟨e.cutoffCoeffs χ, cutoffCoeffs_smooth hO he hχ hs, ?_, ?_, ?_⟩
  · exact e.order_mapCoeff _
  · exact e.loss_mapCoeff _
  · intro G z hz
    rw [cutoffCoeffs_eval, hχone _ hz, one_mul]
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
lemma eval_differentiate_ofExpression (e : Expression) (j : Fin 3)
    (G : Fin 4 → Base → Space) (z : Base × ℝ) :
    ((ofExpression e).differentiate j).eval G z = e.variation (G 0) (G j.succ) z := by
  induction e with
  | coeff c => exact differentiate_coeff_eval c j G z
  | atom w a e ih =>
    simp only [ofExpression, differentiate, ↓reduceIte, eval, ofExpression_eval,
      Expression.variation, ih]
  | add e f ihe ihf => simp only [ofExpression, differentiate, eval, Expression.variation, ihe, ihf]
namespace Expression
theorem second_variation_hasDerivAt {O : Set LowJet} (hO : IsOpen O)
    {e : Expression} (he : e.SmoothCoeffs O) {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (z : Base × ℝ) (hQ : lowJet (G 0) z.1 ∈ O) :
    HasDerivAt (fun s : ℝ => e.variation (fun p => G 0 p + s • G 2 p) (G 1) z)
      ((e.variations 1).eval G z) 0 := by
  have hd := differentiate_hasDerivAt hO hG
    (e.variations_smoothCoeffs hO he 0) 1 z hQ
  simp only [show (1 : Fin 3).succ = (2 : Fin 4) by decide] at hd
  have heq : (fun s : ℝ => (e.variations 0).eval (varyBase G (G 2) s) z) =
      (fun s : ℝ => e.variation (fun p => G 0 p + s • G 2 p) (G 1) z) := by
    funext s
    change ((ofExpression e).differentiate 0).eval (varyBase G (G 2) s) z = _
    rw [eval_differentiate_ofExpression, varyBase_base, Fin.succ_zero_eq_one,
      varyBase_other _ _ _ (by decide : (1 : Fin 4) ≠ 0)]
  rw [heq] at hd
  exact hd
theorem third_variation_hasDerivAt {O : Set LowJet} (hO : IsOpen O)
    {e : Expression} (he : e.SmoothCoeffs O) {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (z : Base × ℝ) (hQ : lowJet (G 0) z.1 ∈ O) :
    HasDerivAt (fun s : ℝ => (e.variations 1).eval (varyBase G (G 3) s) z)
      ((e.variations 2).eval G z) 0 := by
  exact differentiate_hasDerivAt hO hG (e.variations_smoothCoeffs hO he 1) 2 z hQ
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
variable {n : ℕ}
public def eval (P : Fin n → Expression) (ε : ℝ) (G : Base → Space) (z : Base × ℝ) : ℝ :=
  ∑ l, ε ^ (l.val + 1) * (P l).eval G z
public def variation (P : Fin n → Expression) (ε : ℝ) (G H : Base → Space) (z : Base × ℝ) : ℝ :=
  ∑ l, ε ^ (l.val + 1) * (P l).variation G H z
theorem variation_hasDerivAt {O : Set LowJet} (hO : IsOpen O)
    {P : Fin n → Expression} (hP : ∀ l, (P l).SmoothCoeffs O) (ε : ℝ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (z : Base × ℝ) (hQ : lowJet G z.1 ∈ O) :
    HasDerivAt (fun s : ℝ => eval P ε (fun p => G p + s • H p) z)
      (variation P ε G H z) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    ((P l).variation_hasDerivAt hO hG hH (hP l) z hQ).const_mul (ε ^ (l.val + 1)))
  simpa only [eval, variation] using h
lemma variation_add (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {H K : Base → Space} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) (z : Base × ℝ) :
    variation P ε G (fun p => H p + K p) z = variation P ε G H z + variation P ε G K z := by
  simp only [variation, Expression.variation_add _ _ hH hK, mul_add, Finset.sum_add_distrib]
lemma variation_smul (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {H : Base → Space} (hH : ContDiff ℝ ∞ H) (c : ℝ) (z : Base × ℝ) :
    variation P ε G (fun p => c • H p) z = c * variation P ε G H z := by
  simp only [variation, Expression.variation_smul _ _ hH, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma eval_smooth {O : Set LowJet} {U : Set Base} {P : Fin n → Expression}
    (hP : ∀ l, (P l).SmoothCoeffs O) (ε : ℝ) {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O) :
    ContDiffOn ℝ ∞ (eval P ε G) (U ×ˢ Set.univ) := by
  exact ContDiffOn.sum (fun l _ => contDiffOn_const.mul ((P l).eval_smooth hG hQ (hP l)))
lemma variation_smooth {O : Set LowJet} (hO : IsOpen O) {U : Set Base}
    {P : Fin n → Expression} (hP : ∀ l, (P l).SmoothCoeffs O) (ε : ℝ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hQ : Set.MapsTo (lowJet G) U O) :
    ContDiffOn ℝ ∞ (variation P ε G H) (U ×ˢ Set.univ) := by
  exact ContDiffOn.sum (fun l _ => contDiffOn_const.mul
    ((P l).variation_smooth hO hG hH hQ (hP l)))
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open SmoothPeriodicCalculus
namespace Expression
public def sumList {ι : Type*} : List ι → (ι → Expression) → Expression
  | [], _ => .coeff (fun _ => 0)
  | i :: l, f => .add (f i) (sumList l f)
lemma eval_sumList {ι : Type*} (l : List ι) (f : ι → Expression) (G : Base → Space)
    (z : Base × ℝ) : (sumList l f).eval G z = (l.map (fun i => (f i).eval G z)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [sumList, eval, List.map_cons, List.sum_cons, ih]
lemma order_sumList_le {ι : Type*} (l : List ι) (f : ι → Expression) (N : ℕ)
    (hN : 2 ≤ N) (hf : ∀ i ∈ l, (f i).order ≤ N) : (sumList l f).order ≤ N := by
  induction l with
  | nil => exact hN
  | cons i l ih =>
    exact max_le (hf i (List.mem_cons_self ..))
      (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))
lemma loss_sumList_le {ι : Type*} (l : List ι) (f : ι → Expression) (N : ℕ)
    (hf : ∀ i ∈ l, (f i).loss ≤ N) : (sumList l f).loss ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    exact max_le (hf i (List.mem_cons_self ..))
      (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))
lemma smoothCoeffs_sumList {ι : Type*} {O : Set LowJet} (l : List ι) (f : ι → Expression)
    (hf : ∀ i ∈ l, (f i).SmoothCoeffs O) : (sumList l f).SmoothCoeffs O := by
  induction l with
  | nil => exact contDiffOn_const
  | cons i l ih => exact ⟨hf i (List.mem_cons_self ..),
      ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))⟩
public def lowFactor (v : Fin 2) : LowIndex → Expression
  | .inl i => .coeff (fun _ => coordinateVector v i)
  | .inr (w, a) => .atom (v :: lowWord w) a (.coeff (fun _ => 1))
lemma eval_lowFactor (v : Fin 2) (i : LowIndex) (G : Base → Space) (z : Base × ℝ) :
    (lowFactor v i).eval G z = lowDerivative G v z.1 i := by
  cases i with
  | inl i => rfl
  | inr i => simp [lowFactor, eval, lowDerivative]
lemma order_lowFactor (v : Fin 2) (i : LowIndex) : (lowFactor v i).order ≤ 3 := by
  cases i with
  | inl i => simp [lowFactor, order]
  | inr i =>
    obtain ⟨w, a⟩ := i
    have h : (lowWord w).length ≤ 2 := by fin_cases w <;> simp [lowWord]
    simp only [lowFactor, order, List.length_cons]
    omega
lemma loss_lowFactor (v : Fin 2) (i : LowIndex) : (lowFactor v i).loss ≤ 1 := by
  cases i with
  | inl i => simp [lowFactor, loss]
  | inr i =>
    obtain ⟨w, a⟩ := i
    have h : (lowWord w).length ≤ 2 := by fin_cases w <;> simp [lowWord]
    simp only [lowFactor, loss, List.length_cons]
    omega
lemma smoothCoeffs_lowFactor (O : Set LowJet) (v : Fin 2) (i : LowIndex) :
    (lowFactor v i).SmoothCoeffs O := by
  cases i with
  | inl i => exact contDiffOn_const
  | inr i => exact contDiffOn_const
public def slow (v : Fin 2) : Expression → Expression
  | .coeff c => sumList Finset.univ.toList (fun i : LowIndex =>
      (lowFactor v i).mul (.coeff (slowDerivative c (lowBasis i))))
  | .atom w a e => .add (.atom (v :: w) a e) (.atom w a (slow v e))
  | .add e f => .add (slow v e) (slow v f)
lemma smoothCoeffs_slow {O : Set LowJet} (hO : IsOpen O) (v : Fin 2)
    {e : Expression} (he : e.SmoothCoeffs O) : (e.slow v).SmoothCoeffs O := by
  induction e with
  | coeff c =>
    apply smoothCoeffs_sumList
    intro i _
    exact smoothCoeffs_mul (smoothCoeffs_lowFactor O v i)
      (LocalPeriodicCalculus.slow_smooth hO he (lowBasis i))
  | atom w a e ih => exact ⟨he, ih he⟩
  | add e f ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
lemma order_slow_le (v : Fin 2) (e : Expression) :
    (e.slow v).order ≤ max 3 (e.order + 1) := by
  induction e with
  | coeff c =>
    apply order_sumList_le _ _ _ (by simp [order])
    intro i _
    exact (order_mul_le _ _).trans (max_le (order_lowFactor v i) (by simp [order]))
  | atom w a e ih => simp only [slow, order, List.length_cons] at *; omega
  | add e f ihe ihf => simp only [slow, order] at *; omega
lemma loss_slow_le (v : Fin 2) (e : Expression) : (e.slow v).loss ≤ e.loss + 1 := by
  induction e with
  | coeff c =>
    apply loss_sumList_le
    intro i _
    exact (loss_mul_le _ _).trans (by simpa only [loss, add_zero] using loss_lowFactor v i)
  | atom w a e ih => simp only [slow, loss, List.length_cons] at *; omega
  | add e f ihe ihf => simp only [slow, loss] at *; omega
lemma coefficient_chain_rule_joint {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) {c : LowJet × ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)) (v : Fin 2) (p : Base)
    (hp : lowJet G p ∈ O) (t : ℝ) :
    fderiv ℝ (fun q => c (lowJet G q, t)) p (coordinateVector v) =
      ∑ i : LowIndex, lowDerivative G v p i * slowDerivative c (lowBasis i) (lowJet G p, t) := by
  have hs : DifferentiableAt ℝ (fun Q : LowJet => c (Q, t)) (lowJet G p) :=
    ((hc.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp _
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  simpa only [smul_eq_mul, LocalPeriodicCalculus.fderiv_slice hO hc hp] using
    coefficient_chain_rule hG v p hs
theorem eval_slow {O : Set LowJet} {S : Set Base} (hO : IsOpen O) (hS : IsOpen S)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (v : Fin 2) {e : Expression} (he : e.SmoothCoeffs O) {p : Base} (hp : p ∈ S) (t : ℝ) :
    (e.slow v).eval G (p, t) = fderiv ℝ (fun q => e.eval G (q, t)) p (coordinateVector v) := by
  induction e with
  | coeff c =>
    rw [slow, eval_sumList, ← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [eval_mul, eval_lowFactor, eval]
    exact (coefficient_chain_rule_joint hO hG he v p (hQ hp) t).symm
  | atom w a e ih =>
    have hj := (jet_smooth hG w a).differentiable (by simp) p
    have he' : DifferentiableAt ℝ (fun q => e.eval G (q, t)) p :=
      (((eval_smooth hG hQ (e := e) he).contDiffAt
        ((hS.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    simp only [slow, eval, ih he]
    rw [fderiv_fun_mul hj he']
    simp only [add_apply, smul_apply, smul_eq_mul,
      jet_cons]
    ring
  | add e f ihe ihf =>
    have hd (g : Expression) (hg : g.SmoothCoeffs O) :
        DifferentiableAt ℝ (fun q => g.eval G (q, t)) p :=
      (((eval_smooth hG hQ hg).contDiffAt
        ((hS.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    simpa only [slow, eval, fderiv_fun_add (hd e he.1) (hd f he.2),
      add_apply] using congrArg₂ (· + ·) (ihe he.1) (ihf he.2)
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open SmoothPeriodicCalculus
namespace Expression
lemma eval_slice_smooth {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) :
    ContDiff ℝ ∞ (fun t => e.eval G (p, t)) := by
  induction e with
  | coeff c => exact LocalPeriodicCalculus.smooth_slice hO he hp
  | atom w a e ih =>
    change ContDiff ℝ ∞ (fun t => jet G w a p * e.eval G (p, t))
    exact contDiff_const.mul (ih he)
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
public def angle (e : Expression) : Expression := e.mapCoeff angleDerivative
public def mean (e : Expression) : Expression :=
  e.mapCoeff (fun c z => ∫ t in 0..1, c (z.1, t))
public def primitive (e : Expression) : Expression :=
  e.mapCoeff (fun c z => PeriodicPrimitive.primitive (fun t => c (z.1, t)) z.2)
lemma smoothCoeffs_angle {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) : e.angle.SmoothCoeffs O :=
  smoothCoeffs_map e _ (fun _ hc => LocalPeriodicCalculus.angle_smooth hO hc) he
lemma smoothCoeffs_mean {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) : e.mean.SmoothCoeffs O := by
  apply smoothCoeffs_map e _ _ he
  intro c hc
  exact (SmoothParameterIntegral.contDiffOn_integral hO hc 0 1).comp contDiffOn_fst
    (fun _ hz => hz.1)
lemma smoothCoeffs_primitive {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) : e.primitive.SmoothCoeffs O :=
  smoothCoeffs_map e _ (fun _ hc => PeriodicPrimitive.contDiffOn_primitive_joint hO hc) he
@[simp] lemma order_angle (e : Expression) : e.angle.order = e.order := order_mapCoeff _ _
@[simp] lemma loss_angle (e : Expression) : e.angle.loss = e.loss := loss_mapCoeff _ _
@[simp] lemma order_mean (e : Expression) : e.mean.order = e.order := order_mapCoeff _ _
@[simp] lemma loss_mean (e : Expression) : e.mean.loss = e.loss := loss_mapCoeff _ _
@[simp] lemma order_primitive (e : Expression) : e.primitive.order = e.order := order_mapCoeff _ _
@[simp] lemma loss_primitive (e : Expression) : e.primitive.loss = e.loss := loss_mapCoeff _ _
lemma eval_angle {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    e.angle.eval G (p, t) = deriv (fun s => e.eval G (p, s)) t := by
  induction e with
  | coeff c => exact (LocalPeriodicCalculus.angle_hasDerivAt hO he hp t).deriv.symm
  | atom w a e ih =>
    change jet G w a p * e.angle.eval G (p, t) =
      deriv (fun s => jet G w a p * e.eval G (p, s)) t
    rw [deriv_const_mul _ ((eval_slice_smooth hO (e := e) he G hp).differentiable (by simp) t),
      ih he]
  | add e f ihe ihf =>
    change e.angle.eval G (p, t) + f.angle.eval G (p, t) =
      deriv (fun s => e.eval G (p, s) + f.eval G (p, s)) t
    rw [deriv_fun_add ((eval_slice_smooth hO he.1 G hp).differentiable (by simp) t)
      ((eval_slice_smooth hO he.2 G hp).differentiable (by simp) t), ihe he.1, ihf he.2]
lemma eval_mean {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    e.mean.eval G (p, t) = ∫ s in 0..1, e.eval G (p, s) := by
  induction e with
  | coeff c => rfl
  | atom w a e ih =>
    change jet G w a p * e.mean.eval G (p, t) = ∫ s in 0..1, jet G w a p * e.eval G (p, s)
    rw [intervalIntegral.integral_const_mul, ih he]
  | add e f ihe ihf =>
    change e.mean.eval G (p, t) + f.mean.eval G (p, t) =
      ∫ s in 0..1, (e.eval G (p, s) + f.eval G (p, s))
    rw [intervalIntegral.integral_add
      ((eval_slice_smooth hO he.1 G hp).continuous.intervalIntegrable 0 1)
      ((eval_slice_smooth hO he.2 G hp).continuous.intervalIntegrable 0 1), ihe he.1, ihf he.2]
lemma normalizedPrimitive_const_mul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    PeriodicPrimitive.primitive (fun s => c * f s) t = c * PeriodicPrimitive.primitive f t := by
  simp only [PeriodicPrimitive.primitive, PeriodicPrimitive.rawPrimitive,
    intervalIntegral.integral_const_mul, mul_sub]
lemma normalizedPrimitive_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    PeriodicPrimitive.primitive (fun s => f s + g s) t =
      PeriodicPrimitive.primitive f t + PeriodicPrimitive.primitive g t := by
  have hi (s : ℝ) : PeriodicPrimitive.rawPrimitive (fun x => f x + g x) s =
      PeriodicPrimitive.rawPrimitive f s + PeriodicPrimitive.rawPrimitive g s :=
    intervalIntegral.integral_add (hf.intervalIntegrable 0 s) (hg.intervalIntegrable 0 s)
  simp only [PeriodicPrimitive.primitive, hi]
  rw [intervalIntegral.integral_add
    ((PeriodicPrimitive.rawPrimitive_continuous hf).intervalIntegrable 0 1)
    ((PeriodicPrimitive.rawPrimitive_continuous hg).intervalIntegrable 0 1)]
  ring
lemma eval_primitive {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    e.primitive.eval G (p, t) = PeriodicPrimitive.primitive (fun s => e.eval G (p, s)) t := by
  induction e with
  | coeff c => rfl
  | atom w a e ih =>
    change jet G w a p * e.primitive.eval G (p, t) =
      PeriodicPrimitive.primitive (fun s => jet G w a p * e.eval G (p, s)) t
    rw [normalizedPrimitive_const_mul, ih he]
  | add e f ihe ihf =>
    change e.primitive.eval G (p, t) + f.primitive.eval G (p, t) =
      PeriodicPrimitive.primitive (fun s => e.eval G (p, s) + f.eval G (p, s)) t
    rw [normalizedPrimitive_add (eval_slice_smooth hO he.1 G hp).continuous
      (eval_slice_smooth hO he.2 G hp).continuous, ihe he.1, ihf he.2]
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
public def liftOperator (T : LowJet → (ℝ → ℝ) → ℝ → ℝ) (e : Expression) : Expression :=
  e.mapCoeff (fun c z => T z.1 (fun t => c (z.1, t)) z.2)
lemma smoothCoeffs_liftOperator {O : Set LowJet} {T : LowJet → (ℝ → ℝ) → ℝ → ℝ}
    (hT : ∀ c : LowJet × ℝ → ℝ, ContDiffOn ℝ ∞ c (O ×ˢ Set.univ) →
      ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => T z.1 (fun t => c (z.1, t)) z.2)
        (O ×ˢ Set.univ)) {e : Expression} (he : e.SmoothCoeffs O) :
    (e.liftOperator T).SmoothCoeffs O := smoothCoeffs_map e _ hT he
@[simp] lemma order_liftOperator (T : LowJet → (ℝ → ℝ) → ℝ → ℝ) (e : Expression) :
    (e.liftOperator T).order = e.order := order_mapCoeff _ _
@[simp] lemma loss_liftOperator (T : LowJet → (ℝ → ℝ) → ℝ → ℝ) (e : Expression) :
    (e.liftOperator T).loss = e.loss := loss_mapCoeff _ _
lemma eval_liftOperator {O : Set LowJet} (hO : IsOpen O)
    (T : LowJet → (ℝ → ℝ) → ℝ → ℝ)
    (hadd : ∀ Q ∈ O, ∀ f g : ℝ → ℝ, Continuous f → Continuous g → ∀ t,
      T Q (fun s => f s + g s) t = T Q f t + T Q g t)
    (hsmul : ∀ Q ∈ O, ∀ a : ℝ, ∀ f : ℝ → ℝ, ∀ t,
      T Q (fun s => a * f s) t = a * T Q f t)
    {e : Expression} (he : e.SmoothCoeffs O) (G : Base → Space)
    {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    (e.liftOperator T).eval G (p, t) = T (lowJet G p) (fun s => e.eval G (p, s)) t := by
  induction e with
  | coeff c => rfl
  | atom w a e ih =>
    change jet G w a p * (e.liftOperator T).eval G (p, t) =
      T (lowJet G p) (fun s => jet G w a p * e.eval G (p, s)) t
    rw [hsmul _ hp, ih he]
  | add e f ihe ihf =>
    change (e.liftOperator T).eval G (p, t) + (f.liftOperator T).eval G (p, t) =
      T (lowJet G p) (fun s => e.eval G (p, s) + f.eval G (p, s)) t
    rw [hadd _ hp _ _ (eval_slice_smooth hO he.1 G hp).continuous
      (eval_slice_smooth hO he.2 G hp).continuous, ihe he.1, ihf he.2]
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
open CovarianceCorrector
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def covariance (V : LowJet → C(Period, E)) (q : LowJet → ℝ) (L : E →L[ℝ] ℝ)
    (e : Expression) : Expression :=
  e.liftOperator (fun Q f t => L (realCorrector (V Q) (q Q) f t))
lemma smoothCoeffs_covariance {O : Set LowJet} (hO : IsOpen O)
    {V : LowJet → C(Period, E)} {q : LowJet → ℝ}
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hq : ContDiffOn ℝ ∞ q O) (hqpos : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    (L : E →L[ℝ] ℝ) {e : Expression} (he : e.SmoothCoeffs O) :
    (e.covariance V q L).SmoothCoeffs O := by
  apply smoothCoeffs_liftOperator _ he
  intro c hc
  exact L.contDiff.comp_contDiffOn (contDiffOn_realCorrector hO hV hq hqpos hcircle hc)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma order_covariance (V : LowJet → C(Period, E)) (q : LowJet → ℝ)
    (L : E →L[ℝ] ℝ) (e : Expression) : (e.covariance V q L).order = e.order :=
  order_liftOperator _ _
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma loss_covariance (V : LowJet → C(Period, E)) (q : LowJet → ℝ)
    (L : E →L[ℝ] ℝ) (e : Expression) : (e.covariance V q L).loss = e.loss :=
  loss_liftOperator _ _
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma eval_covariance {O : Set LowJet} (hO : IsOpen O)
    (V : LowJet → C(Period, E)) (q : LowJet → ℝ) (L : E →L[ℝ] ℝ)
    {e : Expression} (he : e.SmoothCoeffs O) (G : Base → Space)
    {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    (e.covariance V q L).eval G (p, t) =
      L (realCorrector (V (lowJet G p)) (q (lowJet G p)) (fun s => e.eval G (p, s)) t) := by
  apply eval_liftOperator hO _ _ _ he G hp t
  · intro Q _ f g hf hg s
    rw [realCorrector_add _ _ hf hg, map_add]
  · intro Q _ a f s
    rw [realCorrector_smul, map_smul, smul_eq_mul]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem eval_covariance_periodic {O : Set LowJet} (hO : IsOpen O)
    (V : LowJet → C(Period, E)) (q : LowJet → ℝ) (L : E →L[ℝ] ℝ)
    {e : Expression} (he : e.SmoothCoeffs O) (G : Base → Space)
    (r : Base → C(Period, ℝ)) {p : Base} (hp : lowJet G p ∈ O)
    (hr : ∀ s : ℝ, e.eval G (p, s) = r p (s : Period)) (t : ℝ) :
    (e.covariance V q L).eval G (p, t) =
      L (parameterCorrector (fun x => V (lowJet G x)) r (fun x => q (lowJet G x))
        p (t : Period)) := by
  rw [eval_covariance hO V q L he G hp]
  have heq : (fun s => e.eval G (p, s)) = (fun s : ℝ => r p (s : Period)) := funext hr
  rw [heq]
  exact congrArg L (realCorrector_eq_parameterCorrector (fun x => V (lowJet G x))
    (fun x => q (lowJet G x)) r p t)
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
public def neg (e : Expression) : Expression := e.mapCoeff (fun c z => -c z)
public def sub (e f : Expression) : Expression := .add e f.neg
public def fluct (e : Expression) : Expression := e.sub e.mean
@[simp] lemma eval_neg (e : Expression) (G : Base → Space) (z : Base × ℝ) :
    e.neg.eval G z = -e.eval G z := by
  induction e with
  | coeff c => rfl
  | atom w a e ih => simp only [neg, mapCoeff, eval] at *; rw [ih]; ring
  | add e f ihe ihf => simp only [neg, mapCoeff, eval] at *; rw [ihe, ihf]; ring
@[simp] lemma eval_sub (e f : Expression) (G : Base → Space) (z : Base × ℝ) :
    (e.sub f).eval G z = e.eval G z - f.eval G z := by
  simp only [sub, eval, eval_neg, sub_eq_add_neg]
@[simp] lemma order_neg (e : Expression) : e.neg.order = e.order := order_mapCoeff _ _
@[simp] lemma loss_neg (e : Expression) : e.neg.loss = e.loss := loss_mapCoeff _ _
@[simp] lemma order_sub (e f : Expression) : (e.sub f).order = max e.order f.order := by
  simp only [sub, order, order_neg]
@[simp] lemma loss_sub (e f : Expression) : (e.sub f).loss = max e.loss f.loss := by
  simp only [sub, loss, loss_neg]
@[simp] lemma order_fluct (e : Expression) : e.fluct.order = e.order := by
  simp only [fluct, order_sub, order_mean, max_self]
@[simp] lemma loss_fluct (e : Expression) : e.fluct.loss = e.loss := by
  simp only [fluct, loss_sub, loss_mean, max_self]
lemma smoothCoeffs_neg {O : Set LowJet} {e : Expression} (he : e.SmoothCoeffs O) :
    e.neg.SmoothCoeffs O := smoothCoeffs_map e _ (fun _ hc => hc.neg) he
lemma smoothCoeffs_sub {O : Set LowJet} {e f : Expression}
    (he : e.SmoothCoeffs O) (hf : f.SmoothCoeffs O) : (e.sub f).SmoothCoeffs O :=
  ⟨he, smoothCoeffs_neg hf⟩
lemma smoothCoeffs_fluct {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) : e.fluct.SmoothCoeffs O :=
  smoothCoeffs_sub he (smoothCoeffs_mean hO he)
lemma eval_fluct {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    e.fluct.eval G (p, t) = e.eval G (p, t) - ∫ s in (0 : ℝ)..1, e.eval G (p, s) := by
  rw [fluct, eval_sub, eval_mean hO he G hp]
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open PeriodicCorrector CovarianceCorrector
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def spanCoefficient (Y C : LowJet → E) (L : E →L[ℝ] ℝ) (b : ℝ × ℝ) : LowJet × ℝ → ℝ :=
  fun z => L (spanSolve (Y z.1) (C z.1) b)
public def metricCoefficient (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (b : ℝ × ℝ) : LowJet × ℝ → ℝ :=
  fun z => inner ℝ (X₀ z.1 + V z.1 (z.2 : Period)) (spanSolve (Y z.1) (C z.1) b)
namespace Expression
public def spanTerm (Y C : LowJet → E) (L : E →L[ℝ] ℝ) (H K : Expression) : Expression :=
  Expression.add ((Expression.coeff (spanCoefficient Y C L (1, 0))).mul H)
    ((Expression.coeff (spanCoefficient Y C L (0, 1))).mul K)
public def angularSource (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (h K e : Expression) : Expression :=
  e.sub (Expression.add ((Expression.coeff (metricCoefficient Y C X₀ V (1, 0))).mul h)
    ((Expression.coeff (metricCoefficient Y C X₀ V (0, 1))).mul K.angle)).fluct
public def fullComponent (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (q : LowJet → ℝ) (L : E →L[ℝ] ℝ) (v : Fin 2) (h j e : Expression) : Expression :=
  let H := h.primitive
  let K := (H.slow v).sub j
  Expression.add (spanTerm Y C L H K) ((angularSource Y C X₀ V h K e).covariance V q L).primitive
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma smoothCoeffs_spanTerm {O : Set LowJet} {Y C : LowJet → E}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O)
    (hd : ∀ Q ∈ O, gramDet (Y Q) (C Q) ≠ 0) (L : E →L[ℝ] ℝ)
    {H K : Expression} (hH : H.SmoothCoeffs O) (hK : K.SmoothCoeffs O) :
    (spanTerm Y C L H K).SmoothCoeffs O := by
  have hb (b : ℝ × ℝ) : ContDiffOn ℝ ∞ (spanCoefficient Y C L b) (O ×ˢ Set.univ) :=
    (L.contDiff.comp_contDiffOn (contDiffOn_spanSolve hY hC contDiffOn_const hd)).comp
      contDiffOn_fst (fun _ hz => hz.1)
  exact ⟨smoothCoeffs_mul (hb (1, 0)) hH, smoothCoeffs_mul (hb (0, 1)) hK⟩
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma smoothCoeffs_angularSource {O : Set LowJet} (hO : IsOpen O)
    {Y C X₀ : LowJet → E} {V : LowJet → C(Period, E)}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O)
    (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, gramDet (Y Q) (C Q) ≠ 0)
    {h K e : Expression} (hh : h.SmoothCoeffs O) (hK : K.SmoothCoeffs O)
    (he : e.SmoothCoeffs O) : (angularSource Y C X₀ V h K e).SmoothCoeffs O := by
  have hb (b : ℝ × ℝ) : ContDiffOn ℝ ∞ (metricCoefficient Y C X₀ V b) (O ×ˢ Set.univ) :=
    ((hX.comp contDiffOn_fst (fun _ hz => hz.1)).add hV).inner ℝ
      ((contDiffOn_spanSolve hY hC contDiffOn_const hd).comp contDiffOn_fst (fun _ hz => hz.1))
  exact smoothCoeffs_sub he (smoothCoeffs_fluct hO
    ⟨smoothCoeffs_mul (hb (1, 0)) hh, smoothCoeffs_mul (hb (0, 1)) (smoothCoeffs_angle hO hK)⟩)
lemma smoothCoeffs_fullComponent {O : Set LowJet} (hO : IsOpen O)
    {Y C X₀ : LowJet → E} {V : LowJet → C(Period, E)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    (L : E →L[ℝ] ℝ) (v : Fin 2) {h j e : Expression}
    (hh : h.SmoothCoeffs O) (hj : j.SmoothCoeffs O) (he : e.SmoothCoeffs O) :
    (fullComponent Y C X₀ V q L v h j e).SmoothCoeffs O := by
  have hH := smoothCoeffs_primitive hO hh
  have hK := smoothCoeffs_sub (smoothCoeffs_slow hO v hH) hj
  exact ⟨smoothCoeffs_spanTerm hY hC hd L hH hK,
    smoothCoeffs_primitive hO (smoothCoeffs_covariance hO hV hq hqp hcircle L
      (smoothCoeffs_angularSource hO hY hC hX hV hd hh hK he))⟩
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma order_spanTerm_le (Y C : LowJet → E) (L : E →L[ℝ] ℝ) (H K : Expression) :
    (spanTerm Y C L H K).order ≤ max 2 (max H.order K.order) := by
  exact max_le ((order_mul_le _ _).trans (by simp only [order]; omega))
    ((order_mul_le _ _).trans (by simp only [order]; omega))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma loss_spanTerm_le (Y C : LowJet → E) (L : E →L[ℝ] ℝ) (H K : Expression) :
    (spanTerm Y C L H K).loss ≤ max H.loss K.loss := by
  exact max_le ((loss_mul_le _ _).trans (by simp only [loss, zero_add]; omega))
    ((loss_mul_le _ _).trans (by simp only [loss, zero_add]; omega))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma order_angularSource_le (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (h K e : Expression) :
    (angularSource Y C X₀ V h K e).order ≤ max 2 (max h.order (max K.order e.order)) := by
  unfold angularSource
  rw [order_sub, order_fluct]
  exact max_le (by omega) (max_le
    ((order_mul_le _ _).trans (by simp only [order]; omega))
    ((order_mul_le _ _).trans (by simp only [order, order_angle]; omega)))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma loss_angularSource_le (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (h K e : Expression) :
    (angularSource Y C X₀ V h K e).loss ≤ max h.loss (max K.loss e.loss) := by
  unfold angularSource
  rw [loss_sub, loss_fluct]
  exact max_le (by omega) (max_le
    ((loss_mul_le _ _).trans (by simp only [loss, zero_add]; omega))
    ((loss_mul_le _ _).trans (by simp only [loss, zero_add, loss_angle]; omega)))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem fullComponent_bounds (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (q : LowJet → ℝ) (L : E →L[ℝ] ℝ) (v : Fin 2) (h j e : Expression)
    (N R : ℕ) (hN : 2 ≤ N) (hh : h.order ≤ N) (hj : j.order ≤ N) (he : e.order ≤ N)
    (lh : h.loss ≤ R) (lj : j.loss ≤ R) (le : e.loss ≤ R) :
    (fullComponent Y C X₀ V q L v h j e).order ≤ N + 1 ∧
      (fullComponent Y C X₀ V q L v h j e).loss ≤ R + 1 := by
  have ho := order_slow_le v h.primitive
  have hl := loss_slow_le v h.primitive
  have hos := order_spanTerm_le Y C L h.primitive ((h.primitive.slow v).sub j)
  have hls := loss_spanTerm_le Y C L h.primitive ((h.primitive.slow v).sub j)
  have hor := order_angularSource_le Y C X₀ V h ((h.primitive.slow v).sub j) e
  have hlr := loss_angularSource_le Y C X₀ V h ((h.primitive.slow v).sub j) e
  simp only [order_primitive, order_sub, loss_primitive, loss_sub] at ho hl hos hls hor hlr
  constructor
  · change max (spanTerm Y C L h.primitive ((h.primitive.slow v).sub j)).order _ ≤ _
    rw [order_primitive, order_covariance]
    omega
  · change max (spanTerm Y C L h.primitive ((h.primitive.slow v).sub j)).loss _ ≤ _
    rw [loss_primitive, loss_covariance]
    omega
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open PeriodicCorrector CovarianceCorrector
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma spanSolve_decompose (Y C : E) (a b : ℝ) :
    spanSolve Y C (a, b) = a • spanSolve Y C (1, 0) + b • spanSolve Y C (0, 1) := by
  have hp : (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hp, map_add, map_smul, map_smul]
namespace Expression
lemma eval_spanTerm (Y C : LowJet → E) (L : E →L[ℝ] ℝ) (H K : Expression)
    (G : Base → Space) (p : Base) (t : ℝ) :
    (spanTerm Y C L H K).eval G (p, t) =
      L (spanSolve (Y (lowJet G p)) (C (lowJet G p)) (H.eval G (p, t), K.eval G (p, t))) := by
  conv_rhs => rw [spanSolve_decompose]
  simp only [spanTerm, eval, eval_mul, spanCoefficient,
    map_add, map_smul, smul_eq_mul]
  ring
lemma eval_metricTerm (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    (h K : Expression) (G : Base → Space) (p : Base) (t : ℝ) :
    (Expression.add ((Expression.coeff (metricCoefficient Y C X₀ V (1, 0))).mul h)
      ((Expression.coeff (metricCoefficient Y C X₀ V (0, 1))).mul K)).eval G (p, t) =
    inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (t : Period))
      (spanSolve (Y (lowJet G p)) (C (lowJet G p)) (h.eval G (p, t), K.eval G (p, t))) := by
  conv_rhs => rw [spanSolve_decompose]
  simp only [eval, eval_mul, metricCoefficient,
    inner_add_right, inner_smul_right]
  ring
lemma eval_angularSource {O : Set LowJet} (hO : IsOpen O)
    (Y C X₀ : LowJet → E) (V : LowJet → C(Period, E))
    {h K e : Expression} (hh : h.SmoothCoeffs O) (hK : K.SmoothCoeffs O)
    (hb : ∀ b : ℝ × ℝ, ContDiffOn ℝ ∞ (metricCoefficient Y C X₀ V b) (O ×ˢ Set.univ))
    (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    (angularSource Y C X₀ V h K e).eval G (p, t) =
      let a := fun s : ℝ => inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (s : Period))
        (spanSolve (Y (lowJet G p)) (C (lowJet G p))
          (h.eval G (p, s), deriv (fun u => K.eval G (p, u)) s))
      e.eval G (p, t) - (a t - ∫ s in 0..1, a s) := by
  let f : Expression := Expression.add ((Expression.coeff (metricCoefficient Y C X₀ V (1, 0))).mul h)
    ((Expression.coeff (metricCoefficient Y C X₀ V (0, 1))).mul K.angle)
  have hf : f.SmoothCoeffs O :=
    ⟨smoothCoeffs_mul (hb (1, 0)) hh, smoothCoeffs_mul (hb (0, 1)) (smoothCoeffs_angle hO hK)⟩
  have ha (s : ℝ) : f.eval G (p, s) =
      inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (s : Period))
        (spanSolve (Y (lowJet G p)) (C (lowJet G p))
          (h.eval G (p, s), deriv (fun u => K.eval G (p, u)) s)) := by
    rw [show f = Expression.add ((Expression.coeff (metricCoefficient Y C X₀ V (1, 0))).mul h)
      ((Expression.coeff (metricCoefficient Y C X₀ V (0, 1))).mul K.angle) from rfl,
      eval_metricTerm, eval_angle hO hK G hp]
  change (e.sub f.fluct).eval G (p, t) = _
  rw [eval_sub]
  rw [eval_fluct hO hf G hp, ha]
  simp only [ha]
lemma eval_transverseDatum {O : Set LowJet} {S : Set Base} (hO : IsOpen O) (hS : IsOpen S)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (v : Fin 2) {h j : Expression} (hh : h.SmoothCoeffs O) {p : Base} (hp : p ∈ S) (t : ℝ) :
    ((h.primitive.slow v).sub j).eval G (p, t) =
      fderiv ℝ (fun x => PeriodicPrimitive.primitive (fun s => h.eval G (x, s)) t)
        p (coordinateVector v) - j.eval G (p, t) := by
  rw [eval_sub, eval_slow hO hS hG hQ v (smoothCoeffs_primitive hO hh) hp]
  have heq : (fun x => h.primitive.eval G (x, t)) =ᶠ[nhds p]
      (fun x => PeriodicPrimitive.primitive (fun s => h.eval G (x, s)) t) := by
    filter_upwards [hS.mem_nhds hp] with x hx
    exact eval_primitive hO hh G (hQ hx) t
  rw [heq.fderiv_eq]
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open PeriodicCorrector CovarianceCorrector
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma realCorrector_continuous (V : C(Period, E)) (q : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous (realCorrector V q f) := by
  have hv : Continuous (fun t : ℝ => V (t : Period)) :=
    V.continuous.comp (AddCircle.continuous_mk' 1)
  exact continuous_const.smul ((hf.add (((hv.sub continuous_const).inner continuous_const).div_const q)).smul hv
    |>.sub continuous_const)
variable [CompleteSpace E]
lemma primitive_map (L : E →L[ℝ] ℝ) {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    L (PeriodicPrimitive.primitive f t) = PeriodicPrimitive.primitive (fun s => L (f s)) t := by
  have hr (s : ℝ) : L (PeriodicPrimitive.rawPrimitive f s) =
      PeriodicPrimitive.rawPrimitive (fun u => L (f u)) s :=
    (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm
  simp only [PeriodicPrimitive.primitive, map_sub, hr]
  rw [← L.intervalIntegral_comp_comm
    ((PeriodicPrimitive.rawPrimitive_continuous hf).intervalIntegrable 0 1)]
  simp only [hr]
variable [FiniteDimensional ℝ E]
namespace Expression
theorem eval_angularCorrection {O : Set LowJet} (hO : IsOpen O)
    {Y C X₀ : LowJet → E} {V : LowJet → C(Period, E)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    (L : E →L[ℝ] ℝ) {h K e : Expression}
    (hh : h.SmoothCoeffs O) (hK : K.SmoothCoeffs O) (he : e.SmoothCoeffs O)
    (G : Base → Space) {p : Base} (hp : lowJet G p ∈ O) (t : ℝ) :
    (Expression.add (spanTerm Y C L h.primitive K)
      ((angularSource Y C X₀ V h K e).covariance V q L).primitive).eval G (p, t) =
    L (angularCorrectionFunction (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
      (V (lowJet G p)) (q (lowJet G p))
      (fun s => h.eval G (p, s)) (fun s => K.eval G (p, s)) (fun s => e.eval G (p, s)) t) := by
  let r := angularSource Y C X₀ V h K e
  have hr : r.SmoothCoeffs O := smoothCoeffs_angularSource hO hY hC hX hV hd hh hK he
  have hw := smoothCoeffs_covariance hO hV hq hqp hcircle L hr
  have hb (b : ℝ × ℝ) : ContDiffOn ℝ ∞ (metricCoefficient Y C X₀ V b) (O ×ˢ Set.univ) :=
    ((hX.comp contDiffOn_fst (fun _ hz => hz.1)).add hV).inner ℝ
      ((contDiffOn_spanSolve hY hC contDiffOn_const hd).comp contDiffOn_fst (fun _ hz => hz.1))
  have hs (s : ℝ) : r.eval G (p, s) =
      angularSourceFunction (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
        (V (lowJet G p)) (fun u => h.eval G (p, u)) (fun u => K.eval G (p, u))
        (fun u => e.eval G (p, u)) s :=
    eval_angularSource hO Y C X₀ V hh hK hb G hp s
  have hf : Continuous (fun s => r.eval G (p, s)) := (eval_slice_smooth hO hr G hp).continuous
  have hW := realCorrector_continuous (V (lowJet G p)) (q (lowJet G p)) hf
  change (spanTerm Y C L h.primitive K).eval G (p, t) +
    (r.covariance V q L).primitive.eval G (p, t) = _
  rw [eval_spanTerm, eval_primitive hO hh G hp, eval_primitive hO hw G hp]
  simp only [angularCorrectionFunction, map_add]
  have heq : (fun s => r.eval G (p, s)) =
      angularSourceFunction (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
        (V (lowJet G p)) (fun u => h.eval G (p, u)) (fun u => K.eval G (p, u))
        (fun u => e.eval G (p, u)) := funext hs
  rw [← heq, primitive_map L hW]
  congr 1
  congr 1
  funext s
  exact eval_covariance hO V q L hr G hp s
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial.Expression
open CovarianceCorrector PeriodicCorrector
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
theorem eval_fullComponent {O : Set LowJet} {S : Set Base} (hO : IsOpen O) (hS : IsOpen S)
    {Y C X₀ : LowJet → E} {V : LowJet → C(Period, E)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    (L : E →L[ℝ] ℝ) (v : Fin 2) {h j e : Expression}
    (hh : h.SmoothCoeffs O) (hj : j.SmoothCoeffs O) (he : e.SmoothCoeffs O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (hf jf ef : Base → C(Period, ℝ))
    (hhr : ∀ p ∈ S, ∀ t : ℝ, h.eval G (p, t) = hf p (t : Period))
    (hjr : ∀ p ∈ S, ∀ t : ℝ, j.eval G (p, t) = jf p (t : Period))
    (her : ∀ p ∈ S, ∀ t : ℝ, e.eval G (p, t) = ef p (t : Period))
    {p : Base} (hp : p ∈ S) (t : ℝ) :
    (fullComponent Y C X₀ V q L v h j e).eval G (p, t) =
      L (fullSolutionFormula (coordinateVector v) (fun x => Y (lowJet G x))
        (fun x => C (lowJet G x)) (fun x => X₀ (lowJet G x))
        (fun x => V (lowJet G x)) (fun x => q (lowJet G x)) hf jf ef (p, t)) := by
  let K := (h.primitive.slow v).sub j
  have hK : K.SmoothCoeffs O :=
    smoothCoeffs_sub (smoothCoeffs_slow hO v (smoothCoeffs_primitive hO hh)) hj
  have hk : (fun s => K.eval G (p, s)) = fun s : ℝ =>
      fderiv ℝ (fun x => PeriodicPrimitive.primitive (fun u : ℝ => hf x (u : Period)) s)
        p (coordinateVector v) - jf p (s : Period) := by
    funext s
    rw [show K = (h.primitive.slow v).sub j from rfl,
      eval_transverseDatum hO hS hG hQ v hh hp, hjr p hp s]
    have heq : (fun x => PeriodicPrimitive.primitive (fun u => h.eval G (x, u)) s) =ᶠ[𝓝 p]
        (fun x => PeriodicPrimitive.primitive (fun u : ℝ => hf x (u : Period)) s) := by
      filter_upwards [hS.mem_nhds hp] with x hx
      rw [show (fun u => h.eval G (x, u)) = (fun u : ℝ => hf x (u : Period)) from
        funext (hhr x hx)]
    rw [heq.fderiv_eq]
  have hhp : (fun s => h.eval G (p, s)) = (fun s : ℝ => hf p (s : Period)) :=
    funext (hhr p hp)
  have hep : (fun s => e.eval G (p, s)) = (fun s : ℝ => ef p (s : Period)) :=
    funext (her p hp)
  change (Expression.add (spanTerm Y C L h.primitive K)
    ((angularSource Y C X₀ V h K e).covariance V q L).primitive).eval G (p, t) = _
  rw [eval_angularCorrection hO hY hC hX hV hd hq hqp hcircle L hh hK he G (hQ hp),
    hhp, hep, hk]
  rfl
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open LocalPeriodicExpansion SmoothPeriodicCalculus
public abbrev R4 := EuclideanSpace ℝ (Fin 4)
public abbrev VectorExpression := Fin 4 → Expression
namespace VectorExpression
public def SmoothCoeffs (O : Set LowJet) (R : VectorExpression) : Prop :=
  ∀ i, (R i).SmoothCoeffs O
public def Represents {S : TopologicalSpace.Opens Base} (G : Base → Space)
    (R : VectorExpression) (U : Family S R4) : Prop :=
  ∀ i p, p ∈ S → ∀ t : ℝ, (R i).eval G (p, t) = U.val p (t : CovarianceCorrector.Period) i
public def add (R T : VectorExpression) : VectorExpression := fun i => .add (R i) (T i)
public def slow (R : VectorExpression) (v : Fin 2) : VectorExpression := fun i => (R i).slow v
public def angle (R : VectorExpression) : VectorExpression := fun i => (R i).angle
public def mean (R : VectorExpression) : VectorExpression := fun i => (R i).mean
public def primitive (R : VectorExpression) : VectorExpression := fun i => (R i).primitive
public def dot (R T : VectorExpression) : Expression :=
  Expression.sumList Finset.univ.toList (fun i : Fin 4 => (R i).mul (T i))
lemma smoothCoeffs_dot {O : Set LowJet} {R T : VectorExpression}
    (hR : R.SmoothCoeffs O) (hT : T.SmoothCoeffs O) : (R.dot T).SmoothCoeffs O := by
  apply Expression.smoothCoeffs_sumList
  intro i _
  exact Expression.smoothCoeffs_mul (hR i) (hT i)
lemma order_dot_le {R T : VectorExpression} {N : ℕ} (hN : 2 ≤ N)
    (hR : ∀ i, (R i).order ≤ N) (hT : ∀ i, (T i).order ≤ N) : (R.dot T).order ≤ N := by
  apply Expression.order_sumList_le _ _ _ hN
  intro i _
  exact (Expression.order_mul_le _ _).trans (max_le (hR i) (hT i))
lemma loss_dot_le {R T : VectorExpression} {a b : ℕ}
    (hR : ∀ i, (R i).loss ≤ a) (hT : ∀ i, (T i).loss ≤ b) : (R.dot T).loss ≤ a + b := by
  apply Expression.loss_sumList_le
  intro i _
  exact (Expression.loss_mul_le _ _).trans (Nat.add_le_add (hR i) (hT i))
lemma order_slow_le {R : VectorExpression} {N : ℕ} (hN : 2 ≤ N)
    (hR : ∀ i, (R i).order ≤ N) (v : Fin 2) : ∀ i, (R.slow v i).order ≤ N + 1 := by
  intro i
  have hi := hR i
  exact (Expression.order_slow_le v (R i)).trans (by omega)
lemma loss_slow_le {R : VectorExpression} {N : ℕ}
    (hR : ∀ i, (R i).loss ≤ N) (v : Fin 2) : ∀ i, (R.slow v i).loss ≤ N + 1 := by
  intro i
  exact (Expression.loss_slow_le v (R i)).trans (Nat.add_le_add_right (hR i) 1)
lemma represents_add {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {R T : VectorExpression} {U W : Family S R4} (hR : Represents G R U)
    (hT : Represents G T W) : Represents G (R.add T) (U + W) := by
  intro i p hp t
  simp only [add, Expression.eval, hR i p hp t, hT i p hp t, Family.add_apply]
  rfl
lemma eval_dot {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {R T : VectorExpression} {U W : Family S R4} (hR : Represents G R U)
    (hT : Represents G T W) {p : Base} (hp : p ∈ S) (t : ℝ) :
    (R.dot T).eval G (p, t) = inner ℝ (U.val p (t : CovarianceCorrector.Period))
      (W.val p (t : CovarianceCorrector.Period)) := by
  rw [dot, Expression.eval_sumList, ← List.sum_toFinset _ Finset.univ.nodup_toList,
    Finset.toList_toFinset]
  simp only [Expression.eval_mul, hR _ p hp t, hT _ p hp t]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin 4, U.val p (t : CovarianceCorrector.Period) i *
    W.val p (t : CovarianceCorrector.Period) i) =
    ∑ i : Fin 4, W.val p (t : CovarianceCorrector.Period) i * U.val p (t : CovarianceCorrector.Period) i
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
lemma represents_slow {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {R : VectorExpression} {U : Family S R4} (hRs : R.SmoothCoeffs O)
    (hR : Represents G R U) (v : Fin 2) : Represents G (R.slow v) (U.slow (coordinateVector v)) := by
  intro i p hp t
  rw [slow, Expression.eval_slow hO S.isOpen hG hQ v (hRs i) hp]
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj i
  have heq : (fun x => (R i).eval G (x, t)) =ᶠ[𝓝 p]
      (fun x => L (U.val x (t : CovarianceCorrector.Period))) := by
    filter_upwards [S.isOpen.mem_nhds hp] with x hx
    exact hR i x hx t
  rw [heq.fderiv_eq]
  have hU : DifferentiableAt ℝ (fun x => U.val x (t : CovarianceCorrector.Period)) p :=
    ((U.smooth.contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp p
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  change fderiv ℝ (L ∘ fun x => U.val x (t : CovarianceCorrector.Period)) p
    (coordinateVector v) = _
  rw [(L.hasFDerivAt.comp p hU.hasFDerivAt).fderiv]
  rw [Family.slow_apply U (coordinateVector v) hp t,
    ← LocalPeriodicCalculus.fderiv_slice S.isOpen U.smooth hp]
  rfl
lemma represents_angle {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hQ : Set.MapsTo (lowJet G) S O)
    {R : VectorExpression} {U : Family S R4} (hRs : R.SmoothCoeffs O)
    (hR : Represents G R U) : Represents G R.angle U.angle := by
  intro i p hp t
  rw [angle, Expression.eval_angle hO (hRs i) G (hQ hp)]
  have heq : (fun s => (R i).eval G (p, s)) =
      (fun s : ℝ => U.val p (s : CovarianceCorrector.Period) i) := funext (hR i p hp)
  rw [heq]
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (L.hasFDerivAt.comp_hasDerivAt t (U.angle_hasDerivAt hp t)).deriv
lemma represents_mean {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hQ : Set.MapsTo (lowJet G) S O)
    {R : VectorExpression} {U : Family S R4} (hRs : R.SmoothCoeffs O)
    (hR : Represents G R U) : Represents G R.mean U.vectorMean := by
  intro i p hp t
  rw [mean, Expression.eval_mean hO (hRs i) G (hQ hp)]
  simp only [hR i p hp, Family.vectorMean_apply]
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ s in (0 : ℝ)..1, L (U.val p (s : CovarianceCorrector.Period))) =
    L (CovarianceCorrector.average (U.val p))
  have hInt : IntervalIntegrable (fun s : ℝ => U.val p (s : CovarianceCorrector.Period))
      MeasureTheory.volume 0 1 :=
    ((U.val p).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
  rw [L.intervalIntegral_comp_comm hInt, PeriodicPrimitive.integral_lift_eq_haar]
  rfl
lemma represents_primitive {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hQ : Set.MapsTo (lowJet G) S O)
    {R : VectorExpression} {U : Family S R4} (hRs : R.SmoothCoeffs O)
    (hR : Represents G R U) (hm : ∀ p ∈ S, CovarianceCorrector.average (U.val p) = 0) :
    Represents G R.primitive (U.primitive hm) := by
  intro i p hp t
  rw [primitive, Expression.eval_primitive hO (hRs i) G (hQ hp)]
  have heq : (fun s => (R i).eval G (p, s)) =
      (fun s : ℝ => U.val p (s : CovarianceCorrector.Period) i) := funext (hR i p hp)
  rw [heq, Family.primitive, Family.ofLocal_apply _ _ hp,
    LocalPeriodicCalculus.primitiveOn_apply _ _ _ _ _ hp]
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (primitive_map L ((U.val p).continuous.comp (AddCircle.continuous_mk' 1)) t).symm
end VectorExpression
end ClosedSurfaceR4.JetPolynomial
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
namespace Geometry
variable {v : A} (g : Geometry (E := E) O v)
theorem exists_system_formula (h j e : Family O ℝ)
    (hh : ∀ p ∈ O, average (h.val p) = 0) (hj : ∀ p ∈ O, average (j.val p) = 0)
    (he : ∀ p ∈ O, average (e.val p) = 0) :
    ∃ U : Family O E, (∀ p ∈ O, average (U.val p) = 0) ∧
      g.transverse.inner U.angle = h ∧
      g.transverse.inner (U.slow v) = j ∧
      (g.longitudinal.inner U.angle).fluct = e ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, h.val p = 0) →
        (∀ p ∈ Z, j.val p = 0) → (∀ p ∈ Z, e.val p = 0) → ∀ p ∈ Z, U.val p = 0) ∧
      (∀ p ∈ O, ∀ t : ℝ, U.val p (t : Period) =
        PeriodicCorrector.fullSolutionFormula v g.Y g.C g.X₀ g.V.val g.q h.val j.val e.val (p, t)) := by
  obtain ⟨U, D, hUs, _, hU0, hUd, hYd, hYs, hX, hzero, hformula⟩ :=
    PeriodicCorrector.solve_full_smooth_family_on_formula O O.isOpen v g.plane g.Y g.C g.X₀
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
  refine ⟨U', ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro p hp t
    rw [hval p hp]
    exact hformula p hp t
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open CovarianceCorrector LocalPeriodicExpansion
theorem exists_polynomial_system {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) (v : Fin 2) (g : Geometry (E := R4) S (coordinateVector v))
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (hYg : ∀ p ∈ S, g.Y p = Y (lowJet G p))
    (hCg : ∀ p ∈ S, g.C p = C (lowJet G p))
    (hXg : ∀ p ∈ S, g.X₀ p = X₀ (lowJet G p))
    (hVg : ∀ p ∈ S, g.V.val p = V (lowJet G p))
    (hqg : ∀ p ∈ S, g.q p = q (lowJet G p))
    {h j e : Expression} (hh : h.SmoothCoeffs O) (hj : j.SmoothCoeffs O) (he : e.SmoothCoeffs O)
    (hf jf ef : Family S ℝ)
    (hhr : ∀ p ∈ S, ∀ t : ℝ, h.eval G (p, t) = hf.val p (t : Period))
    (hjr : ∀ p ∈ S, ∀ t : ℝ, j.eval G (p, t) = jf.val p (t : Period))
    (her : ∀ p ∈ S, ∀ t : ℝ, e.eval G (p, t) = ef.val p (t : Period))
    (hh0 : ∀ p ∈ S, average (hf.val p) = 0)
    (hj0 : ∀ p ∈ S, average (jf.val p) = 0)
    (he0 : ∀ p ∈ S, average (ef.val p) = 0) :
    ∃ U : Family S R4,
      (∀ p ∈ S, average (U.val p) = 0) ∧
      g.transverse.inner U.angle = hf ∧
      g.transverse.inner (U.slow (coordinateVector v)) = jf ∧
      (g.longitudinal.inner U.angle).fluct = ef ∧
      (∀ Z : Set Base, IsOpen Z → Z ⊆ S → (∀ p ∈ Z, hf.val p = 0) →
        (∀ p ∈ Z, jf.val p = 0) → (∀ p ∈ Z, ef.val p = 0) → ∀ p ∈ Z, U.val p = 0) ∧
      VectorExpression.Represents G
        (fun i => Expression.fullComponent Y C X₀ V q (EuclideanSpace.proj i) v h j e) U := by
  obtain ⟨U, hU0, hUa, hUs, hUfl, hUz, hform⟩ := g.exists_system_formula hf jf ef hh0 hj0 he0
  refine ⟨U, hU0, hUa, hUs, hUfl, hUz, ?_⟩
  intro i p hp t
  rw [Expression.eval_fullComponent hO S.isOpen hY hC hX hV hd hq hqp hcircle
    (EuclideanSpace.proj i) v hh hj he hG hQ hf.val jf.val ef.val hhr hjr her hp]
  change (EuclideanSpace.proj i) (PeriodicCorrector.fullSolutionFormula (coordinateVector v)
    (fun x => Y (lowJet G x)) (fun x => C (lowJet G x)) (fun x => X₀ (lowJet G x))
    (fun x => V (lowJet G x)) (fun x => q (lowJet G x)) hf.val jf.val ef.val (p, t)) =
      (EuclideanSpace.proj i) (U.val p (t : Period))
  rw [hform p hp t]
  unfold PeriodicCorrector.fullSolutionFormula
  rw [hYg p hp, hCg p hp, hXg p hp, hVg p hp, hqg p hp]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Expression
open LocalPeriodicExpansion CovarianceCorrector
public def Represents {S : TopologicalSpace.Opens Base} (G : Base → Space)
    (e : Expression) (f : Family S ℝ) : Prop :=
  ∀ p ∈ S, ∀ t : ℝ, e.eval G (p, t) = f.val p (t : Period)
public def scale (a : ℝ) (e : Expression) : Expression :=
  e.mapCoeff (fun c z => a * c z)
public def sumFinset {ι : Type*} (s : Finset ι) (f : ι → Expression) : Expression :=
  sumList s.toList f
@[simp] lemma eval_scale (a : ℝ) (e : Expression) (G : Base → Space) (z : Base × ℝ) :
    (e.scale a).eval G z = a * e.eval G z := eval_mapCoeff_mul e G (fun _ => a) z
@[simp] lemma order_scale (a : ℝ) (e : Expression) : (e.scale a).order = e.order := order_mapCoeff _ _
@[simp] lemma loss_scale (a : ℝ) (e : Expression) : (e.scale a).loss = e.loss := loss_mapCoeff _ _
lemma smoothCoeffs_scale {O : Set LowJet} (a : ℝ) {e : Expression} (he : e.SmoothCoeffs O) :
    (e.scale a).SmoothCoeffs O := smoothCoeffs_map e _ (fun _ hc => contDiffOn_const.mul hc) he
lemma represents_add {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {e f : Expression} {U W : Family S ℝ} (he : Represents G e U) (hf : Represents G f W) :
    Represents G (.add e f) (U + W) := by
  intro p hp t
  simp only [eval, he p hp t, hf p hp t, Family.add_apply]
lemma represents_scale {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {e : Expression} {U : Family S ℝ} (he : Represents G e U) (a : ℝ) :
    Represents G (e.scale a) (a • U) := by
  intro p hp t
  simp only [eval_scale, he p hp t, Family.smul_apply, smul_eq_mul]
lemma represents_fluct {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hQ : Set.MapsTo (lowJet G) S O)
    {e : Expression} {U : Family S ℝ} (hs : e.SmoothCoeffs O) (he : Represents G e U) :
    Represents G e.fluct U.fluct := by
  intro p hp t
  rw [eval_fluct hO hs G (hQ hp)]
  simp only [he p hp, Family.fluct_apply, fluctuation]
  rw [PeriodicPrimitive.integral_lift_eq_haar]
  rfl
lemma represents_sumFinset {ι : Type*} {S : TopologicalSpace.Opens Base} {G : Base → Space}
    (a : Finset ι) {e : ι → Expression} {U : ι → Family S ℝ}
    (he : ∀ i ∈ a, Represents G (e i) (U i)) :
    Represents G (sumFinset a e) (∑ i ∈ a, U i) := by
  classical
  intro p hp t
  rw [sumFinset, eval_sumList, ← List.sum_toFinset _ a.nodup_toList, Finset.toList_toFinset,
    Family.sum_apply]
  exact Finset.sum_congr rfl (fun i hi => he i hi p hp t)
lemma smoothCoeffs_sumFinset {ι : Type*} {O : Set LowJet} (a : Finset ι) (e : ι → Expression)
    (he : ∀ i ∈ a, (e i).SmoothCoeffs O) : (sumFinset a e).SmoothCoeffs O := by
  apply smoothCoeffs_sumList
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma order_sumFinset_le {ι : Type*} (a : Finset ι) (e : ι → Expression) (N : ℕ)
    (hN : 2 ≤ N) (he : ∀ i ∈ a, (e i).order ≤ N) : (sumFinset a e).order ≤ N := by
  apply order_sumList_le _ _ _ hN
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma loss_sumFinset_le {ι : Type*} (a : Finset ι) (e : ι → Expression) (N : ℕ)
    (he : ∀ i ∈ a, (e i).loss ≤ N) : (sumFinset a e).loss ≤ N := by
  apply loss_sumList_le
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma represents_dot {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {R T : VectorExpression} {U W : Family S R4} (hR : VectorExpression.Represents G R U)
    (hT : VectorExpression.Represents G T W) : Represents G (R.dot T) (U.inner W) := by
  intro p hp t
  rw [VectorExpression.eval_dot hR hT hp, Family.inner_apply]
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open CovarianceCorrector LocalPeriodicExpansion
theorem exists_polynomial_cancellation {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) (v : Fin 2) (g : Geometry (E := R4) S (coordinateVector v))
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (hYg : ∀ p ∈ S, g.Y p = Y (lowJet G p))
    (hCg : ∀ p ∈ S, g.C p = C (lowJet G p))
    (hXg : ∀ p ∈ S, g.X₀ p = X₀ (lowJet G p))
    (hVg : ∀ p ∈ S, g.V.val p = V (lowJet G p))
    (hqg : ∀ p ∈ S, g.q p = q (lowJet G p))
    {b c d : Expression} (hb : b.SmoothCoeffs O) (hc : c.SmoothCoeffs O) (hdp : d.SmoothCoeffs O)
    (bf cf df : Family S ℝ)
    (hbr : Expression.Represents G b bf) (hcr : Expression.Represents G c cf)
    (hdr : Expression.Represents G d df) :
    ∃ U : Family S R4,
      (∀ p ∈ S, average (U.val p) = 0) ∧
      (g.transverse.inner U.angle + bf).fluct = 0 ∧
      (g.longitudinal.inner U.angle + cf).fluct = 0 ∧
      ((2 : ℝ) • g.transverse.inner (U.slow (coordinateVector v)) + df).fluct = 0 ∧
      (∀ Z : Set Base, IsOpen Z → Z ⊆ S → (∀ p ∈ Z, bf.val p = 0) →
        (∀ p ∈ Z, cf.val p = 0) → (∀ p ∈ Z, df.val p = 0) → ∀ p ∈ Z, U.val p = 0) ∧
      VectorExpression.Represents G
        (fun i => Expression.fullComponent Y C X₀ V q (EuclideanSpace.proj i) v
          (b.fluct.scale (-1)) (d.fluct.scale (-1 / 2)) (c.fluct.scale (-1))) U := by
  have hmean (a : ℝ) (f : Family S ℝ) (p : Base) (_ : p ∈ S) :
      average ((a • f.fluct).val p) = 0 := by
    change average (fun t => a • f.fluct.val p t) = 0
    rw [average_const_smul, f.fluct_mean_zero, smul_zero]
  have hbs := Expression.smoothCoeffs_scale (-1) (Expression.smoothCoeffs_fluct hO hb)
  have hcs := Expression.smoothCoeffs_scale (-1) (Expression.smoothCoeffs_fluct hO hc)
  have hds := Expression.smoothCoeffs_scale (-1 / 2) (Expression.smoothCoeffs_fluct hO hdp)
  have hbr' := Expression.represents_scale (Expression.represents_fluct hO hQ hb hbr) (-1)
  have hcr' := Expression.represents_scale (Expression.represents_fluct hO hQ hc hcr) (-1)
  have hdr' := Expression.represents_scale (Expression.represents_fluct hO hQ hdp hdr) (-1 / 2)
  obtain ⟨U, hU0, hYf, hYs, hXf, hzero, hrep⟩ := exists_polynomial_system hO v g
    hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg hbs hds hcs
    ((-1 : ℝ) • bf.fluct) ((-1 / 2 : ℝ) • df.fluct) ((-1 : ℝ) • cf.fluct)
    hbr' hdr' hcr' (hmean _ _) (hmean _ _) (hmean _ _)
  refine ⟨U, hU0, ?_, ?_, ?_, ?_, hrep⟩
  · rw [Family.fluct_add, hYf, Family.fluct_smul, Family.fluct_fluct]
    module
  · rw [Family.fluct_add, hXf]
    module
  · rw [Family.fluct_add, Family.fluct_smul, hYs, Family.fluct_smul, Family.fluct_fluct]
    module
  · intro Z hZ hZS hbZ hcZ hdZ
    have hz (a : ℝ) (f : Family S ℝ) (hf : ∀ p ∈ Z, f.val p = 0) :
        ∀ p ∈ Z, (a • f.fluct).val p = 0 := by
      intro p hp
      change a • f.fluct.val p = 0
      rw [f.fluct_zero_at (hf p hp), smul_zero]
    exact hzero Z hZ hZS (hz _ _ hbZ) (hz _ _ hdZ) (hz _ _ hcZ)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
public def xCoefficient (dx : Fin 2) (U : ℕ → VectorExpression) (i : ℕ) : VectorExpression :=
  ((U (i - 1)).slow dx).add (U i).angle
public def yCoefficient (dy : Fin 2) (U : ℕ → VectorExpression) (i : ℕ) : VectorExpression :=
  (U (i - 1)).slow dy
public def xxQuadratic (dx : Fin 2) (U : ℕ → VectorExpression) (r : ℕ) : Expression :=
  Expression.sumFinset (Finset.Ico 1 r) (fun i =>
    (xCoefficient dx U i).dot (xCoefficient dx U (r - i)))
public def xyQuadratic (dx dy : Fin 2) (U : ℕ → VectorExpression) (r : ℕ) : Expression :=
  Expression.sumFinset (Finset.Ico 1 r) (fun i =>
    (xCoefficient dx U i).dot (yCoefficient dy U (r - i)))
public def yyQuadratic (dy : Fin 2) (U : ℕ → VectorExpression) (r : ℕ) : Expression :=
  Expression.sumFinset (Finset.Ico 1 r) (fun i =>
    (yCoefficient dy U i).dot (yCoefficient dy U (r - i)))
lemma order_xCoefficient {U : ℕ → VectorExpression} {r i : ℕ}
    (hi : 1 ≤ i) (hir : i < r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2) (dx : Fin 2) (a : Fin 4) :
    (xCoefficient dx U i a).order ≤ 2 * i + 2 := by
  have hp := Expression.order_slow_le dx (U (i - 1) a)
  have hprev := hU (i - 1) (by omega) a
  have hcur := hU i hir a
  change max ((U (i - 1) a).slow dx).order ((U i a).angle).order ≤ _
  rw [Expression.order_angle]
  omega
lemma order_yCoefficient {U : ℕ → VectorExpression} {r i : ℕ}
    (hi : 1 ≤ i) (hir : i ≤ r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2) (dy : Fin 2) (a : Fin 4) :
    (yCoefficient dy U i a).order ≤ 2 * i + 1 := by
  have hp := Expression.order_slow_le dy (U (i - 1) a)
  have hprev := hU (i - 1) (by omega) a
  exact hp.trans (by omega)
lemma order_xxQuadratic {U : ℕ → VectorExpression} {r : ℕ} (hr : 1 ≤ r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2) (dx : Fin 2) :
    (xxQuadratic dx U r).order ≤ 2 * r := by
  apply Expression.order_sumFinset_le _ _ _ (by omega)
  intro i hi
  obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
  apply VectorExpression.order_dot_le (by omega)
  · intro a
    exact (order_xCoefficient hi hir hU dx a).trans (by omega)
  · intro a
    exact (order_xCoefficient (by omega) (by omega) hU dx a).trans (by omega)
lemma order_xyQuadratic {U : ℕ → VectorExpression} {r : ℕ} (hr : 1 ≤ r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2) (dx dy : Fin 2) :
    (xyQuadratic dx dy U r).order ≤ 2 * r := by
  apply Expression.order_sumFinset_le _ _ _ (by omega)
  intro i hi
  obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
  apply VectorExpression.order_dot_le (by omega)
  · intro a
    exact (order_xCoefficient hi hir hU dx a).trans (by omega)
  · intro a
    exact (order_yCoefficient (by omega) (by omega) hU dy a).trans (by omega)
lemma order_yyQuadratic {U : ℕ → VectorExpression} {r : ℕ} (hr : 1 ≤ r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2) (dy : Fin 2) :
    (yyQuadratic dy U (r + 1)).order ≤ 2 * r + 1 := by
  apply Expression.order_sumFinset_le _ _ _ (by omega)
  intro i hi
  obtain ⟨hi, hir⟩ := Finset.mem_Ico.mp hi
  apply VectorExpression.order_dot_le (by omega)
  · intro a
    exact (order_yCoefficient hi (by omega) hU dy a).trans (by omega)
  · intro a
    exact (order_yCoefficient (by omega) (by omega) hU dy a).trans (by omega)
lemma represents_xCoefficient {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {U : ℕ → VectorExpression} {W : ℕ → LocalPeriodicExpansion.Family S R4}
    (hUs : ∀ j, (U j).SmoothCoeffs O)
    (hU : ∀ j, VectorExpression.Represents G (U j) (W j)) (dx : Fin 2) (i : ℕ) :
    VectorExpression.Represents G (xCoefficient dx U i)
      (LocalPeriodicExpansion.xCoefficient (coordinateVector dx) W i) :=
  VectorExpression.represents_add
    (VectorExpression.represents_slow hO hG hQ (hUs _) (hU _) dx)
    (VectorExpression.represents_angle hO hQ (hUs _) (hU _))
lemma represents_yCoefficient {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {U : ℕ → VectorExpression} {W : ℕ → LocalPeriodicExpansion.Family S R4}
    (hUs : ∀ j, (U j).SmoothCoeffs O)
    (hU : ∀ j, VectorExpression.Represents G (U j) (W j)) (dy : Fin 2) (i : ℕ) :
    VectorExpression.Represents G (yCoefficient dy U i)
      (LocalPeriodicExpansion.yCoefficient (coordinateVector dy) W i) :=
  VectorExpression.represents_slow hO hG hQ (hUs _) (hU _) dy
lemma represents_xxQuadratic {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {U : ℕ → VectorExpression} {W : ℕ → LocalPeriodicExpansion.Family S R4}
    (hUs : ∀ j, (U j).SmoothCoeffs O)
    (hU : ∀ j, VectorExpression.Represents G (U j) (W j)) (dx : Fin 2) (r : ℕ) :
    Expression.Represents G (xxQuadratic dx U r)
      (LocalPeriodicExpansion.xxQuadratic (coordinateVector dx) W r) := by
  apply Expression.represents_sumFinset
  intro i _
  exact Expression.represents_dot (represents_xCoefficient hO hG hQ hUs hU dx i)
    (represents_xCoefficient hO hG hQ hUs hU dx (r - i))
lemma represents_xyQuadratic {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {U : ℕ → VectorExpression} {W : ℕ → LocalPeriodicExpansion.Family S R4}
    (hUs : ∀ j, (U j).SmoothCoeffs O)
    (hU : ∀ j, VectorExpression.Represents G (U j) (W j)) (dx dy : Fin 2) (r : ℕ) :
    Expression.Represents G (xyQuadratic dx dy U r)
      (LocalPeriodicExpansion.xyQuadratic (coordinateVector dx) (coordinateVector dy) W r) := by
  apply Expression.represents_sumFinset
  intro i _
  exact Expression.represents_dot (represents_xCoefficient hO hG hQ hUs hU dx i)
    (represents_yCoefficient hO hG hQ hUs hU dy (r - i))
lemma represents_yyQuadratic {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {U : ℕ → VectorExpression} {W : ℕ → LocalPeriodicExpansion.Family S R4}
    (hUs : ∀ j, (U j).SmoothCoeffs O)
    (hU : ∀ j, VectorExpression.Represents G (U j) (W j)) (dy : Fin 2) (r : ℕ) :
    Expression.Represents G (yyQuadratic dy U r)
      (LocalPeriodicExpansion.yyQuadratic (coordinateVector dy) W r) := by
  apply Expression.represents_sumFinset
  intro i _
  exact Expression.represents_dot (represents_yCoefficient hO hG hQ hUs hU dy i)
    (represents_yCoefficient hO hG hQ hUs hU dy (r - i))
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
public def mixedForcing (X Y : VectorExpression) (dx dy : Fin 2) (U : ℕ → VectorExpression)
    (r : ℕ) : Expression :=
  .add (.add (X.dot (yCoefficient dy U r)) (Y.dot ((U (r - 1)).slow dx)))
    (xyQuadratic dx dy U r)
public def longitudinalForcing (X : VectorExpression) (dx : Fin 2) (U : ℕ → VectorExpression)
    (r : ℕ) : Expression :=
  .add (X.dot ((U (r - 1)).slow dx)) ((xxQuadratic dx U r).scale (1 / 2))
public def transverseForcing (dy : Fin 2) (U : ℕ → VectorExpression) (r : ℕ) : Expression :=
  yyQuadratic dy U (r + 1)
lemma smooth_xCoefficient {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) (dx : Fin 2) (i : ℕ) :
    (xCoefficient dx U i).SmoothCoeffs O := by
  intro a
  exact ⟨Expression.smoothCoeffs_slow hO dx (hU _ _),
    Expression.smoothCoeffs_angle hO (hU _ _)⟩
lemma smooth_yCoefficient {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) (dy : Fin 2) (i : ℕ) :
    (yCoefficient dy U i).SmoothCoeffs O := by
  intro a
  exact Expression.smoothCoeffs_slow hO dy (hU _ _)
lemma smooth_xxQuadratic {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) (dx : Fin 2) (r : ℕ) :
    (xxQuadratic dx U r).SmoothCoeffs O := by
  apply Expression.smoothCoeffs_sumFinset
  intro i _
  exact VectorExpression.smoothCoeffs_dot (smooth_xCoefficient hO hU dx i)
    (smooth_xCoefficient hO hU dx (r - i))
lemma smooth_xyQuadratic {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) (dx dy : Fin 2) (r : ℕ) :
    (xyQuadratic dx dy U r).SmoothCoeffs O := by
  apply Expression.smoothCoeffs_sumFinset
  intro i _
  exact VectorExpression.smoothCoeffs_dot (smooth_xCoefficient hO hU dx i)
    (smooth_yCoefficient hO hU dy (r - i))
lemma smooth_yyQuadratic {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) (dy : Fin 2) (r : ℕ) :
    (yyQuadratic dy U r).SmoothCoeffs O := by
  apply Expression.smoothCoeffs_sumFinset
  intro i _
  exact VectorExpression.smoothCoeffs_dot (smooth_yCoefficient hO hU dy i)
    (smooth_yCoefficient hO hU dy (r - i))
lemma smooth_mixedForcing {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) {X Y : VectorExpression}
    (hX : X.SmoothCoeffs O) (hY : Y.SmoothCoeffs O) (dx dy : Fin 2) (r : ℕ) :
    (mixedForcing X Y dx dy U r).SmoothCoeffs O :=
  ⟨⟨VectorExpression.smoothCoeffs_dot hX (smooth_yCoefficient hO hU dy r),
    VectorExpression.smoothCoeffs_dot hY (fun a => Expression.smoothCoeffs_slow hO dx (hU _ a))⟩,
    smooth_xyQuadratic hO hU dx dy r⟩
lemma smooth_longitudinalForcing {O : Set LowJet} (hO : IsOpen O) {U : ℕ → VectorExpression}
    (hU : ∀ j, (U j).SmoothCoeffs O) {X : VectorExpression}
    (hX : X.SmoothCoeffs O) (dx : Fin 2) (r : ℕ) :
    (longitudinalForcing X dx U r).SmoothCoeffs O :=
  ⟨VectorExpression.smoothCoeffs_dot hX (fun a => Expression.smoothCoeffs_slow hO dx (hU _ a)),
    Expression.smoothCoeffs_scale _ (smooth_xxQuadratic hO hU dx r)⟩
lemma forcing_orders {U : ℕ → VectorExpression} {r : ℕ} (hr : 1 ≤ r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2)
    {X Y : VectorExpression} (hX : ∀ a, (X a).order ≤ 2) (hY : ∀ a, (Y a).order ≤ 2)
    (dx dy : Fin 2) :
    (mixedForcing X Y dx dy U r).order ≤ 2 * r + 1 ∧
      (longitudinalForcing X dx U r).order ≤ 2 * r + 1 ∧
      (transverseForcing dy U r).order ≤ 2 * r + 1 := by
  have hprev : ∀ a, ((U (r - 1)).slow dx a).order ≤ 2 * r + 1 := by
    intro a
    have hd := Expression.order_slow_le dx (U (r - 1) a)
    have hp := hU (r - 1) (by omega) a
    exact hd.trans (by omega)
  have hXslow := VectorExpression.order_dot_le (by omega : 2 ≤ 2 * r + 1)
    (fun a => (hX a).trans (by omega)) hprev
  have hYslow := VectorExpression.order_dot_le (by omega : 2 ≤ 2 * r + 1)
    (fun a => (hY a).trans (by omega)) hprev
  have hXy := VectorExpression.order_dot_le (by omega : 2 ≤ 2 * r + 1)
    (fun a => (hX a).trans (by omega)) (order_yCoefficient hr (le_refl r) hU dy)
  have hxy := order_xyQuadratic hr hU dx dy
  have hxx := order_xxQuadratic hr hU dx
  have hyy := order_yyQuadratic hr hU dy
  refine ⟨?_, ?_, hyy⟩
  · change max (max _ _) _ ≤ _
    exact max_le (max_le hXy hYslow) (hxy.trans (by omega))
  · change max _ ((xxQuadratic dx U r).scale (1 / 2)).order ≤ _
    rw [Expression.order_scale]
    exact max_le hXslow (hxx.trans (by omega))
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
open Expression
public def longitudinal (X₀ : LowJet → R4) (V : LowJet → C(CovarianceCorrector.Period, R4)) :
    VectorExpression := fun a => .coeff (fun z => (X₀ z.1 + V z.1 (z.2 : CovarianceCorrector.Period)) a)
public def transverse (Y : LowJet → R4) : VectorExpression := fun a => .coeff (fun z => Y z.1 a)
public def initial (V : LowJet → C(CovarianceCorrector.Period, R4)) : VectorExpression := fun a =>
  (Expression.coeff (fun z => V z.1 (z.2 : CovarianceCorrector.Period) a)).fluct.primitive
public def step (Y C X₀ : LowJet → R4) (V : LowJet → C(CovarianceCorrector.Period, R4))
    (q : LowJet → ℝ) (dx dy : Fin 2) (U : ℕ → VectorExpression) (r : ℕ) : VectorExpression :=
  fun a => fullComponent Y C X₀ V q (EuclideanSpace.proj a) dy
    ((mixedForcing (longitudinal X₀ V) (transverse Y) dx dy U r).fluct.scale (-1))
    ((transverseForcing dy U r).fluct.scale (-1 / 2))
    ((longitudinalForcing (longitudinal X₀ V) dx U r).fluct.scale (-1))
public def coefficients (Y C X₀ : LowJet → R4) (V : LowJet → C(CovarianceCorrector.Period, R4))
    (q : LowJet → ℝ) (dx dy : Fin 2) : ℕ → ℕ → VectorExpression
  | 0 => fun _ => initial V
  | n + 1 => Function.update (coefficients Y C X₀ V q dx dy n) (n + 1)
      (step Y C X₀ V q dx dy (coefficients Y C X₀ V q dx dy n) (n + 1))
lemma order_step {Y C X₀ : LowJet → R4} {V : LowJet → C(CovarianceCorrector.Period, R4)}
    {q : LowJet → ℝ} {dx dy : Fin 2} {U : ℕ → VectorExpression} {r : ℕ} (hr : 1 ≤ r)
    (hU : ∀ j < r, ∀ a, (U j a).order ≤ 2 * j + 2) (a : Fin 4) :
    (step Y C X₀ V q dx dy U r a).order ≤ 2 * r + 2 := by
  have hs := forcing_orders hr hU
    (X := longitudinal X₀ V) (Y := transverse Y) (fun _ => le_refl 2) (fun _ => le_refl 2) dx dy
  let h := (mixedForcing (longitudinal X₀ V) (transverse Y) dx dy U r).fluct.scale (-1)
  let j := (transverseForcing dy U r).fluct.scale (-1 / 2)
  let e := (longitudinalForcing (longitudinal X₀ V) dx U r).fluct.scale (-1)
  have hh : h.order ≤ 2 * r + 1 := by simpa only [h, order_scale, order_fluct] using hs.1
  have hj : j.order ≤ 2 * r + 1 := by simpa only [j, order_scale, order_fluct] using hs.2.2
  have he : e.order ≤ 2 * r + 1 := by simpa only [e, order_scale, order_fluct] using hs.2.1
  have hb := fullComponent_bounds Y C X₀ V q (EuclideanSpace.proj a) dy h j e
    (2 * r + 1) (max h.loss (max j.loss e.loss)) (by omega) hh hj he
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  exact hb.1
theorem coefficients_order (Y C X₀ : LowJet → R4)
    (V : LowJet → C(CovarianceCorrector.Period, R4)) (q : LowJet → ℝ)
    (dx dy : Fin 2) (n i : ℕ) (a : Fin 4) :
    (coefficients Y C X₀ V q dx dy n i a).order ≤ 2 * i + 2 := by
  induction n generalizing i a with
  | zero =>
    change ((Expression.coeff _).fluct.primitive).order ≤ _
    simp only [order_primitive, order_fluct, order]
    omega
  | succ n ih =>
    by_cases hi : i = n + 1
    · subst i
      rw [coefficients, Function.update_self]
      exact order_step (by omega) (fun j _ a => ih j a) a
    · rw [coefficients, Function.update_of_ne hi]
      exact ih i a
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
open CovarianceCorrector
lemma smooth_longitudinal {O : Set LowJet} {X₀ : LowJet → R4} {V : LowJet → C(Period, R4)}
    (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ)) :
    (longitudinal X₀ V).SmoothCoeffs O := by
  intro a
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj a
  exact L.contDiff.comp_contDiffOn
    ((hX.comp contDiffOn_fst (fun _ hz => hz.1)).add hV)
lemma smooth_transverse {O : Set LowJet} {Y : LowJet → R4} (hY : ContDiffOn ℝ ∞ Y O) :
    (transverse Y).SmoothCoeffs O := by
  intro a
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hi : ContDiffOn ℝ ∞ (fun Q => Y Q a) O :=
    L.contDiff.comp_contDiffOn hY
  exact hi.comp contDiffOn_fst (fun _ hz => hz.1)
lemma smooth_initial {O : Set LowJet} (hO : IsOpen O) {V : LowJet → C(Period, R4)}
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ)) :
    (initial V).SmoothCoeffs O := by
  intro a
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hc : (Expression.coeff (fun z => V z.1 (z.2 : Period) a)).SmoothCoeffs O :=
    L.contDiff.comp_contDiffOn hV
  exact Expression.smoothCoeffs_primitive hO (Expression.smoothCoeffs_fluct hO hc)
lemma smooth_step {O : Set LowJet} (hO : IsOpen O)
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    {U : ℕ → VectorExpression} (hU : ∀ j, (U j).SmoothCoeffs O) (dx dy : Fin 2) (r : ℕ) :
    (step Y C X₀ V q dx dy U r).SmoothCoeffs O := by
  intro a
  apply Expression.smoothCoeffs_fullComponent hO hY hC hX hV hd hq hqp hcircle (EuclideanSpace.proj a) dy
  · exact Expression.smoothCoeffs_scale _ (Expression.smoothCoeffs_fluct hO
      (smooth_mixedForcing hO hU (smooth_longitudinal hX hV) (smooth_transverse hY) dx dy r))
  · exact Expression.smoothCoeffs_scale _ (Expression.smoothCoeffs_fluct hO (smooth_yyQuadratic hO hU dy (r + 1)))
  · exact Expression.smoothCoeffs_scale _ (Expression.smoothCoeffs_fluct hO
      (smooth_longitudinalForcing hO hU (smooth_longitudinal hX hV) dx r))
theorem coefficients_smooth {O : Set LowJet} (hO : IsOpen O)
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    (dx dy : Fin 2) (n i : ℕ) :
    (coefficients Y C X₀ V q dx dy n i).SmoothCoeffs O := by
  induction n generalizing i with
  | zero => exact smooth_initial hO hV
  | succ n ih =>
    by_cases hi : i = n + 1
    · subst i
      rw [coefficients, Function.update_self]
      exact smooth_step hO hY hC hX hV hd hq hqp hcircle ih dx dy (n + 1)
    · rw [coefficients, Function.update_of_ne hi]
      exact ih i
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open LocalPeriodicExpansion CovarianceCorrector
namespace VectorExpression
public def sub (R T : VectorExpression) : VectorExpression := fun i => (R i).sub (T i)
lemma represents_sub {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {R T : VectorExpression} {U W : Family S R4} (hR : Represents G R U)
    (hT : Represents G T W) : Represents G (R.sub T) (U - W) := by
  intro i p hp t
  simp only [sub, Expression.eval_sub, hR i p hp t, hT i p hp t, Family.sub_apply]
  rfl
end VectorExpression
namespace MetricPolynomial
public def velocity (V : LowJet → C(Period, R4)) : VectorExpression :=
  fun a => .coeff (fun z => V z.1 (z.2 : Period) a)
lemma represents_longitudinal {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {v : Base} (g : Geometry (E := R4) S v) (X₀ : LowJet → R4) (V : LowJet → C(Period, R4))
    (hX : ∀ p ∈ S, g.X₀ p = X₀ (lowJet G p)) (hV : ∀ p ∈ S, g.V.val p = V (lowJet G p)) :
    VectorExpression.Represents G (longitudinal X₀ V) g.longitudinal := by
  intro i p hp t
  change (X₀ (lowJet G p) + V (lowJet G p) (t : Period)) i = _
  rw [Geometry.longitudinal, Family.add_apply, Family.constant_apply _ _ hp,
    hX p hp, hV p hp]
lemma represents_transverse {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {v : Base} (g : Geometry (E := R4) S v) (Y : LowJet → R4)
    (hY : ∀ p ∈ S, g.Y p = Y (lowJet G p)) :
    VectorExpression.Represents G (transverse Y) g.transverse := by
  intro i p hp t
  change Y (lowJet G p) i = _
  rw [Geometry.transverse, Family.constant_apply _ _ hp, hY p hp]
lemma represents_velocity {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {v : Base} (g : Geometry (E := R4) S v) (V : LowJet → C(Period, R4))
    (hV : ∀ p ∈ S, g.V.val p = V (lowJet G p)) :
    VectorExpression.Represents G (velocity V) g.V := by
  intro i p hp t
  change V (lowJet G p) (t : Period) i = _
  rw [hV p hp]
lemma smooth_velocity {O : Set LowJet} {V : LowJet → C(Period, R4)}
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ)) :
    (velocity V).SmoothCoeffs O := by
  intro a
  let L : R4 →L[ℝ] ℝ := EuclideanSpace.proj a
  exact L.contDiff.comp_contDiffOn hV
lemma represents_initial {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hQ : Set.MapsTo (lowJet G) S O) {v : Base}
    (g : Geometry (E := R4) S v) {V : LowJet → C(Period, R4)}
    (hVs : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hV : ∀ p ∈ S, g.V.val p = V (lowJet G p)) :
    VectorExpression.Represents G (initial V) g.initial := by
  have hs := smooth_velocity hVs
  have hv := represents_velocity g V hV
  have hm := VectorExpression.represents_mean hO hQ hs hv
  have hc := VectorExpression.represents_sub hv hm
  have hcs : ((velocity V).sub (velocity V).mean).SmoothCoeffs O := by
    intro a
    exact Expression.smoothCoeffs_fluct hO (hs a)
  exact VectorExpression.represents_primitive hO hQ hcs hc (fun p _ => g.V.centered_mean_zero p)
end MetricPolynomial
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
open LocalPeriodicExpansion
lemma represents_mixedForcing {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {R : ℕ → VectorExpression} {U : ℕ → Family S R4}
    (hRs : ∀ i, (R i).SmoothCoeffs O) (hR : ∀ i, VectorExpression.Represents G (R i) (U i))
    {X Y : VectorExpression} {Xf Yf : Family S R4}
    (hX : VectorExpression.Represents G X Xf) (hY : VectorExpression.Represents G Y Yf)
    (dx dy : Fin 2) (r : ℕ) :
    Expression.Represents G (mixedForcing X Y dx dy R r)
      (Xf.inner (LocalPeriodicExpansion.yCoefficient (coordinateVector dy) U r) +
        Yf.inner ((U (r - 1)).slow (coordinateVector dx)) +
        LocalPeriodicExpansion.xyQuadratic (coordinateVector dx) (coordinateVector dy) U r) :=
  Expression.represents_add (Expression.represents_add
    (Expression.represents_dot hX (represents_yCoefficient hO hG hQ hRs hR dy r))
    (Expression.represents_dot hY (VectorExpression.represents_slow hO hG hQ (hRs _) (hR _) dx)))
    (represents_xyQuadratic hO hG hQ hRs hR dx dy r)
lemma represents_longitudinalForcing {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {R : ℕ → VectorExpression} {U : ℕ → Family S R4}
    (hRs : ∀ i, (R i).SmoothCoeffs O) (hR : ∀ i, VectorExpression.Represents G (R i) (U i))
    {X : VectorExpression} {Xf : Family S R4}
    (hX : VectorExpression.Represents G X Xf) (dx : Fin 2) (r : ℕ) :
    Expression.Represents G (longitudinalForcing X dx R r)
      (Xf.inner ((U (r - 1)).slow (coordinateVector dx)) +
        (1 / 2 : ℝ) • LocalPeriodicExpansion.xxQuadratic (coordinateVector dx) U r) :=
  Expression.represents_add
    (Expression.represents_dot hX (VectorExpression.represents_slow hO hG hQ (hRs _) (hR _) dx))
    (Expression.represents_scale (represents_xxQuadratic hO hG hQ hRs hR dx r) (1 / 2))
lemma represents_transverseForcing {S : TopologicalSpace.Opens Base} {O : Set LowJet} (hO : IsOpen O)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {R : ℕ → VectorExpression} {U : ℕ → Family S R4}
    (hRs : ∀ i, (R i).SmoothCoeffs O) (hR : ∀ i, VectorExpression.Represents G (R i) (U i))
    (dy : Fin 2) (r : ℕ) :
    Expression.Represents G (transverseForcing dy R r)
      (LocalPeriodicExpansion.yyQuadratic (coordinateVector dy) U (r + 1)) :=
  represents_yyQuadratic hO hG hQ hRs hR dy (r + 1)
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open CovarianceCorrector LocalPeriodicExpansion
theorem polynomial_advance {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) (v : Fin 2) (g : Geometry (E := R4) S (coordinateVector v))
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (hYg : ∀ p ∈ S, g.Y p = Y (lowJet G p))
    (hCg : ∀ p ∈ S, g.C p = C (lowJet G p))
    (hXg : ∀ p ∈ S, g.X₀ p = X₀ (lowJet G p))
    (hVg : ∀ p ∈ S, g.V.val p = V (lowJet G p))
    (hqg : ∀ p ∈ S, g.q p = q (lowJet G p))
    (dxIndex : Fin 2) (U : ℕ → Family S R4) (R : ℕ → VectorExpression) (r : ℕ) (hr : 0 < r)
    (hU : ∀ i p, p ∈ S → average ((U i).val p) = 0)
    (hRs : ∀ i, (R i).SmoothCoeffs O)
    (hR : ∀ i, VectorExpression.Represents G (R i) (U i)) :
    ∃ W : ℕ → Family S R4,
      (∀ i < r, W i = U i) ∧ (∀ i p, p ∈ S → average ((W i).val p) = 0) ∧
      (g.xxCoefficient (coordinateVector dxIndex) W r).fluct = 0 ∧
      (g.xyCoefficient (coordinateVector dxIndex) W r).fluct = 0 ∧
      (g.yyCoefficient W (r + 1)).fluct = 0 ∧
      (∀ Z : Set Base, IsOpen Z → Z ⊆ S → (∀ i p, p ∈ Z → (U i).val p = 0) →
        ∀ i p, p ∈ Z → (W i).val p = 0) ∧
      (∀ i, VectorExpression.Represents G
        (Function.update R r (MetricPolynomial.step Y C X₀ V q dxIndex v R r) i) (W i)) := by
  let dx : Base := coordinateVector dxIndex
  let dy : Base := coordinateVector v
  let b := g.longitudinal.inner (yCoefficient dy U r) +
    g.transverse.inner ((U (r - 1)).slow dx) + xyQuadratic dx dy U r
  let c := g.longitudinal.inner ((U (r - 1)).slow dx) +
    (1 / 2 : ℝ) • xxQuadratic dx U r
  let d := yyQuadratic dy U (r + 1)
  let pb := MetricPolynomial.mixedForcing (MetricPolynomial.longitudinal X₀ V)
    (MetricPolynomial.transverse Y) dxIndex v R r
  let pc := MetricPolynomial.longitudinalForcing (MetricPolynomial.longitudinal X₀ V) dxIndex R r
  let pd := MetricPolynomial.transverseForcing v R r
  have hlong := MetricPolynomial.represents_longitudinal g X₀ V hXg hVg
  have htrans := MetricPolynomial.represents_transverse g Y hYg
  have hpbr : Expression.Represents G pb b :=
    MetricPolynomial.represents_mixedForcing hO hG hQ hRs hR hlong htrans dxIndex v r
  have hpcr : Expression.Represents G pc c :=
    MetricPolynomial.represents_longitudinalForcing hO hG hQ hRs hR hlong dxIndex r
  have hpdr : Expression.Represents G pd d :=
    MetricPolynomial.represents_transverseForcing hO hG hQ hRs hR v r
  have hpbs : pb.SmoothCoeffs O := MetricPolynomial.smooth_mixedForcing hO hRs
    (MetricPolynomial.smooth_longitudinal hX hV) (MetricPolynomial.smooth_transverse hY) dxIndex v r
  have hpcs : pc.SmoothCoeffs O := MetricPolynomial.smooth_longitudinalForcing hO hRs
    (MetricPolynomial.smooth_longitudinal hX hV) dxIndex r
  have hpds : pd.SmoothCoeffs O := MetricPolynomial.smooth_yyQuadratic hO hRs v (r + 1)
  obtain ⟨u, hu0, hb, hc, hd', hzero, hurep⟩ := exists_polynomial_cancellation hO v g
    hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg
    hpbs hpcs hpds b c d hpbr hpcr hpdr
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
  refine ⟨W, hlow, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    by_cases hi : i = r
    · subst i
      rw [hcur]
      exact hu0 p hp
    · rw [show W i = U i from Function.update_of_ne hi u U]
      exact hU i p hp
  · have he : g.xxCoefficient dx W r =
        (2 : ℝ) • (g.longitudinal.inner u.angle + c) := by
      unfold Geometry.xxCoefficient c
      rw [hA, hxx, Family.inner_add_right]
      module
    rw [he, Family.fluct_smul, hc, smul_zero]
  · have he : g.xyCoefficient dx W r = g.transverse.inner u.angle + b := by
      unfold Geometry.xyCoefficient b
      rw [hA, hB, hxy, Family.inner_add_right]
      abel
    rw [he, hb]
  · change ((2 : ℝ) • g.transverse.inner (yCoefficient dy W (r + 1)) +
      yyQuadratic dy W (r + 1)).fluct = 0
    rw [hB', hyy]
    exact hd'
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
  · intro i
    by_cases hi : i = r
    · subst i
      rw [Function.update_self, hcur]
      exact hurep
    · rw [Function.update_of_ne hi, show W i = U i from Function.update_of_ne hi u U]
      exact hR i
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open CovarianceCorrector LocalPeriodicExpansion
theorem exists_polynomial_coefficients {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) (v : Fin 2) (g : Geometry (E := R4) S (coordinateVector v))
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hd : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    (hYg : ∀ p ∈ S, g.Y p = Y (lowJet G p))
    (hCg : ∀ p ∈ S, g.C p = C (lowJet G p))
    (hXg : ∀ p ∈ S, g.X₀ p = X₀ (lowJet G p))
    (hVg : ∀ p ∈ S, g.V.val p = V (lowJet G p))
    (hqg : ∀ p ∈ S, g.q p = q (lowJet G p))
    (dxIndex : Fin 2) (n : ℕ) :
    ∃ U : ℕ → Family S R4,
      U 0 = g.initial ∧ (∀ i p, p ∈ S → average ((U i).val p) = 0) ∧
      (g.yyCoefficient U 1).fluct = 0 ∧
      (∀ Z : Set Base, IsOpen Z → Z ⊆ S → (∀ p ∈ Z, g.initial.val p = 0) →
        ∀ i p, p ∈ Z → (U i).val p = 0) ∧
      (∀ r, 1 ≤ r → r ≤ n →
        (g.xxCoefficient (coordinateVector dxIndex) U r).fluct = 0 ∧
        (g.xyCoefficient (coordinateVector dxIndex) U r).fluct = 0 ∧
        (g.yyCoefficient U (r + 1)).fluct = 0) ∧
      (∀ i, VectorExpression.Represents G
        (MetricPolynomial.coefficients Y C X₀ V q dxIndex v n i) (U i)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => g.initial, rfl, fun _ _ hp => g.initial_mean_zero hp, ?_, ?_, ?_, ?_⟩
    · have hz : g.yyCoefficient (fun _ => g.initial) 1 = 0 := by
        simp only [Geometry.yyCoefficient, yCoefficient, yyQuadratic,
          Finset.Ico_self, Finset.sum_empty, g.initial_transverse_derivative, smul_zero, add_zero]
      rw [hz]
      apply Family.ext; intro p hp t
      simp only [Family.fluct_apply, CovarianceCorrector.fluctuation, Family.zero_apply]
      change (0 : ℝ) - average (fun _ => (0 : ℝ)) = 0
      rw [average_const, sub_self]
    · intro Z hZ hZS hz i p hp
      exact hz p hp
    · intro r hr hn
      omega
    · intro i
      exact MetricPolynomial.represents_initial hO hQ g hV hVg
  | succ n ih =>
    obtain ⟨U, hinit, hU, hy₁, hsupport, hcoeff, hrep⟩ := ih
    have hRs := MetricPolynomial.coefficients_smooth hO hY hC hX hV hd hq hqp hcircle dxIndex v n
    obtain ⟨W, hlow, hW, hxx, hxy, hyy, hzero, hWrep⟩ := polynomial_advance hO v g
      hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg
      dxIndex U (MetricPolynomial.coefficients Y C X₀ V q dxIndex v n) (n + 1) (by omega) hU hRs hrep
    refine ⟨W, (hlow 0 (by omega)).trans hinit, hW, ?_, ?_, ?_, ?_⟩
    · rw [g.yyCoefficient_congr (U := W) (W := U) (by omega : 0 < 1)
        (fun i hi => hlow i (by omega))]
      exact hy₁
    · intro Z hZ hZS hz
      exact hzero Z hZ hZS (hsupport Z hZ hZS hz)
    · intro r hr hn
      by_cases heq : r = n + 1
      · subst r
        exact ⟨hxx, hxy, hyy⟩
      · have hrn : r ≤ n := by omega
        obtain ⟨hx, hxy', hy⟩ := hcoeff r hr hrn
        rw [g.xxCoefficient_congr (fun i hi => hlow i (by omega)),
          g.xyCoefficient_congr (fun i hi => hlow i (by omega)),
          g.yyCoefficient_congr (by omega) (fun i hi => hlow i (by omega))]
        exact ⟨hx, hxy', hy⟩
    · exact hWrep
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma weighted_pair {U : Set Base} (hU : IsOpen U)
    {Q : Base → LowJet} {t : Base → ℝ} (hQ : ContDiffOn ℝ ∞ Q U)
    (ht : ContDiffOn ℝ ∞ t U) {s B P : ℝ} {m : ℕ} (hs : 0 < s)
    (hb : WeightedBound U s m B Q) (hp : WeightedBound U s m P t) :
    WeightedBound U s m (B + P) (fun p => (Q p, t p)) := by
  have hleft := hb.linear hU.uniqueDiffOn hs.le hQ (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hright := hp.linear hU.uniqueDiffOn hs.le ht (ContinuousLinearMap.inr ℝ LowJet ℝ)
  simp only [ContinuousLinearMap.norm_inl, ContinuousLinearMap.norm_inr, one_mul,
    Function.comp_def, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at hleft hright
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using
    hleft.add hU.uniqueDiffOn hs.le (hQ.prodMk contDiffOn_const)
      (contDiffOn_const.prodMk ht) hright
namespace Expression
lemma phase_smooth {O : Set LowJet} {U : Set Base} {G : Base → Space} {t : Base → ℝ}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (ht : ContDiffOn ℝ ∞ t U) {e : Expression} (he : e.SmoothCoeffs O) :
    ContDiffOn ℝ ∞ (fun p => e.eval G (p, t p)) U :=
  (eval_smooth hG hQ he).comp (contDiffOn_id.prodMk ht)
    (fun _ hp => ⟨hp, Set.mem_univ _⟩)
theorem compact_phase_bound {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ)
    (B P : ℝ) (hB : 1 ≤ B) (hP : 1 ≤ P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (U : Set Base), IsOpen U →
      ∀ (G : Base → Space) (t : Base → ℝ) (s τ : ℝ),
      0 < τ → τ ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      ContDiffOn ℝ ∞ t U → Set.MapsTo (lowJet G) U K →
      Set.MapsTo t U (Set.Icc (-1) 2) →
      WeightedBound U s (m + e.order) B (lowJet G) →
      WeightedBound U τ m P t →
      WeightedBound U τ m (D / s ^ e.loss) (fun p => e.eval G (p, t p)) := by
  induction e with
  | coeff c =>
    have hcompact : IsCompact (K ×ˢ Set.Icc (-1 : ℝ) 2) := hK.prod isCompact_Icc
    have hsub : K ×ˢ Set.Icc (-1 : ℝ) 2 ⊆ O ×ˢ Set.univ :=
      fun _ hz => ⟨hKO hz.1, Set.mem_univ _⟩
    obtain ⟨D, hD, hd⟩ := compact_coefficient_bound
      (hO.prod isOpen_univ).uniqueDiffOn hcompact hsub he m
    refine ⟨(m.factorial : ℝ) * D * (B + P) ^ m, by positivity, ?_⟩
    intro U hU G t s τ hτ hτs _ hG ht hGK htk hb hp
    have hb' := (hb.mono_order (by simp [order] : m ≤ m + (Expression.coeff c).order)).shrink_scale hτ.le hτs
    have hpq := weighted_pair hU (lowJet_smooth hG).contDiffOn ht hτ hb' hp
    have hh := hpq.comp hU.uniqueDiffOn (hO.prod isOpen_univ).uniqueDiffOn
      hτ (by linarith : 1 ≤ B + P) (zero_le_one.trans hD)
      ((lowJet_smooth hG).contDiffOn.prodMk ht) he
      (fun x hx => ⟨hKO (hGK hx), Set.mem_univ _⟩)
      (fun j hj x hx => hd j hj _ ⟨hGK hx, htk hx⟩)
    simpa only [loss, pow_zero, div_one, eval, Function.comp_def] using hh
  | atom w a e ih =>
    obtain ⟨D, hD, hd⟩ := ih he
    refine ⟨2 ^ m * B * D, by positivity, ?_⟩
    intro U hU G t s τ hτ hτs hs1 hG ht hGK htk hb hp
    have hs : 0 < s := hτ.trans_le hτs
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hx => hKO (hGK hx)
    have hj := (weighted_actual_jet hU hG hs (zero_le_one.trans hB) m w a
      (hb.mono_order (by simp only [order]; omega))).shrink_scale hτ.le hτs
    have hb' := hd U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.mono_order (by simp only [order]; omega)) hp
    have hh := hj.mul_real hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
      (jet_smooth hG w a).contDiffOn (phase_smooth hG hQ ht (e := e) he) hb'
    convert hh using 1 <;> first | rfl | simp only [loss, pow_add]; ring
  | add e f ihe ihf =>
    obtain ⟨D, hD, hd⟩ := ihe he.1
    obtain ⟨C, hC, hc⟩ := ihf he.2
    refine ⟨D + C, add_nonneg hD hC, ?_⟩
    intro U hU G t s τ hτ hτs hs1 hG ht hGK htk hb hp
    have hs : 0 < s := hτ.trans_le hτs
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hx => hKO (hGK hx)
    have hd' := hd U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.mono_order (by simp only [order]; omega)) hp
    have hc' := hc U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.mono_order (by simp only [order]; omega)) hp
    have hd'' : WeightedBound U τ m (D / s ^ max e.loss f.loss) (fun p => e.eval G (p, t p)) :=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'' : WeightedBound U τ m (C / s ^ max e.loss f.loss) (fun p => f.eval G (p, t p)) :=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss, add_div, eval] using hd''.add hU.uniqueDiffOn hτ.le
      (phase_smooth hG hQ ht (e := e) he.1) (phase_smooth hG hQ ht (e := f) he.2) hc''
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff Topology
namespace ClosedSurfaceR4.WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WeightedBound.restrict_open_domain {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {s C : ℝ} {m : ℕ} {f : E → F}
    (hb : WeightedBound U s m C f) : WeightedBound V s m C f := by
  intro j hj p hp
  rw [iteratedFDerivWithin_of_isOpen j hV hp]
  have h := hb j hj p (hVU hp)
  rwa [iteratedFDerivWithin_of_isOpen j hU (hVU hp)] at h
lemma weighted_shifted_phase {U : Set E} (hU : IsOpen U) (ℓ : E →L[ℝ] ℝ)
    (c : ℝ) {z P : ℝ} (hz : 0 < z) (hP : 2 ≤ P) (hℓ : ‖ℓ‖ ≤ P)
    (ht : Set.MapsTo (fun p => ℓ p / z - c) U (Set.Icc (-1) 2)) (m : ℕ) :
    WeightedBound U z m P (fun p => ℓ p / z - c) := by
  intro j _ p hp
  rw [iteratedFDerivWithin_of_isOpen j hU hp]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [(ht hp).1], (ht hp).2⟩).trans hP
  | succ n =>
    have hd : fderiv ℝ (fun p => ℓ p / z - c) = fun _ => z⁻¹ • ℓ := by
      funext q
      simp only [fderiv_sub_const]
      have he : (fun p => ℓ p / z) = ⇑(z⁻¹ • ℓ) := by
        funext x
        simp [div_eq_mul_inv, mul_comm]
      rw [he, ContinuousLinearMap.fderiv]
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, pow_one]
      calc
        z * ‖z⁻¹ • ℓ‖ = ‖ℓ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz]
          field_simp
        _ ≤ P := hℓ
    | succ n => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, mul_zero]; linarith
end ClosedSurfaceR4.WeightedEstimates
namespace ClosedSurfaceR4.JetPolynomial.Expression
open WeightedEstimates CovarianceCorrector
theorem compact_periodic_fast_bound {S : Set Base} (hS : IsOpen S) {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O)
    (ℓ : Base →L[ℝ] ℝ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s z : ℝ),
      0 < z → z ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      Set.MapsTo (lowJet G) S K →
      WeightedBound S s (m + e.order) B (lowJet G) →
      ∀ (H : Base → Period → ℝ),
        (∀ p ∈ S, ∀ t : ℝ, e.eval G (p, t) = H p (t : Period)) →
        WeightedBound S z m (D / s ^ e.loss)
          (fun p => H p ((ℓ p / z : ℝ) : Period)) := by
  obtain ⟨D, hD, hd⟩ := Expression.compact_phase_bound hO hK hKO
    e he m B (2 + ‖ℓ‖) hB (by linarith [norm_nonneg ℓ])
  refine ⟨D, hD, ?_⟩
  intro G s z hz hzs hs1 hG hGK hb H hR j hj p hp
  let a : ℝ := AddCircle.equivIco 1 0 ((ℓ p / z : ℝ) : Period)
  have ha : a ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 ((ℓ p / z : ℝ) : Period)).property
  have hca : (a : Period) = ((ℓ p / z : ℝ) : Period) := AddCircle.coe_equivIco
  let c : ℝ := ℓ p / z - a
  let t : Base → ℝ := fun q => ℓ q / z - c
  have hcz : (c : Period) = 0 := by
    rw [show c = ℓ p / z - a from rfl, AddCircle.coe_sub, hca, sub_self]
  have hct (q : Base) : (t q : Period) = ((ℓ q / z : ℝ) : Period) := by
    rw [show t q = ℓ q / z - c from rfl, AddCircle.coe_sub, hcz, sub_zero]
  have ht : ContDiff ℝ ∞ t := (ℓ.contDiff.div_const z).sub contDiff_const
  let V : Set Base := (S : Set Base) ∩ t ⁻¹' Set.Ioo (-1) 2
  have hV : IsOpen V := hS.inter (isOpen_Ioo.preimage ht.continuous)
  have hVS : V ⊆ S := Set.inter_subset_left
  have hpV : p ∈ V := by
    refine ⟨hp, ?_⟩
    change -1 < ℓ p / z - (ℓ p / z - a) ∧ ℓ p / z - (ℓ p / z - a) < 2
    constructor <;> linarith [ha.1, ha.2]
  have htV : Set.MapsTo t V (Set.Icc (-1) 2) := fun _ hx => ⟨hx.2.1.le, hx.2.2.le⟩
  have hbt := weighted_shifted_phase hV ℓ c hz (by linarith [norm_nonneg ℓ])
    (by linarith : ‖ℓ‖ ≤ 2 + ‖ℓ‖) htV m
  have hh := hd V hV G t s z hz hzs hs1 hG ht.contDiffOn
    (fun _ hx => hGK (hVS hx)) htV (hb.restrict_open_domain hS hV hVS) hbt
  have heq : (fun q => e.eval G (q, t q)) =ᶠ[𝓝 p]
      (fun q => H q ((ℓ q / z : ℝ) : Period)) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    rw [hR q hq (t q), hct q]
  have hjet := (heq.iteratedFDeriv ℝ j).self_of_nhds
  have h := hh j hj p hpV
  rw [iteratedFDerivWithin_of_isOpen j hV hpV, hjet] at h
  rwa [iteratedFDerivWithin_of_isOpen j hS hp]
end ClosedSurfaceR4.JetPolynomial.Expression
namespace ClosedSurfaceR4.JetPolynomial.VectorExpression
open LocalPeriodicExpansion WeightedEstimates CovarianceCorrector
theorem compact_fast_bound {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (R : VectorExpression) (hRs : R.SmoothCoeffs O) (i : Fin 4)
    (ℓ : Base →L[ℝ] ℝ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s z : ℝ),
      0 < z → z ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      Set.MapsTo (lowJet G) S K →
      WeightedBound S s (m + (R i).order) B (lowJet G) →
      ∀ (U : Family S R4), Represents G R U →
        WeightedBound S z m (D / s ^ (R i).loss)
          (fun p => U.fastValue ℓ z p i) := by
  obtain ⟨D, hD, hd⟩ := Expression.compact_periodic_fast_bound S.isOpen hO hK hKO
    (R i) (hRs i) ℓ m B hB
  exact ⟨D, hD, fun G s z hz hzs hs1 hG hGK hb U hR =>
    hd G s z hz hzs hs1 hG hGK hb (fun p t => U.val p t i) (hR i)⟩
end ClosedSurfaceR4.JetPolynomial.VectorExpression
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.VectorExpression
open LocalPeriodicExpansion WeightedEstimates
theorem compact_finite_fast_bound {ι : Type*} [Fintype ι]
    {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (R : ι → VectorExpression) (hRs : ∀ a, (R a).SmoothCoeffs O)
    (N d : ℕ) (hN : ∀ a i, (R a i).order ≤ N) (hd : ∀ a i, (R a i).loss ≤ d)
    (ℓ : Base →L[ℝ] ℝ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s z : ℝ),
      0 < z → z ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      Set.MapsTo (lowJet G) S K → WeightedBound S s (m + N) B (lowJet G) →
      ∀ (U : ι → Family S R4), (∀ a, Represents G (R a) (U a)) → ∀ a,
        WeightedBound S z m (D / s ^ d) ((U a).fastValue ℓ z) := by
  classical
  have hex := fun a : ι × Fin 4 => compact_fast_bound (S := S) hO hK hKO (R a.1) (hRs a.1) a.2 ℓ m B hB
  choose C hC hc using hex
  let C₀ : ℝ := ∑ a : ι × Fin 4, C a
  let L : (Fin 4 → ℝ) →L[ℝ] R4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  refine ⟨‖L‖ * C₀, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun a _ => hC a), ?_⟩
  intro G s z hz hzs hs1 hG hGK hb U hrep a
  have hs : 0 < s := hz.trans_le hzs
  have hcoord (i : Fin 4) :
      WeightedBound S z m (C₀ / s ^ d) (fun p => (U a).fastValue ℓ z p i) := by
    have hi := hc (a, i) G s z hz hzs hs1 hG hGK
      (hb.mono_order (Nat.add_le_add_left (hN a i) m)) (U a) (hrep a)
    apply hi.mono_const
    calc
      C (a, i) / s ^ (R a i).loss ≤ C (a, i) / s ^ d :=
        div_le_div_of_nonneg_left (hC _) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (hd a i))
      _ ≤ C₀ / s ^ d := div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ (a, i))) (pow_nonneg hs.le _)
  have hsmooth (i : Fin 4) : ContDiffOn ℝ ∞ (fun p => (U a).fastValue ℓ z p i) S :=
    (show R4 →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp_contDiffOn ((U a).fastValue_smooth ℓ z)
  have hp := WeightedBound.pi S.isOpen.uniqueDiffOn hz
    (div_nonneg (Finset.sum_nonneg fun b _ => hC b) (pow_nonneg hs.le _)) hsmooth hcoord
  have hp' := hp.linear S.isOpen.uniqueDiffOn hz.le (contDiffOn_pi.mpr hsmooth) L
  have heq : (L ∘ fun p i => (U a).fastValue ℓ z p i) = (U a).fastValue ℓ z := by
    funext p
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm_apply_apply _
  rw [heq] at hp'
  convert hp' using 1
  ring
theorem compact_finite_ansatz_bound {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (R : ℕ → VectorExpression) (L N d : ℕ)
    (hRs : ∀ i < L, (R i).SmoothCoeffs O)
    (hN : ∀ i < L, ∀ a, (R i a).order ≤ N)
    (hd : ∀ i < L, ∀ a, (R i a).loss ≤ d)
    (ℓ : Base →L[ℝ] ℝ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s z : ℝ),
      0 < z → z ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      Set.MapsTo (lowJet G) S K → WeightedBound S s (m + N) B (lowJet G) →
      ∀ (F : Base → R4) (U : ℕ → Family S R4),
        (∀ i < L, Represents G (R i) (U i)) →
        WeightedBound S z m (D * z / s ^ d)
          (fun p => finiteAnsatz F U ℓ L z p - F p) := by
  obtain ⟨C, hC, hc⟩ := compact_finite_fast_bound hO hK hKO
    (fun i : Fin L => R i) (fun i => hRs i i.isLt) N d
    (fun i => hN i i.isLt) (fun i => hd i i.isLt) ℓ m B hB
  refine ⟨L * C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro G s z hz hzs hs1 hG hGK hb F U hrep
  have hs : 0 < s := hz.trans_le hzs
  have hz1 : z ≤ 1 := hzs.trans hs1
  have hbU : ∀ i < L, WeightedBound S z m (C / s ^ d) ((U i).fastValue ℓ z) := by
    intro i hi
    exact hc G s z hz hzs hs1 hG hGK hb (fun j : Fin L => U j)
      (fun j => hrep j j.isLt) ⟨i, hi⟩
  have hterm (i : ℕ) (hi : i ∈ Finset.range L) :
      WeightedBound S z m (z * (C / s ^ d))
        (fun p => z ^ (i + 1) • (U i).fastValue ℓ z p) := by
    have hh := (hbU i (Finset.mem_range.mp hi)).const_smul S.isOpen.uniqueDiffOn
      ((U i).fastValue_smooth ℓ z) (z ^ (i + 1))
    apply hh.mono_const
    rw [abs_of_nonneg (pow_nonneg hz.le _)]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hC (pow_nonneg hs.le _))
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by omega : 1 ≤ i + 1)
  have hh := WeightedBound.finset_sum S.isOpen.uniqueDiffOn hz.le (Finset.range L)
    (fun _ => z * (C / s ^ d))
    (fun i p => z ^ (i + 1) • (U i).fastValue ℓ z p)
    (fun i _ => (contDiffOn_const (c := z ^ (i + 1))).smul ((U i).fastValue_smooth ℓ z)) hterm
  have heq : (fun p => finiteAnsatz F U ℓ L z p - F p) =
      (fun p => ∑ i ∈ Finset.range L, z ^ (i + 1) • (U i).fastValue ℓ z p) := by
    funext p
    simp only [finiteAnsatz, add_sub_cancel_left]
  rw [heq]
  convert hh using 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring
end ClosedSurfaceR4.JetPolynomial.VectorExpression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
namespace VectorExpression
public def finiteLoss (R : ℕ → VectorExpression) (L : ℕ) : ℕ :=
  (Finset.range L).sup (fun i => Finset.univ.sup (fun a => (R i a).loss))
lemma loss_le_finiteLoss (R : ℕ → VectorExpression) {i L : ℕ} (hi : i < L) (a : Fin 4) :
    (R i a).loss ≤ finiteLoss R L :=
  (Finset.le_sup (f := fun a => (R i a).loss) (Finset.mem_univ a)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup (fun a => (R i a).loss)) (Finset.mem_range.mpr hi))
end VectorExpression
theorem exists_bounded_coefficients {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (dx dy : Fin 2) (n : ℕ) (ℓ : Base →L[ℝ] ℝ)
    {Y C X₀ : LowJet → R4} {V : LowJet → C(Period, R4)} {q : LowJet → ℝ}
    (hY : ContDiffOn ℝ ∞ Y O) (hC : ContDiffOn ℝ ∞ C O) (hX : ContDiffOn ℝ ∞ X₀ O)
    (hV : ContDiffOn ℝ ∞ (fun z : LowJet × ℝ => V z.1 (z.2 : Period)) (O ×ˢ Set.univ))
    (hdet : ∀ Q ∈ O, PeriodicCorrector.gramDet (Y Q) (C Q) ≠ 0)
    (hq : ContDiffOn ℝ ∞ q O) (hqp : ∀ Q ∈ O, 0 < q Q)
    (hcircle : ∀ Q ∈ O, ∀ t, inner ℝ (V Q t) (V Q t) = q Q) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : Base → Space) (g : Geometry (E := R4) S (coordinateVector dy)),
      ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) S K →
      (∀ p ∈ S, g.Y p = Y (lowJet G p)) →
      (∀ p ∈ S, g.C p = C (lowJet G p)) →
      (∀ p ∈ S, g.X₀ p = X₀ (lowJet G p)) →
      (∀ p ∈ S, g.V.val p = V (lowJet G p)) →
      (∀ p ∈ S, g.q p = q (lowJet G p)) →
      ∃ U : ℕ → Family S R4,
        U 0 = g.initial ∧ (∀ i p, p ∈ S → average ((U i).val p) = 0) ∧
        (g.yyCoefficient U 1).fluct = 0 ∧
        (∀ Z : Set Base, IsOpen Z → Z ⊆ S → (∀ p ∈ Z, g.initial.val p = 0) →
          ∀ i p, p ∈ Z → (U i).val p = 0) ∧
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector dx) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector dx) U r).fluct = 0 ∧
          (g.yyCoefficient U (r + 1)).fluct = 0) ∧
        (∀ i, VectorExpression.Represents G
          (MetricPolynomial.coefficients Y C X₀ V q dx dy n i) (U i)) ∧
        ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
          WeightedBound S s (m + (2 * n + 2)) B (lowJet G) → ∀ F : Base → R4,
          WeightedBound S z m (D * z / s ^ d)
            (fun p => finiteAnsatz F U ℓ (n + 1) z p - F p) := by
  let R := MetricPolynomial.coefficients Y C X₀ V q dx dy n
  let d := VectorExpression.finiteLoss R (n + 1)
  have hRs : ∀ i, (R i).SmoothCoeffs O :=
    MetricPolynomial.coefficients_smooth hO hY hC hX hV hdet hq hqp hcircle dx dy n
  refine ⟨d, ?_⟩
  intro m B hB
  obtain ⟨D, hD, hbound⟩ := VectorExpression.compact_finite_ansatz_bound (S := S)
    hO hK hKO R (n + 1) (2 * n + 2) d (fun i _ => hRs i)
    (fun i hi a => (MetricPolynomial.coefficients_order Y C X₀ V q dx dy n i a).trans (by omega))
    (fun i hi a => VectorExpression.loss_le_finiteLoss R hi a) ℓ m B hB
  refine ⟨D, hD, ?_⟩
  intro G g hG hGK hYg hCg hXg hVg hqg
  have hQ : Set.MapsTo (lowJet G) S O := fun _ hp => hKO (hGK hp)
  obtain ⟨U, hinit, hmean, hy, hsupport, hcancel, hrep⟩ :=
    exists_polynomial_coefficients hO dy g hY hC hX hV hdet hq hqp hcircle
      hG hQ hYg hCg hXg hVg hqg dx n
  refine ⟨U, hinit, hmean, hy, hsupport, hcancel, hrep, ?_⟩
  intro s z hz hzs hs1 hb F
  exact hbound G s z hz hzs hs1 hG hGK hb F U (fun i _ => hrep i)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion
open CovarianceCorrector WeightedEstimates
namespace Loop
variable {O : TopologicalSpace.Opens LowJet} (l : Loop O)
public def yData (J : LowJet) : Euclidean := JetVelocityCoordinates.toEuclidean (slot 2 J)
public def cData (J : LowJet) : Euclidean := JetVelocityCoordinates.toEuclidean (slot 6 J)
public def xData (J : LowJet) : Euclidean := JetVelocityCoordinates.toEuclidean (tangent J)
public def coefficientExpressions (n : ℕ) : ℕ → VectorExpression :=
  MetricPolynomial.coefficients yData cData xData l.euclideanVelocity l.q 0 1 n
lemma yData_smooth : ContDiffOn ℝ ∞ yData O :=
  (JetVelocityCoordinates.toEuclidean.contDiff.comp (slot_smooth 2)).contDiffOn
lemma cData_smooth : ContDiffOn ℝ ∞ cData O :=
  (JetVelocityCoordinates.toEuclidean.contDiff.comp (slot_smooth 6)).contDiffOn
include l in
lemma xData_smooth : ContDiffOn ℝ ∞ xData O :=
  JetVelocityCoordinates.toEuclidean.contDiff.comp_contDiffOn l.smoothTangent
theorem bounded_surface_correction {S : TopologicalSpace.Opens JetPolynomial.Base}
    {K : Set LowJet} (hK : IsCompact K) (hKO : K ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGK : MapsTo (lowJet G) S K),
      let g := l.geometry G hG (fun _ hp => hKO (hGK hp))
      ∀ A : Set JetPolynomial.Base, IsClosed A → A ⊆ S →
        (∀ p ∈ S, p ∉ A → ∀ t, l.velocity (lowJet G p, t) = normal (lowJet G p)) →
      ∃ U : ℕ → Family S Euclidean,
        U 0 = g.initial ∧ (∀ i p, p ∈ S → average ((U i).val p) = 0) ∧
        (∀ i, ContDiff ℝ ∞ (fun z : JetPolynomial.Base × ℝ => (U i).val z.1 (z.2 : Period))) ∧
        (∀ i p, p ∉ A → (U i).val p = 0) ∧
        (g.yyCoefficient U 1).fluct = 0 ∧
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.yyCoefficient U (r + 1)).fluct = 0) ∧
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) ∧
        ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
          WeightedBound S s (m + (2 * n + 2)) B (lowJet G) →
          WeightedBound S z m (D * z / s ^ d)
            (fun p => finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q)) U ℓ (n + 1) z p - JetVelocityCoordinates.toEuclidean (G p)) := by
  obtain ⟨d, hd⟩ := exists_bounded_coefficients (S := S) O.isOpen hK hKO 0 1 n ℓ
    yData_smooth cData_smooth (xData_smooth l) l.euclideanVelocity_smooth
    (fun J hJ => by rw [yData, cData, gram_toEuclidean]; exact l.gram_ne J hJ)
    l.smoothQ (fun _ hJ => l.q_pos hJ) (fun _ hJ => l.euclideanVelocity_length hJ)
  refine ⟨d, ?_⟩
  intro m B hB
  obtain ⟨D, hD, hcoeff⟩ := hd m B hB
  refine ⟨D, hD, ?_⟩
  intro G hG hGK g A hA hAS hz
  obtain ⟨U, hinit, hmean, hy, hsupport, hc, hrep, hb⟩ := hcoeff G g hG hGK
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hp => l.geometry_velocity hG (fun _ hp => hKO (hGK hp)) hp) (fun _ _ => rfl)
  have hzero : ∀ i p, p ∈ S → p ∉ A → (U i).val p = 0 := by
    intro i p hp hpA
    exact hsupport ((S : Set JetPolynomial.Base) ∩ Aᶜ)
      (S.isOpen.inter hA.isOpen_compl) inter_subset_left
      (fun q hq => l.geometry_initial_zero hG (fun _ hp => hKO (hGK hp)) hq.1 (hz q hq.1 hq.2))
      i p ⟨hp, hpA⟩
  refine ⟨U, hinit, hmean, ?_, ?_, hy, hc, hrep, ?_⟩
  · exact fun i => (U i).smooth_global hA hAS (hzero i)
  · intro i p hp
    by_cases hpS : p ∈ S
    · exact hzero i p hpS hp
    · exact (U i).outside hpS
  · intro s z hz hzs hs1 hbound
    exact hb s z hz hzs hs1 hbound (fun q => JetVelocityCoordinates.toEuclidean (G q))
end Loop
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open ClosedSurfaceR4.PeriodicExpansion (metricPolynomial metricPolynomial_coeff_pos
  metricPolynomial_coeff metricPolynomial_expansion vectorPolynomialValue
  weighted_sum_split_endpoints weighted_sum_split_zero shifted_derivative_sum)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
public def metricCoefficientFamily (n r : ℕ) (a b : ℕ → Family O E) : Family O ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    if i + j = r then (a i).inner (b j) else 0
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma metricCoefficientFamily_apply (n r : ℕ) (a b : ℕ → Family O E) (p : A) (t : Period) :
    (metricCoefficientFamily n r a b).val p t =
      (metricPolynomial n (fun i => (a i).val p t) (fun i => (b i).val p t)).coeff r := by
  simp only [metricCoefficientFamily, Family.sum_apply, metricPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · simp only [h, Family.inner_apply, Polynomial.coeff_monomial_same]
  · simp only [Polynomial.coeff_monomial, h, ite_false, Family.zero_apply]
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
public def xxRemainder (dx : A) (U : ℕ → Family O E) (L r : ℕ) : Family O ℝ :=
  metricCoefficientFamily L r (g.xTangent dx U L) (g.xTangent dx U L)
public def xyRemainder (dx : A) (U : ℕ → Family O E) (L r : ℕ) : Family O ℝ :=
  metricCoefficientFamily L r (g.xTangent dx U L) (g.yTangent U)
public def yyRemainder (U : ℕ → Family O E) (L r : ℕ) : Family O ℝ :=
  metricCoefficientFamily L r (g.yTangent U) (g.yTangent U)
theorem exists_angle_independent_coefficients (dx : A) (L : ℕ) :
    ∃ U : ℕ → Family O E,
      U 0 = g.initial ∧ (∀ i p, p ∈ O → average ((U i).val p) = 0) ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, g.initial.val p = 0) →
        ∀ i p, p ∈ Z → (U i).val p = 0) ∧
      ∀ r, 0 < r → r < L → ∀ p t,
        (g.xxRemainder dx U L r).val p t = average ((g.xxCoefficient dx U r).val p) ∧
        (g.xyRemainder dx U L r).val p t = average ((g.xyCoefficient dx U r).val p) ∧
        (g.yyRemainder U L r).val p t = average ((g.yyCoefficient U r).val p) := by
  obtain ⟨U, hinit, hU, hy₁, hsupport, hcoeff⟩ := g.exists_coefficients dx L
  refine ⟨U, hinit, hU, hsupport, ?_⟩
  intro r hr hL p t
  obtain ⟨hx, hxy, _⟩ := hcoeff r hr (by omega)
  have hy : (g.yyCoefficient U r).fluct = 0 := by
    by_cases he : r = 1
    · simpa only [he] using hy₁
    · have hprev := (hcoeff (r - 1) (by omega) (by omega)).2.2
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hprev
  have mean_eq (f : Family O ℝ) (hf : f.fluct = 0) : f.val p t = average (f.val p) := by
    have ht := congrArg (fun w : Family O ℝ => w.val p t) hf
    simp only [Family.fluct_apply, fluctuation, Family.zero_apply] at ht
    exact sub_eq_zero.mp ht
  change (metricCoefficientFamily L r _ _).val p t = _ ∧
    (metricCoefficientFamily L r _ _).val p t = _ ∧
    (metricCoefficientFamily L r _ _).val p t = _
  simp only [metricCoefficientFamily_apply]
  exact ⟨(g.xxPolynomial_coeff dx U hr hL p t).trans (mean_eq _ hx),
    (g.xyPolynomial_coeff dx U hr hL p t).trans (mean_eq _ hxy),
    (g.yyPolynomial_coeff U hr (by omega) p t).trans (mean_eq _ hy)⟩
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
open LocalPeriodicExpansion
public def finiteMetric (L r : ℕ) (X Y : ℕ → VectorExpression) : Expression :=
  Expression.sumFinset (Finset.range (L + 1)) (fun i =>
    Expression.sumFinset (Finset.range (L + 1)) (fun j =>
      if i + j = r then (X i).dot (Y j) else .coeff (fun _ => 0)))
lemma smooth_finiteMetric {O : Set LowJet} {X Y : ℕ → VectorExpression}
    (hX : ∀ i, (X i).SmoothCoeffs O) (hY : ∀ i, (Y i).SmoothCoeffs O) (L r : ℕ) :
    (finiteMetric L r X Y).SmoothCoeffs O := by
  apply Expression.smoothCoeffs_sumFinset
  intro i _
  apply Expression.smoothCoeffs_sumFinset
  intro j _
  split_ifs
  · exact VectorExpression.smoothCoeffs_dot (hX i) (hY j)
  · exact contDiffOn_const
lemma order_finiteMetric {X Y : ℕ → VectorExpression} {L N : ℕ} (hN : 2 ≤ N)
    (hX : ∀ i ≤ L, ∀ a, (X i a).order ≤ N)
    (hY : ∀ i ≤ L, ∀ a, (Y i a).order ≤ N) (r : ℕ) :
    (finiteMetric L r X Y).order ≤ N := by
  apply Expression.order_sumFinset_le _ _ _ hN
  intro i hi
  apply Expression.order_sumFinset_le _ _ _ hN
  intro j hj
  split_ifs
  · exact VectorExpression.order_dot_le hN
      (hX i (by simpa using Finset.mem_range.mp hi))
      (hY j (by simpa using Finset.mem_range.mp hj))
  · exact hN
lemma represents_finiteMetric {S : TopologicalSpace.Opens Base} {G : Base → Space}
    {X Y : ℕ → VectorExpression} {A B : ℕ → Family S R4}
    (hX : ∀ i, VectorExpression.Represents G (X i) (A i))
    (hY : ∀ i, VectorExpression.Represents G (Y i) (B i)) (L r : ℕ) :
    Expression.Represents G (finiteMetric L r X Y) (metricCoefficientFamily L r A B) := by
  apply Expression.represents_sumFinset
  intro i _
  apply Expression.represents_sumFinset
  intro j _
  split_ifs
  · exact Expression.represents_dot (hX i) (hY j)
  · intro p _ t
    rfl
public def xTangent (X : VectorExpression) (dx : Fin 2) (U : ℕ → VectorExpression) (L i : ℕ) :
    VectorExpression :=
  if i = 0 then X else if i = L then (U (i - 1)).slow dx else xCoefficient dx U i
public def yTangent (Y : VectorExpression) (dy : Fin 2) (U : ℕ → VectorExpression) (i : ℕ) :
    VectorExpression := if i = 0 then Y else yCoefficient dy U i
lemma smooth_xTangent {O : Set LowJet} (hO : IsOpen O) {X : VectorExpression}
    {U : ℕ → VectorExpression} (hX : X.SmoothCoeffs O) (hU : ∀ i, (U i).SmoothCoeffs O)
    (dx : Fin 2) (L i : ℕ) : (xTangent X dx U L i).SmoothCoeffs O := by
  unfold xTangent
  split_ifs
  · exact hX
  · intro a
    exact Expression.smoothCoeffs_slow hO dx (hU _ a)
  · exact smooth_xCoefficient hO hU dx i
lemma smooth_yTangent {O : Set LowJet} (hO : IsOpen O) {Y : VectorExpression}
    {U : ℕ → VectorExpression} (hY : Y.SmoothCoeffs O) (hU : ∀ i, (U i).SmoothCoeffs O)
    (dy : Fin 2) (i : ℕ) : (yTangent Y dy U i).SmoothCoeffs O := by
  unfold yTangent
  split_ifs
  · exact hY
  · exact smooth_yCoefficient hO hU dy i
lemma represents_xTangent {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) {G : Base → Space} (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) S O) {dy : Base} (g : Geometry (E := R4) S dy)
    {X : VectorExpression} {U : ℕ → VectorExpression} {W : ℕ → Family S R4}
    (hX : VectorExpression.Represents G X g.longitudinal)
    (hUs : ∀ i, (U i).SmoothCoeffs O) (hU : ∀ i, VectorExpression.Represents G (U i) (W i))
    (dx : Fin 2) (L i : ℕ) :
    VectorExpression.Represents G (xTangent X dx U L i) (g.xTangent (coordinateVector dx) W L i) := by
  unfold xTangent Geometry.xTangent
  split_ifs
  · exact hX
  · exact VectorExpression.represents_slow hO hG hQ (hUs _) (hU _) dx
  · exact represents_xCoefficient hO hG hQ hUs hU dx i
lemma represents_yTangent {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) {G : Base → Space} (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) S O) (dy : Fin 2) (g : Geometry (E := R4) S (coordinateVector dy))
    {Y : VectorExpression} {U : ℕ → VectorExpression} {W : ℕ → Family S R4}
    (hY : VectorExpression.Represents G Y g.transverse)
    (hUs : ∀ i, (U i).SmoothCoeffs O) (hU : ∀ i, VectorExpression.Represents G (U i) (W i)) (i : ℕ) :
    VectorExpression.Represents G (yTangent Y dy U i) (g.yTangent W i) := by
  unfold yTangent Geometry.yTangent
  split_ifs
  · exact hY
  · exact represents_yCoefficient hO hG hQ hUs hU dy i
lemma order_xTangent {X : VectorExpression} {U : ℕ → VectorExpression} {L : ℕ}
    (hL : 1 ≤ L) (hX : ∀ a, (X a).order ≤ 2)
    (hU : ∀ j < L, ∀ a, (U j a).order ≤ 2 * j + 2) (dx : Fin 2) {i : ℕ} (hi : i ≤ L) (a : Fin 4) :
    (xTangent X dx U L i a).order ≤ 2 * L + 1 := by
  unfold xTangent
  split_ifs with hi0 hiL
  · exact (hX a).trans (by omega)
  · have hprev := hU (i - 1) (by omega) a
    have hh := Expression.order_slow_le dx (U (i - 1) a)
    change ((U (i - 1) a).slow dx).order ≤ _
    omega
  · exact (order_xCoefficient (by omega) (by omega) hU dx a).trans (by omega)
lemma order_yTangent {Y : VectorExpression} {U : ℕ → VectorExpression} {L : ℕ}
    (hL : 1 ≤ L) (hY : ∀ a, (Y a).order ≤ 2)
    (hU : ∀ j < L, ∀ a, (U j a).order ≤ 2 * j + 2) (dy : Fin 2) {i : ℕ} (hi : i ≤ L) (a : Fin 4) :
    (yTangent Y dy U i a).order ≤ 2 * L + 1 := by
  unfold yTangent
  split_ifs with hi0
  · exact (hY a).trans (by omega)
  · exact (order_yCoefficient (by omega) hi hU dy a).trans (by omega)
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Expression
open LocalPeriodicExpansion WeightedEstimates
theorem compact_scalar_fast_bound {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O)
    (ℓ : Base →L[ℝ] ℝ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s z : ℝ),
      0 < z → z ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      Set.MapsTo (lowJet G) S K → WeightedBound S s (m + e.order) B (lowJet G) →
      ∀ (U : Family S ℝ), Represents G e U →
        WeightedBound S z m (D / s ^ e.loss) (U.fastValue ℓ z) := by
  obtain ⟨D, hD, hd⟩ := compact_periodic_fast_bound S.isOpen hO hK hKO e he ℓ m B hB
  exact ⟨D, hD, fun G s z hz hzs hs1 hG hGK hb U hR =>
    hd G s z hz hzs hs1 hG hGK hb (fun p t => U.val p t) hR⟩
theorem compact_tail_bound {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (R : ℕ → Expression) (hRs : ∀ r, (R r).SmoothCoeffs O) (L T N d : ℕ)
    (hN : ∀ r ∈ Finset.Ico L T, (R r).order ≤ N)
    (hd : ∀ r ∈ Finset.Ico L T, (R r).loss ≤ d)
    (ℓ : Base →L[ℝ] ℝ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s z : ℝ),
      0 < z → z ≤ s → s ≤ 1 → ContDiff ℝ ∞ G →
      Set.MapsTo (lowJet G) S K → WeightedBound S s (m + N) B (lowJet G) →
      ∀ (U : ℕ → Family S ℝ), (∀ r ∈ Finset.Ico L T, Represents G (R r) (U r)) →
        WeightedBound S z m (D * z ^ L / s ^ d)
          (fun p => ∑ r ∈ Finset.Ico L T, z ^ r * (U r).fastValue ℓ z p) := by
  classical
  have hex := fun r => compact_scalar_fast_bound (S := S) hO hK hKO (R r) (hRs r) ℓ m B hB
  choose C hC hc using hex
  refine ⟨∑ r ∈ Finset.Ico L T, C r, Finset.sum_nonneg (fun r _ => hC r), ?_⟩
  intro G s z hz hzs hs1 hG hGK hb U hrep
  have hs : 0 < s := hz.trans_le hzs
  have hz1 : z ≤ 1 := hzs.trans hs1
  have hterm (r : ℕ) (hr : r ∈ Finset.Ico L T) :
      WeightedBound S z m (C r * z ^ L / s ^ d)
        (fun p => z ^ r • (U r).fastValue ℓ z p) := by
    have hh := hc r G s z hz hzs hs1 hG hGK
      (hb.mono_order (Nat.add_le_add_left (hN r hr) m)) (U r) (hrep r hr)
    have hh' : WeightedBound S z m (C r / s ^ d) ((U r).fastValue ℓ z) :=
      hh.mono_const (div_le_div_of_nonneg_left (hC r) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (hd r hr)))
    have hmul := hh'.const_smul S.isOpen.uniqueDiffOn ((U r).fastValue_smooth ℓ z) (z ^ r)
    apply hmul.mono_const
    rw [abs_of_nonneg (pow_nonneg hz.le _)]
    calc
      z ^ r * (C r / s ^ d) ≤ z ^ L * (C r / s ^ d) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hz.le hz1 (Finset.mem_Ico.mp hr).1)
          (div_nonneg (hC r) (pow_nonneg hs.le _))
      _ = C r * z ^ L / s ^ d := by ring
  have hh := WeightedBound.finset_sum S.isOpen.uniqueDiffOn hz.le (Finset.Ico L T)
    (fun r => C r * z ^ L / s ^ d) (fun r p => z ^ r • (U r).fastValue ℓ z p)
    (fun r _ => (contDiffOn_const (c := z ^ r)).smul ((U r).fastValue_smooth ℓ z)) hterm
  have heq : (∑ r ∈ Finset.Ico L T, C r * z ^ L / s ^ d) =
      (∑ r ∈ Finset.Ico L T, C r) * z ^ L / s ^ d := by
    rw [← Finset.sum_div, ← Finset.sum_mul]
  rw [heq] at hh
  simpa only [smul_eq_mul] using hh
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
open LocalPeriodicExpansion WeightedEstimates
theorem compact_finite_metric_tail {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (X Y : ℕ → VectorExpression) (hXs : ∀ i, (X i).SmoothCoeffs O)
    (hYs : ∀ i, (Y i).SmoothCoeffs O) (L N : ℕ) (hN : 2 ≤ N)
    (hX : ∀ i ≤ L, ∀ a, (X i a).order ≤ N)
    (hY : ∀ i ≤ L, ∀ a, (Y i a).order ≤ N) (ℓ : Base →L[ℝ] ℝ) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : Base → Space) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) S K →
      WeightedBound S s (m + N) B (lowJet G) →
      ∀ (A B : ℕ → Family S R4),
        (∀ i, VectorExpression.Represents G (X i) (A i)) →
        (∀ i, VectorExpression.Represents G (Y i) (B i)) →
        WeightedBound S z m (D * z ^ L / s ^ d)
          (fun p => ∑ r ∈ Finset.Ico L (2 * L + 1),
            z ^ r * (metricCoefficientFamily L r A B).fastValue ℓ z p) := by
  let R := fun r => finiteMetric L r X Y
  let d := (Finset.Ico L (2 * L + 1)).sup (fun r => (R r).loss)
  refine ⟨d, ?_⟩
  intro m B hB
  obtain ⟨D, hD, hb⟩ := Expression.compact_tail_bound (S := S) hO hK hKO R
    (fun r => smooth_finiteMetric hXs hYs L r) L (2 * L + 1) N d
    (fun r _ => order_finiteMetric hN hX hY r)
    (fun r hr => Finset.le_sup (f := fun r => (R r).loss) hr) ℓ m B hB
  refine ⟨D, hD, ?_⟩
  intro G s z hz hzs hs1 hG hGK hGb A B hA hB
  exact hb G s z hz hzs hs1 hG hGK hGb (fun r => metricCoefficientFamily L r A B)
    (fun r _ => represents_finiteMetric hA hB L r)
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MetricPolynomial
open LocalPeriodicExpansion WeightedEstimates
public def tangentExpression (X Y : VectorExpression) (R : ℕ → VectorExpression)
    (dx dy : Fin 2) (L : ℕ) (b : Bool) : ℕ → VectorExpression :=
  if b then xTangent X dx R L else yTangent Y dy R
public def tangentFamily {S : TopologicalSpace.Opens Base} {dy : Base}
    (g : Geometry (E := R4) S dy) (U : ℕ → Family S R4) (dx : Base) (L : ℕ)
    (b : Bool) : ℕ → Family S R4 :=
  if b then g.xTangent dx U L else g.yTangent U
lemma smooth_tangentExpression {O : Set LowJet} (hO : IsOpen O)
    {X Y : VectorExpression} {R : ℕ → VectorExpression}
    (hX : X.SmoothCoeffs O) (hY : Y.SmoothCoeffs O) (hR : ∀ i, (R i).SmoothCoeffs O)
    (dx dy : Fin 2) (L : ℕ) (b : Bool) (i : ℕ) :
    (tangentExpression X Y R dx dy L b i).SmoothCoeffs O := by
  cases b
  · exact smooth_yTangent hO hY hR dy i
  · exact smooth_xTangent hO hX hR dx L i
lemma order_tangentExpression {X Y : VectorExpression} {R : ℕ → VectorExpression} {L : ℕ}
    (hL : 1 ≤ L) (hX : ∀ a, (X a).order ≤ 2) (hY : ∀ a, (Y a).order ≤ 2)
    (hR : ∀ j < L, ∀ a, (R j a).order ≤ 2 * j + 2)
    (dx dy : Fin 2) (b : Bool) {i : ℕ} (hi : i ≤ L) (a : Fin 4) :
    (tangentExpression X Y R dx dy L b i a).order ≤ 2 * L + 1 := by
  cases b
  · exact order_yTangent hL hY hR dy hi a
  · exact order_xTangent hL hX hR dx hi a
lemma represents_tangentExpression {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) {G : Base → Space} (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) S O) (dx dy : Fin 2)
    (g : Geometry (E := R4) S (coordinateVector dy))
    {X Y : VectorExpression} {R : ℕ → VectorExpression} {U : ℕ → Family S R4}
    (hX : VectorExpression.Represents G X g.longitudinal)
    (hY : VectorExpression.Represents G Y g.transverse)
    (hRs : ∀ i, (R i).SmoothCoeffs O) (hR : ∀ i, VectorExpression.Represents G (R i) (U i))
    (L : ℕ) (b : Bool) (i : ℕ) :
    VectorExpression.Represents G (tangentExpression X Y R dx dy L b i)
      (tangentFamily g U (coordinateVector dx) L b i) := by
  cases b
  · exact represents_yTangent hO hG hQ dy g hY hRs hR i
  · exact represents_xTangent hO hG hQ g hX hRs hR dx L i
theorem compact_tangent_metric_tail {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (X Y : VectorExpression) (R : ℕ → VectorExpression)
    (hXs : X.SmoothCoeffs O) (hYs : Y.SmoothCoeffs O) (hRs : ∀ i, (R i).SmoothCoeffs O)
    (L : ℕ) (hL : 1 ≤ L) (hX : ∀ a, (X a).order ≤ 2) (hY : ∀ a, (Y a).order ≤ 2)
    (hR : ∀ j < L, ∀ a, (R j a).order ≤ 2 * j + 2)
    (dx dy : Fin 2) (b c : Bool) (ℓ : Base →L[ℝ] ℝ) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : Base → Space) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) S K →
      WeightedBound S s (m + (2 * L + 1)) B (lowJet G) →
      ∀ (g : Geometry (E := R4) S (coordinateVector dy)) (U : ℕ → Family S R4),
        VectorExpression.Represents G X g.longitudinal →
        VectorExpression.Represents G Y g.transverse →
        (∀ i, VectorExpression.Represents G (R i) (U i)) →
        WeightedBound S z m (D * z ^ L / s ^ d)
          (fun p => ∑ r ∈ Finset.Ico L (2 * L + 1), z ^ r *
            (metricCoefficientFamily L r (tangentFamily g U (coordinateVector dx) L b)
              (tangentFamily g U (coordinateVector dx) L c)).fastValue ℓ z p) := by
  obtain ⟨d, hd⟩ := compact_finite_metric_tail (S := S) hO hK hKO
    (tangentExpression X Y R dx dy L b) (tangentExpression X Y R dx dy L c)
    (smooth_tangentExpression hO hXs hYs hRs dx dy L b)
    (smooth_tangentExpression hO hXs hYs hRs dx dy L c) L (2 * L + 1) (by omega)
    (fun i hi a => order_tangentExpression hL hX hY hR dx dy b hi a)
    (fun i hi a => order_tangentExpression hL hX hY hR dx dy c hi a) ℓ
  refine ⟨d, ?_⟩
  intro m B hB
  obtain ⟨D, hD, hb⟩ := hd m B hB
  refine ⟨D, hD, ?_⟩
  intro G s z hz hzs hs1 hG hGK hGb g U hXg hYg hrep
  have hQ : Set.MapsTo (lowJet G) S O := fun _ hp => hKO (hGK hp)
  exact hb G s z hz hzs hs1 hG hGK hGb _ _
    (represents_tangentExpression hO hG hQ dx dy g hXg hYg hRs hrep L b)
    (represents_tangentExpression hO hG hQ dx dy g hXg hYg hRs hrep L c)
end ClosedSurfaceR4.JetPolynomial.MetricPolynomial
end
end

section
noncomputable section
open scoped BigOperators ContDiff
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open ClosedSurfaceR4.PeriodicExpansion (metricPolynomial metricPolynomial_coeff_pos
  metricPolynomial_coeff metricPolynomial_expansion vectorPolynomialValue
  weighted_sum_split_endpoints weighted_sum_split_zero shifted_derivative_sum)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma polynomial_zero_coefficients (dx : A) (U : ℕ → Family O E) (L : ℕ)
    {p : A} (hpO : p ∈ O) (t : Period) :
    (g.xxRemainder dx U L 0).val p t = inner ℝ (g.X₀ p) (g.X₀ p) + g.q p ∧
    (g.xyRemainder dx U L 0).val p t = inner ℝ (g.X₀ p) (g.Y p) ∧
    (g.yyRemainder U L 0).val p t = inner ℝ (g.Y p) (g.Y p) := by
  have hp := g.perpX₀ p hpO _ (g.V_mem p hpO t)
  have hy := g.perpY p hpO _ (g.V_mem p hpO t)
  have hp' : inner ℝ (g.V.val p t) (g.X₀ p) = 0 := by
    rw [real_inner_comm]
    exact hp
  have hy' : inner ℝ (g.V.val p t) (g.Y p) = 0 := by
    rw [real_inner_comm]
    exact hy
  simp only [xxRemainder, xyRemainder, yyRemainder, metricCoefficientFamily_apply,
    metricPolynomial_coeff (Nat.zero_le L), Finset.sum_range_one, Nat.sub_zero,
    xTangent_zero, yTangent_zero, longitudinal, transverse, Family.add_apply,
    Family.constant_apply _ _ hpO, inner_add_left, inner_add_right, hp, hp', hy', g.circle p hpO t, add_zero,
    zero_add]
  trivial
omit [FiniteDimensional ℝ E] in
theorem finite_metric_identity {F : A → E} (hF : ContDiffOn ℝ ∞ F O)
    (U : ℕ → Family O E) (hinit : U 0 = g.initial)
    (ℓ : A →L[ℝ] ℝ) (dx : A) (hℓx : ℓ dx = 1) (hℓy : ℓ dy = 0)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p + average (g.V.val p))
    (hY : ∀ p ∈ O, fderiv ℝ F p dy = g.Y p)
    (n : ℕ) (z : ℝ) (hz : z ≠ 0) {p : A} (hpO : p ∈ O) :
    let f := finiteAnsatz F U ℓ (n + 1) z
    let t : Period := ((ℓ p / z : ℝ) : Period)
    let L := n + 1
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx) =
      (∑ r ∈ Finset.range L, (g.xxRemainder dx U L r).val p t * z ^ r) +
        ∑ r ∈ Finset.Ico L (2 * L + 1), (g.xxRemainder dx U L r).val p t * z ^ r ∧
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy) =
      (∑ r ∈ Finset.range L, (g.xyRemainder dx U L r).val p t * z ^ r) +
        ∑ r ∈ Finset.Ico L (2 * L + 1), (g.xyRemainder dx U L r).val p t * z ^ r ∧
    inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy) =
      (∑ r ∈ Finset.range L, (g.yyRemainder U L r).val p t * z ^ r) +
        ∑ r ∈ Finset.Ico L (2 * L + 1), (g.yyRemainder U L r).val p t * z ^ r := by
  dsimp only
  rw [g.finiteAnsatz_x hF U hinit ℓ dx hℓx hX n z hz hpO,
    g.finiteAnsatz_y hF U ℓ hℓy hY (n + 1) z hpO]
  simp only [xxRemainder, xyRemainder, yyRemainder, metricCoefficientFamily_apply]
  exact ⟨metricPolynomial_expansion (n + 1) (n + 1) (by omega) _ _ z,
    metricPolynomial_expansion (n + 1) (n + 1) (by omega) _ _ z,
    metricPolynomial_expansion (n + 1) (n + 1) (by omega) _ _ z⟩
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped BigOperators ContDiff
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open ClosedSurfaceR4.PeriodicExpansion (metricPolynomial metricPolynomial_coeff_pos
  metricPolynomial_coeff metricPolynomial_expansion vectorPolynomialValue
  weighted_sum_split_endpoints weighted_sum_split_zero shifted_derivative_sum)
private lemma replace_low_sum (n : ℕ) (c e : ℕ → ℝ) (q z : ℝ)
    (hzero : c 0 = q) (h : ∀ r, 0 < r → r < n + 1 → c r = e r) :
    (∑ r ∈ Finset.range (n + 1), c r * z ^ r) =
      q + ∑ r ∈ Finset.Ico 1 (n + 1), e r * z ^ r := by
  have hs := weighted_sum_split_zero z c n
  simp only [smul_eq_mul, mul_comm] at hs
  rw [hs, hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr, hrn⟩ := Finset.mem_Ico.mp hr
  rw [h r (by omega) hrn]
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O : TopologicalSpace.Opens A}
namespace Geometry
variable {dy : A} (g : Geometry (E := E) O dy)
theorem finite_periodic_expansion {F : A → E} (hF : ContDiffOn ℝ ∞ F O)
    (ℓ : A →L[ℝ] ℝ) (dx : A) (hℓx : ℓ dx = 1) (hℓy : ℓ dy = 0)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p + average (g.V.val p))
    (hY : ∀ p ∈ O, fderiv ℝ F p dy = g.Y p) (n : ℕ) :
    ∃ U : ℕ → Family O E,
      U 0 = g.initial ∧ (∀ i p, p ∈ O → average ((U i).val p) = 0) ∧
      (∀ Z : Set A, IsOpen Z → Z ⊆ O → (∀ p ∈ Z, g.initial.val p = 0) →
        ∀ i p, p ∈ Z → (U i).val p = 0) ∧
      ∀ z : ℝ, z ≠ 0 → ∀ p ∈ O,
      let L := n + 1
      let f := finiteAnsatz F U ℓ L z
      let t : Period := ((ℓ p / z : ℝ) : Period)
      inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx) =
        (inner ℝ (g.X₀ p) (g.X₀ p) + g.q p) +
        (∑ r ∈ Finset.Ico 1 L, average ((g.xxCoefficient dx U r).val p) * z ^ r) +
        (∑ r ∈ Finset.Ico L (2 * L + 1), (g.xxRemainder dx U L r).val p t * z ^ r) ∧
      inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy) =
        inner ℝ (g.X₀ p) (g.Y p) +
        (∑ r ∈ Finset.Ico 1 L, average ((g.xyCoefficient dx U r).val p) * z ^ r) +
        (∑ r ∈ Finset.Ico L (2 * L + 1), (g.xyRemainder dx U L r).val p t * z ^ r) ∧
      inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy) =
        inner ℝ (g.Y p) (g.Y p) +
        (∑ r ∈ Finset.Ico 1 L, average ((g.yyCoefficient U r).val p) * z ^ r) +
        (∑ r ∈ Finset.Ico L (2 * L + 1), (g.yyRemainder U L r).val p t * z ^ r) := by
  obtain ⟨U, hinit, hU, hsupport, hcoeff⟩ := g.exists_angle_independent_coefficients dx (n + 1)
  refine ⟨U, hinit, hU, hsupport, ?_⟩
  intro z hz p hpO
  dsimp only
  let t : Period := ((ℓ p / z : ℝ) : Period)
  obtain ⟨hxx, hxy, hyy⟩ := g.finite_metric_identity hF U hinit ℓ dx hℓx hℓy hX hY n z hz hpO
  obtain ⟨hxx₀, hxy₀, hyy₀⟩ := g.polynomial_zero_coefficients dx U (n + 1) hpO t
  rw [replace_low_sum n _ _ _ z hxx₀ (fun r hr hn => (hcoeff r hr hn p t).1)] at hxx
  rw [replace_low_sum n _ _ _ z hxy₀ (fun r hr hn => (hcoeff r hr hn p t).2.1)] at hxy
  rw [replace_low_sum n _ _ _ z hyy₀ (fun r hr hn => (hcoeff r hr hn p t).2.2)] at hyy
  exact ⟨hxx, hxy, hyy⟩
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
open ClosedSurfaceR4.PeriodicExpansion (weighted_sum_split_zero)
private lemma split_constant (n : ℕ) (c e : ℕ → ℝ) (q z : ℝ)
    (hzero : c 0 = q) (h : ∀ r, 0 < r → r < n + 1 → c r = e r) :
    (∑ r ∈ Finset.range (n + 1), c r * z ^ r) =
      q + ∑ r ∈ Finset.Ico 1 (n + 1), e r * z ^ r := by
  have hs := weighted_sum_split_zero z c n
  simp only [smul_eq_mul, mul_comm] at hs
  rw [hs, hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr, hrn⟩ := Finset.mem_Ico.mp hr
  rw [h r (by omega) hrn]
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {O : TopologicalSpace.Opens A} {dy : A}
namespace Geometry
omit [CompleteSpace E] in
lemma angle_independent_of_cancellation (g : Geometry (E := E) O dy)
    (dx : A) (U : ℕ → Family O E) (n : ℕ)
    (hy₁ : (g.yyCoefficient U 1).fluct = 0)
    (hc : ∀ r, 1 ≤ r → r ≤ n →
      (g.xxCoefficient dx U r).fluct = 0 ∧
      (g.xyCoefficient dx U r).fluct = 0 ∧ (g.yyCoefficient U (r + 1)).fluct = 0)
    {r : ℕ} (hr : 0 < r) (hrn : r < n + 1) (p : A) (t : Period) :
    (g.xxRemainder dx U (n + 1) r).val p t = average ((g.xxCoefficient dx U r).val p) ∧
    (g.xyRemainder dx U (n + 1) r).val p t = average ((g.xyCoefficient dx U r).val p) ∧
    (g.yyRemainder U (n + 1) r).val p t = average ((g.yyCoefficient U r).val p) := by
  obtain ⟨hx, hxy, _⟩ := hc r hr (by omega)
  have hy : (g.yyCoefficient U r).fluct = 0 := by
    by_cases he : r = 1
    · simpa only [he] using hy₁
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
        (hc (r - 1) (by omega) (by omega)).2.2
  have mean_eq (f : Family O ℝ) (hf : f.fluct = 0) : f.val p t = average (f.val p) := by
    have ht := congrArg (fun w : Family O ℝ => w.val p t) hf
    simp only [Family.fluct_apply, fluctuation, Family.zero_apply] at ht
    exact sub_eq_zero.mp ht
  change (metricCoefficientFamily (n + 1) r _ _).val p t = _ ∧
    (metricCoefficientFamily (n + 1) r _ _).val p t = _ ∧
    (metricCoefficientFamily (n + 1) r _ _).val p t = _
  simp only [metricCoefficientFamily_apply]
  exact ⟨(g.xxPolynomial_coeff dx U hr hrn p t).trans (mean_eq _ hx),
    (g.xyPolynomial_coeff dx U hr hrn p t).trans (mean_eq _ hxy),
    (g.yyPolynomial_coeff U hr (by omega) p t).trans (mean_eq _ hy)⟩
theorem finite_expansion_of_cancellation (g : Geometry (E := E) O dy)
    {F : A → E} (hF : ContDiffOn ℝ ∞ F O) (U : ℕ → Family O E)
    (hinit : U 0 = g.initial) (n : ℕ) (dx : A)
    (hy₁ : (g.yyCoefficient U 1).fluct = 0)
    (hc : ∀ r, 1 ≤ r → r ≤ n →
      (g.xxCoefficient dx U r).fluct = 0 ∧
      (g.xyCoefficient dx U r).fluct = 0 ∧ (g.yyCoefficient U (r + 1)).fluct = 0)
    (ℓ : A →L[ℝ] ℝ) (hℓx : ℓ dx = 1) (hℓy : ℓ dy = 0)
    (hX : ∀ p ∈ O, fderiv ℝ F p dx = g.X₀ p + average (g.V.val p))
    (hY : ∀ p ∈ O, fderiv ℝ F p dy = g.Y p)
    (z : ℝ) (hz : z ≠ 0) {p : A} (hp : p ∈ O) :
    let f := finiteAnsatz F U ℓ (n + 1) z
    let t : Period := ((ℓ p / z : ℝ) : Period)
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx) =
      (inner ℝ (g.X₀ p) (g.X₀ p) + g.q p) +
      (∑ r ∈ Finset.Ico 1 (n + 1), average ((g.xxCoefficient dx U r).val p) * z ^ r) +
      (∑ r ∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.xxRemainder dx U (n + 1) r).val p t * z ^ r) ∧
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy) =
      inner ℝ (g.X₀ p) (g.Y p) +
      (∑ r ∈ Finset.Ico 1 (n + 1), average ((g.xyCoefficient dx U r).val p) * z ^ r) +
      (∑ r ∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.xyRemainder dx U (n + 1) r).val p t * z ^ r) ∧
    inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy) =
      inner ℝ (g.Y p) (g.Y p) +
      (∑ r ∈ Finset.Ico 1 (n + 1), average ((g.yyCoefficient U r).val p) * z ^ r) +
      (∑ r ∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.yyRemainder U (n + 1) r).val p t * z ^ r) := by
  dsimp only
  let t : Period := ((ℓ p / z : ℝ) : Period)
  obtain ⟨hxx, hxy, hyy⟩ := g.finite_metric_identity hF U hinit ℓ dx hℓx hℓy hX hY n z hz hp
  obtain ⟨hxx₀, hxy₀, hyy₀⟩ := g.polynomial_zero_coefficients dx U (n + 1) hp t
  have hcoeff := fun (r : ℕ) (hr : 0 < r) (hn : r < n + 1) =>
    g.angle_independent_of_cancellation dx U n hy₁ hc hr hn p t
  rw [split_constant n _ _ _ z hxx₀ (fun r hr hn => (hcoeff r hr hn).1)] at hxx
  rw [split_constant n _ _ _ z hxy₀ (fun r hr hn => (hcoeff r hr hn).2.1)] at hxy
  rw [split_constant n _ _ _ z hyy₀ (fun r hr hn => (hcoeff r hr hn).2.2)] at hyy
  exact ⟨hxx, hxy, hyy⟩
end Geometry
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open LocalPeriodicExpansion WeightedEstimates CovarianceCorrector
namespace MetricPolynomial
public def metricDirection (dx dy : Base) (b : Bool) : Base := if b then dx else dy
public def meanMetric {S : TopologicalSpace.Opens Base} {dy : Base}
    (g : Geometry (E := R4) S dy) (dx : Base) (U : ℕ → Family S R4)
    (n : ℕ) (b c : Bool) (z : ℝ) (p : Base) : ℝ :=
  if b && c then
    inner ℝ (g.X₀ p) (g.X₀ p) + g.q p +
      ∑ r ∈ Finset.Ico 1 (n + 1), average ((g.xxCoefficient dx U r).val p) * z ^ r
  else if b || c then
    inner ℝ (g.X₀ p) (g.Y p) +
      ∑ r ∈ Finset.Ico 1 (n + 1), average ((g.xyCoefficient dx U r).val p) * z ^ r
  else
    inner ℝ (g.Y p) (g.Y p) +
      ∑ r ∈ Finset.Ico 1 (n + 1), average ((g.yyCoefficient U r).val p) * z ^ r
theorem compact_metric_error {S : TopologicalSpace.Opens Base} {O K : Set LowJet}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (X Y : VectorExpression) (R : ℕ → VectorExpression)
    (hXs : X.SmoothCoeffs O) (hYs : Y.SmoothCoeffs O) (hRs : ∀ i, (R i).SmoothCoeffs O)
    (n : ℕ) (hX : ∀ a, (X a).order ≤ 2) (hY : ∀ a, (Y a).order ≤ 2)
    (hR : ∀ j < n + 1, ∀ a, (R j a).order ≤ 2 * j + 2)
    (dx dy : Fin 2) (b c : Bool) (ℓ : Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector dx) = 1) (hℓy : ℓ (coordinateVector dy) = 0) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : Base → Space) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) S K →
      WeightedBound S s (m + (2 * (n + 1) + 1)) B (lowJet G) →
      ∀ (g : Geometry (E := R4) S (coordinateVector dy)) (U : ℕ → Family S R4)
        (F : Base → R4),
        VectorExpression.Represents G X g.longitudinal →
        VectorExpression.Represents G Y g.transverse →
        (∀ i, VectorExpression.Represents G (R i) (U i)) →
        U 0 = g.initial → (g.yyCoefficient U 1).fluct = 0 →
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector dx) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector dx) U r).fluct = 0 ∧
          (g.yyCoefficient U (r + 1)).fluct = 0) →
        ContDiffOn ℝ ∞ F S →
        (∀ p ∈ S, fderiv ℝ F p (coordinateVector dx) = g.X₀ p + average (g.V.val p)) →
        (∀ p ∈ S, fderiv ℝ F p (coordinateVector dy) = g.Y p) →
        WeightedBound S z m (D * z ^ (n + 1) / s ^ d)
          (fun p => inner ℝ
            (fderiv ℝ (finiteAnsatz F U ℓ (n + 1) z) p
              (metricDirection (coordinateVector dx) (coordinateVector dy) b))
            (fderiv ℝ (finiteAnsatz F U ℓ (n + 1) z) p
              (metricDirection (coordinateVector dx) (coordinateVector dy) c)) -
            meanMetric g (coordinateVector dx) U n b c z p) := by
  obtain ⟨d, hd⟩ := compact_tangent_metric_tail hO hK hKO X Y R hXs hYs hRs
    (n + 1) (by omega) hX hY hR dx dy (b || c) (b && c) ℓ
  refine ⟨d, ?_⟩
  intro m B hB
  obtain ⟨D, hD, hb⟩ := hd m B hB
  refine ⟨D, hD, ?_⟩
  intro G s z hz hzs hs1 hG hGK hGb g U F hXg hYg hrep hinit hy hc hF hDX hDY
  have htail := hb G s z hz hzs hs1 hG hGK hGb g U hXg hYg hrep
  apply htail.congr
  intro p hp
  obtain ⟨hxx, hxy, hyy⟩ := g.finite_expansion_of_cancellation hF U hinit n
    (coordinateVector dx) hy hc ℓ hℓx hℓy hDX hDY z hz.ne' hp
  cases b <;> cases c
  · simp only [metricDirection, meanMetric, tangentFamily, Family.fastValue,
      Bool.and, Bool.or, Bool.false_eq_true, ↓reduceIte]
    change _ - _ = ∑ r ∈ _, z ^ r * (g.yyRemainder U (n + 1) r).val p _
    rw [hyy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · simp only [metricDirection, meanMetric, tangentFamily, Family.fastValue,
      Bool.and, Bool.or, Bool.false_eq_true, ↓reduceIte]
    rw [real_inner_comm]
    change _ - _ = ∑ r ∈ _, z ^ r * (g.xyRemainder (coordinateVector dx) U (n + 1) r).val p _
    rw [hxy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · simp only [metricDirection, meanMetric, tangentFamily, Family.fastValue,
      Bool.and, Bool.or, Bool.false_eq_true, ↓reduceIte]
    change _ - _ = ∑ r ∈ _, z ^ r * (g.xyRemainder (coordinateVector dx) U (n + 1) r).val p _
    rw [hxy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · simp only [metricDirection, meanMetric, tangentFamily, Family.fastValue,
      Bool.and, Bool.or, ↓reduceIte]
    change _ - _ = ∑ r ∈ _, z ^ r * (g.xxRemainder (coordinateVector dx) U (n + 1) r).val p _
    rw [hxx]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
end MetricPolynomial
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion
open CovarianceCorrector WeightedEstimates
namespace Loop
variable {O : TopologicalSpace.Opens LowJet} (l : Loop O)
public def meanCorrection {S : TopologicalSpace.Opens JetPolynomial.Base}
    (g : Geometry (E := Euclidean) S (coordinateVector 1))
    (U : ℕ → Family S Euclidean) (n : ℕ) (b c : Bool) (z : ℝ)
    (p : JetPolynomial.Base) : ℝ :=
  if b && c then
    ∑ r ∈ Finset.Ico 1 (n + 1), average ((g.xxCoefficient (coordinateVector 0) U r).val p) * z ^ r
  else if b || c then
    ∑ r ∈ Finset.Ico 1 (n + 1), average ((g.xyCoefficient (coordinateVector 0) U r).val p) * z ^ r
  else
    ∑ r ∈ Finset.Ico 1 (n + 1), average ((g.yyCoefficient U r).val p) * z ^ r
lemma meanMetric_eq {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) (U : ℕ → Family S Euclidean)
    (n : ℕ) (b c : Bool) (z : ℝ) {p : JetPolynomial.Base} (hp : p ∈ S) :
    let g := l.geometry G hG hGO
    MetricPolynomial.meanMetric g (coordinateVector 0) U n b c z p =
      inner ℝ
        (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
          (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
        (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
          (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) +
      (if b && c then l.amplitude (lowJet G p) ^ 2 else 0) + meanCorrection g U n b c z p := by
  dsimp only
  cases b <;> cases c <;>
    simp only [MetricPolynomial.meanMetric, meanCorrection, MetricPolynomial.metricDirection,
      Bool.and, Bool.or, Bool.false_eq_true, ↓reduceIte,
      euclidean_first_derivative hG, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [add_zero]; rfl
  · change inner ℝ (JetVelocityCoordinates.toEuclidean (tangent (lowJet G p))) (JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G p))) + _ = _
    rw [l.leading_xy (hGO hp), real_inner_comm (JetVelocityCoordinates.toEuclidean (slot 1 (lowJet G p))) (JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G p)))]
    simp only [add_zero]
  · change inner ℝ (JetVelocityCoordinates.toEuclidean (tangent (lowJet G p))) (JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G p))) + _ = _
    rw [l.leading_xy (hGO hp)]
    simp only [add_zero]
  · change (inner ℝ (JetVelocityCoordinates.toEuclidean (tangent (lowJet G p))) (JetVelocityCoordinates.toEuclidean (tangent (lowJet G p))) +
      l.q (lowJet G p)) + _ = _
    rw [l.leading_xx (hGO hp)]
theorem compact_surface_metric_error {S : TopologicalSpace.Opens JetPolynomial.Base}
    {K : Set LowJet} (hK : IsCompact K) (hKO : K ⊆ O)
    (n : ℕ) (b c : Bool) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hℓx : ℓ (coordinateVector 0) = 1) (hℓy : ℓ (coordinateVector 1) = 0) :
    ∃ d : ℕ, ∀ (m : ℕ) (B : ℝ), 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGK : MapsTo (lowJet G) S K) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s (m + (2 * (n + 1) + 1)) B (lowJet G) →
      let g := l.geometry G hG (fun _ hp => hKO (hGK hp))
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = g.initial → (g.yyCoefficient U 1).fluct = 0 →
        (∀ r, 1 ≤ r → r ≤ n →
          (g.xxCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.xyCoefficient (coordinateVector 0) U r).fluct = 0 ∧
          (g.yyCoefficient U (r + 1)).fluct = 0) →
        WeightedBound S z m (D * z ^ (n + 1) / s ^ d)
          (fun p => inner ℝ
            (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q)) U ℓ (n + 1) z) p
              (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) b))
            (fderiv ℝ (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q)) U ℓ (n + 1) z) p
              (MetricPolynomial.metricDirection (coordinateVector 0) (coordinateVector 1) c)) -
            MetricPolynomial.meanMetric g (coordinateVector 0) U n b c z p) := by
  have hd : ∀ J ∈ O, PeriodicCorrector.gramDet (yData J) (cData J) ≠ 0 := by
    intro J hJ
    rw [yData, cData, gram_toEuclidean]
    exact l.gram_ne J hJ
  have hRs := MetricPolynomial.coefficients_smooth O.isOpen yData_smooth cData_smooth
    (xData_smooth l) l.euclideanVelocity_smooth hd l.smoothQ (fun _ hJ => l.q_pos hJ)
    (fun _ hJ => l.euclideanVelocity_length hJ) 0 1 n
  obtain ⟨d, hb⟩ := MetricPolynomial.compact_metric_error (S := S) O.isOpen hK hKO
    (MetricPolynomial.longitudinal xData l.euclideanVelocity) (MetricPolynomial.transverse yData)
    (l.coefficientExpressions n)
    (MetricPolynomial.smooth_longitudinal (xData_smooth l) l.euclideanVelocity_smooth)
    (MetricPolynomial.smooth_transverse yData_smooth) hRs n (fun _ => le_rfl) (fun _ => le_rfl)
    (fun j _ a => MetricPolynomial.coefficients_order _ _ _ _ _ 0 1 n j a)
    0 1 b c ℓ hℓx hℓy
  refine ⟨d, ?_⟩
  intro m B hB
  obtain ⟨D, hD, hbound⟩ := hb m B hB
  refine ⟨D, hD, ?_⟩
  intro G hG hGK s z hz hzs hs1 hGs g U hrep hinit hy hc
  exact hbound G s z hz hzs hs1 hG hGK hGs g U (fun q => JetVelocityCoordinates.toEuclidean (G q))
    (MetricPolynomial.represents_longitudinal g xData l.euclideanVelocity (fun _ _ => rfl)
      (fun _ hp => l.geometry_velocity hG (fun _ hp => hKO (hGK hp)) hp))
    (MetricPolynomial.represents_transverse g yData (fun _ _ => rfl))
    hrep hinit hy hc (JetVelocityCoordinates.toEuclidean.contDiff.comp hG).contDiffOn
    (fun _ hp => l.geometry_dx hG (fun _ hp => hKO (hGK hp)) hp)
    (fun p _ => l.geometry_dy hG (fun _ hp => hKO (hGK hp)) p)
end Loop
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector
namespace Loop
variable {O : TopologicalSpace.Opens LowJet} (l : Loop O)
public def meanTangentExpression (n : ℕ) (b : Bool) : ℕ → VectorExpression :=
  MetricPolynomial.tangentExpression (MetricPolynomial.longitudinal xData l.euclideanVelocity)
    (MetricPolynomial.transverse yData) (l.coefficientExpressions n) 0 1 (n+1) b
public def meanPolynomial (n : ℕ) (b c : Bool) : Fin n → Expression := fun r =>
  (MetricPolynomial.finiteMetric (n+1) (r.val+1)
    (l.meanTangentExpression n (b || c)) (l.meanTangentExpression n (b && c))).mean
lemma coefficientExpressions_smooth (n i : ℕ) :
    (l.coefficientExpressions n i).SmoothCoeffs O :=
  MetricPolynomial.coefficients_smooth O.isOpen yData_smooth cData_smooth
    (xData_smooth l) l.euclideanVelocity_smooth
    (fun J hJ => by rw [yData,cData,gram_toEuclidean]; exact l.gram_ne J hJ)
    l.smoothQ (fun _ hJ => l.q_pos hJ) (fun _ hJ => l.euclideanVelocity_length hJ) 0 1 n i
lemma meanPolynomial_smooth (n : ℕ) (b c : Bool) (r : Fin n) :
    (l.meanPolynomial n b c r).SmoothCoeffs O := by
  apply Expression.smoothCoeffs_mean O.isOpen
  apply MetricPolynomial.smooth_finiteMetric
  all_goals
    intro i
    exact MetricPolynomial.smooth_tangentExpression O.isOpen
      (MetricPolynomial.smooth_longitudinal (xData_smooth l) l.euclideanVelocity_smooth)
      (MetricPolynomial.smooth_transverse yData_smooth) (l.coefficientExpressions_smooth n)
      0 1 (n+1) _ i
lemma meanPolynomial_order (n : ℕ) (b c : Bool) (r : Fin n) :
    (l.meanPolynomial n b c r).order ≤ 2*(n+1)+1 := by
  unfold meanPolynomial
  rw [Expression.order_mean]
  apply MetricPolynomial.order_finiteMetric (by omega)
  all_goals
    intro i hi a
    exact MetricPolynomial.order_tangentExpression (by omega)
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun j _ a => MetricPolynomial.coefficients_order _ _ _ _ _ 0 1 n j a)
      0 1 _ hi a
public def meanCoefficientValue {S : TopologicalSpace.Opens JetPolynomial.Base}
    (g : Geometry (E := Euclidean) S (coordinateVector 1))
    (U : ℕ → Family S Euclidean) (b c : Bool) (r : ℕ) (p : JetPolynomial.Base) : ℝ :=
  if b && c then average ((g.xxCoefficient (coordinateVector 0) U r).val p)
  else if b || c then average ((g.xyCoefficient (coordinateVector 0) U r).val p)
  else average ((g.yyCoefficient U r).val p)
lemma meanPolynomial_eval {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) (n : ℕ) (b c : Bool) (r : Fin n)
    (U : ℕ → Family S Euclidean)
    (hU : ∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i))
    {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    (l.meanPolynomial n b c r).eval G (p,t) =
      meanCoefficientValue (l.geometry G hG hGO) U b c (r.val+1) p := by
  let g := l.geometry G hG hGO
  have hX : VectorExpression.Represents G
      (MetricPolynomial.longitudinal xData l.euclideanVelocity) g.longitudinal :=
    MetricPolynomial.represents_longitudinal g xData l.euclideanVelocity (fun _ _ => rfl)
      (fun _ hp => l.geometry_velocity hG hGO hp)
  have hY : VectorExpression.Represents G (MetricPolynomial.transverse yData) g.transverse :=
    MetricPolynomial.represents_transverse g yData (fun _ _ => rfl)
  have hT (b : Bool) (i : ℕ) := MetricPolynomial.represents_tangentExpression
    O.isOpen hG hGO 0 1 g hX hY (l.coefficientExpressions_smooth n) hU (n+1) b i
  have hrep := MetricPolynomial.represents_finiteMetric (hT (b || c)) (hT (b && c))
    (n+1) (r.val+1)
  have hs := MetricPolynomial.smooth_finiteMetric
    (fun i => MetricPolynomial.smooth_tangentExpression O.isOpen
      (MetricPolynomial.smooth_longitudinal (xData_smooth l) l.euclideanVelocity_smooth)
      (MetricPolynomial.smooth_transverse yData_smooth) (l.coefficientExpressions_smooth n)
      0 1 (n+1) (b || c) i)
    (fun i => MetricPolynomial.smooth_tangentExpression O.isOpen
      (MetricPolynomial.smooth_longitudinal (xData_smooth l) l.euclideanVelocity_smooth)
      (MetricPolynomial.smooth_transverse yData_smooth) (l.coefficientExpressions_smooth n)
      0 1 (n+1) (b && c) i) (n+1) (r.val+1)
  unfold meanPolynomial meanTangentExpression
  rw [Expression.eval_mean O.isOpen hs G (hGO hp)]
  have hr : 0 < r.val+1 := by omega
  have hrn : r.val+1 < n+1 := by omega
  cases b <;> cases c
  all_goals
    simp only [Bool.and,Bool.or,meanCoefficientValue,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.and,Bool.or] at hrep
    simp_rw [hrep p hp,metricCoefficientFamily_apply]
  · change (∫ s in (0 : ℝ)..1, (g.yyPolynomial U (n+1) p (s : Period)).coeff (r.val+1)) =
      average ((g.yyCoefficient U (r.val+1)).val p)
    simp_rw [g.yyPolynomial_coeff U hr hrn.le]
    exact PeriodicPrimitive.integral_lift_eq_haar _
  · change (∫ s in (0 : ℝ)..1, (g.xyPolynomial (coordinateVector 0) U (n+1) p
      (s : Period)).coeff (r.val+1)) = average ((g.xyCoefficient (coordinateVector 0) U
        (r.val+1)).val p)
    simp_rw [g.xyPolynomial_coeff (coordinateVector 0) U hr hrn]
    exact PeriodicPrimitive.integral_lift_eq_haar _
  · change (∫ s in (0 : ℝ)..1, (g.xyPolynomial (coordinateVector 0) U (n+1) p
      (s : Period)).coeff (r.val+1)) = average ((g.xyCoefficient (coordinateVector 0) U
        (r.val+1)).val p)
    simp_rw [g.xyPolynomial_coeff (coordinateVector 0) U hr hrn]
    exact PeriodicPrimitive.integral_lift_eq_haar _
  · change (∫ s in (0 : ℝ)..1, (g.xxPolynomial (coordinateVector 0) U (n+1) p
      (s : Period)).coeff (r.val+1)) = average ((g.xxCoefficient (coordinateVector 0) U
        (r.val+1)).val p)
    simp_rw [g.xxPolynomial_coeff (coordinateVector 0) U hr hrn]
    exact PeriodicPrimitive.integral_lift_eq_haar _
lemma meanPolynomial_eval_sum {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) (n : ℕ) (b c : Bool)
    (U : ℕ → Family S Euclidean)
    (hU : ∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i))
    (z : ℝ) {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    Perturbation.eval (l.meanPolynomial n b c) z G (p,t) =
      meanCorrection (l.geometry G hG hGO) U n b c z p := by
  unfold Perturbation.eval
  simp_rw [l.meanPolynomial_eval hG hGO n b c _ U hU hp t]
  change (∑ r : Fin n, (fun j : ℕ => z^(j+1)*
    meanCoefficientValue (l.geometry G hG hGO) U b c (j+1) p) r.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => z^(j+1)*
    meanCoefficientValue (l.geometry G hG hGO) U b c (j+1) p)]
  have he := Finset.sum_Ico_add'
    (fun r => z^r*meanCoefficientValue (l.geometry G hG hGO) U b c r p) 0 n 1
  simp only [zero_add,Nat.Ico_zero_eq_range] at he
  rw [he]
  cases b <;> cases c <;>
    simp only [meanCoefficientValue,meanCorrection,Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
  all_goals exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
theorem meanMetric_eq_polynomial {S : TopologicalSpace.Opens JetPolynomial.Base}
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
      (if b && c then l.amplitude (lowJet G p)^2 else 0) +
        Perturbation.eval (l.meanPolynomial n b c) z G (p,0) := by
  rw [l.meanPolynomial_eval_sum hG hGO n b c U hU z hp 0]
  exact l.meanMetric_eq hG hGO U n b c z hp
theorem meanPolynomial_global_extension {Q : Set LowJet} (hQ : IsCompact Q)
    (hQO : Q ⊆ O) (n : ℕ) (b c : Bool) :
    ∃ P : Fin n → Expression,
      (∀ r, (P r).SmoothCoeffs univ) ∧
      (∀ r, (P r).order = (l.meanPolynomial n b c r).order) ∧
      (∀ r, (P r).loss = (l.meanPolynomial n b c r).loss) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (z : ℝ)
        (p : JetPolynomial.Base) (t : ℝ), lowJet G p ∈ Q →
        Perturbation.eval P z G (p,t) =
          Perturbation.eval (l.meanPolynomial n b c) z G (p,t) := by
  choose P hs ho hl he using fun r : Fin n =>
    Expression.exists_global_extension O.isOpen (l.meanPolynomial_smooth n b c r) hQ hQO
  refine ⟨P,hs,ho,hl,?_⟩
  intro G z p t hp
  unfold Perturbation.eval
  apply Finset.sum_congr rfl
  intro r _
  rw [he r G (p,t) hp]
end Loop
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.JetPolynomial.VectorExpression
open LocalPeriodicExpansion WeightedEstimates
public def coefficientDerivative (R : VectorExpression) (k : Fin 3) : VectorExpression :=
  ![R.slow 0,R.slow 1,R.angle] k
public def coefficientFamilyDerivative {S : TopologicalSpace.Opens Base}
    (U : Family S R4) (k : Fin 3) : Family S R4 :=
  ![U.slow (coordinateVector 0),U.slow (coordinateVector 1),U.angle] k
lemma coefficientDerivative_smooth {O : Set LowJet} (hO : IsOpen O) {R : VectorExpression}
    (hR : R.SmoothCoeffs O) (k : Fin 3) : (R.coefficientDerivative k).SmoothCoeffs O := by
  fin_cases k
  · exact fun a => Expression.smoothCoeffs_slow hO 0 (hR a)
  · exact fun a => Expression.smoothCoeffs_slow hO 1 (hR a)
  · exact fun a => Expression.smoothCoeffs_angle hO (hR a)
lemma coefficientDerivative_order {R : VectorExpression} {N : ℕ} (hN : 2 ≤ N)
    (hR : ∀ a, (R a).order ≤ N) (k : Fin 3) (a : Fin 4) :
    (R.coefficientDerivative k a).order ≤ N+1 := by
  fin_cases k
  · exact order_slow_le hN hR 0 a
  · exact order_slow_le hN hR 1 a
  · change (R a).angle.order ≤ N+1
    rw [Expression.order_angle]
    exact (hR a).trans (Nat.le_succ N)
lemma represents_coefficientDerivative {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hGO : MapsTo (lowJet G) S O)
    {R : VectorExpression} {U : Family S R4} (hRs : R.SmoothCoeffs O) (hR : Represents G R U)
    (k : Fin 3) : Represents G (R.coefficientDerivative k) (coefficientFamilyDerivative U k) := by
  fin_cases k
  · exact represents_slow hO hG hGO hRs hR 0
  · exact represents_slow hO hG hGO hRs hR 1
  · exact represents_angle hO hGO hRs hR
theorem compact_coefficient_two_jets {S : TopologicalSpace.Opens Base} {O Q : Set LowJet}
    (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (R : ℕ → VectorExpression) (L N : ℕ) (hN : 2 ≤ N)
    (hRs : ∀ i < L, (R i).SmoothCoeffs O) (hRo : ∀ i < L, ∀ a, (R i a).order ≤ N)
    (ℓ : Base →L[ℝ] ℝ) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : Base → Space) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      ContDiff ℝ ∞ G → MapsTo (lowJet G) S Q →
      WeightedBound S s (N+2) B (lowJet G) →
      ∀ U : ℕ → Family S R4, (∀ i < L, Represents G (R i) (U i)) →
      ∀ i < L, ∀ k j : Fin 3, ∀ p ∈ S,
        ‖(coefficientFamilyDerivative (U i) k).fastValue ℓ z p‖ ≤ D/s^loss ∧
        ‖(coefficientFamilyDerivative (coefficientFamilyDerivative (U i) k) j).fastValue ℓ z p‖ ≤
          D/s^loss := by
  classical
  let I := Bool × Fin 3 × Fin 3 × Fin L
  let R' : I → VectorExpression := fun a => if a.1 then
    ((R a.2.2.2).coefficientDerivative a.2.1).coefficientDerivative a.2.2.1
    else (R a.2.2.2).coefficientDerivative a.2.1
  have hR's (a : I) : (R' a).SmoothCoeffs O := by
    dsimp only [R']
    split_ifs
    · exact coefficientDerivative_smooth hO
        (coefficientDerivative_smooth hO (hRs _ a.2.2.2.isLt) _) _
    · exact coefficientDerivative_smooth hO (hRs _ a.2.2.2.isLt) _
  have hR'o (a : I) (v : Fin 4) : (R' a v).order ≤ N+2 := by
    dsimp only [R']
    split_ifs
    · exact coefficientDerivative_order (by omega)
        (coefficientDerivative_order hN (hRo _ a.2.2.2.isLt) _) _ v
    · exact (coefficientDerivative_order hN (hRo _ a.2.2.2.isLt) _ v).trans (by omega)
  let loss := Finset.univ.sup (fun a : I => Finset.univ.sup (fun v : Fin 4 => (R' a v).loss))
  have hl (a : I) (v : Fin 4) : (R' a v).loss ≤ loss :=
    (Finset.le_sup (f := fun v : Fin 4 => (R' a v).loss) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun a : I => Finset.univ.sup (fun v : Fin 4 => (R' a v).loss))
        (Finset.mem_univ a))
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := compact_finite_fast_bound (S := S) hO hQ hQO R' hR's (N+2) loss hR'o hl ℓ 0 B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGQ hb U hrep i hi k j p hp
  have hGO : MapsTo (lowJet G) S O := fun _ hx => hQO (hGQ hx)
  let U' : I → Family S R4 := fun a => if a.1 then
    coefficientFamilyDerivative (coefficientFamilyDerivative (U a.2.2.2) a.2.1) a.2.2.1
    else coefficientFamilyDerivative (U a.2.2.2) a.2.1
  have hrep' (a : I) : Represents G (R' a) (U' a) := by
    dsimp only [R',U']
    split_ifs
    · exact represents_coefficientDerivative hO hG hGO
        (coefficientDerivative_smooth hO (hRs _ a.2.2.2.isLt) _)
        (represents_coefficientDerivative hO hG hGO (hRs _ a.2.2.2.isLt) (hrep _ a.2.2.2.isLt) _) _
    · exact represents_coefficientDerivative hO hG hGO (hRs _ a.2.2.2.isLt) (hrep _ a.2.2.2.isLt) _
  have hh := hd G s z hz hzs hs1 hG hGQ (by simpa only [zero_add] using hb) U' hrep'
  exact ⟨(hh (false,k,j,⟨i,hi⟩)).norm_le hp,(hh (true,k,j,⟨i,hi⟩)).norm_le hp⟩
end ClosedSurfaceR4.JetPolynomial.VectorExpression
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma phaseSum_bound_of_coefficients (U : ℕ → Family A E)
    (ℓ : A →L[ℝ] ℝ) (L : ℕ) {z C : ℝ} {p : A}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hU : ∀ i < L, ‖(U i).fastValue ℓ z p‖ ≤ C) :
    ‖phaseSum U ℓ L z p‖ ≤ L*C := by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i ∈ Finset.range L, ‖z^i • (U i).fastValue ℓ z p‖ ≤
        ∑ _i ∈ Finset.range L, C := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
      exact (mul_le_mul_of_nonneg_left (hU i (Finset.mem_range.mp hi)) (pow_nonneg hz _)).trans
        (mul_le_of_le_one_left hC (pow_le_one₀ hz hz1))
    _ = L*C := by simp
lemma phaseSum_tail_bound_of_coefficients (U : ℕ → Family A E)
    (ℓ : A →L[ℝ] ℝ) (n : ℕ) {z C : ℝ} {p : A}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hU : ∀ i < n+1, ‖(U i).fastValue ℓ z p‖ ≤ C) :
    ‖phaseSum U ℓ (n+1) z p-(U 0).fastValue ℓ z p‖ ≤ (n*C)*z := by
  rw [phaseSum_leading,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
  have hh := phaseSum_bound_of_coefficients (fun i => U (i+1)) ℓ n hz hz1 hC
    (fun i hi => hU (i+1) (by omega))
  exact (mul_le_mul_of_nonneg_left hh hz).trans_eq (mul_comm _ _)
theorem transverse_profiles_of_coefficients {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (L : ℕ) {dy : A} (hy : ℓ dy = 0)
    {z C : ℝ} {p : A} (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hU : ∀ i < L, ‖((U i).slow dy).fastValue ℓ z p‖ ≤ C)
    (hUU : ∀ i < L, ‖(((U i).slow dy).slow dy).fastValue ℓ z p‖ ≤ C) :
    ‖directionalMap (finiteAnsatz F U ℓ L z) dy p-directionalMap F dy p‖ ≤ (L*C)*z ∧
    ‖directionalMap (directionalMap (finiteAnsatz F U ℓ L z) dy) dy p-
      directionalMap (directionalMap F dy) dy p‖ ≤ (L*C)*z := by
  constructor
  · rw [finiteAnsatz_directional hF U ℓ L hz.ne' dy]
    simp only [hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (phaseSum_bound_of_coefficients _ ℓ L hz.le hz1 hC hU) hz.le).trans_eq
      (mul_comm _ _)
  · rw [finiteAnsatz_second_transverse hF U ℓ L hz.ne' dy hy]
    simp only [hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (phaseSum_bound_of_coefficients _ ℓ L hz.le hz1 hC hUU) hz.le).trans_eq
      (mul_comm _ _)
end ClosedSurfaceR4.PeriodicExpansion
namespace ClosedSurfaceR4.LocalPeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : TopologicalSpace.Opens A}
lemma global_slow_eq_local (W : PeriodicExpansion.Family A E) (U : Family O E)
    (hW : W.val = U.val) (v : A) {p : A} (hp : p ∈ O) (t : Period) :
    (W.slow v).val p t = (U.slow v).val p t := by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [PeriodicExpansion.Family.slow_apply,Family.slow_apply U v hp,hW]
lemma global_slow_eq_local_of_eqOn (W : PeriodicExpansion.Family A E) (U : Family O E)
    (hW : ∀ p ∈ O, ∀ t : Period, W.val p t = U.val p t)
    (v : A) {p : A} (hp : p ∈ O) (t : Period) :
    (W.slow v).val p t = (U.slow v).val p t := by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [PeriodicExpansion.Family.slow_apply,Family.slow_apply U v hp]
  have he : (fun z : A × ℝ => W.val z.1 (z.2 : Period)) =ᶠ[nhds (p,s)]
      (fun z => U.val z.1 (z.2 : Period)) := by
    filter_upwards [(O.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩] with z hz
    exact hW z.1 hz.1 (z.2 : Period)
  exact congrArg (fun L : (A × ℝ) →L[ℝ] E => L (v,0)) he.fderiv_eq
end ClosedSurfaceR4.LocalPeriodicExpansion
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicExpansion
open CovarianceCorrector
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem longitudinal_profile_of_coefficients {F : A → E} (hF : ContDiff ℝ ∞ F)
    (U : ℕ → Family A E) (ℓ : A →L[ℝ] ℝ) (n : ℕ) {dx : A} (hx : ℓ dx = 1)
    {z C : ℝ} {p : A} (hz : 0 < z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hU : ∀ i < n+1, ‖((U i).slow dx).fastValue ℓ z p‖ ≤ C)
    (hA : ∀ i < n+1, ‖(U i).angle.fastValue ℓ z p‖ ≤ C) :
    ‖directionalMap (finiteAnsatz F U ℓ (n+1) z) dx p-
      (directionalMap F dx p+(U 0).angle.fastValue ℓ z p)‖ ≤ (2*(n+1)*C)*z := by
  have he : directionalMap (finiteAnsatz F U ℓ (n+1) z) dx p-
      (directionalMap F dx p+(U 0).angle.fastValue ℓ z p) =
      z • phaseSum (fun i => (U i).slow dx) ℓ (n+1) z p+
        (phaseSum (fun i => (U i).angle) ℓ (n+1) z p-(U 0).angle.fastValue ℓ z p) := by
    rw [finiteAnsatz_directional hF U ℓ (n+1) hz.ne' dx]
    simp only [hx,one_smul]
    abel
  rw [he]
  have hs := phaseSum_bound_of_coefficients (fun i => (U i).slow dx) ℓ (n+1) hz.le hz1 hC hU
  have ha := phaseSum_tail_bound_of_coefficients (fun i => (U i).angle) ℓ n hz.le hz1 hC hA
  calc
    _ ≤ ‖z • phaseSum (fun i => (U i).slow dx) ℓ (n+1) z p‖+
        ‖phaseSum (fun i => (U i).angle) ℓ (n+1) z p-(U 0).angle.fastValue ℓ z p‖ := norm_add_le _ _
    _ ≤ z*((n+1 : ℕ)*C)+(n*C)*z := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hz.le) ha
    _ ≤ (2*(n+1)*C)*z := by
      push_cast
      nlinarith [mul_nonneg hC hz.le]
end ClosedSurfaceR4.PeriodicExpansion
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem uniform_longitudinal_profile {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (hx : ℓ (coordinateVector 0) = 1) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q → ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
      ∀ p ∈ S,
        let F := fun q => JetVelocityCoordinates.toEuclidean (G q)
        let f := finiteAnsatz F U ℓ (n+1) z
        ‖PeriodicExpansion.directionalMap f (coordinateVector 0) p-
          (PeriodicExpansion.directionalMap F (coordinateVector 0) p+(U 0).angle.fastValue ℓ z p)‖ ≤
          D*z/s^loss := by
  obtain ⟨loss,hb⟩ := VectorExpression.compact_coefficient_two_jets (S := S) O.isOpen hQ hQO
    (l.coefficientExpressions n) (n+1) (2*n+2) (by omega)
    (fun i _ => l.coefficientExpressions_smooth n i)
    (fun i hi a => (MetricPolynomial.coefficients_order _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := hb B hB
  refine ⟨2*(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W := globalCoefficients U hU
  have hc := hd G s z hz hzs hs1 hG hGQ hGb U (fun i _ => hrep i)
  have hC : 0 ≤ D/s^loss := div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hfirst (i : ℕ) (hi : i < n+1) :
      ‖((W i).slow (coordinateVector 0)).fastValue ℓ z p‖ ≤ D/s^loss := by
    change ‖((W i).slow (coordinateVector 0)).val p ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [global_slow_eq_local (W i) (U i) rfl (coordinateVector 0) hp]
    exact (hc i hi 0 0 p hp).1
  have hangle (i : ℕ) (hi : i < n+1) :
      ‖(W i).angle.fastValue ℓ z p‖ ≤ D/s^loss := by
    change ‖(W i).angle.val p ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [global_angle_eq_local (W i) (U i) rfl hp]
    exact (hc i hi 2 0 p hp).1
  have hout := PeriodicExpansion.longitudinal_profile_of_coefficients
    (JetVelocityCoordinates.toEuclidean.contDiff.comp hG) W ℓ n hx hz (hzs.trans hs1) hC hfirst hangle
  have he : (2*((n : ℝ)+1))*(D/s^loss)*z = (2*((n : ℝ)+1))*D*z/s^loss := by ring
  rw [he] at hout
  have hangle0 : (W 0).angle.fastValue ℓ z p = (U 0).angle.fastValue ℓ z p :=
    global_angle_eq_local (W 0) (U 0) rfl hp _
  rw [hangle0] at hout
  simpa only [W,globalCoefficients_finiteAnsatz,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.VectorExpression
open LocalPeriodicExpansion WeightedEstimates
public def transverse (R : VectorExpression) (second : Bool) : VectorExpression :=
  if second then (R.slow 1).slow 1 else R.slow 1
public def transverseFamily {S : TopologicalSpace.Opens Base} (U : Family S R4) (second : Bool) : Family S R4 :=
  if second then (U.slow (coordinateVector 1)).slow (coordinateVector 1) else U.slow (coordinateVector 1)
lemma transverse_smooth {O : Set LowJet} (hO : IsOpen O) {R : VectorExpression}
    (hR : R.SmoothCoeffs O) (second : Bool) : (R.transverse second).SmoothCoeffs O := by
  have h1 : (R.slow 1).SmoothCoeffs O := fun a => Expression.smoothCoeffs_slow hO 1 (hR a)
  cases second
  · exact h1
  · exact fun a => Expression.smoothCoeffs_slow hO 1 (h1 a)
lemma transverse_order {R : VectorExpression} {N : ℕ} (hN : 2 ≤ N)
    (hR : ∀ a, (R a).order ≤ N) (second : Bool) (a : Fin 4) :
    (R.transverse second a).order ≤ N+2 := by
  have h1 := order_slow_le hN hR 1
  cases second
  · exact (h1 a).trans (by omega)
  · exact order_slow_le (by omega) h1 1 a
lemma represents_transverse {S : TopologicalSpace.Opens Base} {O : Set LowJet}
    (hO : IsOpen O) {G : Base → Space} (hG : ContDiff ℝ ∞ G) (hGO : MapsTo (lowJet G) S O)
    {R : VectorExpression} {U : Family S R4} (hRs : R.SmoothCoeffs O) (hR : Represents G R U)
    (second : Bool) : Represents G (R.transverse second) (transverseFamily U second) := by
  have h1 := represents_slow hO hG hGO hRs hR 1
  cases second
  · exact h1
  · exact represents_slow hO hG hGO
      (fun a => Expression.smoothCoeffs_slow hO 1 (hRs a)) h1 1
theorem compact_transverse_coefficients {S : TopologicalSpace.Opens Base} {O Q : Set LowJet}
    (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (R : ℕ → VectorExpression) (L N : ℕ) (hN : 2 ≤ N)
    (hRs : ∀ i < L, (R i).SmoothCoeffs O) (hRo : ∀ i < L, ∀ a, (R i a).order ≤ N)
    (ℓ : Base →L[ℝ] ℝ) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : Base → Space) (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      ContDiff ℝ ∞ G → MapsTo (lowJet G) S Q →
      WeightedBound S s (N+2) B (lowJet G) →
      ∀ U : ℕ → Family S R4, (∀ i < L, Represents G (R i) (U i)) →
      ∀ i < L, ∀ second : Bool, ∀ p ∈ S,
        ‖(transverseFamily (U i) second).fastValue ℓ z p‖ ≤ D/s^loss := by
  classical
  let R' : Bool × Fin L → VectorExpression := fun j => (R j.2).transverse j.1
  let loss := Finset.univ.sup (fun j : Bool × Fin L => Finset.univ.sup (fun a : Fin 4 => (R' j a).loss))
  have hl (j : Bool × Fin L) (a : Fin 4) : (R' j a).loss ≤ loss :=
    (Finset.le_sup (f := fun a : Fin 4 => (R' j a).loss) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun j : Bool × Fin L => Finset.univ.sup (fun a : Fin 4 => (R' j a).loss))
        (Finset.mem_univ j))
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := compact_finite_fast_bound (S := S) hO hQ hQO R'
    (fun j => transverse_smooth hO (hRs j.2 j.2.isLt) j.1) (N+2) loss
    (fun j a => transverse_order hN (hRo j.2 j.2.isLt) j.1 a) hl ℓ 0 B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGQ hb U hrep i hi second p hp
  have hGO : MapsTo (lowJet G) S O := fun _ hx => hQO (hGQ hx)
  have hh := hd G s z hz hzs hs1 hG hGQ (by simpa only [zero_add] using hb)
    (fun j : Bool × Fin L => transverseFamily (U j.2) j.1)
    (fun j => represents_transverse hO hG hGO (hRs j.2 j.2.isLt) (hrep j.2 j.2.isLt) j.1)
    (second,⟨i,hi⟩)
  exact hh.norm_le hp
end ClosedSurfaceR4.JetPolynomial.VectorExpression
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector WeightedEstimates
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
theorem uniform_transverse_profiles {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (hy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q → ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
      ∀ p ∈ S,
        let F := fun q => JetVelocityCoordinates.toEuclidean (G q)
        let f := finiteAnsatz F U ℓ (n+1) z
        ‖PeriodicExpansion.directionalMap f (coordinateVector 1) p-
          PeriodicExpansion.directionalMap F (coordinateVector 1) p‖ ≤ D*z/s^loss ∧
        ‖PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 1))
            (coordinateVector 1) p-
          PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap F (coordinateVector 1))
            (coordinateVector 1) p‖ ≤ D*z/s^loss := by
  obtain ⟨loss,hb⟩ := VectorExpression.compact_transverse_coefficients (S := S) O.isOpen hQ hQO
    (l.coefficientExpressions n) (n+1) (2*n+2) (by omega)
    (fun i _ => l.coefficientExpressions_smooth n i)
    (fun i hi a => (MetricPolynomial.coefficients_order _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := hb B hB
  refine ⟨(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W := globalCoefficients U hU
  have hw1 (i : ℕ) (q : JetPolynomial.Base) (hq : q ∈ S) (t : Period) :
      ((W i).slow (coordinateVector 1)).val q t =
        ((U i).slow (coordinateVector 1)).val q t :=
    global_slow_eq_local (W i) (U i) rfl (coordinateVector 1) hq t
  have hw2 (i : ℕ) (q : JetPolynomial.Base) (hq : q ∈ S) (t : Period) :
      (((W i).slow (coordinateVector 1)).slow (coordinateVector 1)).val q t =
        (((U i).slow (coordinateVector 1)).slow (coordinateVector 1)).val q t :=
    global_slow_eq_local_of_eqOn ((W i).slow (coordinateVector 1))
      ((U i).slow (coordinateVector 1)) (hw1 i) (coordinateVector 1) hq t
  have hc := hd G s z hz hzs hs1 hG hGQ hGb U (fun i _ => hrep i)
  have hC : 0 ≤ D/s^loss := div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hfirst (i : ℕ) (hi : i < n+1) :
      ‖((W i).slow (coordinateVector 1)).fastValue ℓ z p‖ ≤ D/s^loss := by
    change ‖((W i).slow (coordinateVector 1)).val p ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [hw1 i p hp]
    exact hc i hi false p hp
  have hsecond (i : ℕ) (hi : i < n+1) :
      ‖(((W i).slow (coordinateVector 1)).slow (coordinateVector 1)).fastValue ℓ z p‖ ≤ D/s^loss := by
    change ‖(((W i).slow (coordinateVector 1)).slow (coordinateVector 1)).val p
      ((ℓ p/z : ℝ) : Period)‖ ≤ _
    rw [hw2 i p hp]
    exact hc i hi true p hp
  have hout := PeriodicExpansion.transverse_profiles_of_coefficients
    (JetVelocityCoordinates.toEuclidean.contDiff.comp hG) W ℓ (n+1) hy hz (hzs.trans hs1) hC hfirst hsecond
  have he : ((n+1 : ℕ) : ℝ)*(D/s^loss)*z = ((n+1 : ℕ) : ℝ)*D*z/s^loss := by ring
  rw [he] at hout
  simpa only [W,globalCoefficients_finiteAnsatz,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates LocalPeriodicExpansion CovarianceCorrector
open WeightedEstimates NormalFrame
variable {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
public def primitiveNormalTriple (f : JetPolynomial.Base → Euclidean) (p : JetPolynomial.Base) :
    VelocityFrame.NormalTriple :=
  ![spaceCoordinates (fderiv ℝ f p (coordinateVector 0)),
    spaceCoordinates (fderiv ℝ f p (coordinateVector 1)),
    spaceCoordinates (fderiv ℝ (fun q => fderiv ℝ f q (coordinateVector 1))
      p (coordinateVector 1))]
lemma geometry_longitudinal_coordinates {S : TopologicalSpace.Opens JetPolynomial.Base}
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (hGO : MapsTo (lowJet G) S O) {p : JetPolynomial.Base} (hp : p ∈ S) (t : ℝ) :
    spaceCoordinates ((l.geometry G hG hGO).longitudinal.val p (t : Period)) =
      VelocityFrame.leadingTangent (slot 1 (lowJet G p)) (slot 2 (lowJet G p))
        (slot 6 (lowJet G p)) (l.velocity (lowJet G p,t)) := by
  rw [LocalPeriodicExpansion.Geometry.longitudinal,Family.add_apply,
    Family.constant_apply _ _ hp,map_add,l.geometry_velocity hG hGO hp,
    l.euclideanVelocity_apply (hGO hp)]
  change spaceCoordinates (JetVelocityCoordinates.toEuclidean (tangent (lowJet G p)))+
    l.velocity (lowJet G p,t) = _
  simp only [JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply,
    tangent,normal,VelocityFrame.leadingTangent]
theorem uniform_primitive_normal_triple {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hx : ℓ (coordinateVector 0) = 1) (hy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGQ : MapsTo (lowJet G) S Q),
      ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = (l.geometry G hG (fun _ hp => hQO (hGQ hp))).initial →
      ∀ p ∈ S,
        ‖primitiveNormalTriple (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
            U ℓ (n+1) z) p-
          ![VelocityFrame.leadingTangent (slot 1 (lowJet G p)) (slot 2 (lowJet G p))
            (slot 6 (lowJet G p)) (l.velocity (lowJet G p,ℓ p/z)),
            slot 2 (lowJet G p),slot 6 (lowJet G p)]‖ ≤ D*z/s^loss := by
  obtain ⟨lx,hxb⟩ := l.uniform_longitudinal_profile (S := S) hQ hQO n ℓ hx
  obtain ⟨ly,hyb⟩ := l.uniform_transverse_profiles (S := S) hQ hQO n ℓ hy
  refine ⟨max lx ly,?_⟩
  intro B hB
  obtain ⟨Dx,hDx,hxb⟩ := hxb B hB
  obtain ⟨Dy,hDy,hyb⟩ := hyb B hB
  let D := ‖spaceCoordinates.toContinuousLinearMap‖*(Dx+Dy)
  refine ⟨D,mul_nonneg (norm_nonneg _) (add_nonneg hDx hDy),?_⟩
  intro G hG hGQ s z hz hzs hs1 hb U hU hrep hinit p hp
  have hs : 0 < s := hz.trans_le hzs
  have hGO : MapsTo (lowJet G) S O := fun _ hq => hQO (hGQ hq)
  let F := fun q => JetVelocityCoordinates.toEuclidean (G q)
  let f := finiteAnsatz F U ℓ (n+1) z
  let g := l.geometry G hG hGO
  have hbound (C : ℝ) (hC : 0 ≤ C) (hC' : C ≤ Dx+Dy)
      (d : ℕ) (hd : d ≤ max lx ly) : C*z/s^d ≤ (Dx+Dy)*z/s^(max lx ly) := by
    calc
      _ ≤ C*z/s^(max lx ly) := div_le_div_of_nonneg_left (mul_nonneg hC hz.le)
        (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hd)
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hz.le)
        (pow_nonneg hs.le _)
  have hxerr := (hxb G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dx hDx (by linarith) lx (le_max_left _ _))
  obtain ⟨hyerr,hyyerr⟩ := hyb G hG hGQ s z hz hzs hs1 hb U hU hrep p hp
  have hdy := hbound Dy hDy (by linarith) ly (le_max_right _ _)
  replace hyerr := hyerr.trans hdy
  replace hyyerr := hyyerr.trans hdy
  let W := globalCoefficients U hU
  have hW : (W 0).val = g.initial.val := by
    change (U 0).val = g.initial.val
    rw [hinit]
  have hx0 := g.initial_global_longitudinal (W 0) hW (coordinateVector 0)
    (fun q hq => l.geometry_dx hG hGO hq) hp ((ℓ p/z : ℝ) : Period)
  rw [global_angle_eq_local (W 0) (U 0) rfl hp] at hx0
  change PeriodicExpansion.directionalMap F (coordinateVector 0) p+
    (U 0).angle.fastValue ℓ z p = g.longitudinal.val p ((ℓ p/z : ℝ) : Period) at hx0
  rw [hx0] at hxerr
  have hy0 : PeriodicExpansion.directionalMap F (coordinateVector 1) =
      fun q => JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G q)) := by
    funext q
    exact euclidean_first_derivative hG 1 q
  rw [hy0] at hyerr hyyerr
  change ‖PeriodicExpansion.directionalMap f (coordinateVector 1) p-
    JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G p))‖ ≤ _ at hyerr
  change ‖PeriodicExpansion.directionalMap (PeriodicExpansion.directionalMap f (coordinateVector 1))
    (coordinateVector 1) p-fderiv ℝ (fun q =>
      JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G q))) p (coordinateVector 1)‖ ≤ _ at hyyerr
  rw [euclidean_y_derivative hG] at hyyerr
  have hcoord {u v : Euclidean} (he : ‖u-v‖ ≤ (Dx+Dy)*z/s^(max lx ly)) :
      ‖spaceCoordinates u-spaceCoordinates v‖ ≤ D*z/s^(max lx ly) := by
    calc
      _ = ‖spaceCoordinates (u-v)‖ := by rw [map_sub]
      _ ≤ ‖spaceCoordinates.toContinuousLinearMap‖*‖u-v‖ :=
        spaceCoordinates.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖spaceCoordinates.toContinuousLinearMap‖*((Dx+Dy)*z/s^(max lx ly)) :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = _ := by dsimp [D]; ring
  have hxc := hcoord hxerr
  rw [l.geometry_longitudinal_coordinates hG hGO hp] at hxc
  have hyc := hcoord hyerr
  have hyyc := hcoord hyyerr
  simp only [JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.apply_symm_apply] at hyc hyyc
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
    (add_nonneg hDx hDy)) hz.le) (pow_nonneg hs.le _))).mpr ?_
  intro k
  fin_cases k
  · exact hxc
  · exact hyc
  · exact hyyc
theorem uniform_primitive_normal_geometry {S : TopologicalSpace.Opens JetPolynomial.Base}
    {Q : Set LowJet} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (n : ℕ) (ℓ : JetPolynomial.Base →L[ℝ] ℝ)
    (hx : ℓ (coordinateVector 0) = 1) (hy : ℓ (coordinateVector 1) = 0) :
    ∃ loss : ℕ, ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (hGQ : MapsTo (lowJet G) S Q),
      ∀ (s z : ℝ), 0 < z → z ≤ s → s ≤ 1 →
      WeightedBound S s ((2*n+2)+2) B (lowJet G) → D*z/s^loss < ε →
      ∀ U : ℕ → Family S Euclidean,
        (∀ i, ContDiff ℝ ∞ (fun y : JetPolynomial.Base × ℝ => (U i).val y.1 (y.2 : Period))) →
        (∀ i, VectorExpression.Represents G (l.coefficientExpressions n i) (U i)) →
        U 0 = (l.geometry G hG (fun _ hp => hQO (hGQ hp))).initial →
      ∀ p ∈ S,
        let H := primitiveNormalTriple (finiteAnsatz (fun q => JetVelocityCoordinates.toEuclidean (G q))
          U ℓ (n+1) z) p
        gramDet (H 0) (H 1) ≠ 0 ∧ c < ‖realNormalPart (H 0) (H 1) (H 2)‖ := by
  obtain ⟨loss,hb⟩ := l.uniform_primitive_normal_triple (S := S) hQ hQO n ℓ hx hy
  obtain ⟨ε,c,hε,hc,hn⟩ := l.compact_normal_margin hQ hQO
  refine ⟨loss,ε,c,hε,hc,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩ := hb B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hbound hsmall U hU hrep hinit p hp
  exact hn _ (hGQ hp) (ℓ p/z) _
    ((hd G hG hGQ s z hz hzs hs1 hbound U hU hrep hinit p hp).trans_lt hsmall)
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open RealModes JetPolynomial JetVelocityCoordinates SurfaceJetCoordinates
lemma primitiveNormalTriple_toEuclidean {G : JetPolynomial.Base → JetPolynomial.Space}
    (hG : ContDiff ℝ ∞ G) (p : JetPolynomial.Base) :
    primitiveNormalTriple (fun q => JetVelocityCoordinates.toEuclidean (G q)) p =
      ![slot 1 (lowJet G p),slot 2 (lowJet G p),slot 6 (lowJet G p)] := by
  have hy : (fun q => fderiv ℝ (fun r => JetVelocityCoordinates.toEuclidean (G r)) q
      (coordinateVector 1)) = fun q => JetVelocityCoordinates.toEuclidean (slot 2 (lowJet G q)) :=
    funext (euclidean_first_derivative hG 1)
  ext k a
  fin_cases k
  · change spaceCoordinates (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
      (coordinateVector 0)) a = _
    rw [euclidean_first_derivative hG]
    rfl
  · change spaceCoordinates (fderiv ℝ (fun q => JetVelocityCoordinates.toEuclidean (G q)) p
      (coordinateVector 1)) a = _
    rw [euclidean_first_derivative hG]
    rfl
  · change spaceCoordinates (fderiv ℝ
      (fun q => fderiv ℝ (fun r => JetVelocityCoordinates.toEuclidean (G r)) q
        (coordinateVector 1)) p (coordinateVector 1)) a = _
    rw [hy,euclidean_y_derivative hG]
    rfl
lemma primitiveNormalTriple_chart {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : JetPolynomial.Base) :
    primitiveNormalTriple (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) p =
      ![realTwoJet F (baseEquiv p) 0,realTwoJet F (baseEquiv p) 1,
        realTwoJet F (baseEquiv p) 4] := by
  have he := primitiveNormalTriple_toEuclidean (hF.comp baseEquiv.contDiff) p
  simp only [Function.comp_apply] at he
  rw [he]
  have hh := decode_lowJet hF p
  ext k a
  fin_cases k
  · exact congrArg (fun J : CollarVelocity.JetBase => J.2 0 a) hh
  · exact congrArg (fun J : CollarVelocity.JetBase => J.2 1 a) hh
  · exact congrArg (fun J : CollarVelocity.JetBase => J.2 4 a) hh
theorem good_phase_of_primitive_normal {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : JetPolynomial.Base)
    (hD :
      let H := primitiveNormalTriple
        (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) p
      NormalFrame.gramDet (H 0) (H 1) ≠ 0)
    (hB :
      let H := primitiveNormalTriple
        (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) p
      realNormalPart (H 0) (H 1) (H 2) ≠ 0) :
    Function.Injective (fderiv ℝ F (baseEquiv p)) ∧
      PhaseGeometry.Good (realSecondTensor F (baseEquiv p)) SmallModes.dx := by
  dsimp only at hD hB
  rw [primitiveNormalTriple_chart hF] at hD hB
  change realSecondForm F SmallModes.dy SmallModes.dy (baseEquiv p) ≠ 0 at hB
  refine ⟨injective_of_gramDet_ne_zero _ hD,?_,?_⟩
  · intro hz
    exact one_ne_zero (congrArg Prod.fst hz)
  · simpa [PhaseGeometry.secondQuadratic,realSecondTensor,SmallModes.dx,SmallModes.dy] using hB
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m8 : Prop := ∀ {F : OAI.ClosedSurfaceR4.RealModes.RField 4}, ContDiff ℝ ∞ F → ∀ (p : OAI.ClosedSurfaceR4.JetPolynomial.Base), (have H := OAI.ClosedSurfaceR4.SurfaceVelocityFamily.Loop.primitiveNormalTriple (fun q => OAI.ClosedSurfaceR4.JetVelocityCoordinates.toEuclidean (F (OAI.ClosedSurfaceR4.SurfaceJetCoordinates.baseEquiv q))) p; OAI.ClosedSurfaceR4.NormalFrame.gramDet (H 0) (H 1) ≠ 0) → (have H := OAI.ClosedSurfaceR4.SurfaceVelocityFamily.Loop.primitiveNormalTriple (fun q => OAI.ClosedSurfaceR4.JetVelocityCoordinates.toEuclidean (F (OAI.ClosedSurfaceR4.SurfaceJetCoordinates.baseEquiv q))) p; OAI.ClosedSurfaceR4.RealModes.realNormalPart (H 0) (H 1) (H 2) ≠ 0) → Function.Injective ⇑(fderiv ℝ F (OAI.ClosedSurfaceR4.SurfaceJetCoordinates.baseEquiv p)) ∧ OAI.ClosedSurfaceR4.PhaseGeometry.Good (OAI.ClosedSurfaceR4.RealModes.realSecondTensor F (OAI.ClosedSurfaceR4.SurfaceJetCoordinates.baseEquiv p)) OAI.ClosedSurfaceR4.SmallModes.dx
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m8
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 => h a0 a1 a2 a3 a4 a5 a6 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
