import OMAReductions.R_mo_78026_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean
local instance coordinateFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coordinateFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance coordinateDualAdd : ContinuousAdd (Plane →L[ℝ] ℝ) := inferInstance
local instance coordinateDualSmul : ContinuousSMul ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance coordinateFiberGroup : AddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
  coordinateFiberNormed.toAddCommGroup
public def planeFirst : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp planeCoordinates.toContinuousLinearMap
public def planeSecond : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp planeCoordinates.toContinuousLinearMap
public def fiberToThree : TensorFiber →L[ℝ] Tensor :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B k => B (planeCoordinates.symm (firstDirection k))
      (planeCoordinates.symm (secondDirection k))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
lemma fiberToThree_apply (B : TensorFiber) (k : Fin 3) :
    fiberToThree B k = B (planeCoordinates.symm (firstDirection k))
      (planeCoordinates.symm (secondDirection k)) := rfl
public def fiberFromThree : Tensor →L[ℝ] TensorFiber :=
  (ContinuousLinearMap.proj 0).smulRight (planeFirst.smulRight planeFirst) +
  (ContinuousLinearMap.proj 1).smulRight
    (planeFirst.smulRight planeSecond + planeSecond.smulRight planeFirst) +
  (ContinuousLinearMap.proj 2).smulRight (planeSecond.smulRight planeSecond)
lemma fiberFromThree_apply (H : Tensor) (v w : Plane) :
    fiberFromThree H v w = evaluate H (planeCoordinates v) (planeCoordinates w) := by
  simp [fiberFromThree, planeFirst, planeSecond, evaluate]
  ring
lemma fiberToThree_fromThree (H : Tensor) : fiberToThree (fiberFromThree H) = H := by
  ext k
  change fiberFromThree H (planeCoordinates.symm (firstDirection k))
    (planeCoordinates.symm (secondDirection k)) = H k
  rw [fiberFromThree_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate, firstDirection, secondDirection, SmallModes.dx, SmallModes.dy]
lemma plane_basis_expansion (v : Plane) :
    v = (planeCoordinates v).1 • planeCoordinates.symm SmallModes.dx +
      (planeCoordinates v).2 • planeCoordinates.symm SmallModes.dy := by
  apply planeCoordinates.injective
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  exact RealModes.base_decomposition (planeCoordinates v)
lemma fiberFromThree_toThree (B : TensorFiber) (hB : ∀ v w, B v w = B w v) :
    fiberFromThree (fiberToThree B) = B := by
  ext v w
  rw [fiberFromThree_apply]
  have hcross := hB (planeCoordinates.symm SmallModes.dy) (planeCoordinates.symm SmallModes.dx)
  conv_rhs => rw [plane_basis_expansion v, plane_basis_expansion w]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  simp only [evaluate, fiberToThree_apply]
  simp only [firstDirection, secondDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead]
  dsimp
  rw [hcross]
  ring
lemma fiberFromThree_symmetric (H : Tensor) (v w : Plane) :
    fiberFromThree H v w = fiberFromThree H w v := by
  rw [fiberFromThree_apply, fiberFromThree_apply]
  simp only [evaluate]
  ring
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable (e : A.centers → Trivialization F (TotalSpace.proj : TotalSpace F E → M))
  [∀ i, MemTrivializationAtlas (e i)]
lemma bundleLocalize_add (i : A.centers) (u v : ∀ x, E x) :
    A.bundleLocalize e i (u + v) = A.bundleLocalize e i u + A.bundleLocalize e i v := by
  funext x
  by_cases hx : x ∈ (chart (i : M)).target <;>
    simp [bundleLocalize, localize, bundleComponent, hx, smul_add]
lemma bundleLocalize_smul (i : A.centers) (a : ℝ) (u : ∀ x, E x) :
    A.bundleLocalize e i (a • u) = a • A.bundleLocalize e i u := by
  funext x
  by_cases hx : x ∈ (chart (i : M)).target <;>
    simp [bundleLocalize, localize, bundleComponent, hx, smul_smul, mul_comm]
lemma bundleRestore_add (i : A.centers) (f g : Base → F) :
    A.bundleRestore e i (f + g) = A.bundleRestore e i f + A.bundleRestore e i g := by
  funext x
  simp only [bundleRestore, Pi.add_apply, map_add, smul_add]
lemma bundleRestore_smul (i : A.centers) (a : ℝ) (f : Base → F) :
    A.bundleRestore e i (a • f) = a • A.bundleRestore e i f := by
  funext x
  simp only [bundleRestore, Pi.smul_apply, map_smul, smul_smul]
  rw [mul_comm]
lemma bundleSmooth_smul (r : ℕ) (s a : ℝ) (u : ∀ x, E x) :
    A.bundleSmooth e r s (a • u) = a • A.bundleSmooth e r s u := by
  funext x
  simp only [bundleSmooth, A.bundleLocalize_smul, finiteSmooth_smul,
    A.bundleRestore_smul, Pi.smul_apply, Finset.smul_sum]
variable [ContMDiffVectorBundle ∞ F E planeModel] [CompactSpace M]
variable (hdomain : ∀ i : A.centers, (chart (i : M)).source ⊆ (e i).baseSet)
include hdomain
lemma bundleSmooth_add (r : ℕ) {s : ℝ} (hs : 0 < s) {u v : ∀ x, E x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u x)))
    (hv : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (v x))) :
    A.bundleSmooth e r s (u + v) = A.bundleSmooth e r s u + A.bundleSmooth e r s v := by
  funext x
  simp only [bundleSmooth, A.bundleLocalize_add]
  have hi (i : A.centers) := finiteSmooth_add r hs
    (A.bundleLocalize_smooth e hdomain i hu) (A.bundleLocalize_smooth e hdomain i hv)
  simp only [hi, A.bundleRestore_add, Pi.add_apply, Finset.sum_add_distrib]
  rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates
open JetPolynomial (Base)
local instance meanModelNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance meanModelSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance meanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance meanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance sectionTensorNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance sectionTensorSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorEncode (u : ∀ x : M, CovariantTwoTensor x) : Base → A.centers → TensorFiber :=
  fun x i => A.bundleLocalize A.tensorTriv i u x
public def tensorDecode (f : Base → A.centers → TensorFiber) : ∀ x : M, CovariantTwoTensor x :=
  fun x => ∑ i : A.centers, A.bundleRestore A.tensorTriv i (fun y => f y i) x
lemma tensorDecode_encode (u : ∀ x : M, CovariantTwoTensor x) :
    A.tensorDecode (A.tensorEncode u) = u := by
  funext x
  exact A.bundle_sum_restore_localize A.tensorTriv A.tensorTriv_domain u x
lemma tensorEncode_add (u v : ∀ x : M, CovariantTwoTensor x) :
    A.tensorEncode (u + v) = A.tensorEncode u + A.tensorEncode v := by
  funext x i
  exact congrFun (A.bundleLocalize_add A.tensorTriv i u v) x
lemma tensorEncode_smul (a : ℝ) (u : ∀ x : M, CovariantTwoTensor x) :
    A.tensorEncode (a • u) = a • A.tensorEncode u := by
  funext x i
  exact congrFun (A.bundleLocalize_smul A.tensorTriv i a u) x
lemma tensorDecode_add (f g : Base → A.centers → TensorFiber) :
    A.tensorDecode (f + g) = A.tensorDecode f + A.tensorDecode g := by
  funext x
  simp only [tensorDecode, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.bundleRestore_add A.tensorTriv i (fun y => f y i) (fun y => g y i)) x
lemma tensorDecode_smul (a : ℝ) (f : Base → A.centers → TensorFiber) :
    A.tensorDecode (a • f) = a • A.tensorDecode f := by
  funext x
  simp only [tensorDecode, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.bundleRestore_smul A.tensorTriv i a (fun y => f y i)) x
lemma tensorEncode_sub (u v : ∀ x : M, CovariantTwoTensor x) :
    A.tensorEncode (u - v) = A.tensorEncode u - A.tensorEncode v := by
  funext x i
  change A.bundleLocalize A.tensorTriv i (u - v) x =
    A.bundleLocalize A.tensorTriv i u x - A.bundleLocalize A.tensorTriv i v x
  by_cases hx : x ∈ (chart (i : M)).target
  · simp only [bundleLocalize, localize, indicator_of_mem hx, bundleComponent,
      Pi.sub_apply, map_sub, smul_sub]
  · simp only [bundleLocalize, localize, indicator_of_notMem hx, sub_self]
lemma tensorDecode_sub (f g : Base → A.centers → TensorFiber) :
    A.tensorDecode (f - g) = A.tensorDecode f - A.tensorDecode g := by
  funext x
  simp only [tensorDecode, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [bundleRestore, map_sub, smul_sub]
public def tensorProject (f : Base → A.centers → TensorFiber) : Base → A.centers → TensorFiber :=
  A.tensorEncode (A.tensorDecode f)
lemma tensorProject_encode (u : ∀ x : M, CovariantTwoTensor x) :
    A.tensorProject (A.tensorEncode u) = A.tensorEncode u := by
  unfold tensorProject
  rw [A.tensorDecode_encode]
lemma tensorProject_idempotent (f : Base → A.centers → TensorFiber) :
    A.tensorProject (A.tensorProject f) = A.tensorProject f :=
  A.tensorProject_encode _
variable [CompactSpace M]
lemma tensorEncode_smooth {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x))) : ContDiff ℝ ∞ (A.tensorEncode u) := by
  apply contDiff_pi.mpr
  intro i
  exact A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hu
omit [CompactSpace M] in
lemma tensorDecode_smooth {f : Base → A.centers → TensorFiber} (hf : ContDiff ℝ ∞ f) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.tensorDecode f x)) := by
  apply ContMDiff.sum_section
  intro i _
  exact A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i (contDiff_pi.mp hf i)
lemma tensorEncode_bound {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    {s C : ℝ} {m : ℕ} (hs : 0 < s) (hC : 0 ≤ C) (hb : A.TensorWeightedBound s m C u) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (A.tensorEncode u) :=
  WeightedBound.pi uniqueDiffOn_univ hs hC
    (contDiffOn_pi.mp (A.tensorEncode_smooth hu).contDiffOn) hb
omit [CompactSpace M] in
lemma tensorBound_of_encode {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContDiff ℝ ∞ (A.tensorEncode u)) {s C : ℝ} {m : ℕ}
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (A.tensorEncode u)) :
    A.TensorWeightedBound s m C u :=
  fun i => hb.component uniqueDiffOn_univ hs hC hu.contDiffOn i
lemma tensorDecode_bound (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (f : Base → A.centers → TensorFiber) (s C : ℝ), 0 < s → s ≤ 1 → 0 ≤ C →
      ContDiff ℝ ∞ f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C f →
      A.TensorWeightedBound s m (D * C) (A.tensorDecode f) := by
  obtain ⟨D,hD,hd⟩ := A.bundle_restoration_bound A.tensorTriv A.tensorTriv_domain m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  exact hd (fun i x => f x i) s C hs hs1 hC (fun i => contDiff_pi.mp hf i)
    (fun i => hb.component uniqueDiffOn_univ hs.le hC hf.contDiffOn i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Convolution
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open MeasureTheory ContinuousLinearMap
open JetPolynomial (Base)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma smooth_clm (r : ℕ) {s : ℝ} (hs : 0 < s) (L : E →L[ℝ] F)
    {f : Base → E} (hf : LocallyIntegrable f volume) :
    smooth r s (fun x => L (f x)) = fun x => L (smooth r s f x) := by
  funext x
  have hi := (compact_dilate (kernel_compact r) hs.ne').convolutionExists_left
    (lsmul ℝ ℝ) (smooth_dilate (kernel_smooth r) s).continuous hf x
  change (∫ y, dilate (kernel r) s y • L (f (x - y))) =
    L (∫ y, dilate (kernel r) s y • f (x - y))
  simp_rw [← L.map_smul]
  exact L.integral_comp_comm hi
lemma residual_clm (n : ℕ) {s : ℝ} (hs : 0 < s) (L : E →L[ℝ] F)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) :
    residual s n (fun x => L (f x)) = fun x => L (residual s n f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [residual, ih]
    rw [smooth_clm 0 hs L (residual_smooth hs n hf).continuous.locallyIntegrable]
    ext x
    simp only [Pi.sub_apply, L.map_sub]
lemma finiteSmooth_clm (n : ℕ) {s : ℝ} (hs : 0 < s) (L : E →L[ℝ] F)
    {f : Base → E} (hf : ContDiff ℝ ∞ f) :
    finiteSmooth n s (fun x => L (f x)) = fun x => L (finiteSmooth n s f x) := by
  simp only [finiteSmooth_eq, residual_clm n hs L hf]
  ext x
  simp only [Pi.sub_apply, L.map_sub]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
open JetPolynomial (Base)
local instance symmetryModelNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance symmetryModelSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance symmetryModelComplete : CompleteSpace TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance symmetryDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance symmetryDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
public def tensorTranspose {p : M} (u : CovariantTwoTensor p) : CovariantTwoTensor p :=
  (show TensorFiber from u).flip
omit [IsManifold planeModel ∞ M] in
@[simp] lemma tensorTranspose_apply {p : M} (u : CovariantTwoTensor p)
    (v w : TangentSpace planeModel p) : tensorTranspose u v w = u w v := rfl
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorComponent_flip (i : A.centers) (u : ∀ p : M, CovariantTwoTensor p)
    {p : M} (hp : p ∈ (chart (i : M)).source) :
    A.bundleComponent A.tensorTriv i (fun p => tensorTranspose (u p)) p =
      (A.bundleComponent A.tensorTriv i u p).flip := by
  have ht : p ∈ (trivializationAt Plane (TangentSpace planeModel) (i : M)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, chart_source] using hp
  have hs : p ∈ (trivializationAt ℝ (fun _ : M => ℝ) (i : M)).baseSet := mem_univ p
  unfold bundleComponent
  rw [(A.tensorTriv i).continuousLinearMapAt_apply_of_mem ℝ (A.tensorTriv_domain i hp),
    (A.tensorTriv i).continuousLinearMapAt_apply_of_mem ℝ (A.tensorTriv_domain i hp)]
  unfold tensorTriv
  simp only [hom_trivializationAt_apply]
  ext v w
  simp only [ContinuousLinearMap.flip_apply]
  rw [inCoordinates_apply_eq₂ ht ht hs, inCoordinates_apply_eq₂ ht ht hs]
  rfl
lemma tensorLocalize_flip (i : A.centers) (u : ∀ p : M, CovariantTwoTensor p) :
    A.bundleLocalize A.tensorTriv i (fun p => tensorTranspose (u p)) =
      fun x => (A.bundleLocalize A.tensorTriv i u x).flip := by
  funext x
  by_cases hx : x ∈ (chart (i : M)).target
  · unfold bundleLocalize localize
    rw [indicator_of_mem hx, indicator_of_mem hx,
      A.tensorComponent_flip i u ((chart (i : M)).map_target hx)]
    ext v w
    rfl
  · simp only [bundleLocalize, localize, indicator_of_notMem hx]
    rfl
lemma tensorRestore_flip (i : A.centers) (h : Base → TensorFiber) :
    A.bundleRestore A.tensorTriv i (fun x => (h x).flip) =
      fun p => tensorTranspose (A.bundleRestore A.tensorTriv i h p) := by
  funext p
  by_cases hp : p ∈ (chart (i : M)).source
  · have hd := A.tensorTriv_domain i hp
    have hinj : Function.Injective ((A.tensorTriv i).continuousLinearMapAt ℝ p) := by
      intro v w heq
      have heq' := congrArg ((A.tensorTriv i).symmL ℝ p) heq
      simpa only [(A.tensorTriv i).symmL_continuousLinearMapAt hd] using heq'
    apply hinj
    have hflip := A.tensorComponent_flip i (A.bundleRestore A.tensorTriv i h) hp
    change (A.tensorTriv i).continuousLinearMapAt ℝ p
        (tensorTranspose (A.bundleRestore A.tensorTriv i h p)) =
      ((A.tensorTriv i).continuousLinearMapAt ℝ p (A.bundleRestore A.tensorTriv i h p)).flip at hflip
    have hcoord (f : Base → TensorFiber) :
        (A.tensorTriv i).continuousLinearMapAt ℝ p (A.bundleRestore A.tensorTriv i f p) =
          A.outer i p • f (chart (i : M) p) := by
      change (A.tensorTriv i).continuousLinearMapAt ℝ p
        (A.outer i p • (A.tensorTriv i).symmL ℝ p (f (chart (i : M) p))) = _
      rw [(A.tensorTriv i).continuousLinearMapAt ℝ p |>.map_smul]
      rw [(A.tensorTriv i).continuousLinearMapAt_symmL hd]
    rw [hflip, hcoord, hcoord]
    ext v w
    rfl
  · have ho : A.outer i p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hp (A.outer_support i hh))
    simp only [bundleRestore, ho, zero_smul]
    rfl
variable [CompactSpace M]
theorem tensorSmooth_flip (r : ℕ) {s : ℝ} (hs : 0 < s)
    {u : ∀ p : M, CovariantTwoTensor p}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    A.tensorSmooth r s (fun p => tensorTranspose (u p)) =
      fun p => tensorTranspose (A.tensorSmooth r s u p) := by
  have hflip (i : A.centers) :
      finiteSmooth r s (fun x => (A.bundleLocalize A.tensorTriv i u x).flip) =
        fun x => (finiteSmooth r s (A.bundleLocalize A.tensorTriv i u) x).flip :=
    finiteSmooth_clm r hs
      (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
      (A.bundleLocalize_smooth A.tensorTriv A.tensorTriv_domain i hu)
  funext p
  simp only [tensorSmooth, bundleSmooth, A.tensorLocalize_flip, hflip]
  calc
    _ = ∑ i : A.centers, tensorTranspose
        (A.bundleRestore A.tensorTriv i (finiteSmooth r s (A.bundleLocalize A.tensorTriv i u)) p) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrFun (A.tensorRestore_flip i _) p
    _ = _ := by
      ext v w
      simp only [tensorTranspose_apply, sum_apply]
theorem tensorSmooth_symmetric (r : ℕ) {s : ℝ} (hs : 0 < s)
    {u : ∀ p : M, CovariantTwoTensor p}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p)))
    (hsymm : ∀ p v w, u p v w = u p w v) :
    ∀ p v w, A.tensorSmooth r s u p v w = A.tensorSmooth r s u p w v := by
  have heq : (fun p => tensorTranspose (u p)) = u := by
    funext p
    ext v w
    exact (hsymm p v w).symm
  have h := A.tensorSmooth_flip r hs hu
  rw [heq] at h
  intro p v w
  exact congrArg (fun b : CovariantTwoTensor p => b v w) (congrFun h p)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean PhaseGeometry
open JetPolynomial (Base)
local instance phaseFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance phaseFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance phaseDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance phaseDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance phaseSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance phaseSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma tensorEncode_symmetric {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ∀ p v w, u p v w = u p w v) :
    ∀ x i v w, A.tensorEncode u x i v w = A.tensorEncode u x i w v := by
  have ht : (fun p => tensorTranspose (u p)) = u := by
    funext p
    ext v w
    exact (hu p w v)
  intro x i v w
  have hh := A.tensorLocalize_flip i u
  rw [ht] at hh
  exact congrArg (fun b : TensorFiber => b v w) (congrFun hh x)
lemma tensorDecode_symmetric {f : Base → A.centers → TensorFiber}
    (hf : ∀ x i v w, f x i v w = f x i w v) :
    ∀ p v w, A.tensorDecode f p v w = A.tensorDecode f p w v := by
  have ht (i : A.centers) : (fun x => (f x i).flip) = (fun x => f x i) := by
    funext x
    ext v w
    exact hf x i w v
  intro p v w
  simp only [tensorDecode, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hh := A.tensorRestore_flip i (fun x => f x i)
  rw [ht] at hh
  exact congrArg (fun b : CovariantTwoTensor p => b v w) (congrFun hh p)
public def phaseCoefficient (P : A.centers → PhaseBasis) (u : ∀ x : M, CovariantTwoTensor x)
    (i : A.centers) (j : Fin 3) (y : Base) : ℝ :=
  (P i).Q j (fiberToThree (A.tensorEncode u y i))
public def phaseTensor (P : A.centers → PhaseBasis) (u : ∀ x : M, CovariantTwoTensor x)
    (i : A.centers) (j : Fin 3) : Base → TensorFiber :=
  fun y => A.phaseCoefficient P u i j y • fiberFromThree (covectorSquare ((P i).ξ j))
lemma sum_phaseTensor (P : A.centers → PhaseBasis) {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ∀ p v w, u p v w = u p w v) (y : Base) (i : A.centers) :
    ∑ j : Fin 3, A.phaseTensor P u i j y = A.tensorEncode u y i := by
  change (∑ j : Fin 3, (P i).Q j (fiberToThree (A.tensorEncode u y i)) •
    fiberFromThree (covectorSquare ((P i).ξ j))) = _
  calc
    _ = ∑ j : Fin 3, fiberFromThree
        ((P i).Q j (fiberToThree (A.tensorEncode u y i)) • covectorSquare ((P i).ξ j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (fiberFromThree.map_smul _ _).symm
    _ = fiberFromThree (∑ j : Fin 3,
        (P i).Q j (fiberToThree (A.tensorEncode u y i)) • covectorSquare ((P i).ξ j)) :=
      (map_sum fiberFromThree _ _).symm
    _ = _ := by
      rw [(P i).decomposition, fiberFromThree_toThree _ (A.tensorEncode_symmetric hu y i)]
theorem global_phase_tensor_decomposition (P : A.centers → PhaseBasis)
    {u : ∀ x : M, CovariantTwoTensor x} (hu : ∀ p v w, u p v w = u p w v) (p : M) :
    (∑ i : A.centers, ∑ j : Fin 3, A.bundleRestore A.tensorTriv i (A.phaseTensor P u i j) p) = u p := by
  have hi (i : A.centers) :
      (∑ j : Fin 3, A.bundleRestore A.tensorTriv i (A.phaseTensor P u i j) p) =
        A.bundleRestore A.tensorTriv i (fun y => A.tensorEncode u y i) p := by
    simp only [bundleRestore, ← Finset.smul_sum, ← map_sum]
    rw [A.sum_phaseTensor P hu]
  simp_rw [hi]
  exact congrFun (A.tensorDecode_encode u) p
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle WeightedEstimates PhaseMean
open JetPolynomial (Base)
local instance chartReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance chartReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance chartReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance chartReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance chartReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance chartReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorChartRead (i : A.centers) (u : ∀ x : M, CovariantTwoTensor x) : Base → Tensor :=
  fiberToThree ∘ A.bundleCutoff A.tensorTriv i (A.outer i) u
lemma tensorChartRead_on_weight (i : A.centers) (u : ∀ x : M, CovariantTwoTensor x)
    {p : M} (hp : p ∈ tsupport (A.weight i)) :
    A.tensorChartRead i u (chart (i : M) p) = fiberToThree (A.bundleComponent A.tensorTriv i u p) := by
  change fiberToThree (localize (i : M) (A.outer i)
    (A.bundleComponent A.tensorTriv i u) (chart (i : M) p)) = _
  rw [localize_chart _ _ _ (A.weight_support i hp), A.outer_one i p hp]
  simp only [one_pow, one_smul]
lemma tensorEncode_read (i : A.centers) (u : ∀ x : M, CovariantTwoTensor x)
    {p : M} (hp : p ∈ (chart (i : M)).source) :
    fiberToThree (A.tensorEncode u (chart (i : M) p) i) =
      (A.weight i p)^2 • A.tensorChartRead i u (chart (i : M) p) := by
  change fiberToThree (localize (i : M) (A.weight i)
    (A.bundleComponent A.tensorTriv i u) (chart (i : M) p)) = _
  rw [localize_chart _ _ _ hp, map_smul]
  by_cases hz : A.weight i p = 0
  · simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_smul]
  · rw [A.tensorChartRead_on_weight i u (subset_tsupport _ hz)]
variable [CompactSpace M]
lemma tensorChartRead_smooth (i : A.centers) {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x))) :
    ContDiff ℝ ∞ (A.tensorChartRead i u) :=
  fiberToThree.contDiff.comp (A.bundleCutoff_smooth A.tensorTriv A.tensorTriv_domain i
    (A.outer_smooth i) (A.outer_support i) hu)
lemma tensorChartRead_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : ∀ x : M, CovariantTwoTensor x) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) → A.TensorWeightedBound s m C u →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (D * C) (A.tensorChartRead i u) := by
  obtain ⟨D,hD,hd⟩ := A.bundleCutoff_bound A.tensorTriv A.tensorTriv_domain i
    (A.outer_smooth i) (A.outer_support i) m
  refine ⟨‖fiberToThree‖ * D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro u s C hs hs1 hC hu hbu
  have hh := (hd u s C hs hs1 hC hu hbu).linear uniqueDiffOn_univ hs.le
    (A.bundleCutoff_smooth A.tensorTriv A.tensorTriv_domain i
      (A.outer_smooth i) (A.outer_support i) hu).contDiffOn fiberToThree
  simpa only [tensorChartRead, mul_assoc] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma weightedBound_comp_isometry_on {A B F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : A ≃ₗᵢ[ℝ] B) {U : Set B} (hU : IsOpen U) {f : B → F}
    (hf : ContDiff ℝ ∞ f) {s C : ℝ} {m : ℕ}
    (hb : WeightedBound U s m C f) :
    WeightedBound (e ⁻¹' U) s m C (f ∘ e) := by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j (hU.preimage e.continuous) hx]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap : A → B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  have hh := hb j hj (e x) hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hh
  exact hh
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates RealModes
open JetPolynomial (Base planeCoordinateIsometry weightedBound_comp_isometry)
local instance planeReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance planeReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance planeReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance planeReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance planeReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance planeReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorPlaneRead (i : A.centers) (u : ∀ x : M, CovariantTwoTensor x) : SmallModes.Base → Tensor :=
  A.tensorChartRead i u ∘ planeCoordinateIsometry.symm
public def tensorPlaneRestore (f : A.centers → SmallModes.Base → Tensor) : ∀ x : M, CovariantTwoTensor x :=
  fun p => ∑ i : A.centers, A.bundleRestore A.tensorTriv i
    (fun y => fiberFromThree (f i (planeCoordinateIsometry y))) p
lemma tensorPlaneRead_sub (i : A.centers) (u v : ∀ x : M, CovariantTwoTensor x) :
    A.tensorPlaneRead i (u - v) = A.tensorPlaneRead i u - A.tensorPlaneRead i v := by
  funext x
  change fiberToThree (localize (i : M) (A.outer i) (A.bundleComponent A.tensorTriv i (u-v))
    (planeCoordinateIsometry.symm x)) = _
  by_cases hx : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target
  · simp only [tensorPlaneRead, tensorChartRead, Function.comp_apply, bundleCutoff, localize,
      indicator_of_mem hx, bundleComponent, Pi.sub_apply, map_sub, smul_sub]
  · simp only [tensorPlaneRead, tensorChartRead, Function.comp_apply, bundleCutoff, localize,
      indicator_of_notMem hx, map_zero, Pi.sub_apply, sub_self]
lemma tensorPlaneRestore_sub (f g : A.centers → SmallModes.Base → Tensor) :
    A.tensorPlaneRestore (f-g) = A.tensorPlaneRestore f - A.tensorPlaneRestore g := by
  funext p
  simp only [tensorPlaneRestore, Pi.sub_apply, map_sub, bundleRestore, smul_sub,
    Finset.sum_sub_distrib]
lemma tensorPlaneRestore_smooth {f : A.centers → SmallModes.Base → Tensor}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.tensorPlaneRestore f p)) := by
  apply ContMDiff.sum_section
  intro i _
  exact A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i
    (fiberFromThree.contDiff.comp ((hf i).comp planeCoordinateIsometry.contDiff))
lemma tensorPlaneRestore_symmetric (f : A.centers → SmallModes.Base → Tensor) :
    ∀ p v w, A.tensorPlaneRestore f p v w = A.tensorPlaneRestore f p w v := by
  apply A.tensorDecode_symmetric
  intro x i v w
  exact fiberFromThree_symmetric _ _ _
variable [CompactSpace M]
lemma tensorPlaneRead_smooth (i : A.centers) {u : ∀ x : M, CovariantTwoTensor x}
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (u p))) :
    ContDiff ℝ ∞ (A.tensorPlaneRead i u) :=
  (A.tensorChartRead_smooth i hu).comp planeCoordinateIsometry.symm.contDiff
lemma tensorPlaneRead_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : ∀ x : M, CovariantTwoTensor x) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) → A.TensorWeightedBound s m C u →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (D * C) (A.tensorPlaneRead i u) := by
  obtain ⟨D,hD,hd⟩ := A.tensorChartRead_bound i m
  refine ⟨D,hD,?_⟩
  intro u s C hs hs1 hC hu hb
  exact weightedBound_comp_isometry planeCoordinateIsometry.symm (A.tensorChartRead_smooth i hu)
    (hd u s C hs hs1 hC hu hb)
lemma tensorPlaneRestore_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : A.centers → SmallModes.Base → Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (f i)) →
      A.TensorWeightedBound s m (D*C) (A.tensorPlaneRestore f) := by
  obtain ⟨D,hD,hd⟩ := A.bundle_restoration_bound A.tensorTriv A.tensorTriv_domain m
  refine ⟨D * ‖fiberFromThree‖, mul_nonneg hD (norm_nonneg _), ?_⟩
  intro f s C hs hs1 hC hf hb
  have hh := hd (fun i y => fiberFromThree (f i (planeCoordinateIsometry y))) s
    (‖fiberFromThree‖ * C) hs hs1 (mul_nonneg (norm_nonneg _) hC)
    (fun i => fiberFromThree.contDiff.comp ((hf i).comp planeCoordinateIsometry.contDiff))
    (fun i => (weightedBound_comp_isometry planeCoordinateIsometry (hf i) (hb i)).linear
      uniqueDiffOn_univ hs.le ((hf i).comp planeCoordinateIsometry.contDiff).contDiffOn fiberFromThree)
  have hout : A.TensorWeightedBound s m (D * (‖fiberFromThree‖ * C))
      (A.tensorPlaneRestore f) := hh
  convert hout using 1
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean
open JetPolynomial (Base planeCoordinateIsometry)
local instance reconstructionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance reconstructionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance reconstructionDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance reconstructionDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance reconstructionSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance reconstructionSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorPlaneEncode (u : ∀ x : M, CovariantTwoTensor x) (i : A.centers) : SmallModes.Base → Tensor :=
  fun y => fiberToThree (A.tensorEncode u (planeCoordinateIsometry.symm y) i)
lemma tensorPlaneRestore_encode (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ∀ p v w, u p v w = u p w v) : A.tensorPlaneRestore (A.tensorPlaneEncode u) = u := by
  have he : (fun x i => fiberFromThree (A.tensorPlaneEncode u i (planeCoordinateIsometry x))) =
      A.tensorEncode u := by
    funext x i
    simp only [tensorPlaneEncode, LinearIsometryEquiv.symm_apply_apply]
    exact fiberFromThree_toThree _ (A.tensorEncode_symmetric hu x i)
  change A.tensorDecode (fun x i => fiberFromThree (A.tensorPlaneEncode u i (planeCoordinateIsometry x))) = u
  rw [he, A.tensorDecode_encode]
lemma tensorPlaneRestore_add (f g : A.centers → SmallModes.Base → Tensor) :
    A.tensorPlaneRestore (f+g) = A.tensorPlaneRestore f + A.tensorPlaneRestore g := by
  funext p
  simp only [tensorPlaneRestore, Pi.add_apply, map_add, bundleRestore, smul_add,
    Finset.sum_add_distrib]
lemma tensorPlaneRestore_smul (a : ℝ) (f : A.centers → SmallModes.Base → Tensor) :
    A.tensorPlaneRestore (a • f) = a • A.tensorPlaneRestore f := by
  funext p
  simp only [tensorPlaneRestore, Pi.smul_apply, map_smul, bundleRestore, smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates
open JetPolynomial (Base planeCoordinateIsometry)
local instance weightPlaneFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance weightPlaneFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
local instance weightPlaneDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance weightPlaneDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance weightPlaneSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance weightPlaneSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def chartWeight (i : A.centers) : Base → ℝ :=
  (chart (i : M)).target.indicator (fun x => A.weight i ((chart (i : M)).symm x))
public def planeWeight (i : A.centers) : SmallModes.Base → ℝ :=
  A.chartWeight i ∘ planeCoordinateIsometry.symm
lemma tensorPlaneEncode_weight (i : A.centers) (u : ∀ x : M, CovariantTwoTensor x)
    (y : SmallModes.Base) :
    A.tensorPlaneEncode u i y = (A.planeWeight i y)^2 • A.tensorPlaneRead i u y := by
  let x := planeCoordinateIsometry.symm y
  change fiberToThree (A.tensorEncode u x i) = (A.chartWeight i x)^2 • A.tensorChartRead i u x
  by_cases hx : x ∈ (chart (i : M)).target
  · have hp := (chart (i : M)).map_target hx
    have hh := A.tensorEncode_read i u hp
    rw [(chart (i : M)).right_inv hx] at hh
    simpa only [chartWeight, indicator_of_mem hx] using hh
  · simp only [tensorEncode, bundleLocalize, localize, indicator_of_notMem hx, map_zero,
      chartWeight, zero_pow (by decide : 2 ≠ 0), zero_smul]
variable [CompactSpace M]
lemma chartWeight_smooth (i : A.centers) : ContDiff ℝ ∞ (A.chartWeight i) := by
  let K : Set Base := (chart (i : M)) '' tsupport (A.weight i)
  have hK : IsCompact K := (isClosed_tsupport (A.weight i)).isCompact.image_of_continuousOn
    ((chart (i : M)).continuousOn.mono (A.weight_support i))
  have hKU : K ⊆ (chart (i : M)).target := by
    rintro x ⟨p,hp,rfl⟩
    exact (chart (i : M)).map_source (A.weight_support i hp)
  apply contDiff_indicator_of_support (chart (i : M)).open_target hK.isClosed hKU
    ((A.weight_smooth i).comp_contMDiffOn (chart_symm_smooth (i : M))).contDiffOn
  intro x hx hnot
  by_contra hz
  exact hnot ⟨(chart (i : M)).symm x,subset_tsupport (A.weight i) hz,(chart (i : M)).right_inv hx⟩
lemma planeWeight_smooth (i : A.centers) : ContDiff ℝ ∞ (A.planeWeight i) :=
  (A.chartWeight_smooth i).comp planeCoordinateIsometry.symm.contDiff
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
variable {A B F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def chartSupport (e : OpenPartialHomeomorph A B) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) : Compacts B :=
  ⟨e '' K, K.isCompact.image_of_continuousOn (e.continuousOn.mono hK)⟩
omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma chartSupport_subset (e : OpenPartialHomeomorph A B) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) : (chartSupport e K hK : Set B) ⊆ e.target := by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hK hx)
omit [NormedSpace ℝ B] in
lemma chartPush_zero (e : OpenPartialHomeomorph A B) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) K) :
    ∀ y ∈ e.target, y ∉ (chartSupport e K hK : Set B) → f (e.symm y) = 0 := by
  intro y hy hn
  apply f.zero_on_compl
  intro hx
  exact hn ⟨e.symm y,hx,e.right_inv hy⟩
public def chartPush (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) K) :
    SupportedField (F := F) (chartSupport e K hK) :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_indicator_of_support e.open_target (chartSupport e K hK).isCompact.isClosed
      (chartSupport_subset e K hK) (f.contDiff.comp_contDiffOn he) (chartPush_zero e K hK f))
    (subset_closure.trans (tsupport_indicator_subset (chartSupport e K hK).isCompact.isClosed
      (chartPush_zero e K hK f)))
@[simp] lemma chartPush_apply (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) K) (y : B) :
    chartPush e he K hK f y = e.target.indicator (f ∘ e.symm) y := rfl
public def chartPushLM (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) :
    SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := F) (chartSupport e K hK) where
  toFun := chartPush e he K hK
  map_add' f g := by
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ e.target <;> simp [chartPush_apply, hy]
  map_smul' c f := by
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ e.target <;> simp [chartPush_apply, hy]
lemma chartPush_eval_source (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) K)
    {x : A} (hx : x ∈ e.source) : chartPush e he K hK f (e x) = f x := by
  rw [chartPush_apply, Set.indicator_of_mem (e.map_source hx)]
  simp only [Function.comp_apply, e.left_inv hx]
lemma chartPush_bound (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) {s : ℝ≥0} {J : ℝ} {m : ℕ}
    (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hJ : 1 ≤ J)
    (hderiv : ∀ j, 1 ≤ j → j ≤ m → ∀ y ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J)
    (f : SupportedField (F := F) K) :
    supportedWeightedSeminorm (chartSupport e K hK) s m (chartPush e he K hK f) ≤
      (m.factorial : ℝ) * supportedWeightedSeminorm K s m f * J ^ m := by
  have hf := (weightedBound_of_supportedSeminorm s m f).restrict_open e.open_source
  have hb := hf.comp_coordinates e.open_target.uniqueDiffOn e.open_source.uniqueDiffOn hs hs1 hJ
    (apply_nonneg _ _) he f.contDiff.contDiffOn (fun _ hy => e.map_target hy) hderiv
  apply supportedSeminorm_le_of_weightedBound hs (by positivity)
  exact hb.indicator_of_support e.open_target (chartSupport e K hK).isCompact.isClosed
    (chartSupport_subset e K hK) (by positivity) (chartPush_zero e K hK f)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
variable {A B F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ A] in
lemma chartPull_zero (e : OpenPartialHomeomorph A B) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) (chartSupport e K hK)) :
    ∀ x ∈ e.source, x ∉ (K : Set A) → f (e x) = 0 := by
  intro x hx hn
  apply f.zero_on_compl
  rintro ⟨z,hz,hez⟩
  have hzx : z = x := by
    have hh := congrArg e.symm hez
    simpa only [e.left_inv (hK hz), e.left_inv hx] using hh
  exact hn (hzx ▸ hz)
public def chartPull (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e e.source) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) (chartSupport e K hK)) :
    SupportedField (F := F) K :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_indicator_of_support e.open_source K.isCompact.isClosed hK
      (f.contDiff.comp_contDiffOn he) (chartPull_zero e K hK f))
    (subset_closure.trans (tsupport_indicator_subset K.isCompact.isClosed (chartPull_zero e K hK f)))
@[simp] lemma chartPull_apply (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e e.source) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) (chartSupport e K hK)) (x : A) :
    chartPull e he K hK f x = e.source.indicator (f ∘ e) x := rfl
lemma chartPull_push (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) K) :
    chartPull e he K hK (chartPush e hi K hK f) = f := by
  apply DFunLike.ext
  intro x
  by_cases hx : x ∈ e.source
  · rw [chartPull_apply, Set.indicator_of_mem hx]
    exact chartPush_eval_source e hi K hK f hx
  · rw [chartPull_apply, Set.indicator_of_notMem hx]
    exact (f.zero_on_compl (fun hk => hx (hK hk))).symm
lemma chartPush_pull (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) (f : SupportedField (F := F) (chartSupport e K hK)) :
    chartPush e hi K hK (chartPull e he K hK f) = f := by
  apply DFunLike.ext
  intro y
  by_cases hy : y ∈ e.target
  · rw [chartPush_apply, Set.indicator_of_mem hy]
    change chartPull e he K hK f (e.symm y) = f y
    rw [chartPull_apply, Set.indicator_of_mem (e.map_target hy)]
    simp only [Function.comp_apply, e.right_inv hy]
  · rw [chartPush_apply, Set.indicator_of_notMem hy]
    exact (f.zero_on_compl (fun hk => hy (chartSupport_subset e K hK hk))).symm
public def chartEquiv (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) :
    SupportedField (F := F) K ≃ₗ[ℝ] SupportedField (F := F) (chartSupport e K hK) where
  toFun := chartPush e hi K hK
  invFun := chartPull e he K hK
  left_inv := chartPull_push e he hi K hK
  right_inv := chartPush_pull e he hi K hK
  map_add' := (chartPushLM e hi K hK).map_add
  map_smul' := (chartPushLM e hi K hK).map_smul
lemma chartPull_bound (e : OpenPartialHomeomorph A B)
    (he : ContDiffOn ℝ ∞ e e.source) (K : Compacts A)
    (hK : (K : Set A) ⊆ e.source) {s : ℝ≥0} {J : ℝ} {m : ℕ}
    (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hJ : 1 ≤ J)
    (hderiv : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (f : SupportedField (F := F) (chartSupport e K hK)) :
    supportedWeightedSeminorm K s m (chartPull e he K hK f) ≤
      (m.factorial : ℝ) * supportedWeightedSeminorm (chartSupport e K hK) s m f * J ^ m := by
  have hf := (weightedBound_of_supportedSeminorm s m f).restrict_open e.open_target
  have hb := hf.comp_coordinates e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ
    (apply_nonneg _ _) he f.contDiff.contDiffOn (fun _ hx => e.map_source hx) hderiv
  apply supportedSeminorm_le_of_weightedBound hs (by positivity)
  exact hb.indicator_of_support e.open_source K.isCompact.isClosed hK (by positivity)
    (chartPull_zero e K hK f)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates PhaseMean
variable (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (K : Compacts SmallModes.Base) (hK : (K : Set SmallModes.Base) ⊆ e.source)
lemma tensorChartPush_zero (f : SupportedField (F := ComplexTensor) K) :
    ∀ y ∈ e.target, y ∉ (chartSupport e K hK : Set SmallModes.Base) →
      coordinateTarget e.symm f y = 0 := by
  intro y hy hn
  simp only [coordinateTarget, chartPush_zero e K hK f y hy hn, map_zero]
public def tensorChartPush (f : SupportedField (F := ComplexTensor) K) :
    SupportedField (F := ComplexTensor) (chartSupport e K hK) :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_indicator_of_support e.open_target (chartSupport e K hK).isCompact.isClosed
      (chartSupport_subset e K hK)
      (contDiffOn_coordinateTarget e.open_target f.contDiff.contDiffOn hi (fun _ _ => Set.mem_univ _))
      (tensorChartPush_zero e K hK f))
    (subset_closure.trans (tsupport_indicator_subset (chartSupport e K hK).isCompact.isClosed
      (tensorChartPush_zero e K hK f)))
@[simp] lemma tensorChartPush_apply (f : SupportedField (F := ComplexTensor) K) (y : SmallModes.Base) :
    tensorChartPush e hi K hK f y = e.target.indicator (coordinateTarget e.symm f) y := rfl
public def tensorChartPushLM :
    SupportedField (F := ComplexTensor) K →ₗ[ℝ] SupportedField (F := ComplexTensor) (chartSupport e K hK) where
  toFun := tensorChartPush e hi K hK
  map_add' f g := by
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ e.target <;>
      simp [tensorChartPush_apply, hy, coordinateTarget, map_add]
  map_smul' c f := by
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ e.target <;>
      simp [tensorChartPush_apply, hy, coordinateTarget]
lemma tensorChartPull_zero (f : SupportedField (F := ComplexTensor) (chartSupport e K hK)) :
    ∀ x ∈ e.source, x ∉ (K : Set SmallModes.Base) → coordinateTarget e f x = 0 := by
  intro x hx hn
  simp only [coordinateTarget, chartPull_zero e K hK f x hx hn, map_zero]
public def tensorChartPull (f : SupportedField (F := ComplexTensor) (chartSupport e K hK)) :
    SupportedField (F := ComplexTensor) K :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_indicator_of_support e.open_source K.isCompact.isClosed hK
      (contDiffOn_coordinateTarget e.open_source f.contDiff.contDiffOn he (fun _ _ => Set.mem_univ _))
      (tensorChartPull_zero e K hK f))
    (subset_closure.trans (tsupport_indicator_subset K.isCompact.isClosed
      (tensorChartPull_zero e K hK f)))
@[simp] lemma tensorChartPull_apply (f : SupportedField (F := ComplexTensor) (chartSupport e K hK))
    (x : SmallModes.Base) :
    tensorChartPull e he K hK f x = e.source.indicator (coordinateTarget e f) x := rfl
lemma tensorChartPull_push (f : SupportedField (F := ComplexTensor) K) :
    tensorChartPull e he K hK (tensorChartPush e hi K hK f) = f := by
  apply DFunLike.ext
  intro x
  by_cases hx : x ∈ e.source
  · rw [tensorChartPull_apply, Set.indicator_of_mem hx]
    change complexPullbackField e x (tensorChartPush e hi K hK f (e x)) = f x
    rw [tensorChartPush_apply, Set.indicator_of_mem (e.map_source hx)]
    change complexPullbackField e x (complexPullbackField e.symm (e x) (f (e.symm (e x)))) = f x
    rw [e.left_inv hx]
    apply complexPullbackField_inverse
    · exact (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    · exact (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
    · filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  · rw [tensorChartPull_apply, Set.indicator_of_notMem hx]
    exact (f.zero_on_compl (fun hk => hx (hK hk))).symm
lemma tensorChartPush_pull (f : SupportedField (F := ComplexTensor) (chartSupport e K hK)) :
    tensorChartPush e hi K hK (tensorChartPull e he K hK f) = f := by
  apply DFunLike.ext
  intro y
  by_cases hy : y ∈ e.target
  · rw [tensorChartPush_apply, Set.indicator_of_mem hy]
    change complexPullbackField e.symm y (tensorChartPull e he K hK f (e.symm y)) = f y
    rw [tensorChartPull_apply, Set.indicator_of_mem (e.map_target hy)]
    change complexPullbackField e.symm y (complexPullbackField e (e.symm y) (f (e (e.symm y)))) = f y
    rw [e.right_inv hy]
    apply complexPullbackField_inverse
    · exact (hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    · exact (he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp)
    · filter_upwards [e.open_target.mem_nhds hy] with z hz using e.right_inv hz
  · rw [tensorChartPush_apply, Set.indicator_of_notMem hy]
    exact (f.zero_on_compl (fun hk => hy (chartSupport_subset e K hK hk))).symm
public def tensorChartEquiv :
    SupportedField (F := ComplexTensor) K ≃ₗ[ℝ] SupportedField (F := ComplexTensor) (chartSupport e K hK) where
  toFun := tensorChartPush e hi K hK
  invFun := tensorChartPull e he K hK
  left_inv := tensorChartPull_push e he hi K hK
  right_inv := tensorChartPush_pull e he hi K hK
  map_add' := (tensorChartPushLM e hi K hK).map_add
  map_smul' := (tensorChartPushLM e hi K hK).map_smul
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates PhaseMean
variable (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (K : Compacts SmallModes.Base) (hK : (K : Set SmallModes.Base) ⊆ e.source)
public def tensorChartBudget (m : ℕ) (J D : ℝ) : ℝ :=
  4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) * J ^ m) * D) * D)
lemma tensorChartBudget_nonneg (m : ℕ) {J D : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D) :
    0 ≤ tensorChartBudget m J D := by unfold tensorChartBudget; positivity
lemma tensorChartPush_bound (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {s : ℝ≥0} {J D : ℝ} {m : ℕ} (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
    (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hderiv : ∀ j, 1 ≤ j → j ≤ m → ∀ y ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J)
    (hfield : ∀ v, ‖v‖ ≤ 1 → WeightedBound e.target s m D
      (SmallModes.coordDeriv v e.symm)) (f : SupportedField (F := ComplexTensor) K) :
    supportedWeightedSeminorm (chartSupport e K hK) s m (tensorChartPush e hi K hK f) ≤
      tensorChartBudget m J D * supportedWeightedSeminorm K s m f := by
  have hN : 0 ≤ supportedWeightedSeminorm K s m f := apply_nonneg _ _
  have hb := ((weightedBound_of_supportedSeminorm s m f).restrict_open e.open_source).comp_coordinates
    e.open_target.uniqueDiffOn e.open_source.uniqueDiffOn hs hs1 hJ hN hi
    f.contDiff.contDiffOn (fun _ hy => e.map_target hy) hderiv
  have ht := weighted_complexPullbackField_apply e.open_target hs (by positivity) hD
    (f.contDiff.comp_contDiffOn hi) hi hb hfield
  have hg := ht.indicator_of_support e.open_target (chartSupport e K hK).isCompact.isClosed
    (chartSupport_subset e K hK) (by positivity) (tensorChartPush_zero e K hK f)
  apply supportedSeminorm_le_of_weightedBound hs
    (mul_nonneg (tensorChartBudget_nonneg m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold tensorChartBudget; ring)
lemma tensorChartPull_bound (he : ContDiffOn ℝ ∞ e e.source)
    {s : ℝ≥0} {J D : ℝ} {m : ℕ} (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
    (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hderiv : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield : ∀ v, ‖v‖ ≤ 1 → WeightedBound e.source s m D
      (SmallModes.coordDeriv v e)) (f : SupportedField (F := ComplexTensor) (chartSupport e K hK)) :
    supportedWeightedSeminorm K s m (tensorChartPull e he K hK f) ≤
      tensorChartBudget m J D * supportedWeightedSeminorm (chartSupport e K hK) s m f := by
  have hN : 0 ≤ supportedWeightedSeminorm (chartSupport e K hK) s m f := apply_nonneg _ _
  have hb := ((weightedBound_of_supportedSeminorm s m f).restrict_open e.open_target).comp_coordinates
    e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ hN he
    f.contDiff.contDiffOn (fun _ hx => e.map_source hx) hderiv
  have ht := weighted_complexPullbackField_apply e.open_source hs (by positivity) hD
    (f.contDiff.comp_contDiffOn he) he hb hfield
  have hg := ht.indicator_of_support e.open_source K.isCompact.isClosed hK
    (by positivity) (tensorChartPull_zero e K hK f)
  apply supportedSeminorm_le_of_weightedBound hs
    (mul_nonneg (tensorChartBudget_nonneg m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold tensorChartBudget; ring)
public def chartTensorTransportLM (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (R : SupportedField (F := Fin 4 → ℂ) K →ₗ[ℝ] SupportedField (F := ComplexTensor) K) :
    SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK) →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (chartSupport e K hK) :=
  (tensorChartEquiv e he hi K hK).toLinearMap.comp
    (R.comp (chartEquiv e he hi K hK).symm.toLinearMap)
lemma chartTensorTransportLM_bound (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (R : SupportedField (F := Fin 4 → ℂ) K →ₗ[ℝ] SupportedField (F := ComplexTensor) K)
    {s : ℝ≥0} {J I D C : ℝ} {m r : ℕ} (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
    (hJ : 1 ≤ J) (hI : 1 ≤ I) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hebound : ∀ j, 1 ≤ j → j ≤ r → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hibound : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I)
    (hfield : ∀ v, ‖v‖ ≤ 1 → WeightedBound e.target s m D
      (SmallModes.coordDeriv v e.symm))
    (hR : ∀ f, supportedWeightedSeminorm K s m (R f) ≤ C * supportedWeightedSeminorm K s r f)
    (f : SupportedField (F := Fin 4 → ℂ) (chartSupport e K hK)) :
    supportedWeightedSeminorm (chartSupport e K hK) s m (chartTensorTransportLM e K hK he hi R f) ≤
      (tensorChartBudget m I D * C * ((r.factorial : ℝ) * J ^ r)) *
        supportedWeightedSeminorm (chartSupport e K hK) s r f := by
  have hbudget := tensorChartBudget_nonneg m (zero_le_one.trans hI) hD
  have hpush := tensorChartPush_bound e K hK hi hs hs1 hI hD hibound hfield (R (chartPull e he K hK f))
  have hpull := chartPull_bound e he K hK hs hs1 hJ hebound f
  change supportedWeightedSeminorm _ s m (tensorChartPush e hi K hK (R (chartPull e he K hK f))) ≤ _
  calc
    _ ≤ tensorChartBudget m I D * (C * supportedWeightedSeminorm K s r (chartPull e he K hK f)) :=
      hpush.trans (mul_le_mul_of_nonneg_left (hR _) hbudget)
    _ ≤ tensorChartBudget m I D * (C * ((r.factorial : ℝ) *
        supportedWeightedSeminorm (chartSupport e K hK) s r f * J ^ r)) := by gcongr
    _ = _ := by ring
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open PhaseMean WeightedEstimates
variable (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (K : Compacts SmallModes.Base)
    (hK : (K : Set SmallModes.Base) ⊆ e.source)
lemma realTensorChartPull_zero (f : SupportedField (F := Tensor) (chartSupport e K hK)) :
    ∀ x ∈ e.source, x ∉ (K : Set SmallModes.Base) → pullbackField e x (f (e x)) = 0 := by
  intro x hx hn
  rw [chartPull_zero e K hK f x hx hn, map_zero]
public def realTensorChartPull (f : SupportedField (F := Tensor) (chartSupport e K hK)) :
    SupportedField (F := Tensor) K :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_indicator_of_support e.open_source K.isCompact.isClosed hK
      (contDiffOn_pullbackField_apply e.open_source (f.contDiff.comp_contDiffOn he) he)
      (realTensorChartPull_zero e K hK f))
    (subset_closure.trans (tsupport_indicator_subset K.isCompact.isClosed
      (realTensorChartPull_zero e K hK f)))
@[simp] lemma realTensorChartPull_apply
    (f : SupportedField (F := Tensor) (chartSupport e K hK)) (x : SmallModes.Base) :
    realTensorChartPull e he K hK f x =
      e.source.indicator (fun x => pullbackField e x (f (e x))) x := rfl
lemma realTensorChartPull_sub (f g : SupportedField (F := Tensor) (chartSupport e K hK)) :
    realTensorChartPull e he K hK (f - g) =
      realTensorChartPull e he K hK f - realTensorChartPull e he K hK g := by
  apply DFunLike.ext
  intro x
  by_cases hx : x ∈ e.source <;> simp [realTensorChartPull_apply, hx, map_sub]
lemma realTensorChartPull_bound {s : ℝ≥0} {J D : ℝ} {m : ℕ}
    (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hderiv : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield : ∀ v, ‖v‖ ≤ 1 → WeightedBound e.source s m D (SmallModes.coordDeriv v e))
    (f : SupportedField (F := Tensor) (chartSupport e K hK)) :
    supportedWeightedSeminorm K s m (realTensorChartPull e he K hK f) ≤
      tensorChartBudget m J D * supportedWeightedSeminorm (chartSupport e K hK) s m f := by
  have hN : 0 ≤ supportedWeightedSeminorm (chartSupport e K hK) s m f := apply_nonneg _ _
  have hb := ((weightedBound_of_supportedSeminorm s m f).restrict_open e.open_target).comp_coordinates
    e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ hN he
    f.contDiff.contDiffOn (fun _ hx => e.map_source hx) hderiv
  have ht := weighted_pullbackField_apply e.open_source hs (by positivity) hD
    (f.contDiff.comp_contDiffOn he) he hb hfield
  have hg := ht.indicator_of_support e.open_source K.isCompact.isClosed hK
    (by positivity) (realTensorChartPull_zero e K hK f)
  apply supportedSeminorm_le_of_weightedBound hs
    (mul_nonneg (tensorChartBudget_nonneg m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold tensorChartBudget; ring)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
public def extendedMeanTerm (U : Set Base) (δ s : ℝ) (F : RField 4) (ψ : Base → ℝ)
    (Q : Base → Tensor →L[ℝ] ℝ) (χ e : Base → Base) (q : ℕ)
    (η : ℝ) (A : Base → Tensor) : Base → Tensor :=
  U.indicator (meanTerm δ s F ψ Q χ e q η A)
lemma meanTerm_vanishes {U K : Set Base} {χ : Base → Base} {ψ : Base → ℝ}
    (hsp : ∀ p ∈ U, χ p ∈ tsupport ψ → p ∈ K)
    (δ s : ℝ) (F : RField 4) (Q : Base → Tensor →L[ℝ] ℝ) (e : Base → Base)
    (q : ℕ) (η : ℝ) (A : Base → Tensor) :
    ∀ p ∈ U, p ∉ K → meanTerm δ s F ψ Q χ e q η A p = 0 := by
  intro p hp hn
  have hz : χ p ∉ tsupport (meanTensor δ (η * s) F (phaseAmplitude ψ (coefficient Q e A)) q) :=
    fun hh => hn (hsp p hp (meanTensor_tsupport δ (η * s) F ψ (coefficient Q e A) q hh))
  unfold meanTerm
  rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
theorem actual_extended_mean_bounds {U V S : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
    {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
    (h : LocalBounds U V s r ρ R reference F ψ Q χ e)
    (d : Budgets U V s F ψ Q χ e) (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ)
    (hS : IsClosed S) (hSU : S ⊆ U) (hsp : ∀ p ∈ U, χ p ∈ tsupport ψ → p ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (q : ℕ) :
    ∃ B K : ℕ → ℝ → ℝ, MeanBounds univ s reference r (q + 2)
      (extendedMeanTerm U δ s F ψ Q χ e q) B K := by
  classical
  obtain ⟨B, K, hT⟩ := actual_local_mean_bounds h d hs hs1 hρ hδ q
  have hb {A : Base → Tensor} (hA : InTrialBall univ reference r A) :
      InTrialBall U reference r A := fun p hp => hA p (mem_univ p)
  have hz := meanTerm_vanishes hsp δ s F Q e q
  refine ⟨B, K, ?_⟩
  constructor
  · exact hT.B_pos
  · exact hT.K_pos
  · intro η hη hη1 A hA hball
    exact (contDiff_indicator_of_support h.openU hS hSU
      (hT.smooth η hη hη1 A (hA.mono (subset_univ U)) (hb hball)) (hz η A)).contDiffOn
  · intro η hη hη1 m C A hC hA hball hAB
    have hm := hT.value η hη hη1 m C A hC (hA.mono (subset_univ U)) (hb hball)
      (hAB.restrict_open h.openU)
    exact hm.indicator_of_support h.openU hS hSU
      (mul_nonneg hη.le (le_trans zero_le_one (hT.B_pos m C hC))) (hz η A)
  · intro η hη hη1 m C D A A' hC hD hA hA' hball hball' hbA hbA' hbD
    have hm := hT.difference η hη hη1 m C D A A' hC hD
      (hA.mono (subset_univ U)) (hA'.mono (subset_univ U)) (hb hball) (hb hball')
      (hbA.restrict_open h.openU) (hbA'.restrict_open h.openU) (hbD.restrict_open h.openU)
    have hzero : ∀ p ∈ U, p ∉ S →
        (meanTerm δ s F ψ Q χ e q η A - meanTerm δ s F ψ Q χ e q η A') p = 0 := by
      intro p hp hn
      simp only [Pi.sub_apply, hz η A p hp hn, hz η A' p hp hn, sub_self]
    have hh := hm.indicator_of_support h.openU hS hSU
      (mul_nonneg (mul_nonneg (le_trans zero_le_one (hT.K_pos m C hC)) hη.le) hD) hzero
    apply hh.congr
    intro p hp
    by_cases hpU : p ∈ U
    · simp [extendedMeanTerm, indicator_of_mem hpU]
    · simp [extendedMeanTerm, indicator_of_notMem hpU]
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseMean
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.RealModes ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
public def assembledMean {ι : Type*} (a : Finset ι) (U : ι → Set Base) (δ s : ℝ)
    (F : ι → RField 4) (ψ : ι → Base → ℝ) (Q : ι → Base → Tensor →L[ℝ] ℝ)
    (χ e : ι → Base → Base) (q : ℕ) (η : ℝ) (A : Base → Tensor) : Base → Tensor :=
  fun p => ∑ i ∈ a, extendedMeanTerm (U i) δ s (F i) (ψ i) (Q i) (χ i) (e i) q η A p
theorem assembledMean_bounds {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d : ∀ i ∈ a, Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    {δ : ℝ} (hδ : 0 < δ) (q : ℕ) :
    ∃ B K : ℕ → ℝ → ℝ, MeanBounds univ s reference r (q + 2)
      (assembledMean a U δ s F ψ Q χ e q) B K := by
  classical
  have he (i : {i // i ∈ a}) := actual_extended_mean_bounds (h i i.2) (d i i.2)
    hs hs1 hρ (hS i i.2) (hSU i i.2) (hsp i i.2) hδ q
  choose B K hT using he
  let B' : ι → ℕ → ℝ → ℝ := fun i => if hi : i ∈ a then B ⟨i, hi⟩ else fun _ _ => 1
  let K' : ι → ℕ → ℝ → ℝ := fun i => if hi : i ∈ a then K ⟨i, hi⟩ else fun _ _ => 1
  refine ⟨fun m C => 1 + ∑ i ∈ a, B' i m C, fun m C => 1 + ∑ i ∈ a, K' i m C, ?_⟩
  apply MeanBounds.finset_sum uniqueDiffOn_univ hs.le a
    (fun i => extendedMeanTerm (U i) δ s (F i) (ψ i) (Q i) (χ i) (e i) q) B' K'
  intro i hi
  simpa only [B', K', dif_pos hi] using hT ⟨i, hi⟩
theorem assembledMean_finite_adjustment {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r₀ r₁ ρ R : ℝ} {reference H : Base → Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r₁ ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d : ∀ i ∈ a, Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (hgap : r₀ < r₁)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    {δ : ℝ} (hδ : 0 < δ) (q n : ℕ) {C : ℕ → ℝ}
    (hC : ∀ m, 1 ≤ C m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ p, ‖H p - reference p‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C m) H) :
    ∃ B K : ℕ → ℝ → ℝ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ j ≤ n,
        ContDiff ℝ ∞ (trial H (assembledMean a U δ s F ψ Q χ e q) η j) ∧
        InTrialBall univ reference r₁ (trial H (assembledMean a U δ s F ψ Q χ e q) η j) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (sizeBound (q + 2) C B j m)
          (trial H (assembledMean a U δ s F ψ Q χ e q) η j)) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (differenceBound (q + 2) C B K j m * η ^ (j + 1))
          (trial H (assembledMean a U δ s F ψ Q χ e q) η j +
            assembledMean a U δ s F ψ Q χ e q η
              (trial H (assembledMean a U δ s F ψ Q χ e q) η j) - H)) := by
  obtain ⟨B, K, hT⟩ := assembledMean_bounds a h d hs hs1 hρ hS hSU hsp hδ q
  obtain ⟨η₀, hη₀, hη₁, htrial⟩ := finite_substitution uniqueDiffOn_univ hs.le hgap hT hC
    hH.contDiffOn (fun p _ => hH0 p) hbH n
  refine ⟨B, K, η₀, hη₀, hη₁, ?_⟩
  intro η hη hsmall j hj
  obtain ⟨hsmooth, hball, hsize, hrest⟩ := htrial η hη hsmall j hj
  exact ⟨contDiffOn_univ.mp hsmooth, hball, hsize, hrest⟩
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
public def phaseFreeFamily {ι : Type*} (U : ι → Set Base) (δ τ : ℝ)
    (F : ι → RField 4) (ψ : ι → Base → ℝ) (Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ)
    (χ e : ι → Base → Base) (q : ℕ) (A : Base → PhaseMean.Tensor) : ι → Field 4 :=
  fun i => (U i).indicator (chartFreeAmplitude δ τ (F i)
    (phaseAmplitude (ψ i) (coefficient (Q i) (e i) A)) q (χ i))
lemma finite_free_mean {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r ρ R : ℝ} {reference A : Base → PhaseMean.Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ : 0 < ρ) (hA : ContDiff ℝ ∞ A) (hball : InTrialBall univ reference r A)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    (hdecomp : ∀ p, (∑ i ∈ a, (U i).indicator
      (chartLeadingTensor (phaseAmplitude (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p) = A p)
    {δ η : ℝ} (hδ : δ ≠ 0) (hηs : η * s ≠ 0) (q : ℕ) :
    (fun p => ∑ i ∈ a, phaseZeroTensor (η * s) (fun p => (χ i p).1)
        (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) p) =
      fun p => δ ^ 2 • (A p + assembledMean a U δ s F ψ Q χ e q η A p) := by
  classical
  have he (i : ι) (hi : i ∈ a) := extended_free_mean (h i hi).openU
    (hS i hi) (hSU i hi) (h i hi).smoothF (h i hi).domain
    ((h i hi).amplitude_smooth hρ hA.contDiffOn (fun p _ => hball p (mem_univ p)))
    (h i hi).smoothChi (h i hi).chiInto (hsp i hi) hδ hηs q
  funext p
  calc
    _ = ∑ i ∈ a, (δ ^ 2 • (U i).indicator
          (chartLeadingTensor (phaseAmplitude (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p +
        δ ^ 2 • extendedMeanTerm (U i) δ s (F i) (ψ i) (Q i) (χ i) (e i) q η A p) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrFun (he i hi) p
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hdecomp p, ← smul_add]
      rfl
lemma phaseFreeFamily_smooth {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r ρ R : ℝ} {reference A : Base → PhaseMean.Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ : 0 < ρ) (hA : ContDiff ℝ ∞ A) (hball : InTrialBall univ reference r A)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    (δ τ : ℝ) (q : ℕ) :
    ∀ i ∈ a, ContDiff ℝ ∞ (phaseFreeFamily U δ τ F ψ Q χ e q A i) ∧
      tsupport (phaseFreeFamily U δ τ F ψ Q χ e q A i) ⊆ S i := by
  intro i hi
  have hz := chartFree_vanishes (hsp i hi) δ τ (F i) (coefficient (Q i) (e i) A) q
  constructor
  · exact contDiff_indicator_of_support (h i hi).openU (hS i hi) (hSU i hi)
      (contDiffOn_chartFreeAmplitude (h i hi).smoothF (h i hi).domain
        ((h i hi).amplitude_smooth hρ hA.contDiffOn (fun p _ => hball p (mem_univ p)))
        (h i hi).smoothChi (h i hi).chiInto δ τ q) hz
  · exact tsupport_indicator_subset (hS i hi) hz
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
theorem finite_free_mean_adjustment {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r₀ r₁ ρ R : ℝ} {reference H : Base → PhaseMean.Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r₁ ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d : ∀ i ∈ a, Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (hgap : r₀ < r₁)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    (hdecomp : ∀ A : Base → PhaseMean.Tensor, InTrialBall univ reference r₁ A →
      ∀ p, (∑ i ∈ a, (U i).indicator
        (chartLeadingTensor (phaseAmplitude (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p) = A p)
    {δ : ℝ} (hδ : 0 < δ) (q n : ℕ) {C : ℕ → ℝ}
    (hC : ∀ m, 1 ≤ C m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ p, ‖H p - reference p‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C m) H) :
    ∃ B K : ℕ → ℝ → ℝ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ j ≤ n, ∃ A : Base → PhaseMean.Tensor,
        ContDiff ℝ ∞ A ∧ InTrialBall univ reference r₁ A ∧
        (∀ i ∈ a, ContDiff ℝ ∞ (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) ∧
          tsupport (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) ⊆ S i) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (sizeBound (q + 2) C B j m) A) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (differenceBound (q + 2) C B K j m * η ^ (j + 1))
          (fun p => (δ ^ 2)⁻¹ • (∑ i ∈ a, phaseZeroTensor (η * s) (fun p => (χ i p).1)
            (phaseFreeFamily U δ (η * s) F ψ Q χ e q A i) p) - H p)) := by
  obtain ⟨B, K, η₀, hη₀, hη₁, ht⟩ := assembledMean_finite_adjustment a h d hs hs1 hρ hgap
    hS hSU hsp hδ q n hC hH hH0 hbH
  refine ⟨B, K, η₀, hη₀, hη₁, ?_⟩
  intro η hη hηsmall j hj
  obtain ⟨hA, hball, hsize, hres⟩ := ht η hη hηsmall j hj
  let A := trial H (assembledMean a U δ s F ψ Q χ e q) η j
  have he := finite_free_mean a h hρ hA hball hS hSU hsp (hdecomp A hball)
    hδ.ne' (mul_ne_zero hη.ne' hs.ne') q
  refine ⟨A, hA, hball, phaseFreeFamily_smooth a h hρ hA hball hS hSU hsp δ (η * s) q,
    hsize, ?_⟩
  intro m
  apply (hres m).congr
  intro p _
  dsimp only [A]
  rw [congrFun he p, inv_smul_smul₀ (pow_ne_zero 2 hδ.ne')]
  rfl
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.SmallModes
lemma partial_const_smul {n : ℕ} (a : ℂ) {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (v : Base) :
    coordDeriv v (fun q => a • Z q) p = a • coordDeriv v Z p := by
  rw [partial_smul (differentiableAt_const a) hZ]
  simp [coordDeriv]
lemma reducedKx_smul {n : ℕ} (a : ℂ) (G V : Field n) (f g : Scalar) :
    reducedKx G (fun p => a • V p) (fun p => a * f p) (fun p => a * g p) =
      fun p => a * reducedKx G V f g p := by
  funext p
  simp only [reducedKx, dotProduct_smul, smul_eq_mul]
  ring
lemma reducedKy_smul {n : ℕ} (a : ℂ) (G V : Field n) (f g : Scalar) :
    reducedKy G (fun p => a • V p) (fun p => a * f p) (fun p => a * g p) =
      fun p => a * reducedKy G V f g p := by
  funext p
  simp only [reducedKy, dotProduct_smul, smul_eq_mul]
  ring
lemma component_const_smul (a : ℂ) (f : Tensor) (i : Fin 3) :
    component (fun p => a • f p) i = fun p => a * component f i p := rfl
lemma amplitudeCorrection_smul {n : ℕ} (a : ℂ) {G V : Field n} {f : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hf : ContDiffAt ℝ ∞ f p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    amplitudeCorrection G (fun q => a • V q) (fun q => a • f q) p =
      a • amplitudeCorrection G V f p := by
  have hy := contDiffAt_reducedKy hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  change ContDiffAt ℝ ∞ (reducedKy G V (component f 1) (component f 2)) p at hy
  simp only [amplitudeCorrection, component_const_smul]
  rw [reducedKx_smul, reducedKy_smul, partial_const_mul (a := a) (hy.differentiableAt (by simp)) dy,
    connectionTerm_mul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma initialAmplitude_smul {n : ℕ} (τ : ℝ) (a : ℂ) {G V : Field n} {f : Tensor} {p : Base}
    (hG : ContDiffAt ℝ ∞ G p) (hV : ContDiffAt ℝ ∞ V p) (hf : ContDiffAt ℝ ∞ f p)
    (hD : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0)
    (hb : goodSecond G p ⬝ᵥ goodSecond G p ≠ 0) :
    initialAmplitude τ G (fun q => a • V q) (fun q => a • f q) p =
      a • initialAmplitude τ G V f p := by
  rw [initialAmplitude_expansion τ hG (hV.const_smul a) (hf.const_smul a) hD hb,
    initialAmplitude_expansion τ hG hV hf hD hb,
    amplitudeCorrection_smul a hG hV hf hD hb]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma conjugatedMetric_smul {n : ℕ} (τ : ℝ) (a : ℂ) (G : Field n) {Z : Field n}
    {p : Base} (hZ : DifferentiableAt ℝ Z p) (v w : Base) :
    conjugatedMetric τ G (fun q => a • Z q) v w p = a * conjugatedMetric τ G Z v w p := by
  simp only [conjugatedMetric, linearizedMetric, partial_const_smul a hZ,
    covector, dotProduct_smul, smul_eq_mul]
  ring
lemma conjugatedD_smul {n : ℕ} (τ : ℝ) (a : ℂ) (G : Field n) {Z : Field n}
    {p : Base} (hZ : DifferentiableAt ℝ Z p) :
    conjugatedD τ G (fun q => a • Z q) p = a • conjugatedD τ G Z p := by
  ext i
  fin_cases i <;> simp [conjugatedD, tensorOf, conjugatedMetric_smul τ a G hZ]
theorem modeApprox_smul {n : ℕ} (τ : ℝ) (a : ℂ) {G V : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U) (hV : ContDiffOn ℝ ∞ V U)
    {f : Tensor} (hf : ContDiffOn ℝ ∞ f U) (q : ℕ) :
    EqOn (modeApprox τ G (fun p => a • V p) (fun p => a • f p) q)
      (fun p => a • modeApprox τ G V f q p) U := by
  have atU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Base → E} (hb : ContDiffOn ℝ ∞ b U) {p : Base} (hp : p ∈ U) :
      ContDiffAt ℝ ∞ b p := (hb p hp).contDiffAt (h.isOpen.mem_nhds hp)
  induction q with
  | zero =>
    intro p hp
    exact initialAmplitude_smul τ a hG.contDiffAt (atU hV hp) (atU hf hp)
      (h.determinant p hp) (h.good p hp)
  | succ q ih =>
    have hZ := contDiffOn_modeApprox τ h hV hf q
    have he : EqOn
        (residual τ G (fun p => a • f p)
          (modeApprox τ G (fun p => a • V p) (fun p => a • f p) q))
        (fun p => a • residual τ G f (modeApprox τ G V f q) p) U := by
      intro p hp
      have hei := Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz => ih hz)
      unfold residual
      rw [conjugatedD_congr τ G hei,
        conjugatedD_smul τ a G ((atU hZ hp).differentiableAt (by simp))]
      exact (smul_sub a _ _).symm
    intro p hp
    have hee := Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz => he hz)
    change modeApprox τ G _ _ q p - initialAmplitude τ G (fun _ => 0) _ p = _
    rw [ih hp, initialAmplitude_congr τ G (Filter.EventuallyEq.refl _ _) hee]
    have hh := initialAmplitude_smul τ a hG.contDiffAt (contDiffAt_const (c := (0 : Ambient n)))
      (contDiffAt_residual τ hG.contDiffAt (atU hZ hp) (atU hf hp))
      (h.determinant p hp) (h.good p hp)
    simp only [smul_zero] at hh
    rw [hh]
    simp only [modeApprox, zeroParametrix, smul_sub]
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.RootMean
open ClosedSurfaceR4.WeightedEstimates ClosedSurfaceR4.FiniteMean Set
open ClosedSurfaceR4.QuadraticMean (derivativeAmplitude zeroPair)
lemma freeSeed_scale (δ τ : ℝ) (b : Base → ℝ) (F : RField 4) :
    freeSeed δ τ b F = fun p => (δ : ℂ) • freeSeed 1 τ b F p := by
  funext p
  ext i
  simp only [freeSeed, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_one]
  ring
lemma chartFreeAmplitude_scale {F : RField 4} {U V : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V) {b : Base → ℝ}
    (hb : ContDiffOn ℝ ∞ b V) {χ : Base → Base} (hχV : MapsTo χ U V)
    (δ τ : ℝ) (q : ℕ) :
    EqOn (chartFreeAmplitude δ τ F b q χ)
      (fun p => δ • chartFreeAmplitude 1 τ F b q χ p) U := by
  have hseed := freeSeed_isFree hF h 1 τ hb
  have hFc : ContDiff ℝ ∞ (fun p => complexify (F p)) := (complexifyCLM 4).contDiff.comp hF
  have hh := modeApprox_smul τ (δ : ℂ) hFc
    (h.complexDomain hF) hseed.smooth (f := fun _ => 0) contDiffOn_const q
  intro p hp
  change modeApprox τ _ (freeSeed δ τ b F) _ q (χ p) = _
  rw [freeSeed_scale]
  have he := hh (hχV hp)
  simpa only [smul_zero, chartFreeAmplitude, Function.comp_apply, Complex.coe_smul] using he
lemma phaseFreeFamily_scale {ι : Type*} (a : Finset ι)
    {U V : ι → Set Base} {s r ρ R : ℝ} {reference A : Base → PhaseMean.Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ : 0 < ρ) (hA : ContDiff ℝ ∞ A) (hball : InTrialBall univ reference r A)
    (δ τ : ℝ) (q : ℕ) (i : ι) (hi : i ∈ a) :
    phaseFreeFamily U δ τ F ψ Q χ e q A i =
      fun p => δ • phaseFreeFamily U 1 τ F ψ Q χ e q A i p := by
  funext p
  by_cases hp : p ∈ U i
  · simp only [phaseFreeFamily, indicator_of_mem hp]
    exact chartFreeAmplitude_scale (h i hi).smoothF (h i hi).domain
      ((h i hi).amplitude_smooth hρ hA.contDiffOn (fun p _ => hball p (mem_univ p)))
      (h i hi).chiInto δ τ q hp
  · simp [phaseFreeFamily, hp]
lemma derivativeAmplitude_real_smul {n : ℕ} {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (τ a : ℝ) (φ : Base → ℝ) (v : Base) :
    derivativeAmplitude τ φ (fun p => a • Z p) v p = a • derivativeAmplitude τ φ Z v p := by
  have hh := fderiv_const_smul hZ a
  change fderiv ℝ (fun p => a • Z p) p = _ at hh
  rw [derivativeAmplitude, hh]
  simp only [smul_apply, derivativeAmplitude, smul_add]
  congr 1
  exact smul_comm _ _ _
lemma phaseZeroTensor_real_smul {n : ℕ} {Z : Field n} {p : Base}
    (hZ : DifferentiableAt ℝ Z p) (τ a : ℝ) (φ : Base → ℝ) :
    phaseZeroTensor τ φ (fun p => a • Z p) p = a ^ 2 • phaseZeroTensor τ φ Z p := by
  ext i
  simp only [phaseZeroTensor, derivativeAmplitude_real_smul hZ,
    QuadraticMean.zeroPair_smul_left, QuadraticMean.zeroPair_smul_right, Pi.smul_apply, smul_eq_mul]
  ring
lemma phaseFreeZero_scale {ι : Type*} (a : Finset ι)
    {U V S : ι → Set Base} {s r ρ R : ℝ} {reference A : Base → PhaseMean.Tensor}
    {F : ι → RField 4} {ψ : ι → Base → ℝ} {Q : ι → Base → PhaseMean.Tensor →L[ℝ] ℝ}
    {χ e : ι → Base → Base}
    (h : ∀ i ∈ a, LocalBounds (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ : 0 < ρ) (hA : ContDiff ℝ ∞ A) (hball : InTrialBall univ reference r A)
    (hS : ∀ i ∈ a, IsClosed (S i)) (hSU : ∀ i ∈ a, S i ⊆ U i)
    (hsp : ∀ i ∈ a, ∀ p ∈ U i, χ i p ∈ tsupport (ψ i) → p ∈ S i)
    (δ τ : ℝ) (q : ℕ) :
    (fun p => ∑ i ∈ a, phaseZeroTensor τ (fun p => (χ i p).1)
      (phaseFreeFamily U δ τ F ψ Q χ e q A i) p) =
    fun p => δ ^ 2 • (∑ i ∈ a, phaseZeroTensor τ (fun p => (χ i p).1)
      (phaseFreeFamily U 1 τ F ψ Q χ e q A i) p) := by
  funext p
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [phaseFreeFamily_scale a h hρ hA hball δ τ q i hi]
  exact phaseZeroTensor_real_smul
    (((phaseFreeFamily_smooth a h hρ hA hball hS hSU hsp 1 τ q i hi).1).differentiable (by simp) p)
    τ δ _
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace Set
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
lemma tsupport_conjugatedD (τ : ℝ) (G Z : Field n) :
    tsupport (conjugatedD τ G Z) ⊆ tsupport Z := by
  apply closure_minimal _ (isClosed_tsupport Z)
  intro p hp
  by_contra hn
  have hz : Z =ᶠ[nhds p] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  exact hp (by rw [conjugatedD_congr τ G hz]; exact congrFun (conjugatedD_zero τ G) p)
public def conjugatedDLM (τ : ℝ) (hG : ContDiff ℝ ∞ G) (K : Compacts Base) :
    SupportedField (F := Ambient n) K →ₗ[ℂ] SupportedField (F := Fin 3 → ℂ) K where
  toFun Z := ContDiffMapSupportedIn.of_support_subset
    (contDiff_iff_contDiffAt.mpr (fun _ => contDiffAt_conjugatedD τ hG.contDiffAt Z.contDiff.contDiffAt))
    (subset_closure.trans ((tsupport_conjugatedD τ G Z).trans Z.tsupport_subset))
  map_add' Z W := by
    apply DFunLike.ext
    intro p
    change conjugatedD τ G (fun q => Z q + W q) p =
      conjugatedD τ G Z p + conjugatedD τ G W p
    have hh := conjugatedD_sub τ G ((Z.contDiff.add W.contDiff).differentiable (by simp) p)
      (W.contDiff.differentiable (by simp) p)
    have he : (fun q => (Z q + W q) - W q) = (Z : Field n) := by
      funext q
      exact add_sub_cancel_right _ _
    rw [he] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  map_smul' c Z := by
    apply DFunLike.ext
    intro p
    exact conjugatedD_smul τ c G (Z.contDiff.differentiable (by simp) p)
lemma conjugatedDLM_apply (τ : ℝ) (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
    (Z : SupportedField (F := Ambient n) K) (p : Base) :
    conjugatedDLM τ hG K Z p = conjugatedD τ G Z p := rfl
public def forcedMode (τ : ℝ) (h : ModeDomain G U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (q : ℕ) (f : SupportedField (F := Fin 3 → ℂ) K) :
    SupportedField (F := Ambient n) K :=
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset h.isOpen
      ((forcedMode_tsupport τ G f q).trans (f.tsupport_subset.trans hKU))
      (contDiffOn_modeApprox τ h contDiffOn_const f.contDiff.contDiffOn q))
    (subset_closure.trans ((forcedMode_tsupport τ G f q).trans f.tsupport_subset))
lemma forcedMode_apply (τ : ℝ) (h : ModeDomain G U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (q : ℕ) (f : SupportedField (F := Fin 3 → ℂ) K) (p : Base) :
    forcedMode τ h K hKU q f p = modeApprox τ G (fun _ => 0) f q p := rfl
lemma forcedMode_sub (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (q : ℕ)
    (f g : SupportedField (F := Fin 3 → ℂ) K) :
    forcedMode τ h K hKU q (f - g) =
      forcedMode τ h K hKU q f - forcedMode τ h K hKU q g := by
  apply DFunLike.ext
  intro p
  by_cases hp : p ∈ U
  · have hh := modeApprox_sub τ hG h (V := fun _ => 0) (W := fun _ => 0)
      contDiffOn_const contDiffOn_const f.contDiff.contDiffOn g.contDiff.contDiffOn q hp
    change modeApprox τ G (fun _ => 0) (fun p => f p - g p) q p =
      modeApprox τ G (fun _ => 0) f q p - modeApprox τ G (fun _ => 0) g q p
    simpa only [sub_self] using hh
  · have hk : p ∉ (K : Set Base) := fun hmem => hp (hKU hmem)
    change forcedMode τ h K hKU q (f - g) p =
      forcedMode τ h K hKU q f p - forcedMode τ h K hKU q g p
    rw [(forcedMode τ h K hKU q (f - g)).zero_on_compl hk,
      (forcedMode τ h K hKU q f).zero_on_compl hk,
      (forcedMode τ h K hKU q g).zero_on_compl hk]
    exact (sub_self _).symm
public def forcedModeLM (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (q : ℕ) :
    SupportedField (F := Fin 3 → ℂ) K →ₗ[ℂ] SupportedField (F := Ambient n) K where
  toFun := forcedMode τ h K hKU q
  map_add' f g := by
    have hh := forcedMode_sub τ hG h K hKU q (f + g) g
    rw [add_sub_cancel_right] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  map_smul' c f := by
    apply DFunLike.ext
    intro p
    by_cases hp : p ∈ U
    · have hh := modeApprox_smul τ c hG h (V := fun _ => 0)
        contDiffOn_const f.contDiff.contDiffOn q hp
      change modeApprox τ G (fun _ => 0) (fun p => c • f p) q p =
        c • modeApprox τ G (fun _ => 0) f q p
      simpa only [smul_zero] using hh
    · have hk : p ∉ (K : Set Base) := fun hmem => hp (hKU hmem)
      change forcedMode τ h K hKU q (c • f) p = c • forcedMode τ h K hKU q f p
      rw [(forcedMode τ h K hKU q (c • f)).zero_on_compl hk,
        (forcedMode τ h K hKU q f).zero_on_compl hk]
      simp only [Pi.zero_apply, smul_zero]
lemma forcedModeLM_apply (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (q : ℕ)
    (f : SupportedField (F := Fin 3 → ℂ) K) (p : Base) :
    forcedModeLM τ hG h K hKU q f p = modeApprox τ G (fun _ => 0) f q p := rfl
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
lemma forcedModeLM_zero_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {B : ℝ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hB : 0 ≤ B)
    (m : ℕ) (hc : ReconstructionCoefficientBound G U s (m + 1) B)
    (f : SupportedField (F := Fin 3 → ℂ) K) :
    supportedWeightedSeminorm K s m (forcedModeLM τ hG h K hKU 0 f) ≤
      initialConstant n m B * supportedWeightedSeminorm K s (m + 1) f := by
  let C := supportedWeightedSeminorm K s (m + 1) f
  have hC : 0 ≤ C := apply_nonneg _ _
  have hb := (weightedBound_of_supportedSeminorm s (m + 1) f).restrict_open h.isOpen
  have hv := weighted_initialAmplitude hτ h hs hτs hs1 hB hC hc
    f.contDiff.contDiffOn (V := fun _ => 0) contDiffOn_const hb
    ((weightedBound_zero U s (m + 1)).mono_const hC)
  have hg : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (initialConstant n m B * C)
      (forcedModeLM τ hG h K hKU 0 f) :=
    hv.extend_support h.isOpen
      ((forcedModeLM τ hG h K hKU 0 f).tsupport_subset.trans hKU)
      (mul_nonneg (initialConstant_nonneg _ _ hB) hC)
  exact supportedSeminorm_le_of_weightedBound hs
    (mul_nonneg (initialConstant_nonneg _ _ hB) hC) _ hg
lemma geometric_defect_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {B : ℝ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hB : 0 ≤ B)
    (m : ℕ) (hc : ModeCoefficientBound G U s (m + 1) B)
    (f : SupportedField (F := Fin 3 → ℂ) K) :
    supportedWeightedSeminorm K s m
      (conjugatedDLM τ hG K (forcedModeLM τ hG h K hKU 0 f) - f) ≤
      (τ / s) * errorConstant m B * supportedWeightedSeminorm K s (m + 1) f := by
  let C := supportedWeightedSeminorm K s (m + 1) f
  have hC : 0 ≤ C := apply_nonneg _ _
  have hb := (weightedBound_of_supportedSeminorm s (m + 1) f).restrict_open h.isOpen
  have hv := weighted_residual_modeApprox_zero hτ hG h hs hs1 hB hC
    f.contDiff.contDiffOn 0 m hc hb
  have hn : 0 ≤ errorConstant m B * (τ / s) * C :=
    mul_nonneg (mul_nonneg (errorConstant_nonneg _ hB) (div_nonneg hτ.le hs.le)) hC
  have hg : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (errorConstant m B * (τ / s) * C)
      (conjugatedDLM τ hG K (forcedModeLM τ hG h K hKU 0 f) - f) := by
    apply (show WeightedBound U s m (errorConstant m B * (τ / s) * C)
      (conjugatedDLM τ hG K (forcedModeLM τ hG h K hKU 0 f) - f) by
        change WeightedBound U s m (errorConstant m B * (τ / s) * C)
          (residual τ G f (modeApprox τ G (fun _ => 0) f 0))
        simpa only [Nat.add_zero, zero_add, pow_one] using hv).extend_support h.isOpen
      ((conjugatedDLM τ hG K (forcedModeLM τ hG h K hKU 0 f) - f).tsupport_subset.trans hKU) hn
  have hh := supportedSeminorm_le_of_weightedBound hs hn
    (conjugatedDLM τ hG K (forcedModeLM τ hG h K hKU 0 f) - f) hg
  convert hh using 1
  dsimp only [C]
  ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4.FiniteParametrix
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
public def improve (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E) : ℕ → E
  | 0 => z
  | j + 1 => improve A S b z j - S (A (improve A S b z j) - b)
public def residual (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E) (j : ℕ) : F :=
  A (improve A S b z j) - b
public def defect (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) : F →ₗ[ℝ] F :=
  A.comp S - LinearMap.id
lemma residual_succ (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E) (j : ℕ) :
    residual A S b z (j + 1) = -defect A S (residual A S b z j) := by
  simp only [residual, improve, map_sub, defect, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply]
  abel
lemma improve_difference (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E) (j : ℕ) :
    improve A S b z (j + 1) - improve A S b z j = -S (residual A S b z j) := by
  simp only [improve, residual]
  abel
public def boundProfile (L : ℕ) (K C : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => C m
  | j + 1, m => K m * boundProfile L K C j (m + L)
lemma boundProfile_nonneg {L : ℕ} {K C : ℕ → ℝ}
    (hK : ∀ m, 0 ≤ K m) (hC : ∀ m, 0 ≤ C m) (j m : ℕ) :
    0 ≤ boundProfile L K C j m := by
  induction j generalizing m with
  | zero => exact hC m
  | succ j ih => exact mul_nonneg (hK m) (ih (m + L))
theorem residual_bound (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E)
    (p : ℕ → Seminorm ℝ F) (L : ℕ) (K C : ℕ → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hK : ∀ m, 0 ≤ K m)
    (hdef : ∀ m f, p m (defect A S f) ≤ η * K m * p (m + L) f)
    (hinit : ∀ m, p m (A z - b) ≤ C m) (j m : ℕ) :
    p m (residual A S b z j) ≤ η ^ j * boundProfile L K C j m := by
  induction j generalizing m with
  | zero => simpa only [residual, improve, boundProfile, pow_zero, one_mul] using hinit m
  | succ j ih =>
    rw [residual_succ, map_neg_eq_map]
    calc
      _ ≤ η * K m * p (m + L) (residual A S b z j) := hdef m _
      _ ≤ η * K m * (η ^ j * boundProfile L K C j (m + L)) :=
        mul_le_mul_of_nonneg_left (ih (m + L)) (mul_nonneg hη (hK m))
      _ = _ := by simp only [boundProfile, pow_succ]; ring
theorem increment_bound (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E)
    (p : ℕ → Seminorm ℝ F) (q : ℕ → Seminorm ℝ E) (L : ℕ) (K C B : ℕ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hK : ∀ m, 0 ≤ K m) (hB : ∀ m, 0 ≤ B m)
    (hdef : ∀ m f, p m (defect A S f) ≤ η * K m * p (m + L) f)
    (hS : ∀ m f, q m (S f) ≤ B m * p (m + L) f)
    (hinit : ∀ m, p m (A z - b) ≤ C m) (j m : ℕ) :
    q m (improve A S b z (j + 1) - improve A S b z j) ≤
      B m * η ^ j * boundProfile L K C j (m + L) := by
  rw [improve_difference, map_neg_eq_map]
  calc
    _ ≤ B m * p (m + L) (residual A S b z j) := hS m _
    _ ≤ B m * (η ^ j * boundProfile L K C j (m + L)) :=
      mul_le_mul_of_nonneg_left (residual_bound A S b z p L K C hη hK hdef hinit j (m + L)) (hB m)
    _ = _ := by ring
end ClosedSurfaceR4.FiniteParametrix
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.FiniteParametrix
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma defect_add (A R : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (f : F) :
    defect (A + R) S f = defect A S f + R (S f) := by
  simp only [defect, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply]
  abel
theorem perturbed_defect_bound (A R : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E)
    (p : ℕ → Seminorm ℝ F) (L : ℕ) (K₀ K₁ : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : ∀ m f, p m (defect A S f) ≤ a * K₀ m * p (m + L) f)
    (h₁ : ∀ m f, p m (R (S f)) ≤ b * K₁ m * p (m + L) f)
    (m : ℕ) (f : F) :
    p m (defect (A + R) S f) ≤ (a + b) * max (K₀ m) (K₁ m) * p (m + L) f := by
  rw [defect_add]
  calc
    _ ≤ p m (defect A S f) + p m (R (S f)) := map_add_le_add _ _ _
    _ ≤ a * K₀ m * p (m + L) f + b * K₁ m * p (m + L) f := add_le_add (h₀ m f) (h₁ m f)
    _ ≤ a * max (K₀ m) (K₁ m) * p (m + L) f +
        b * max (K₀ m) (K₁ m) * p (m + L) f := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (apply_nonneg _ _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          (apply_nonneg _ _)
    _ = _ := by ring
theorem perturbed_residual_bound (A R : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (f : F) (z : E)
    (p : ℕ → Seminorm ℝ F) (L : ℕ) (K₀ K₁ C : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : ∀ m, 0 ≤ K₀ m)
    (h₀ : ∀ m g, p m (defect A S g) ≤ a * K₀ m * p (m + L) g)
    (h₁ : ∀ m g, p m (R (S g)) ≤ b * K₁ m * p (m + L) g)
    (hinit : ∀ m, p m ((A + R) z - f) ≤ C m) (j m : ℕ) :
    p m (residual (A + R) S f z j) ≤
      (a + b) ^ j * boundProfile L (fun r => max (K₀ r) (K₁ r)) C j m := by
  exact residual_bound (A + R) S f z p L _ C (add_nonneg ha hb)
    (fun m => (hK m).trans (le_max_left _ _))
    (perturbed_defect_bound A R S p L K₀ K₁ ha hb h₀ h₁) hinit j m
end ClosedSurfaceR4.FiniteParametrix
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
variable {A F E ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup E] [Module ℝ E]
  [Fintype ι]
lemma supportedWeightedSeminorm_mono {K : Compacts A} (s : ℝ≥0) {m r : ℕ} (hmr : m ≤ r)
    (f : SupportedField (F := F) K) :
    supportedWeightedSeminorm K s m f ≤ supportedWeightedSeminorm K s r f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact supportedWeightedSeminorm_component s r j (hjm.trans hmr) f
public def tupleSupportedLM (K : Compacts A) (L : ι → E →ₗ[ℝ] SupportedField (F := F) K) :
    E →ₗ[ℝ] SupportedField (F := ι → F) K where
  toFun z := ⟨fun p i => L i z p,
    contDiff_pi.mpr (fun i => (L i z).contDiff), fun p hp => by
      funext i
      exact (L i z).zero_on_compl hp⟩
  map_add' z w := by
    apply DFunLike.ext
    intro p
    funext i
    exact congrArg (fun f : SupportedField (F := F) K => f p) ((L i).map_add z w)
  map_smul' c z := by
    apply DFunLike.ext
    intro p
    funext i
    exact congrArg (fun f : SupportedField (F := F) K => f p) ((L i).map_smul c z)
lemma tupleSupportedLM_apply (K : Compacts A) (L : ι → E →ₗ[ℝ] SupportedField (F := F) K)
    (z : E) (p : A) (i : ι) : tupleSupportedLM K L z p i = L i z p := rfl
lemma tupleSupportedLM_bound (K : Compacts A) (L : ι → E →ₗ[ℝ] SupportedField (F := F) K)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (m : ℕ) (z : E) :
    supportedWeightedSeminorm K s m (tupleSupportedLM K L z) ≤
      ∑ i, supportedWeightedSeminorm K s m (L i z) := by
  have hn : 0 ≤ ∑ i, supportedWeightedSeminorm K s m (L i z) :=
    Finset.sum_nonneg fun i _ => apply_nonneg _ _
  apply supportedSeminorm_le_of_weightedBound hs hn
  apply WeightedBound.pi uniqueDiffOn_univ hs hn
  · intro i
    exact (L i z).contDiff.contDiffOn
  · intro i
    exact (weightedBound_of_supportedSeminorm s m (L i z)).mono_const
      (Finset.single_le_sum (f := fun j => supportedWeightedSeminorm K s m (L j z))
        (fun j _ => apply_nonneg _ _) (Finset.mem_univ i))
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
public def perturbedMode (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (f : SupportedField (F := Fin 3 → ℂ) K) (q : ℕ) : SupportedField (F := Ambient n) K :=
  FiniteParametrix.improve ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) f
    (forcedModeLM τ hG h K hKU 0 f) q
lemma perturbed_geometric_defect_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (m : ℕ) (f : SupportedField (F := Fin 3 → ℂ) K) :
    supportedWeightedSeminorm K s m
      (FiniteParametrix.defect ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
        ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) f) ≤
      (τ / s + ε / τ ^ p) *
        max (errorConstant m (B m)) (D m * initialConstant n (m + L) (B (m + L))) *
        supportedWeightedSeminorm K s (m + (L + 1)) f := by
  apply FiniteParametrix.perturbed_defect_bound
    ((conjugatedDLM τ hG K).restrictScalars ℝ) R
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ)
    (fun r => supportedWeightedSeminorm K s r) (L + 1)
    (fun r => errorConstant r (B r))
    (fun r => D r * initialConstant n (r + L) (B (r + L)))
    (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  · intro r g
    have hh := geometric_defect_bound τ hG h K hKU hτ hs hs1 (hB r) r
      (hc r).toFullModeCoefficientBound.toModeCoefficientBound g
    calc
      _ ≤ (τ / s) * errorConstant r (B r) * supportedWeightedSeminorm K s (r + 1) g := hh
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (supportedWeightedSeminorm_mono s (by omega) g)
        (mul_nonneg (div_nonneg hτ.le hs.le) (errorConstant_nonneg _ (hB r)))
  · intro r g
    calc
      _ ≤ ε / τ ^ p * D r * supportedWeightedSeminorm K s (r + L)
          (forcedModeLM τ hG h K hKU 0 g) := hR r _
      _ ≤ ε / τ ^ p * D r * (initialConstant n (r + L) (B (r + L)) *
          supportedWeightedSeminorm K s (r + L + 1) g) :=
        mul_le_mul_of_nonneg_left
          (forcedModeLM_zero_bound τ hG h K hKU hτ hs hτs hs1 (hB (r + L)) (r + L) (hc (r + L)) g)
          (mul_nonneg (div_nonneg hε (pow_nonneg hτ.le _)) (hD r))
      _ = _ := by rw [Nat.add_assoc]; ring
theorem perturbedMode_residual_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (f : SupportedField (F := Fin 3 → ℂ) K) (q m : ℕ) :
    let η := τ / s + ε / τ ^ p
    let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
    supportedWeightedSeminorm K s m
      (((conjugatedDLM τ hG K).restrictScalars ℝ + R)
        (perturbedMode τ hG h K hKU R f q) - f) ≤
      η ^ q * FiniteParametrix.boundProfile (L + 1) κ
        (fun r => η * κ r * supportedWeightedSeminorm K s (r + (L + 1)) f) q m := by
  dsimp only
  let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ : ∀ r, 0 ≤ κ r := fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _)
  have hd := perturbed_geometric_defect_bound τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  exact FiniteParametrix.residual_bound
    ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) f
    (forcedModeLM τ hG h K hKU 0 f) (fun r => supportedWeightedSeminorm K s r)
    (L + 1) κ _ hη hκ hd (fun r => hd r f) q m
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped NNReal
namespace ClosedSurfaceR4.JetPolynomial
variable {A B F G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def transportSupportedLM (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A)
    (L : SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := G) K) :
    SupportedField (F := F) (K.map e e.continuous) →ₗ[ℝ]
      SupportedField (F := G) (K.map e e.continuous) :=
  (supportedCoordinateEquiv e K).toLinearMap.comp
    (L.comp (supportedCoordinateEquiv e K).symm.toLinearMap)
lemma transportSupportedLM_bound (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A)
    (L : SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := G) K)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (m r : ℕ) (C : ℝ)
    (hL : ∀ f, supportedWeightedSeminorm K s m (L f) ≤ C * supportedWeightedSeminorm K s r f)
    (f : SupportedField (F := F) (K.map e e.continuous)) :
    supportedWeightedSeminorm (K.map e e.continuous) s m (transportSupportedLM e K L f) ≤
      C * supportedWeightedSeminorm (K.map e e.continuous) s r f := by
  change supportedWeightedSeminorm (K.map e e.continuous) s m
    (supportedCoordinateEquiv e K (L ((supportedCoordinateEquiv e K).symm f))) ≤ _
  rw [supportedCoordinateEquiv_norm e K hs]
  calc
    _ ≤ C * supportedWeightedSeminorm K s r ((supportedCoordinateEquiv e K).symm f) := hL _
    _ = _ := by
      have he := supportedCoordinateEquiv_norm e K hs r ((supportedCoordinateEquiv e K).symm f)
      rw [LinearEquiv.apply_symm_apply] at he
      rw [he]
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
variable {A J E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_higher_jet_monomial {ι : Type*} {U : Set A} {V K : Set J}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {c : J → E} (hc : ContDiffOn ℝ ∞ c V) (a : Finset ι) (vs : ι → List A) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (Q : A → J) (f : ι → A → ℝ) (s B : ℝ) (C : ι → ℝ),
      0 < s → 1 ≤ B → (∀ i ∈ a, 0 ≤ C i) →
      (∀ i ∈ a, ∀ v ∈ vs i, ‖v‖ ≤ 1) →
      ContDiffOn ℝ ∞ Q U → Set.MapsTo Q U K → WeightedBound U s m B Q →
      (∀ i ∈ a, ContDiffOn ℝ ∞ (f i) U) →
      (∀ i ∈ a, WeightedBound U s (m + (vs i).length) (C i) (f i)) →
      WeightedBound U s m
        ((2 ^ m * ((2 ^ m) ^ a.card * ∏ i ∈ a, C i) *
          ((m.factorial : ℝ) * D * B ^ m)) / s ^ (∑ i ∈ a, (vs i).length))
        (fun x => (∏ i ∈ a, iteratedDirectional (vs i) (f i) x) • c (Q x)) := by
  obtain ⟨D, hD, hd⟩ := smooth_compact_weighted_bound hU.uniqueDiffOn hV.uniqueDiffOn hK hKV hc m
  refine ⟨D, hD, ?_⟩
  intro Q f s B C hs hB hC hv hQ hQK hbQ hf hbf
  have hp := weighted_higher_jet_monomial hU hs a C vs f m hC hv hf hbf
  have hcs := hc.comp hQ (fun x hx => hKV (hQK hx))
  have hcb := hd Q s B hs hB hQ hQK hbQ
  have hps : ContDiffOn ℝ ∞ (fun x => ∏ i ∈ a, iteratedDirectional (vs i) (f i) x) U :=
    contDiffOn_prod (fun i hi => contDiffOn_iteratedDirectional hU (hf i hi) (vs i))
  have hCn : 0 ≤ (2 ^ m) ^ a.card * ∏ i ∈ a, C i :=
    mul_nonneg (by positivity) (Finset.prod_nonneg hC)
  have hDn : 0 ≤ (m.factorial : ℝ) * D * B ^ m := by positivity
  have h := hp.smul_real hU.uniqueDiffOn hs.le
    (div_nonneg hCn (pow_nonneg hs.le _)) hDn hps hcs hcb
  convert h using 1 <;> (first | rfl | ring)
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
variable {A J E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem compact_higher_jet_polynomial {ι τ : Type*} {U : Set A} {V K : Set J}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (c : τ → J → E) (hc : ∀ j, ContDiffOn ℝ ∞ (c j) V)
    (b : Finset τ) (a : τ → Finset ι) (vs : τ → ι → List A) (P m : ℕ)
    (hP : ∀ j ∈ b, (∑ i ∈ a j, (vs j i).length) ≤ P) :
    ∃ D : τ → ℝ, (∀ j, 1 ≤ D j) ∧
      ∀ (Q : A → J) (f : τ → ι → A → ℝ) (s B : ℝ) (C : τ → ι → ℝ),
      0 < s → s ≤ 1 → 1 ≤ B → (∀ j ∈ b, ∀ i ∈ a j, 0 ≤ C j i) →
      (∀ j ∈ b, ∀ i ∈ a j, ∀ v ∈ vs j i, ‖v‖ ≤ 1) →
      ContDiffOn ℝ ∞ Q U → Set.MapsTo Q U K → WeightedBound U s m B Q →
      (∀ j ∈ b, ∀ i ∈ a j, ContDiffOn ℝ ∞ (f j i) U) →
      (∀ j ∈ b, ∀ i ∈ a j,
        WeightedBound U s (m + (vs j i).length) (C j i) (f j i)) →
      WeightedBound U s m
        ((∑ j ∈ b, 2 ^ m * ((2 ^ m) ^ (a j).card * ∏ i ∈ a j, C j i) *
          ((m.factorial : ℝ) * D j * B ^ m)) / s ^ P)
        (fun x => ∑ j ∈ b, (∏ i ∈ a j, iteratedDirectional (vs j i) (f j i) x) • c j (Q x)) := by
  choose D hD hd using fun j =>
    compact_higher_jet_monomial hU hV hK hKV (hc j) (a j) (vs j) m
  refine ⟨D, hD, ?_⟩
  intro Q f s B C hs hs1 hB hC hv hQ hQK hbQ hf hbf
  apply WeightedBound.finset_sum_losses hU.uniqueDiffOn hs hs1 b
    (fun j => 2 ^ m * ((2 ^ m) ^ (a j).card * ∏ i ∈ a j, C j i) *
      ((m.factorial : ℝ) * D j * B ^ m))
    (fun j => ∑ i ∈ a j, (vs j i).length)
  · intro j hj
    have hprod : 0 ≤ ∏ i ∈ a j, C j i := Finset.prod_nonneg (hC j hj)
    have hDj : 0 ≤ D j := zero_le_one.trans (hD j)
    positivity
  · exact hP
  · intro j hj
    exact (contDiffOn_prod (fun i hi => contDiffOn_iteratedDirectional hU (hf j hj i hi)
      (vs j i))).smul (hc j |>.comp hQ (fun x hx => hKV (hQK hx)))
  · intro j hj
    exact hd j Q (f j) s B (C j) hs hB (hC j hj) (hv j hj) hQ hQK hbQ (hf j hj) (hbf j hj)
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma weighted_lowJet_pair {U : Set Base} (hU : IsOpen U) {Q : Base → LowJet}
    (hQ : ContDiffOn ℝ ∞ Q U) {s B : ℝ} (hs : 0 < s) (hB : 1 ≤ B) (m : ℕ)
    (hb : WeightedBound U s m B Q) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    WeightedBound U s m (2 * B) (fun p => (Q p, t)) := by
  have hleft : WeightedBound U s m B (fun p => (Q p, (0 : ℝ))) := by
    simpa only [ContinuousLinearMap.norm_inl, one_mul, Function.comp_def,
      ContinuousLinearMap.inl_apply] using
      hb.linear hU.uniqueDiffOn hs.le hQ (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hc : ‖((0 : LowJet), t)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg ht.1]
    exact max_le (by norm_num) ht.2
  have hright : WeightedBound U s m 1 (fun _ : Base => ((0 : LowJet), t)) :=
    (weightedBound_const U s m ((0 : LowJet), t)).mono_const hc
  have hsum := hleft.add hU.uniqueDiffOn hs.le (hQ.prodMk contDiffOn_const) contDiffOn_const hright
  have hp : WeightedBound U s m (B + 1) (fun p => (Q p, t)) := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hsum
  exact hp.mono_const (by linarith)
theorem compact_low_coefficient {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {c : LowJet × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Q : Base → LowJet) (s : ℝ), 0 < s →
      ContDiffOn ℝ ∞ Q U → Set.MapsTo Q U K → WeightedBound U s m B Q →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U s m D (fun p => c (Q p, t)) := by
  have hcompact : IsCompact (K ×ˢ Set.Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have hsub : K ×ˢ Set.Icc (0 : ℝ) 1 ⊆ O ×ˢ Set.univ :=
    fun _ hz => ⟨hKO hz.1, Set.mem_univ _⟩
  obtain ⟨D, hD, hb⟩ := smooth_compact_weighted_bound hU.uniqueDiffOn
    (hO.prod isOpen_univ).uniqueDiffOn hcompact hsub hc m
  refine ⟨(m.factorial : ℝ) * D * (2 * B) ^ m, by positivity, ?_⟩
  intro Q s hs hQ hQK hQB t ht
  exact hb (fun p => (Q p, t)) s (2 * B) hs (by linarith)
    (hQ.prodMk contDiffOn_const) (fun p hp => ⟨hQK hp, ht⟩)
    (weighted_lowJet_pair hU hQ hs hB m hQB ht)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace ClosedSurfaceR4.SmoothParameterIntegral
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def partialDerivative (F : P × ℝ → E) (z : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma contDiff_partialDerivative {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialDerivative F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma partial_hasFDerivAt {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) (p : P) (t : ℝ) :
    HasFDerivAt (fun q => F (q, t)) (partialDerivative F (p, t)) p := by
  have hi : HasFDerivAt (fun q : P => (q, t)) (ContinuousLinearMap.inl ℝ P ℝ) p := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x := p)).add_const (0, t)
  exact (hF.differentiable (by simp) (p, t)).hasFDerivAt.comp p hi
omit [CompleteSpace E] in
theorem hasFDerivAt_integral {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (p₀ : P) :
    HasFDerivAt (fun p => ∫ t in a..b, F (p, t))
      (∫ t in a..b, partialDerivative F (p₀, t)) p₀ := by
  have hDs := contDiff_partialDerivative hF
  have hK : IsCompact (closedBall p₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall p₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDs.continuous.continuousOn
  have hcF (p : P) : Continuous (fun t => F (p, t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hcD (p : P) : Continuous (fun t => partialDerivative F (p, t)) :=
    hDs.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s := ball p₀ 1) (bound := fun _ => C) (ball_mem_nhds p₀ zero_lt_one)
  · exact Eventually.of_forall (fun p => (hcF p).aestronglyMeasurable)
  · exact (hcF p₀).intervalIntegrable a b
  · exact (hcD p₀).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro p hp
    exact hC (p, t) ⟨ball_subset_closedBall hp, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun t p _ => partial_hasFDerivAt hF p t)
theorem contDiff_integral_nat (a b : ℝ) (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : P × ℝ → E), ContDiff ℝ ∞ F →
      ContDiff ℝ n (fun p => ∫ t in a..b, F (p, t)) := by
  induction n with
  | zero =>
    intro E _ _ _ F hF
    apply contDiff_zero.mpr
    exact (show Differentiable ℝ (fun p => ∫ t in a..b, F (p, t)) from
      fun p => (hasFDerivAt_integral hF a b p).differentiableAt).continuous
  | succ n ih =>
    intro E _ _ _ F hF
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨fun p => ∫ t in a..b, partialDerivative F (p, t),
      ih (P →L[ℝ] E) (partialDerivative F) (contDiff_partialDerivative hF),
      fun p => hasFDerivAt_integral hF a b p⟩
theorem contDiff_integral {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    ContDiff ℝ ∞ (fun p => ∫ t in a..b, F (p, t)) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiff_integral_nat a b n E F hF
end ClosedSurfaceR4.SmoothParameterIntegral
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def rawPrimitive (f : ℝ → E) (x : ℝ) : E := ∫ t in 0..x, f t
public def primitive (f : ℝ → E) (x : ℝ) : E :=
  rawPrimitive f x - ∫ t in 0..1, rawPrimitive f t
theorem rawPrimitive_hasDerivAt {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (rawPrimitive f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
theorem rawPrimitive_continuous {f : ℝ → E} (hf : Continuous f) :
    Continuous (rawPrimitive f) :=
  (show Differentiable ℝ (rawPrimitive f) from
    fun x => (rawPrimitive_hasDerivAt hf x).differentiableAt).continuous
theorem rawPrimitive_contDiff {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rawPrimitive f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (rawPrimitive_hasDerivAt hf.continuous x).differentiableAt, ?_⟩
  have he : deriv (rawPrimitive f) = f := by
    funext x
    exact (rawPrimitive_hasDerivAt hf.continuous x).deriv
  rwa [he]
omit [CompleteSpace E] in
theorem rawPrimitive_periodic {f : ℝ → E} (hf : Continuous f)
    (hperiod : Function.Periodic f 1) (hmean : (∫ t in 0..1, f t) = 0) :
    Function.Periodic (rawPrimitive f) 1 := by
  intro x
  unfold rawPrimitive
  rw [hperiod.intervalIntegral_add_eq_add 0 x (fun a b => hf.intervalIntegrable a b)]
  simp only [zero_add, hmean, add_zero]
theorem primitive_hasDerivAt {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  (rawPrimitive_hasDerivAt hf x).sub_const _
theorem primitive_continuous {f : ℝ → E} (hf : Continuous f) :
    Continuous (primitive f) :=
  (rawPrimitive_continuous hf).sub continuous_const
theorem primitive_contDiff {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) :=
  (rawPrimitive_contDiff hf).sub contDiff_const
omit [CompleteSpace E] in
theorem primitive_periodic {f : ℝ → E} (hf : Continuous f)
    (hperiod : Function.Periodic f 1) (hmean : (∫ t in 0..1, f t) = 0) :
    Function.Periodic (primitive f) 1 := by
  intro x
  simp only [primitive, rawPrimitive_periodic hf hperiod hmean x]
theorem primitive_mean_zero {f : ℝ → E} (hf : Continuous f) :
    (∫ t in 0..1, primitive f t) = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_sub
    ((rawPrimitive_continuous hf).intervalIntegrable 0 1) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, sub_self]
theorem exists_smooth_periodic_primitive {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hperiod : Function.Periodic f 1) (hmean : (∫ t in 0..1, f t) = 0) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ Function.Periodic F 1 ∧
      (∀ x, HasDerivAt F (f x) x) ∧ (∫ t in 0..1, F t) = 0 :=
  ⟨primitive f, primitive_contDiff hf, primitive_periodic hf.continuous hperiod hmean,
    primitive_hasDerivAt hf.continuous, primitive_mean_zero hf.continuous⟩
omit [CompleteSpace E] in
theorem integral_lift_eq_haar (f : UnitAddCircle → E) :
    (∫ t in 0..1, f (t : UnitAddCircle)) = ∫ t, f t ∂AddCircle.haarAddCircle := by
  calc
    _ = ∫ t : UnitAddCircle, f t := by
      simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage 0 f
    _ = _ := by simpa only [inv_one, one_smul] using
      (AddCircle.integral_haarAddCircle (f := f)).symm
theorem exists_smooth_primitive_of_haar_mean_zero {f : UnitAddCircle → E}
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : UnitAddCircle)))
    (hmean : (∫ t, f t ∂AddCircle.haarAddCircle) = 0) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ Function.Periodic F 1 ∧
      (∀ x : ℝ, HasDerivAt F (f (x : UnitAddCircle)) x) ∧ (∫ t in 0..1, F t) = 0 := by
  apply exists_smooth_periodic_primitive hf
  · intro x
    change f ((x + 1 : ℝ) : UnitAddCircle) = f (x : UnitAddCircle)
    rw [AddCircle.coe_add_period]
  · rw [integral_lift_eq_haar, hmean]
end ClosedSurfaceR4.PeriodicPrimitive
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.PeriodicPrimitive
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem contDiff_rawPrimitive_joint {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : P × ℝ => rawPrimitive (fun t => F (z.1, t)) z.2) := by
  let A : (P × ℝ) × ℝ → E := fun z => F (z.1.1, z.1.2 * z.2)
  have hA : ContDiff ℝ ∞ A := hF.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi := SmoothParameterIntegral.contDiff_integral hA 0 1
  have hs := contDiff_snd.smul hi
  convert hs using 1
  funext z
  change (∫ t in 0..z.2, F (z.1, t)) =
    z.2 • (∫ t in 0..1, F (z.1, z.2 * t))
  simpa only [A, rawPrimitive, mul_zero, mul_one, Pi.smul_apply] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t => F (z.1, t)) z.2).symm
theorem contDiff_primitive_joint {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : P × ℝ => primitive (fun t => F (z.1, t)) z.2) := by
  have hraw := contDiff_rawPrimitive_joint hF
  have hmean := SmoothParameterIntegral.contDiff_integral hraw 0 1
  exact hraw.sub (hmean.comp contDiff_fst)
omit [CompleteSpace E] in
lemma primitive_zero (x : ℝ) : primitive (fun _ : ℝ => (0 : E)) x = 0 := by
  simp [primitive, rawPrimitive]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] in
lemma primitive_zero_at_parameter {F : P × ℝ → E} {p : P}
    (hz : ∀ t, F (p, t) = 0) (x : ℝ) :
    primitive (fun t => F (p, t)) x = 0 := by
  simp only [hz]
  exact primitive_zero x
end ClosedSurfaceR4.PeriodicPrimitive
end
end

section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace ClosedSurfaceR4.SmoothParameterIntegral
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma contDiff_supported_smul {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ univ)) {χ : P → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ S) :
    ContDiff ℝ ∞ (fun z : P × ℝ => χ z.1 • F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 ∈ S
  · exact (hχ.comp contDiff_fst).contDiffAt.smul
      ((hF z ⟨hz, mem_univ z.2⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hz, mem_univ z.2⟩))
  · have hn : z.1 ∉ tsupport χ := fun h => hz (hsupp h)
    have he : χ =ᶠ[𝓝 z.1] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport hp
    have he' := he.comp_tendsto (continuous_fst.continuousAt :
      Tendsto Prod.fst (𝓝 z) (𝓝 z.1))
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [he'] with w hw
    exact (congrArg (fun a : ℝ => a • F w) hw).trans (zero_smul ℝ (F w))
omit [CompleteSpace E] in
lemma exists_smooth_extension_near {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ univ)) {p : P} (hp : p ∈ S) :
    ∃ G : P × ℝ → E, ContDiff ℝ ∞ G ∧
      ∀ᶠ q in 𝓝 p, ∀ t : ℝ, G (q, t) = F (q, t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hp
  let χ : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport (χ : P → ℝ) ⊆ S := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  refine ⟨fun z => χ z.1 • F z, contDiff_supported_smul hS hF χ.contDiff hsupp, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with q hq
  intro t
  rw [show χ q = 1 from hq, one_smul]
theorem contDiffOn_integral {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun p => ∫ t in a..b, F (p, t)) S := by
  apply hS.contDiffOn_iff.mpr
  intro p hp
  obtain ⟨G, hG, he⟩ := exists_smooth_extension_near hS hF hp
  apply (contDiff_integral hG a b).contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact intervalIntegral.integral_congr (fun t _ => (hq t).symm)
omit [CompleteSpace E] in
theorem hasFDerivAt_integral_on {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ univ)) (a b : ℝ) {p : P} (hp : p ∈ S) :
    HasFDerivAt (fun q => ∫ t in a..b, F (q, t))
      (∫ t in a..b, partialDerivative F (p, t)) p := by
  obtain ⟨G, hG, he⟩ := exists_smooth_extension_near hS hF hp
  have hd : (fun t => partialDerivative G (p, t)) =
      fun t => partialDerivative F (p, t) := by
    funext t
    have he' : G =ᶠ[𝓝 (p, t)] F := by
      filter_upwards [(continuous_fst.continuousAt :
        Tendsto Prod.fst (𝓝 (p, t)) (𝓝 p)).eventually he] with z hz
      exact hz z.2
    simp only [partialDerivative, he'.fderiv_eq]
  have h := hasFDerivAt_integral hG a b p
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact intervalIntegral.integral_congr (fun t _ => (hq t).symm)
end ClosedSurfaceR4.SmoothParameterIntegral
end
end

section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
universe u
namespace ClosedSurfaceR4.PeriodicPrimitive
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem contDiffOn_primitive_joint {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => primitive (fun t => F (z.1, t)) z.2) (S ×ˢ univ) := by
  apply (hS.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨G, hG, he⟩ := SmoothParameterIntegral.exists_smooth_extension_near hS hF hz.1
  apply (contDiff_primitive_joint hG).contDiffAt.congr_of_eventuallyEq
  have he' := (continuous_fst.continuousAt :
    Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually he
  filter_upwards [he'] with w hw
  have hf : (fun t => F (w.1, t)) = fun t => G (w.1, t) := funext (fun t => (hw t).symm)
  rw [hf]
end ClosedSurfaceR4.PeriodicPrimitive
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.CovarianceCorrector
public abbrev Period := UnitAddCircle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def average (f : Period → E) : E := ∫ t, f t ∂AddCircle.haarAddCircle
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma integrable_of_continuous {f : Period → E} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact isCompact_univ
omit [CompleteSpace E] in
lemma average_add {f g : Period → E} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t + g t) = average f + average g :=
  integral_add (integrable_of_continuous hf) (integrable_of_continuous hg)
omit [CompleteSpace E] in
lemma average_sub {f g : Period → E} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t - g t) = average f - average g :=
  integral_sub (integrable_of_continuous hf) (integrable_of_continuous hg)
@[simp] lemma average_const (v : E) : average (fun _ : Period => v) = v := by
  simp [average]
omit [CompleteSpace E] in
lemma average_const_smul (c : ℝ) (f : Period → E) :
    average (fun t => c • f t) = c • average f := integral_smul c f
lemma average_smul_const (f : Period → ℝ) (v : E) :
    average (fun t => f t • v) = average f • v := integral_smul_const f v
lemma average_inner_right {f : Period → E} (hf : Continuous f) (m : E) :
    average (fun t => inner ℝ (f t) m) = inner ℝ (average f) m := by
  calc
    _ = average (fun t => inner ℝ m (f t)) := by
      congr 1
      funext t
      exact real_inner_comm _ _
    _ = inner ℝ m (average f) := by
      simpa only [average, innerSL_apply_apply] using
        (innerSL ℝ m).integral_comp_comm (integrable_of_continuous hf)
    _ = _ := real_inner_comm _ _
public def covariance (V : Period → E) (v m : E) : E :=
  average (fun t => inner ℝ (V t - v) m • (V t - v))
public def correctedScalar (V : Period → E) (v : E) (q : ℝ)
    (r : Period → ℝ) (m : E) : Period → ℝ :=
  fun t => r t + inner ℝ (V t - v) m / q
public def correctedVector (V : Period → E) (v : E) (q : ℝ)
    (r : Period → ℝ) (m : E) : Period → E :=
  fun t => q⁻¹ • (correctedScalar V v q r m t • V t - m)
public def fluctuation (r : Period → ℝ) : Period → ℝ := fun t => r t - average r
lemma average_centered_inner {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) (m : E) :
    average (fun t => inner ℝ (V t - v) m) = 0 := by
  rw [average_inner_right (f := fun t => V t - v) (hV.sub continuous_const),
    average_sub (f := V) (g := fun _ => v) hV continuous_const,
    average_const, hv, sub_self, inner_zero_left]
lemma average_centered_tensor {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) (m : E) :
    average (fun t => inner ℝ (V t - v) m • V t) = covariance V v m := by
  have hi : Continuous (fun t => inner ℝ (V t - v) m) :=
    (hV.sub continuous_const).inner continuous_const
  calc
    _ = average (fun t => inner ℝ (V t - v) m • (V t - v) +
          inner ℝ (V t - v) m • v) := by
      congr 1
      funext t
      rw [← smul_add, sub_add_cancel]
    _ = covariance V v m + average (fun t => inner ℝ (V t - v) m • v) :=
      average_add (hi.smul (hV.sub continuous_const)) (hi.smul continuous_const)
    _ = covariance V v m := by
      rw [average_smul_const, average_centered_inner hV hv, zero_smul, add_zero]
theorem average_correctedScalar {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) {r : Period → ℝ} (hr : Continuous r)
    (hr0 : average r = 0) (q : ℝ) (m : E) :
    average (correctedScalar V v q r m) = 0 := by
  have hi : Continuous (fun t => inner ℝ (V t - v) m) :=
    (hV.sub continuous_const).inner continuous_const
  change average (fun t => r t + inner ℝ (V t - v) m * q⁻¹) = 0
  rw [average_add (f := r) (g := fun t => inner ℝ (V t - v) m * q⁻¹)
    hr (hi.mul continuous_const)]
  have he : average (fun t => inner ℝ (V t - v) m * q⁻¹) =
      q⁻¹ * average (fun t => inner ℝ (V t - v) m) := by
    simpa only [smul_eq_mul, mul_comm] using
      average_const_smul q⁻¹ (fun t => inner ℝ (V t - v) m)
  rw [he, average_centered_inner hV hv, hr0, mul_zero, add_zero]
theorem average_weighted_correctedScalar {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) {r : Period → ℝ} (hr : Continuous r)
    (q : ℝ) (m : E)
    (hsolve : m - q⁻¹ • covariance V v m = average (fun t => r t • V t)) :
    average (fun t => correctedScalar V v q r m t • V t) = m := by
  have hi : Continuous (fun t => inner ℝ (V t - v) m) :=
    (hV.sub continuous_const).inner continuous_const
  calc
    _ = average (fun t => r t • V t +
          q⁻¹ • (inner ℝ (V t - v) m • V t)) := by
      congr 1
      funext t
      simp only [correctedScalar, add_smul, div_eq_mul_inv, smul_smul]
      rw [mul_comm]
    _ = average (fun t => r t • V t) +
          q⁻¹ • average (fun t => inner ℝ (V t - v) m • V t) := by
      rw [average_add (f := fun t => r t • V t)
          (g := fun t => q⁻¹ • (inner ℝ (V t - v) m • V t))
          (hr.smul hV) (continuous_const.smul (hi.smul hV)),
        average_const_smul]
    _ = average (fun t => r t • V t) + q⁻¹ • covariance V v m := by
      rw [average_centered_tensor hV hv]
    _ = m := (sub_eq_iff_eq_add.mp hsolve).symm
theorem average_correctedVector {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) {r : Period → ℝ} (hr : Continuous r)
    (q : ℝ) (m : E)
    (hsolve : m - q⁻¹ • covariance V v m = average (fun t => r t • V t)) :
    average (correctedVector V v q r m) = 0 := by
  have hh : Continuous (correctedScalar V v q r m) :=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  change average (fun t => q⁻¹ • (correctedScalar V v q r m t • V t - m)) = 0
  rw [average_const_smul,
    average_sub (f := fun t => correctedScalar V v q r m t • V t)
      (g := fun _ => m) (hh.smul hV) continuous_const, average_const,
    average_weighted_correctedScalar hV hv hr q m hsolve, sub_self, smul_zero]
omit [CompleteSpace E] in
theorem corrected_projection (V : Period → E)
    (v : E) {r : Period → ℝ} (hr : Continuous r) (hr0 : average r = 0)
    {q : ℝ} (hq : q ≠ 0) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) (m : E) :
    fluctuation (fun t => inner ℝ (V t) (correctedVector V v q r m t)) = r := by
  have he : ∀ t, inner ℝ (V t) (correctedVector V v q r m t) =
      r t - inner ℝ v m / q := by
    intro t
    simp only [correctedVector, correctedScalar, inner_smul_right, inner_sub_right,
      inner_sub_left, hcircle t]
    field_simp [hq]
    ring
  have hav : average (fun t => inner ℝ (V t) (correctedVector V v q r m t)) =
      -inner ℝ v m / q := by
    simp_rw [he]
    rw [average_sub hr continuous_const, average_const, hr0]
    ring
  funext t
  rw [fluctuation, he, hav]
  ring
theorem exists_covariance_corrector {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) {r : Period → ℝ} (hr : Continuous r)
    (hr0 : average r = 0) {q : ℝ} (hq : q ≠ 0)
    (hcircle : ∀ t, inner ℝ (V t) (V t) = q)
    (hsurj : Function.Surjective (fun m : E => m - q⁻¹ • covariance V v m)) :
    ∃ W : Period → E, Continuous W ∧ average W = 0 ∧
      fluctuation (fun t => inner ℝ (V t) (W t)) = r := by
  obtain ⟨m, hm⟩ := hsurj (average (fun t => r t • V t))
  refine ⟨correctedVector V v q r m, ?_,
    average_correctedVector hV hv hr q m hm,
    corrected_projection V v hr hr0 hq hcircle m⟩
  have hh : Continuous (correctedScalar V v q r m) :=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  exact continuous_const.smul ((hh.smul hV).sub continuous_const)
theorem constant_of_constant_square {a : Period → ℝ} (ha : Continuous a)
    (hsq : ∀ t, a t ^ 2 = a 0 ^ 2) : a = fun _ => a 0 := by
  have hfinite : (Set.range a).Finite := by
    apply ((Set.finite_singleton (-a 0)).insert (a 0)).subset
    rintro _ ⟨t, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq t))
  have hsub : (Set.range a).Subsingleton :=
    (isPreconnected_range ha).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete
  funext t
  exact hsub ⟨t, rfl⟩ ⟨0, rfl⟩
public def covarianceLinearMap (V : Period → E) (hV : Continuous V) (v : E) : E →ₗ[ℝ] E where
  toFun := covariance V v
  map_add' m n := by
    change average (fun t => inner ℝ (V t - v) (m + n) • (V t - v)) = _
    simp_rw [inner_add_right, add_smul]
    exact average_add
      (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const))
      (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const))
  map_smul' c m := by
    change average (fun t => inner ℝ (V t - v) (c • m) • (V t - v)) = _
    simp_rw [inner_smul_right, mul_smul]
    exact average_const_smul c _
public def meanOperator (V : Period → E) (hV : Continuous V) (v : E) (q : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id - q⁻¹ • covarianceLinearMap V hV v
omit [CompleteSpace E] in
@[simp] lemma meanOperator_apply (V : Period → E) (hV : Continuous V)
    (v : E) (q : ℝ) (m : E) :
    meanOperator V hV v q m = m - q⁻¹ • covariance V v m := rfl
theorem covariance_inner {V : Period → E} (hV : Continuous V) (v m : E) :
    inner ℝ (covariance V v m) m = average (fun t => (inner ℝ (V t - v) m) ^ 2) := by
  rw [covariance, ← average_inner_right
    (f := fun t => inner ℝ (V t - v) m • (V t - v))
    (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const)) m]
  congr 1
  funext t
  rw [real_inner_smul_left, pow_two]
theorem average_centered_square {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) (m : E) :
    average (fun t => (inner ℝ (V t - v) m) ^ 2) =
      average (fun t => (inner ℝ (V t) m) ^ 2) - (inner ℝ v m) ^ 2 := by
  let a : Period → ℝ := fun t => inner ℝ (V t) m
  let c : ℝ := inner ℝ v m
  have ha : Continuous a := hV.inner continuous_const
  have hav : average a = c := (average_inner_right hV m).trans (congrArg (fun w => inner ℝ w m) hv)
  have he : (fun t => (inner ℝ (V t - v) m) ^ 2) =
      (fun t => a t ^ 2 - (2 * c) * a t + c ^ 2) := by
    funext t
    dsimp [a, c]
    rw [inner_sub_left]
    ring
  have hasq : Continuous (fun t => a t ^ 2) := by fun_prop
  have hscale : Continuous (fun t => (2 * c) * a t) := continuous_const.mul ha
  have hscaled : average (fun t => (2 * c) * a t) = (2 * c) * average a := by
    simpa only [smul_eq_mul] using average_const_smul (2 * c) a
  rw [he, average_add (f := fun t => a t ^ 2 - (2 * c) * a t)
      (g := fun _ => c ^ 2) (hasq.sub hscale) continuous_const,
    average_sub (f := fun t => a t ^ 2) (g := fun t => (2 * c) * a t)
      hasq hscale, hscaled, average_const, hav]
  change average (fun t => a t ^ 2) - (2 * c) * c + c ^ 2 =
    average (fun t => a t ^ 2) - c ^ 2
  ring
theorem meanOperator_kernel_trivial {V : Period → E} (hV : Continuous V)
    {v : E} (hv : average V = v) {q : ℝ} (hq : 0 < q)
    (hcircle : ∀ t, inner ℝ (V t) (V t) = q)
    (m : E) (hm : meanOperator V hV v q m = 0) : m = 0 := by
  let a : Period → ℝ := fun t => inner ℝ (V t) m
  let c : ℝ := inner ℝ v m
  let gap : Period → ℝ := fun t => q * inner ℝ m m - a t ^ 2
  have ha : Continuous a := hV.inner continuous_const
  have hgap : Continuous gap := continuous_const.sub (ha.pow 2)
  have hgapnonneg : ∀ t, 0 ≤ gap t := by
    intro t
    have hcauchy := real_inner_mul_inner_self_le (V t) m
    rw [hcircle t] at hcauchy
    dsimp [gap, a]
    nlinarith only [hcauchy]
  have hmean : average gap = q * inner ℝ m m - average (fun t => a t ^ 2) := by
    exact (average_sub (f := fun _ => q * inner ℝ m m)
      (g := fun t => a t ^ 2) continuous_const (by fun_prop)).trans (by rw [average_const])
  have hkernel : inner ℝ (covariance V v m) m = q * inner ℝ m m := by
    have he := congrArg (fun w => inner ℝ w m) hm
    simp only [meanOperator_apply, inner_sub_left, real_inner_smul_left, inner_zero_left] at he
    have hi : q⁻¹ * inner ℝ (covariance V v m) m = inner ℝ m m := by linarith
    have he' := congrArg (fun x : ℝ => q * x) hi
    simpa only [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] using he'
  have hvariance := (covariance_inner hV v m).trans (average_centered_square hV hv m)
  have hsum : average gap + c ^ 2 = 0 := by
    dsimp [c, a] at hmean ⊢
    linarith [hmean, hkernel, hvariance]
  have hnonneg : 0 ≤ average gap := integral_nonneg hgapnonneg
  have havzero : average gap = 0 := by nlinarith [sq_nonneg c]
  have hczero : c = 0 := by nlinarith [sq_nonneg c]
  have hae : gap =ᵐ[AddCircle.haarAddCircle] 0 :=
    (integral_eq_zero_iff_of_nonneg hgapnonneg (integrable_of_continuous hgap)).mp havzero
  have hgapzero : gap = 0 :=
    (hgap.ae_eq_iff_eq AddCircle.haarAddCircle continuous_zero).mp hae
  have hsq : ∀ t, a t ^ 2 = q * inner ℝ m m := by
    intro t
    have h := congrFun hgapzero t
    dsimp [gap] at h
    linarith
  have haconst : a = fun _ => a 0 :=
    constant_of_constant_square ha (fun t => (hsq t).trans (hsq 0).symm)
  have hav : average a = c :=
    (average_inner_right hV m).trans (congrArg (fun w => inner ℝ w m) hv)
  have ha0 : a 0 = 0 := by
    rw [haconst, average_const, hczero] at hav
    exact hav
  have hmm : inner ℝ m m = 0 := by
    have he := hsq 0
    rw [ha0, zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hq.ne'
  exact (inner_self_eq_zero.mp hmm)
theorem meanOperator_surjective [FiniteDimensional ℝ E]
    {V : Period → E} (hV : Continuous V) {v : E} (hv : average V = v)
    {q : ℝ} (hq : 0 < q) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) :
    Function.Surjective (fun m : E => m - q⁻¹ • covariance V v m) := by
  have hinj : Function.Injective (meanOperator V hV v q) := by
    intro m n hmn
    apply sub_eq_zero.mp
    apply meanOperator_kernel_trivial hV hv hq hcircle
    rw [map_sub, hmn, sub_self]
  exact LinearMap.surjective_of_injective hinj
theorem exists_covariance_corrector_unconditional [FiniteDimensional ℝ E]
    {V : Period → E} (hV : Continuous V) {v : E} (hv : average V = v)
    {r : Period → ℝ} (hr : Continuous r) (hr0 : average r = 0)
    {q : ℝ} (hq : 0 < q) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) :
    ∃ W : Period → E, Continuous W ∧ average W = 0 ∧
      fluctuation (fun t => inner ℝ (V t) (W t)) = r :=
  exists_covariance_corrector hV hv hr hr0 hq.ne' hcircle
    (meanOperator_surjective hV hv hq hcircle)
theorem exists_smooth_covariance_corrector [FiniteDimensional ℝ E]
    {V : Period → E} (hV : Continuous V) {v : E} (hv : average V = v)
    {r : Period → ℝ} (hr : Continuous r) (hr0 : average r = 0)
    (hVsmooth : ContDiff ℝ ∞ (fun t : ℝ => V (t : Period)))
    (hrsmooth : ContDiff ℝ ∞ (fun t : ℝ => r (t : Period)))
    {q : ℝ} (hq : 0 < q) (hcircle : ∀ t, inner ℝ (V t) (V t) = q) :
    ∃ W : Period → E, Continuous W ∧
      ContDiff ℝ ∞ (fun t : ℝ => W (t : Period)) ∧ average W = 0 ∧
      fluctuation (fun t => inner ℝ (V t) (W t)) = r := by
  obtain ⟨m, hm⟩ := meanOperator_surjective hV hv hq hcircle
    (average (fun t => r t • V t))
  have hh : Continuous (correctedScalar V v q r m) :=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  refine ⟨correctedVector V v q r m,
    continuous_const.smul ((hh.smul hV).sub continuous_const), ?_,
    average_correctedVector hV hv hr q m hm,
    corrected_projection V v hr hr0 hq.ne' hcircle m⟩
  have hs : ContDiff ℝ ∞ (fun t : ℝ => correctedScalar V v q r m (t : Period)) :=
    hrsmooth.add (((hVsmooth.sub contDiff_const).inner ℝ contDiff_const).div_const q)
  exact contDiff_const.smul ((hs.smul hVsmooth).sub contDiff_const)
end ClosedSurfaceR4.CovarianceCorrector
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.PeriodicCalculus
open CovarianceCorrector PeriodicPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem exists_circle_primitive {f : Period → E}
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : Period)))
    (hm : (∫ t, f t ∂AddCircle.haarAddCircle) = 0) :
    ∃ F : Period → E, Continuous F ∧
      ContDiff ℝ ∞ (fun t : ℝ => F (t : Period)) ∧
      (∫ t, F t ∂AddCircle.haarAddCircle) = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (s : Period)) (f (t : Period)) t := by
  obtain ⟨F, hF, hp, hd, hmF⟩ := exists_smooth_primitive_of_haar_mean_zero hf hm
  refine ⟨hp.lift, continuous_coinduced_dom.mpr hF.continuous, ?_, ?_, ?_⟩
  · simpa only [Function.Periodic.lift_coe] using hF
  · rw [← integral_lift_eq_haar]
    simpa only [Function.Periodic.lift_coe] using hmF
  · simpa only [Function.Periodic.lift_coe] using hd
omit [CompleteSpace E] in
lemma periodic_deriv {f : ℝ → E} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  have he : (fun t => f (t + 1)) = f := funext hp
  have hd := congrArg (fun g : ℝ → E => deriv g x) he
  simpa only [deriv_comp_add_const] using hd
theorem exists_circle_derivative {f : Period → E}
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : Period))) :
    ∃ D : Period → E, Continuous D ∧
      ContDiff ℝ ∞ (fun t : ℝ => D (t : Period)) ∧
      (∫ t, D t ∂AddCircle.haarAddCircle) = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s : Period)) (D (t : Period)) t := by
  let g : ℝ → E := fun t => f (t : Period)
  have hg : ContDiff ℝ ∞ g := hf
  have hp : Function.Periodic g 1 := by
    intro x
    change f ((x + 1 : ℝ) : Period) = f (x : Period)
    rw [AddCircle.coe_add_period]
  have hD : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  let D : Period → E := (periodic_deriv hp).lift
  have hDc : Continuous D := continuous_coinduced_dom.mpr hD.continuous
  have hd (t : ℝ) : HasDerivAt g (D (t : Period)) t :=
    (hg.differentiable (by simp) t).hasDerivAt
  refine ⟨D, hDc, ?_, ?_, hd⟩
  · simpa only [D, Function.Periodic.lift_coe] using hD
  · rw [← integral_lift_eq_haar]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hD.continuous).intervalIntegrable 0 1)]
    exact sub_eq_zero.mpr (by simpa using hp 0)
end ClosedSurfaceR4.PeriodicCalculus
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
universe u
namespace ClosedSurfaceR4.SmoothPeriodicCalculus
open CovarianceCorrector PeriodicPrimitive PeriodicCalculus
variable {A E : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def angleDerivative (F : A × ℝ → E) (z : A × ℝ) : E :=
  fderiv ℝ F z (0, 1)
lemma contDiff_angleDerivative {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (angleDerivative F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma angle_hasDerivAt {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) (p : A) (t : ℝ) :
    HasDerivAt (fun s => F (p, s)) (angleDerivative F (p, t)) t := by
  have hi : HasFDerivAt (fun s : ℝ => (p, s)) (ContinuousLinearMap.inr ℝ A ℝ) t := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inr ℝ A ℝ).hasFDerivAt (x := t)).add_const (p, 0)
  have hd := ((hF.differentiable (by simp) (p, t)).hasFDerivAt.comp t hi).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    angleDerivative] using hd
public def bundle (f : ℝ → E) (hp : Function.Periodic f 1) (hc : Continuous f) : C(Period, E) :=
  ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
omit [NormedSpace ℝ E] in
@[simp] lemma bundle_apply (f : ℝ → E) (hp : Function.Periodic f 1) (hc : Continuous f)
    (t : ℝ) : bundle f hp hc (t : Period) = f t := rfl
public def bundleFamily (F : A × ℝ → E) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p, Function.Periodic (fun t => F (p, t)) 1) : A → C(Period, E) :=
  fun p => bundle (fun t => F (p, t)) (hp p)
    (hF.continuous.comp (continuous_const.prodMk continuous_id))
@[simp] lemma bundleFamily_apply (F : A × ℝ → E) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p, Function.Periodic (fun t => F (p, t)) 1) (p : A) (t : ℝ) :
    bundleFamily F hF hp p (t : Period) = F (p, t) := rfl
lemma periodic_angleDerivative {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p, Function.Periodic (fun t => F (p, t)) 1) (p : A) :
    Function.Periodic (fun t => angleDerivative F (p, t)) 1 := by
  have he : (fun t => angleDerivative F (p, t)) = deriv (fun t => F (p, t)) :=
    funext (fun t => (angle_hasDerivAt hF p t).deriv.symm)
  rw [he]
  exact periodic_deriv (hp p)
omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] in
lemma periodic_lift (F : A → C(Period, E)) (p : A) :
    Function.Periodic (fun t : ℝ => F p (t : Period)) 1 := by
  intro t
  change F p ((t + 1 : ℝ) : Period) = _
  rw [AddCircle.coe_add_period]
public def derivativeFamily (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period))) : A → C(Period, E) :=
  bundleFamily (angleDerivative (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (contDiff_angleDerivative hF) (periodic_angleDerivative hF (periodic_lift F))
lemma derivativeFamily_hasDerivAt (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period))) (p : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F p (s : Period)) (derivativeFamily F hF p (t : Period)) t :=
  angle_hasDerivAt hF p t
lemma derivativeFamily_smooth (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period))) :
    ContDiff ℝ ∞ (fun z : A × ℝ => derivativeFamily F hF z.1 (z.2 : Period)) :=
  contDiff_angleDerivative hF
variable [CompleteSpace E]
lemma derivativeFamily_mean_zero (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period))) (p : A) :
    (∫ t, derivativeFamily F hF p t ∂AddCircle.haarAddCircle) = 0 := by
  rw [← integral_lift_eq_haar]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivativeFamily_hasDerivAt F hF p t)
    (((derivativeFamily F hF p).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)]
  exact sub_eq_zero.mpr (by simpa using periodic_lift F p 0)
variable [FiniteDimensional ℝ A]
public def primitiveFamily (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) : A → C(Period, E) :=
  bundleFamily (fun z : A × ℝ => primitive (fun t : ℝ => F z.1 (t : Period)) z.2)
    (contDiff_primitive_joint hF) (fun p => primitive_periodic
      ((F p).continuous.comp (AddCircle.continuous_mk' 1)) (periodic_lift F p)
      ((integral_lift_eq_haar (F p)).trans (hm p)))
@[simp] lemma primitiveFamily_apply (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) (p : A) (t : ℝ) :
    primitiveFamily F hF hm p (t : Period) = primitive (fun s : ℝ => F p (s : Period)) t := rfl
lemma primitiveFamily_smooth (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) :
    ContDiff ℝ ∞ (fun z : A × ℝ => primitiveFamily F hF hm z.1 (z.2 : Period)) :=
  contDiff_primitive_joint hF
lemma primitiveFamily_hasDerivAt (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) (p : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => primitiveFamily F hF hm p (s : Period)) (F p (t : Period)) t :=
  primitive_hasDerivAt ((F p).continuous.comp (AddCircle.continuous_mk' 1)) t
lemma primitiveFamily_mean_zero (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) (p : A) :
    (∫ t, primitiveFamily F hF hm p t ∂AddCircle.haarAddCircle) = 0 := by
  rw [← integral_lift_eq_haar]
  exact primitive_mean_zero ((F p).continuous.comp (AddCircle.continuous_mk' 1))
lemma derivativeFamily_primitiveFamily (F : A → C(Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) :
    derivativeFamily (primitiveFamily F hF hm) (primitiveFamily_smooth F hF hm) = F := by
  funext p
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  exact (derivativeFamily_hasDerivAt _ (primitiveFamily_smooth F hF hm) p x).unique
    (primitiveFamily_hasDerivAt F hF hm p x)
end ClosedSurfaceR4.SmoothPeriodicCalculus
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSurfaceR4.SmoothPeriodicCalculus
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def slowDerivative (F : A × ℝ → E) (v : A) (z : A × ℝ) : E :=
  fderiv ℝ F z (v, 0)
lemma contDiff_slowDerivative {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) (v : A) :
    ContDiff ℝ ∞ (slowDerivative F v) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma fderiv_slice {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F) (p v : A) (t : ℝ) :
    fderiv ℝ (fun q => F (q, t)) p v = slowDerivative F v (p, t) := by
  rw [(SmoothParameterIntegral.partial_hasFDerivAt hF p t).fderiv]
  rfl
lemma periodic_slowDerivative {F : A × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p, Function.Periodic (fun t => F (p, t)) 1) (v p : A) :
    Function.Periodic (fun t => slowDerivative F v (p, t)) 1 := by
  intro t
  have he : (fun q => F (q, t + 1)) = fun q => F (q, t) := funext (fun q => hp q t)
  have hd := congrArg (fun f : A → E => fderiv ℝ f p v) he
  simpa only [fderiv_slice hF] using hd
public def slowDerivativeFamily (F : A → C(CovarianceCorrector.Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : CovarianceCorrector.Period))) (v : A) :
    A → C(CovarianceCorrector.Period, E) :=
  bundleFamily (slowDerivative (fun z : A × ℝ => F z.1 (z.2 : CovarianceCorrector.Period)) v)
    (contDiff_slowDerivative hF v) (periodic_slowDerivative hF (periodic_lift F) v)
lemma slowDerivativeFamily_smooth (F : A → C(CovarianceCorrector.Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : CovarianceCorrector.Period))) (v : A) :
    ContDiff ℝ ∞ (fun z : A × ℝ => slowDerivativeFamily F hF v z.1
      (z.2 : CovarianceCorrector.Period)) := contDiff_slowDerivative hF v
variable [FiniteDimensional ℝ A]
lemma slowDerivativeFamily_mean_zero (F : A → C(CovarianceCorrector.Period, E))
    (hF : ContDiff ℝ ∞ (fun z : A × ℝ => F z.1 (z.2 : CovarianceCorrector.Period)))
    (hm : ∀ p, (∫ t, F p t ∂AddCircle.haarAddCircle) = 0) (v p : A) :
    (∫ t, slowDerivativeFamily F hF v p t ∂AddCircle.haarAddCircle) = 0 := by
  let f : A × ℝ → E := fun z => F z.1 (z.2 : CovarianceCorrector.Period)
  have hzero : (fun p => ∫ t in 0..1, f (p, t)) = fun _ => (0 : E) := by
    funext q
    exact (PeriodicPrimitive.integral_lift_eq_haar (F q)).trans (hm q)
  have hd := (SmoothParameterIntegral.hasFDerivAt_integral hF 0 1 p).fderiv
  change fderiv ℝ (fun q => ∫ t in 0..1, f (q, t)) p = _ at hd
  rw [hzero, fderiv_const_apply] at hd
  have he := congrArg (fun L : A →L[ℝ] E => L v) hd.symm
  have hi := ContinuousLinearMap.intervalIntegral_apply (μ := volume)
    (φ := fun t => SmoothParameterIntegral.partialDerivative f (p, t))
    ((SmoothParameterIntegral.contDiff_partialDerivative hF).continuous.comp
      (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 1) v
  rw [← PeriodicPrimitive.integral_lift_eq_haar]
  change (∫ t in 0..1, slowDerivative f v (p, t)) = 0
  calc
    _ = (∫ t in 0..1, SmoothParameterIntegral.partialDerivative f (p, t)) v := hi.symm
    _ = 0 := he
end ClosedSurfaceR4.SmoothPeriodicCalculus
namespace ClosedSurfaceR4.PeriodicCorrector
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem directional_pairing_constraint {Y U : A → E} {H : A → ℝ}
    {p v : A} {C : E} {j : ℝ}
    (hY : DifferentiableAt ℝ Y p) (hU : DifferentiableAt ℝ U p)
    (hH : DifferentiableAt ℝ H p) (he : ∀ q, inner ℝ (Y q) (U q) = H q)
    (hC : fderiv ℝ Y p v = C)
    (hK : inner ℝ C (U p) = fderiv ℝ H p v - j) :
    inner ℝ (Y p) (fderiv ℝ U p v) = j := by
  have hd := hY.hasFDerivAt.inner ℝ hU.hasFDerivAt
  have hid : (fun q => inner ℝ (Y q) (U q)) = H := funext he
  rw [hid] at hd
  have hv := congrArg (fun L : A →L[ℝ] ℝ => L v) (hd.unique hH.hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hv
  rw [hC] at hv
  linarith
end ClosedSurfaceR4.PeriodicCorrector
end
end

section
noncomputable section
open MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.LocalPeriodicCalculus
open CovarianceCorrector SmoothPeriodicCalculus
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
lemma smooth_slice [NormedSpace ℝ E] {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p : P} (hp : p ∈ S) :
    ContDiff ℝ ∞ (fun t => F (p, t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).comp t
    (contDiff_const.prodMk contDiff_id).contDiffAt
public def bundleOn (F : P × ℝ → E) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper : ∀ p ∈ S, Function.Periodic (fun t => F (p, t)) 1) : P → C(Period, E) := by
  classical
  exact fun p => if hp : p ∈ S then
    bundle (fun t => F (p, t)) (hper p hp) (smooth_slice hS hF hp).continuous else 0
lemma bundleOn_apply (F : P × ℝ → E) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper : ∀ p ∈ S, Function.Periodic (fun t => F (p, t)) 1)
    {p : P} (hp : p ∈ S) (t : ℝ) : bundleOn F S hS hF hper p (t : Period) = F (p, t) := by
  simp only [bundleOn, dif_pos hp, bundle_apply]
lemma bundleOn_smooth (F : P × ℝ → E) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper : ∀ p ∈ S, Function.Periodic (fun t => F (p, t)) 1) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => bundleOn F S hS hF hper z.1 (z.2 : Period))
      (S ×ˢ Set.univ) := by
  apply hF.congr
  intro z hz
  exact bundleOn_apply F S hS hF hper hz.1 z.2
lemma angle_smooth {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (angleDerivative F) (S ×ˢ Set.univ) :=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma slow_smooth {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) (v : P) :
    ContDiffOn ℝ ∞ (slowDerivative F v) (S ×ˢ Set.univ) :=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma angle_hasDerivAt {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p : P} (hp : p ∈ S) (t : ℝ) :
    HasDerivAt (fun s => F (p, s)) (angleDerivative F (p, t)) t := by
  have hi : HasFDerivAt (fun s : ℝ => (p, s)) (ContinuousLinearMap.inr ℝ P ℝ) t := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inr ℝ P ℝ).hasFDerivAt (x := t)).add_const (p, 0)
  have hd := ((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp t hi
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    angleDerivative] using hd.hasDerivAt
lemma fderiv_slice {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p : P} (hp : p ∈ S) (v : P) (t : ℝ) :
    fderiv ℝ (fun q => F (q, t)) p v = slowDerivative F v (p, t) := by
  have hi : HasFDerivAt (fun q : P => (q, t)) (ContinuousLinearMap.inl ℝ P ℝ) p := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x := p)).add_const (0, t)
  have hd := ((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp p hi
  change fderiv ℝ (F ∘ fun q => (q, t)) p v = _
  rw [hd.fderiv]
  rfl
lemma periodic_angle {F : P × ℝ → E} {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper : ∀ p ∈ S, Function.Periodic (fun t => F (p, t)) 1) {p : P} (hp : p ∈ S) :
    Function.Periodic (fun t => angleDerivative F (p, t)) 1 := by
  have he : (fun t => angleDerivative F (p, t)) = deriv (fun t => F (p, t)) :=
    funext (fun t => (angle_hasDerivAt hS hF hp t).deriv.symm)
  rw [he]
  exact PeriodicCalculus.periodic_deriv (hper p hp)
lemma periodic_slow (F : P → C(Period, E)) {S : Set P} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (v : P) {p : P} (hp : p ∈ S) :
    Function.Periodic (fun t => slowDerivative (fun z : P × ℝ => F z.1 (z.2 : Period)) v (p, t)) 1 := by
  intro t
  have he : (fun q => F q ((t + 1 : ℝ) : Period)) = fun q => F q (t : Period) :=
    funext (fun q => periodic_lift F q t)
  have hd := congrArg (fun f : P → E => fderiv ℝ f p v) he
  simpa only [fderiv_slice hS hF hp] using hd
public def angleOn (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ)) :
    P → C(Period, E) :=
  bundleOn (angleDerivative (fun z : P × ℝ => F z.1 (z.2 : Period))) S hS
    (angle_smooth hS hF) (fun _ hp => periodic_angle hS hF (fun p _ => periodic_lift F p) hp)
lemma angleOn_hasDerivAt (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    {p : P} (hp : p ∈ S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F p (s : Period)) (angleOn F S hS hF p (t : Period)) t := by
  rw [angleOn, bundleOn_apply _ _ _ _ _ hp]
  exact angle_hasDerivAt hS hF hp t
lemma angleOn_smooth (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => angleOn F S hS hF z.1 (z.2 : Period))
      (S ×ˢ Set.univ) := bundleOn_smooth _ _ _ _ _
lemma angleOn_zero_at (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    {p : P} (hp : p ∈ S) (hz : F p = 0) : angleOn F S hS hF p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  have hd := angleOn_hasDerivAt F S hS hF hp t
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const t (0 : E))
public def slowOn (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (v : P) : P → C(Period, E) :=
  bundleOn (slowDerivative (fun z : P × ℝ => F z.1 (z.2 : Period)) v) S hS
    (slow_smooth hS hF v) (fun _ hp => periodic_slow F hS hF v hp)
lemma slowOn_apply (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (v : P) {p : P} (hp : p ∈ S) (t : ℝ) :
    slowOn F S hS hF v p (t : Period) =
      slowDerivative (fun z : P × ℝ => F z.1 (z.2 : Period)) v (p, t) :=
  bundleOn_apply _ _ _ _ _ hp t
lemma slowOn_smooth (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ)) (v : P) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => slowOn F S hS hF v z.1 (z.2 : Period))
      (S ×ˢ Set.univ) := bundleOn_smooth _ _ _ _ _
lemma slowOn_zero_on (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    {O : Set P} (hO : IsOpen O) (hz : ∀ p ∈ O, F p = 0) (v : P)
    {p : P} (hp : p ∈ S) (hpO : p ∈ O) : slowOn F S hS hF v p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  rw [slowOn_apply F S hS hF v hp, ← fderiv_slice hS hF hp]
  have he : (fun q => F q (t : Period)) =ᶠ[𝓝 p] fun _ => (0 : E) := by
    filter_upwards [hO.mem_nhds hpO] with q hq
    rw [hz q hq]
    rfl
  rw [he.fderiv_eq, fderiv_const_apply, zero_apply]
  rfl
variable [FiniteDimensional ℝ P] [CompleteSpace E]
public def primitiveOn (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) : P → C(Period, E) :=
  bundleOn (fun z : P × ℝ => PeriodicPrimitive.primitive (fun t => F z.1 (t : Period)) z.2)
    S hS (PeriodicPrimitive.contDiffOn_primitive_joint hS hF)
    (fun p hp => PeriodicPrimitive.primitive_periodic
      ((F p).continuous.comp (AddCircle.continuous_mk' 1)) (periodic_lift F p)
      ((PeriodicPrimitive.integral_lift_eq_haar (F p)).trans (hm p hp)))
lemma primitiveOn_apply (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) {p : P} (hp : p ∈ S) (t : ℝ) :
    primitiveOn F S hS hF hm p (t : Period) =
      PeriodicPrimitive.primitive (fun s => F p (s : Period)) t :=
  bundleOn_apply _ _ _ _ _ hp t
lemma primitiveOn_smooth (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ => primitiveOn F S hS hF hm z.1 (z.2 : Period))
      (S ×ˢ Set.univ) := bundleOn_smooth _ _ _ _ _
lemma primitiveOn_hasDerivAt (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) {p : P} (hp : p ∈ S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => primitiveOn F S hS hF hm p (s : Period)) (F p (t : Period)) t := by
  simp only [primitiveOn_apply F S hS hF hm hp]
  exact PeriodicPrimitive.primitive_hasDerivAt ((F p).continuous.comp (AddCircle.continuous_mk' 1)) t
lemma primitiveOn_mean_zero (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) {p : P} (hp : p ∈ S) :
    average (primitiveOn F S hS hF hm p) = 0 := by
  rw [CovarianceCorrector.average, ← PeriodicPrimitive.integral_lift_eq_haar]
  simp only [primitiveOn_apply F S hS hF hm hp]
  exact PeriodicPrimitive.primitive_mean_zero
    ((F p).continuous.comp (AddCircle.continuous_mk' 1))
lemma primitiveOn_zero_at (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) {p : P} (hp : p ∈ S) (hz : F p = 0) :
    primitiveOn F S hS hF hm p = 0 := by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  rw [primitiveOn_apply F S hS hF hm hp, hz]
  exact PeriodicPrimitive.primitive_zero t
omit [CompleteSpace E] in
lemma slowOn_mean_zero (F : P → C(Period, E)) (S : Set P) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ => F z.1 (z.2 : Period)) (S ×ˢ Set.univ))
    (hm : ∀ p ∈ S, average (F p) = 0) (v : P) {p : P} (hp : p ∈ S) :
    average (slowOn F S hS hF v p) = 0 := by
  let f : P × ℝ → E := fun z => F z.1 (z.2 : Period)
  have hzero : (fun q => ∫ t in 0..1, f (q, t)) =ᶠ[𝓝 p] fun _ => (0 : E) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (PeriodicPrimitive.integral_lift_eq_haar (F q)).trans (hm q hq)
  have hd := (SmoothParameterIntegral.hasFDerivAt_integral_on hS hF 0 1 hp).fderiv
  change fderiv ℝ (fun q => ∫ t in 0..1, f (q, t)) p = _ at hd
  rw [hzero.fderiv_eq, fderiv_const_apply] at hd
  have he := congrArg (fun L : P →L[ℝ] E => L v) hd.symm
  have hi := ContinuousLinearMap.intervalIntegral_apply (μ := volume)
    (φ := fun t => SmoothParameterIntegral.partialDerivative f (p, t))
    ((smooth_slice hS (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)) hp).continuous
      |>.clm_comp continuous_const |>.intervalIntegrable 0 1) v
  rw [CovarianceCorrector.average, ← PeriodicPrimitive.integral_lift_eq_haar]
  simp only [slowOn_apply F S hS hF v hp]
  exact hi.symm.trans he
end ClosedSurfaceR4.LocalPeriodicCalculus
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
public inductive Expression where
  | coeff (c : LowJet × ℝ → ℝ)
  | atom (word : List (Fin 2)) (component : Fin 4) (tail : Expression)
  | add (left right : Expression)
namespace Expression
public def eval : Expression → (Base → Space) → Base × ℝ → ℝ
  | .coeff c, G, z => c (lowJet G z.1, z.2)
  | .atom w a e, G, z => jet G w a z.1 * eval e G z
  | .add e f, G, z => eval e G z + eval f G z
public def mapCoeff (f : (LowJet × ℝ → ℝ) → (LowJet × ℝ → ℝ)) : Expression → Expression
  | .coeff c => .coeff (f c)
  | .atom w a e => .atom w a (mapCoeff f e)
  | .add e g => .add (mapCoeff f e) (mapCoeff f g)
public def mul : Expression → Expression → Expression
  | .coeff c, f => mapCoeff (fun d z => c z * d z) f
  | .atom w a e, f => .atom w a (mul e f)
  | .add e g, f => .add (mul e f) (mul g f)
public def order : Expression → ℕ
  | .coeff _ => 2
  | .atom w _ e => max w.length e.order
  | .add e f => max e.order f.order
public def loss : Expression → ℕ
  | .coeff _ => 0
  | .atom w _ e => (w.length - 2) + e.loss
  | .add e f => max e.loss f.loss
public def SmoothCoeffs (O : Set LowJet) : Expression → Prop
  | .coeff c => ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)
  | .atom _ _ e => e.SmoothCoeffs O
  | .add e f => e.SmoothCoeffs O ∧ f.SmoothCoeffs O
lemma eval_mapCoeff_mul (e : Expression) (G : Base → Space) (c : LowJet × ℝ → ℝ)
    (z : Base × ℝ) :
    (e.mapCoeff (fun d x => c x * d x)).eval G z = c (lowJet G z.1, z.2) * e.eval G z := by
  induction e with
  | coeff d => rfl
  | atom w a e ih => simp only [mapCoeff, eval, ih]; ring
  | add e f ihe ihf => simp only [mapCoeff, eval, ihe, ihf]; ring
lemma eval_mul (e f : Expression) (G : Base → Space) (z : Base × ℝ) :
    (e.mul f).eval G z = e.eval G z * f.eval G z := by
  induction e with
  | coeff c => exact eval_mapCoeff_mul f G c z
  | atom w a e ih => simp only [mul, eval, ih]; ring
  | add e g ihe ihg => simp only [mul, eval, ihe, ihg]; ring
@[simp] lemma order_mapCoeff (e : Expression) (f) : (e.mapCoeff f).order = e.order := by
  induction e with
  | coeff c => rfl
  | atom w a e ih => simp only [mapCoeff, order, ih]
  | add e g ihe ihg => simp only [mapCoeff, order, ihe, ihg]
@[simp] lemma loss_mapCoeff (e : Expression) (f) : (e.mapCoeff f).loss = e.loss := by
  induction e with
  | coeff c => rfl
  | atom w a e ih => simp only [mapCoeff, loss, ih]
  | add e g ihe ihg => simp only [mapCoeff, loss, ihe, ihg]
lemma order_mul_le (e f : Expression) : (e.mul f).order ≤ max e.order f.order := by
  induction e with
  | coeff c => simp only [mul, order_mapCoeff, order]; exact le_max_right _ _
  | atom w a e ih => simp only [mul, order] at *; omega
  | add e g ihe ihg => simp only [mul, order] at *; omega
lemma loss_mul_le (e f : Expression) : (e.mul f).loss ≤ e.loss + f.loss := by
  induction e with
  | coeff c => simp only [mul, loss_mapCoeff, loss, zero_add, le_refl]
  | atom w a e ih => simp only [mul, loss] at *; omega
  | add e g ihe ihg => simp only [mul, loss] at *; omega
lemma smoothCoeffs_map {O : Set LowJet} (e : Expression) (f)
    (hf : ∀ c, ContDiffOn ℝ ∞ c (O ×ˢ Set.univ) → ContDiffOn ℝ ∞ (f c) (O ×ˢ Set.univ))
    (he : e.SmoothCoeffs O) : (e.mapCoeff f).SmoothCoeffs O := by
  induction e with
  | coeff c => exact hf c he
  | atom w a e ih => exact ih he
  | add e g ihe ihg => exact ⟨ihe he.1, ihg he.2⟩
lemma smoothCoeffs_mul {O : Set LowJet} {e f : Expression}
    (he : e.SmoothCoeffs O) (hf : f.SmoothCoeffs O) : (e.mul f).SmoothCoeffs O := by
  induction e with
  | coeff c => exact smoothCoeffs_map f _ (fun d hd => he.mul hd) hf
  | atom w a e ih => exact ih he
  | add e g ihe ihg => exact ⟨ihe he.1, ihg he.2⟩
lemma eval_smooth {O : Set LowJet} {S : Set Base} {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) S O)
    {e : Expression} (he : e.SmoothCoeffs O) :
    ContDiffOn ℝ ∞ (e.eval G) (S ×ˢ Set.univ) := by
  induction e with
  | coeff c =>
    exact he.comp (((lowJet_smooth hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hQ hz.1, Set.mem_univ _⟩)
  | atom w a e ih =>
    exact (((jet_smooth hG w a).comp contDiff_fst).contDiffOn).mul (ih he)
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
open WeightedEstimates
public def variation : Expression → (Base → Space) → (Base → Space) → Base × ℝ → ℝ
  | .coeff c, G, H, z =>
      fderiv ℝ c (lowJet G z.1, z.2) (variationLowJet H z.1, 0)
  | .atom w a e, G, H, z =>
      jet H w a z.1 * e.eval G z + jet G w a z.1 * e.variation G H z
  | .add e f, G, H, z => e.variation G H z + f.variation G H z
theorem variation_hasDerivAt {O : Set LowJet} (hO : IsOpen O)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {e : Expression} (he : e.SmoothCoeffs O) (z : Base × ℝ)
    (hQ : lowJet G z.1 ∈ O) :
    HasDerivAt (fun s : ℝ => e.eval (fun p => G p + s • H p) z) (e.variation G H z) 0 := by
  induction e with
  | coeff c =>
    have hmem : (lowJet G z.1, z.2) ∈ O ×ˢ Set.univ := ⟨hQ, Set.mem_univ z.2⟩
    have hc : DifferentiableAt ℝ c (lowJet G z.1, z.2) :=
      (he.contDiffAt ((hO.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
    have hj := (lowJet_affine_hasDerivAt hG hH z.1 0).prodMk (hasDerivAt_const 0 z.2)
    have hd := hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 hj (by simp)
    simpa only [Function.comp_def, zero_smul, add_zero, eval, variation] using hd
  | atom w a e ih =>
    have hj : HasDerivAt (fun s : ℝ => jet (fun p => G p + s • H p) w a z.1)
        (jet H w a z.1) 0 := by
      have hpath : (fun s : ℝ => jet (fun p => G p + s • H p) w a z.1) =
          (fun s : ℝ => jet G w a z.1 + s * jet H w a z.1) := by
        funext s
        rw [jet_add (H := fun p => s • H p) hG (ContDiff.const_smul s hH), jet_smul hH]
      rw [hpath]
      simpa only [one_mul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (jet H w a z.1)).const_add (jet G w a z.1)
    have hzero : (fun p => G p + (0 : ℝ) • H p) = G := by funext p; simp
    simpa only [eval, variation, hzero, Pi.mul_apply] using hj.fun_mul (ih he)
  | add e f ihe ihf =>
    exact (ihe he.1).add (ihf he.2)
theorem variation_smooth {O : Set LowJet} (hO : IsOpen O) {U : Set Base}
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hQ : Set.MapsTo (lowJet G) U O) {e : Expression} (he : e.SmoothCoeffs O) :
    ContDiffOn ℝ ∞ (e.variation G H) (U ×ˢ Set.univ) := by
  induction e with
  | coeff c =>
    have hc : ContDiffOn ℝ ∞ (fderiv ℝ c) (O ×ˢ Set.univ) :=
      he.fderiv_of_isOpen (hO.prod isOpen_univ) (m := ∞) (by simp)
    exact (hc.comp (((lowJet_smooth hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hQ hz.1, hz.2⟩)).clm_apply
        (((variationLowJet_smooth hH).comp contDiff_fst).prodMk contDiff_const).contDiffOn
  | atom w a e ih =>
    exact (((jet_smooth hH w a).comp contDiff_fst).contDiffOn.mul (eval_smooth (e := e) hG hQ he)).add
      (((jet_smooth hG w a).comp contDiff_fst).contDiffOn.mul (ih he))
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
theorem compact_low_coefficient_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {c : LowJet × ℝ → E} (hc : ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Q : Base → LowJet) (s : ℝ), 0 < s →
      ContDiffOn ℝ ∞ Q U → Set.MapsTo Q U K → WeightedBound U s m B Q →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U s m D (fun p => c (Q p, t)) := by
  have hsub : K ×ˢ Set.Icc (0 : ℝ) 1 ⊆ O ×ˢ Set.univ :=
    fun _ hz => ⟨hKO hz.1, Set.mem_univ _⟩
  obtain ⟨D, hD, hb⟩ := smooth_compact_weighted_bound hU.uniqueDiffOn
    (hO.prod isOpen_univ).uniqueDiffOn (hK.prod isCompact_Icc) hsub hc m
  refine ⟨(m.factorial : ℝ) * D * (2 * B) ^ m, by positivity, ?_⟩
  intro Q s hs hQ hQK hQB t ht
  exact hb (fun p => (Q p, t)) s (2 * B) hs (by linarith)
    (hQ.prodMk contDiffOn_const) (fun p hp => ⟨hQK hp, ht⟩)
    (weighted_lowJet_pair hU hQ hs hB m hQB ht)
theorem compact_coefficient_variation {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {c : LowJet × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G H : Base → Space) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      Set.MapsTo (lowJet G) U K → WeightedBound U s m B (lowJet G) →
      WeightedBound U s (m + 2) C H → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      WeightedBound U s m (D * C / s ^ 2)
        (fun p => fderiv ℝ c (lowJet G p, t) (variationLowJet H p, 0)) := by
  have hdc : ContDiffOn ℝ ∞ (fderiv ℝ c) (O ×ˢ Set.univ) :=
    hc.fderiv_of_isOpen (hO.prod isOpen_univ) (m := ∞) (by simp)
  obtain ⟨D, hD, hb⟩ := compact_low_coefficient_vector hU hO hK hKO hdc m B hB
  refine ⟨2 ^ m * D, by positivity, ?_⟩
  intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
  have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
  have hdb := hb (lowJet G) s hs (lowJet_smooth hG).contDiffOn hGK hGb t ht
  have hvb := weighted_variationLowJet hU hH hs hs1 hC m hHb
  have hpair : WeightedBound U s m (C / s ^ 2)
      (fun p => (variationLowJet H p, (0 : ℝ))) := by
    simpa only [ContinuousLinearMap.norm_inl, one_mul, Function.comp_def,
      ContinuousLinearMap.inl_apply] using
      hvb.linear hU.uniqueDiffOn hs.le (variationLowJet_smooth hH).contDiffOn
        (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hds : ContDiffOn ℝ ∞ (fun p => fderiv ℝ c (lowJet G p, t)) U :=
    hdc.comp ((lowJet_smooth hG).contDiffOn.prodMk contDiffOn_const)
      (fun p hp => ⟨hQ hp, Set.mem_univ t⟩)
  have hvar := hdb.clm_apply hU.uniqueDiffOn hs.le hD (div_nonneg hC (sq_nonneg s)) hds
    ((variationLowJet_smooth hH).contDiffOn.prodMk contDiffOn_const) hpair
  convert hvar using 1
  ring
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
open WeightedEstimates
lemma parameter_smooth {O : Set LowJet} {U : Set Base} {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    {e : Expression} (he : e.SmoothCoeffs O) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun p => e.eval G (p, t)) U :=
  (eval_smooth hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp => ⟨hp, Set.mem_univ t⟩)
theorem compact_expression_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (s : ℝ), 0 < s → s ≤ 1 →
      ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) U K →
      WeightedBound U s (m + e.order) B (lowJet G) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D / s ^ e.loss) (fun p => e.eval G (p, t)) := by
  induction e with
  | coeff c =>
    obtain ⟨D, hD, hd⟩ := compact_low_coefficient hU hO hK hKO he m B hB
    refine ⟨D, hD, ?_⟩
    intro G s hs _ hG hGK hb t ht
    simpa only [loss, pow_zero, div_one, eval] using
      hd (lowJet G) s hs (lowJet_smooth hG).contDiffOn hGK (hb.mono_order (by omega)) t ht
  | atom w a e ih =>
    obtain ⟨D, hD, hd⟩ := ih he
    refine ⟨2 ^ m * B * D, by positivity, ?_⟩
    intro G s hs hs1 hG hGK hb t ht
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
    have hj := weighted_actual_jet hU hG hs (zero_le_one.trans hB) m w a
      (hb.mono_order (by simp only [order]; omega))
    have hb' := hd G s hs hs1 hG hGK (hb.mono_order (by simp only [order]; omega)) t ht
    have hp := hj.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (jet_smooth hG w a).contDiffOn (parameter_smooth hG hQ (e := e) he t) hb'
    convert hp using 1 <;> first | rfl | simp only [loss, pow_add]; ring
  | add e f ihe ihf =>
    obtain ⟨D, hD, hd⟩ := ihe he.1
    obtain ⟨C, hC, hc⟩ := ihf he.2
    refine ⟨D + C, add_nonneg hD hC, ?_⟩
    intro G s hs hs1 hG hGK hb t ht
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
    have hd' := hd G s hs hs1 hG hGK (hb.mono_order (by simp only [order]; omega)) t ht
    have hc' := hc G s hs hs1 hG hGK (hb.mono_order (by simp only [order]; omega)) t ht
    have hd'' : WeightedBound U s m (D / s ^ max e.loss f.loss) (fun p => e.eval G (p, t)) :=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'' : WeightedBound U s m (C / s ^ max e.loss f.loss) (fun p => f.eval G (p, t)) :=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss, add_div, eval] using hd''.add hU.uniqueDiffOn hs.le
      (parameter_smooth hG hQ (e := e) he.1 t) (parameter_smooth hG hQ (e := f) he.2 t) hc''
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma weighted_plain_jet {U : Set Base} (hU : IsOpen U) {H : Base → Space}
    (hH : ContDiff ℝ ∞ H) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (m : ℕ) (w : List (Fin 2)) (a : Fin 4)
    (hb : WeightedBound U s (m + w.length) C H) :
    WeightedBound U s m (C / s ^ w.length) (jet H w a) := by
  have hc := hb.component hU.uniqueDiffOn hs.le hC hH.contDiffOn a
  have hcw : WeightedBound U s (m + (w.map coordinateVector).length) C (fun p => H p a) := by
    simpa only [List.length_map] using hc
  change WeightedBound U s m (C / s ^ w.length)
    (iteratedDirectional (w.map coordinateVector) (fun x => H x a))
  simpa only [List.length_map] using hcw.iteratedDirectional hU hs hC
    (contDiff_pi.mp hH a).contDiffOn (w.map coordinateVector)
    (fun v hv => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact norm_coordinateVector_le i) m
namespace Expression
lemma order_ge_two (e : Expression) : 2 ≤ e.order := by
  induction e with
  | coeff => rfl
  | atom _ _ _ ih => exact ih.trans (le_max_right _ _)
  | add _ _ ih _ => exact ih.trans (le_max_left _ _)
private lemma increase_loss {U : Set Base} {s D : ℝ} {m d p : ℕ} {f : Base → ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hD : 0 ≤ D) (hdp : d ≤ p)
    (hb : WeightedBound U s m (D / s ^ d) f) : WeightedBound U s m (D / s ^ p) f :=
  hb.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs p)
    (pow_le_pow_of_le_one hs.le hs1 hdp))
theorem compact_variation_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G H : Base → Space) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      Set.MapsTo (lowJet G) U K →
      WeightedBound U s (m + e.order) B (lowJet G) →
      WeightedBound U s (m + e.order) C H →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D * C / s ^ (e.loss + e.order))
          (fun p => e.variation G H (p, t)) := by
  induction e with
  | coeff c =>
    obtain ⟨D, hD, hb⟩ := compact_coefficient_variation hU hO hK hKO he m B hB
    refine ⟨D, hD, ?_⟩
    intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
    exact hb G H s C hs hs1 hC hG hH hGK (hGb.mono_order (by simp [order])) hHb t ht
  | atom w a e ih =>
    obtain ⟨D, hD, hb⟩ := ih he
    obtain ⟨A, hA, ha⟩ := compact_expression_bound hU hO hK hKO e he m B hB
    refine ⟨2 ^ m * A + 2 ^ m * B * D, by positivity, ?_⟩
    intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
    have htail := ha G s hs hs1 hG hGK (hGb.mono_order (by simp only [order]; omega)) t ht
    have hvar := hb G H s C hs hs1 hC hG hH hGK
      (hGb.mono_order (by simp only [order]; omega)) (hHb.mono_order (by simp only [order]; omega)) t ht
    have hhjet := weighted_plain_jet hU hH hs hC m w a
      (hHb.mono_order (by simp only [order]; omega))
    have hgjet := weighted_actual_jet hU hG hs (zero_le_one.trans hB) m w a
      (hGb.mono_order (by simp only [order]; omega))
    have hfirst := hhjet.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (jet_smooth hH w a).contDiffOn (parameter_smooth (e := e) hG hQ he t) htail
    have hsecond := hgjet.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (jet_smooth hG w a).contDiffOn
      ((variation_smooth (e := e) hO hG hH hQ he).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => ⟨hp, Set.mem_univ t⟩)) hvar
    have hfirst' : WeightedBound U s m ((2 ^ m * A * C) / s ^ (w.length + e.loss))
        (fun p => jet H w a p * e.eval G (p, t)) := by
      convert hfirst using 1
      rw [pow_add]
      ring
    have hsecond' : WeightedBound U s m
        ((2 ^ m * B * D * C) / s ^ ((w.length - 2) + (e.loss + e.order)))
        (fun p => jet G w a p * e.variation G H (p, t)) := by
      convert hsecond using 1 <;> first | rfl | rw [pow_add]; ring
    have hp1 := increase_loss hs hs1 (by positivity : 0 ≤ 2 ^ m * A * C)
      (show w.length + e.loss ≤ (atom w a e).loss + (atom w a e).order by
        have hn := order_ge_two e
        simp only [loss, order]
        omega) hfirst'
    have hp2 := increase_loss hs hs1 (by positivity : 0 ≤ 2 ^ m * B * D * C)
      (show (w.length - 2) + (e.loss + e.order) ≤ (atom w a e).loss + (atom w a e).order by
        simp only [loss, order]
        omega) hsecond'
    have hsum := hp1.add hU.uniqueDiffOn hs.le
      ((jet_smooth hH w a).contDiffOn.mul (parameter_smooth (e := e) hG hQ he t))
      ((jet_smooth hG w a).contDiffOn.mul
        ((variation_smooth (e := e) hO hG hH hQ he).comp
          (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => ⟨hp, Set.mem_univ t⟩))) hp2
    convert hsum using 1 <;> first | rfl | ring
  | add e f ihe ihf =>
    obtain ⟨D, hD, hd⟩ := ihe he.1
    obtain ⟨A, hA, ha⟩ := ihf he.2
    refine ⟨D + A, add_nonneg hD hA, ?_⟩
    intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
    have hd' := hd G H s C hs hs1 hC hG hH hGK
      (hGb.mono_order (by simp only [order]; omega)) (hHb.mono_order (by simp only [order]; omega)) t ht
    have ha' := ha G H s C hs hs1 hC hG hH hGK
      (hGb.mono_order (by simp only [order]; omega)) (hHb.mono_order (by simp only [order]; omega)) t ht
    have hd'' := increase_loss hs hs1 (mul_nonneg hD hC)
      (show e.loss + e.order ≤ (add e f).loss + (add e f).order by simp only [loss, order]; omega) hd'
    have ha'' := increase_loss hs hs1 (mul_nonneg hA hC)
      (show f.loss + f.order ≤ (add e f).loss + (add e f).order by simp only [loss, order]; omega) ha'
    have hsum := hd''.add hU.uniqueDiffOn hs.le
      ((variation_smooth (e := e) hO hG hH hQ he.1).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => ⟨hp, Set.mem_univ t⟩))
      ((variation_smooth (e := f) hO hG hH hQ he.2).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => ⟨hp, Set.mem_univ t⟩)) ha''
    convert hsum using 1 <;> first | rfl | ring
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
public inductive MixedExpression where
  | coeff (c : LowJet × ℝ → ℝ)
  | atom (tag : Fin 4) (word : List (Fin 2)) (component : Fin 4) (tail : MixedExpression)
  | add (left right : MixedExpression)
namespace MixedExpression
public def eval : MixedExpression → (Fin 4 → Base → Space) → Base × ℝ → ℝ
  | .coeff c, G, z => c (lowJet (G 0) z.1, z.2)
  | .atom i w a e, G, z => jet (G i) w a z.1 * e.eval G z
  | .add e f, G, z => e.eval G z + f.eval G z
public def loss : MixedExpression → ℕ
  | .coeff _ => 0
  | .atom i w _ e => (if i = 0 then w.length - 2 else w.length) + e.loss
  | .add e f => max e.loss f.loss
public def SmoothCoeffs (O : Set LowJet) : MixedExpression → Prop
  | .coeff c => ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)
  | .atom _ _ _ e => e.SmoothCoeffs O
  | .add e f => e.SmoothCoeffs O ∧ f.SmoothCoeffs O
public def ofExpression : Expression → MixedExpression
  | .coeff c => .coeff c
  | .atom w a e => .atom 0 w a (ofExpression e)
  | .add e f => .add (ofExpression e) (ofExpression f)
lemma ofExpression_eval (e : Expression) (G : Fin 4 → Base → Space) (z : Base × ℝ) :
    (ofExpression e).eval G z = e.eval (G 0) z := by
  induction e with
  | coeff => rfl
  | atom _ _ _ ih => simp only [ofExpression, eval, Expression.eval, ih]
  | add _ _ ihe ihf => simp only [ofExpression, eval, Expression.eval, ihe, ihf]
lemma ofExpression_loss (e : Expression) : (ofExpression e).loss = e.loss := by
  induction e with
  | coeff => rfl
  | atom _ _ _ ih => simp only [ofExpression, loss, ↓reduceIte, Expression.loss, ih]
  | add _ _ ihe ihf => simp only [ofExpression, loss, Expression.loss, ihe, ihf]
public def sumList {ι : Type*} : List ι → (ι → MixedExpression) → MixedExpression
  | [], _ => .coeff (fun _ => 0)
  | i :: l, f => .add (f i) (sumList l f)
lemma loss_sumList_le {ι : Type*} (l : List ι) (f : ι → MixedExpression) (N : ℕ)
    (h : ∀ i ∈ l, (f i).loss ≤ N) : (sumList l f).loss ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
public def coefficientDerivative (c : LowJet × ℝ → ℝ) (i : Fin 7 × Fin 4) : LowJet × ℝ → ℝ :=
  fun z => fderiv ℝ c z (lowBasis (.inr i), 0)
public def differentiate (j : Fin 3) : MixedExpression → MixedExpression
  | .coeff c => sumList Finset.univ.toList (fun i : Fin 7 × Fin 4 =>
      .atom j.succ (lowWord i.1) i.2 (.coeff (coefficientDerivative c i)))
  | .atom i w a e => if i = 0 then
      .add (.atom j.succ w a e) (.atom i w a (differentiate j e))
    else .atom i w a (differentiate j e)
  | .add e f => .add (differentiate j e) (differentiate j f)
theorem loss_differentiate (j : Fin 3) (e : MixedExpression) :
    (e.differentiate j).loss ≤ e.loss + 2 := by
  induction e with
  | coeff c =>
    apply loss_sumList_le
    intro i _
    have hl : (lowWord i.1).length ≤ 2 := by
      obtain ⟨i, a⟩ := i
      fin_cases i <;> simp [lowWord]
    simpa only [loss, Fin.succ_ne_zero, ↓reduceIte, Nat.add_zero] using hl
  | atom i w a e ih =>
    by_cases hi : i = 0
    · subst i
      simp only [differentiate, loss, Fin.succ_ne_zero, ↓reduceIte]
      omega
    · simp only [differentiate, hi, ↓reduceIte, loss]
      omega
  | add e f ihe ihf =>
    simp only [differentiate, loss]
    omega
theorem loss_third_variation (e : Expression) :
    ((((ofExpression e).differentiate 0).differentiate 1).differentiate 2).loss ≤ e.loss + 6 := by
  have h₁ := loss_differentiate 0 (ofExpression e)
  have h₂ := loss_differentiate 1 ((ofExpression e).differentiate 0)
  have h₃ := loss_differentiate 2 (((ofExpression e).differentiate 0).differentiate 1)
  rw [ofExpression_loss] at h₁
  omega
end MixedExpression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
public def order : MixedExpression → ℕ
  | .coeff _ => 2
  | .atom _ w _ e => max w.length e.order
  | .add e f => max e.order f.order
lemma order_ge_two (e : MixedExpression) : 2 ≤ e.order := by
  induction e with
  | coeff => rfl
  | atom _ _ _ _ ih => exact ih.trans (le_max_right _ _)
  | add _ _ ih _ => exact ih.trans (le_max_left _ _)
lemma order_sumList_le {ι : Type*} (l : List ι) (f : ι → MixedExpression) (N : ℕ)
    (hN : 2 ≤ N) (h : ∀ i ∈ l, (f i).order ≤ N) : (sumList l f).order ≤ N := by
  induction l with
  | nil => exact hN
  | cons i l ih =>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
lemma order_differentiate (j : Fin 3) (e : MixedExpression) :
    (e.differentiate j).order ≤ e.order := by
  induction e with
  | coeff c =>
    apply order_sumList_le _ _ 2 (le_refl 2)
    intro i _
    have hl : (lowWord i.1).length ≤ 2 := by
      obtain ⟨i, a⟩ := i
      fin_cases i <;> simp [lowWord]
    exact max_le hl (le_refl 2)
  | atom i w a e ih =>
    by_cases hi : i = 0
    · simp only [differentiate, hi, ↓reduceIte, order]
      omega
    · simp only [differentiate, hi, ↓reduceIte, order]
      omega
  | add e f ihe ihf =>
    simp only [differentiate, order]
    omega
lemma order_ofExpression (e : Expression) : (ofExpression e).order = e.order := by
  induction e with
  | coeff => rfl
  | atom _ _ _ ih => simp only [ofExpression, order, Expression.order, ih]
  | add _ _ ihe ihf => simp only [ofExpression, order, Expression.order, ihe, ihf]
lemma smoothCoeffs_ofExpression {O : Set LowJet} {e : Expression} (he : e.SmoothCoeffs O) :
    (ofExpression e).SmoothCoeffs O := by
  induction e with
  | coeff => exact he
  | atom _ _ _ ih => exact ih he
  | add _ _ ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
theorem eval_smooth {O : Set LowJet} {U : Set Base} {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hQ : Set.MapsTo (lowJet (G 0)) U O)
    {e : MixedExpression} (he : e.SmoothCoeffs O) :
    ContDiffOn ℝ ∞ (e.eval G) (U ×ˢ Set.univ) := by
  induction e with
  | coeff c =>
    exact he.comp (((lowJet_smooth (hG 0)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hQ hz.1, hz.2⟩)
  | atom i w a e ih =>
    exact (((jet_smooth (hG i) w a).comp contDiff_fst).contDiffOn.mul (ih he))
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
lemma parameter_smooth {O : Set LowJet} {U : Set Base} {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hQ : Set.MapsTo (lowJet (G 0)) U O)
    {e : MixedExpression} (he : e.SmoothCoeffs O) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun p => e.eval G (p, t)) U :=
  (eval_smooth hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp => ⟨hp, Set.mem_univ t⟩)
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
open WeightedEstimates
theorem compact_mixed_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : MixedExpression) (he : e.SmoothCoeffs O) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Fin 4 → Base → Space) (s : ℝ), 0 < s → s ≤ 1 →
      (∀ i, ContDiff ℝ ∞ (G i)) → Set.MapsTo (lowJet (G 0)) U K →
      WeightedBound U s (m + e.order) B (lowJet (G 0)) →
      (∀ i : Fin 3, WeightedBound U s (m + e.order) 1 (G i.succ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D / s ^ e.loss) (fun p => e.eval G (p, t)) := by
  induction e with
  | coeff c =>
    obtain ⟨D, hD, hd⟩ := compact_low_coefficient hU hO hK hKO he m B hB
    refine ⟨D, hD, ?_⟩
    intro G s hs _ hG hGK hb _ t ht
    simpa only [loss, pow_zero, div_one, eval] using
      hd (lowJet (G 0)) s hs (lowJet_smooth (hG 0)).contDiffOn hGK
        (hb.mono_order (by omega)) t ht
  | atom i w a e ih =>
    obtain ⟨D, hD, hd⟩ := ih he
    refine ⟨2 ^ m * B * D, by positivity, ?_⟩
    intro G s hs hs1 hG hGK hb hv t ht
    have hQ : Set.MapsTo (lowJet (G 0)) U O := fun _ hp => hKO (hGK hp)
    have htail := hd G s hs hs1 hG hGK
      (hb.mono_order (by simp only [order]; omega))
      (fun j => (hv j).mono_order (by simp only [order]; omega)) t ht
    have hj : WeightedBound U s m
        (B / s ^ (if i = 0 then w.length - 2 else w.length)) (jet (G i) w a) := by
      by_cases hi : i = 0
      · subst i
        simp only [↓reduceIte]
        exact weighted_actual_jet hU (hG 0) hs (zero_le_one.trans hB) m w a
          (hb.mono_order (by simp only [order]; omega))
      · let j : Fin 3 := i.pred hi
        have hij : i = j.succ := (Fin.succ_pred i hi).symm
        rw [hij]
        simp only [Fin.succ_ne_zero, ↓reduceIte]
        exact (weighted_plain_jet hU (hG j.succ) hs zero_le_one m w a
          ((hv j).mono_order (by simp only [order]; omega))).mono_const
            (div_le_div_of_nonneg_right hB (pow_nonneg hs.le _))
    have hp := hj.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (jet_smooth (hG i) w a).contDiffOn (parameter_smooth hG hQ (e := e) he t) htail
    convert hp using 1 <;> first | rfl | simp only [loss, pow_add]; ring
  | add e f ihe ihf =>
    obtain ⟨D, hD, hd⟩ := ihe he.1
    obtain ⟨C, hC, hc⟩ := ihf he.2
    refine ⟨D + C, add_nonneg hD hC, ?_⟩
    intro G s hs hs1 hG hGK hb hv t ht
    have hQ : Set.MapsTo (lowJet (G 0)) U O := fun _ hp => hKO (hGK hp)
    have hd' := hd G s hs hs1 hG hGK (hb.mono_order (by simp only [order]; omega))
      (fun j => (hv j).mono_order (by simp only [order]; omega)) t ht
    have hc' := hc G s hs hs1 hG hGK (hb.mono_order (by simp only [order]; omega))
      (fun j => (hv j).mono_order (by simp only [order]; omega)) t ht
    have hd'' : WeightedBound U s m (D / s ^ max e.loss f.loss) (fun p => e.eval G (p, t)) :=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'' : WeightedBound U s m (C / s ^ max e.loss f.loss) (fun p => f.eval G (p, t)) :=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss, add_div, eval] using hd''.add hU.uniqueDiffOn hs.le
      (parameter_smooth hG hQ (e := e) he.1 t) (parameter_smooth hG hQ (e := f) he.2 t) hc''
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
lemma variationLowJet_expansion (H : Base → Space) (p : Base) :
    variationLowJet H p = ∑ i : Fin 7 × Fin 4,
      jet H (lowWord i.1) i.2 p • lowBasis (.inr i) := by
  funext k
  cases k with
  | inl k => simp [variationLowJet, lowBasis]
  | inr k => simp [variationLowJet, lowBasis, Pi.single_apply]
lemma coefficient_variation_sum (c : LowJet × ℝ → ℝ) (G H : Base → Space) (z : Base × ℝ) :
    fderiv ℝ c (lowJet G z.1, z.2) (variationLowJet H z.1, 0) =
      ∑ i : Fin 7 × Fin 4, jet H (lowWord i.1) i.2 z.1 *
        fderiv ℝ c (lowJet G z.1, z.2) (lowBasis (.inr i), 0) := by
  let L : LowJet →L[ℝ] ℝ :=
    (fderiv ℝ c (lowJet G z.1, z.2)).comp (ContinuousLinearMap.inl ℝ LowJet ℝ)
  change L (variationLowJet H z.1) = _
  rw [variationLowJet_expansion, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl
namespace MixedExpression
lemma sumList_eval {ι : Type*} (l : List ι) (f : ι → MixedExpression)
    (G : Fin 4 → Base → Space) (z : Base × ℝ) :
    (sumList l f).eval G z = (l.map (fun i => (f i).eval G z)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [sumList, eval, List.map_cons, List.sum_cons, ih]
lemma differentiate_coeff_eval (c : LowJet × ℝ → ℝ) (j : Fin 3)
    (G : Fin 4 → Base → Space) (z : Base × ℝ) :
    ((coeff c).differentiate j).eval G z =
      fderiv ℝ c (lowJet (G 0) z.1, z.2) (variationLowJet (G j.succ) z.1, 0) := by
  rw [coefficient_variation_sum]
  simp only [differentiate, sumList_eval, eval, coefficientDerivative]
  exact Finset.sum_map_toList _ _
lemma smoothCoeffs_sumList {ι : Type*} {O : Set LowJet} (l : List ι) (f : ι → MixedExpression)
    (h : ∀ i ∈ l, (f i).SmoothCoeffs O) : (sumList l f).SmoothCoeffs O := by
  induction l with
  | nil => exact contDiffOn_const
  | cons i l ih => exact ⟨h i (List.mem_cons_self ..),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩
theorem differentiate_smoothCoeffs {O : Set LowJet} (hO : IsOpen O) (j : Fin 3)
    {e : MixedExpression} (he : e.SmoothCoeffs O) : (e.differentiate j).SmoothCoeffs O := by
  induction e with
  | coeff c =>
    apply smoothCoeffs_sumList
    intro i _
    exact (he.fderiv_of_isOpen (hO.prod isOpen_univ) (m := ∞) (by simp)).clm_apply contDiffOn_const
  | atom i w a e ih =>
    by_cases hi : i = 0
    · simpa only [differentiate, hi, ↓reduceIte, SmoothCoeffs] using And.intro he (ih he)
    · simpa only [differentiate, hi, ↓reduceIte, SmoothCoeffs] using ih he
  | add e f ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
end MixedExpression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
lemma jet_affine_hasDerivAt {G H : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (w : List (Fin 2)) (a : Fin 4) (p : Base) (t : ℝ) :
    HasDerivAt (fun s : ℝ => jet (fun q => G q + s • H q) w a p)
      (jet H w a p) t := by
  have hpath : (fun s : ℝ => jet (fun q => G q + s • H q) w a p) =
      (fun s : ℝ => jet G w a p + s * jet H w a p) := by
    funext s
    rw [jet_add (H := fun q => s • H q) hG (ContDiff.const_smul s hH), jet_smul hH]
  rw [hpath]
  simpa only [one_mul, id_eq] using
    ((hasDerivAt_id t).mul_const (jet H w a p)).const_add (jet G w a p)
namespace MixedExpression
public def varyBase (G : Fin 4 → Base → Space) (H : Base → Space) (s : ℝ) : Fin 4 → Base → Space :=
  fun i p => if i = 0 then G 0 p + s • H p else G i p
lemma varyBase_zero (G : Fin 4 → Base → Space) (H : Base → Space) : varyBase G H 0 = G := by
  funext i p
  by_cases hi : i = 0 <;> simp [varyBase, hi]
lemma varyBase_base (G : Fin 4 → Base → Space) (H : Base → Space) (s : ℝ) :
    varyBase G H s 0 = fun p => G 0 p + s • H p := by
  funext p
  simp only [varyBase, ↓reduceIte]
lemma varyBase_other (G : Fin 4 → Base → Space) (H : Base → Space) (s : ℝ)
    {i : Fin 4} (hi : i ≠ 0) : varyBase G H s i = G i := by
  funext p
  simp only [varyBase, hi, ↓reduceIte]
theorem differentiate_hasDerivAt {O : Set LowJet} (hO : IsOpen O)
    {G : Fin 4 → Base → Space} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    {e : MixedExpression} (he : e.SmoothCoeffs O) (j : Fin 3) (z : Base × ℝ)
    (hQ : lowJet (G 0) z.1 ∈ O) :
    HasDerivAt (fun s : ℝ => e.eval (varyBase G (G j.succ) s) z)
      ((e.differentiate j).eval G z) 0 := by
  induction e with
  | coeff c =>
    have hd := Expression.variation_hasDerivAt hO (hG 0) (hG j.succ)
      (e := .coeff c) he z hQ
    simpa only [eval, varyBase_base, Expression.eval, Expression.variation,
      differentiate_coeff_eval] using hd
  | atom i w a e ih =>
    by_cases hi : i = 0
    · subst i
      have hj := jet_affine_hasDerivAt (hG 0) (hG j.succ) w a z.1 0
      have hd := hj.fun_mul (ih he)
      simpa only [eval, varyBase_base, varyBase_zero, differentiate, ↓reduceIte,
        Pi.mul_apply, zero_smul, add_zero] using hd
    · have hj := (hasDerivAt_const (0 : ℝ) (jet (G i) w a z.1)).fun_mul (ih he)
      simpa only [eval, varyBase_other G (G j.succ) _ hi, varyBase_zero,
        differentiate, hi, ↓reduceIte, zero_mul, zero_add, Pi.mul_apply] using hj
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
end MixedExpression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
public inductive DegreeIn (j : Fin 3) : MixedExpression → ℕ → Prop
  | coeff (c) : DegreeIn j (.coeff c) 0
  | zero (n) : DegreeIn j (.coeff (fun _ => 0)) n
  | other {e n} (i w a) (hi : i ≠ j.succ) (h : DegreeIn j e n) :
      DegreeIn j (.atom i w a e) n
  | same {e n} (w a) (h : DegreeIn j e n) : DegreeIn j (.atom j.succ w a e) (n + 1)
  | add {e f n} (he : DegreeIn j e n) (hf : DegreeIn j f n) : DegreeIn j (.add e f) n
lemma degree_sumList {ι : Type*} (j : Fin 3) (n : ℕ) (l : List ι) (f : ι → MixedExpression)
    (h : ∀ i ∈ l, DegreeIn j (f i) n) : DegreeIn j (sumList l f) n := by
  induction l with
  | nil => exact DegreeIn.zero n
  | cons i l ih =>
    exact DegreeIn.add (h i (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
lemma degree_ofExpression (j : Fin 3) (e : Expression) : DegreeIn j (ofExpression e) 0 := by
  induction e with
  | coeff c => exact DegreeIn.coeff c
  | atom w a e ih => exact DegreeIn.other 0 w a (Ne.symm (Fin.succ_ne_zero j)) ih
  | add e f ihe ihf => exact DegreeIn.add ihe ihf
lemma coefficientDerivative_zero (i : Fin 7 × Fin 4) :
    coefficientDerivative (fun _ => 0) i = fun _ => 0 := by
  funext z
  simp [coefficientDerivative]
theorem DegreeIn.differentiate {j : Fin 3} {e : MixedExpression} {n : ℕ}
    (h : DegreeIn j e n) (k : Fin 3) :
    DegreeIn j (e.differentiate k) (n + if k = j then 1 else 0) := by
  induction h with
  | coeff c =>
    apply degree_sumList
    intro i _
    by_cases hk : k = j
    · subst k
      simpa only [↓reduceIte, Nat.zero_add] using
        DegreeIn.same (j := j) (lowWord i.1) i.2 (DegreeIn.coeff (coefficientDerivative c i))
    · simpa only [hk, ↓reduceIte, Nat.zero_add] using
        DegreeIn.other k.succ (lowWord i.1) i.2 (by simpa using hk)
          (DegreeIn.coeff (coefficientDerivative c i))
  | zero n =>
    apply degree_sumList
    intro i _
    rw [coefficientDerivative_zero]
    by_cases hk : k = j
    · subst k
      simpa only [↓reduceIte] using
        DegreeIn.same (j := j) (lowWord i.1) i.2 (DegreeIn.zero n)
    · simpa only [hk, ↓reduceIte, Nat.add_zero] using
        DegreeIn.other k.succ (lowWord i.1) i.2 (by simpa using hk) (DegreeIn.zero n)
  | @other e n i w a hi h ih =>
    by_cases hi0 : i = 0
    · subst i
      simp only [MixedExpression.differentiate, ↓reduceIte]
      apply DegreeIn.add
      · by_cases hk : k = j
        · subst k
          simpa only [↓reduceIte] using DegreeIn.same w a h
        · simpa only [hk, ↓reduceIte, Nat.add_zero] using
            DegreeIn.other k.succ w a (by simpa using hk) h
      · exact DegreeIn.other 0 w a hi ih
    · simpa only [MixedExpression.differentiate, hi0, ↓reduceIte] using DegreeIn.other i w a hi ih
  | @same e n w a h ih =>
    simpa only [MixedExpression.differentiate, Fin.succ_ne_zero, ↓reduceIte, Nat.add_right_comm n 1]
      using DegreeIn.same w a ih
  | add he hf ihe ihf => exact DegreeIn.add ihe ihf
public def scaleSlot (G : Fin 4 → Base → Space) (j : Fin 3) (c : ℝ) : Fin 4 → Base → Space :=
  fun i p => if i = j.succ then c • G i p else G i p
lemma scaleSlot_base (G : Fin 4 → Base → Space) (j : Fin 3) (c : ℝ) :
    scaleSlot G j c 0 = G 0 := by
  funext p
  simp only [scaleSlot, Ne.symm (Fin.succ_ne_zero j), ↓reduceIte]
lemma scaleSlot_smooth {G : Fin 4 → Base → Space} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (j : Fin 3) (c : ℝ) : ∀ i, ContDiff ℝ ∞ (scaleSlot G j c i) := by
  intro i
  change ContDiff ℝ ∞ (fun p => if i = j.succ then c • G i p else G i p)
  by_cases hi : i = j.succ
  · simpa only [scaleSlot, hi, ↓reduceIte] using ContDiff.const_smul c (hG j.succ)
  · simpa only [scaleSlot, hi, ↓reduceIte] using hG i
theorem DegreeIn.eval_scaleSlot {j : Fin 3} {e : MixedExpression} {n : ℕ}
    (h : DegreeIn j e n) {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (c : ℝ) (z : Base × ℝ) :
    e.eval (scaleSlot G j c) z = c ^ n * e.eval G z := by
  induction h with
  | coeff d => simp only [eval, scaleSlot_base, pow_zero, one_mul]
  | zero n => simp only [eval, mul_zero]
  | other i w a hi h ih =>
    have he : scaleSlot G j c i = G i := by
      funext p
      simp only [scaleSlot, hi, ↓reduceIte]
    simp only [eval, he, ih]
    ring
  | same w a h ih =>
    have he : scaleSlot G j c j.succ = fun p => c • G j.succ p := by
      funext p
      simp only [scaleSlot, ↓reduceIte]
    simp only [eval, he, jet_smul (hG j.succ), ih, pow_succ]
    ring
  | add he hf ihe ihf => simp only [eval, ihe, ihf, mul_add]
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression
namespace Expression
public def variations (e : Expression) : Fin 3 → MixedExpression :=
  ![(ofExpression e).differentiate 0,
    ((ofExpression e).differentiate 0).differentiate 1,
    (((ofExpression e).differentiate 0).differentiate 1).differentiate 2]
lemma variations_smoothCoeffs {O : Set LowJet} (hO : IsOpen O)
    {e : Expression} (he : e.SmoothCoeffs O) (i : Fin 3) :
    (e.variations i).SmoothCoeffs O := by
  have h₀ := smoothCoeffs_ofExpression he
  have h₁ := differentiate_smoothCoeffs hO 0 h₀
  have h₂ := differentiate_smoothCoeffs hO 1 h₁
  have h₃ := differentiate_smoothCoeffs hO 2 h₂
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
lemma variations_order (e : Expression) (i : Fin 3) : (e.variations i).order ≤ e.order := by
  have h₁ := order_differentiate 0 (ofExpression e)
  have h₂ := order_differentiate 1 ((ofExpression e).differentiate 0)
  have h₃ := order_differentiate 2 (((ofExpression e).differentiate 0).differentiate 1)
  rw [order_ofExpression] at h₁
  fin_cases i
  · exact h₁
  · exact h₂.trans h₁
  · exact h₃.trans (h₂.trans h₁)
lemma variations_loss (e : Expression) (i : Fin 3) : (e.variations i).loss ≤ e.loss + 6 := by
  have h₁ := loss_differentiate 0 (ofExpression e)
  have h₂ := loss_differentiate 1 ((ofExpression e).differentiate 0)
  have h₃ := loss_differentiate 2 (((ofExpression e).differentiate 0).differentiate 1)
  rw [ofExpression_loss] at h₁
  fin_cases i
  · change ((ofExpression e).differentiate 0).loss ≤ e.loss + 6
    omega
  · change (((ofExpression e).differentiate 0).differentiate 1).loss ≤ e.loss + 6
    omega
  · exact loss_third_variation e
lemma first_variation_eval {O : Set LowJet} (hO : IsOpen O) {e : Expression}
    (he : e.SmoothCoeffs O) {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (z : Base × ℝ) (hQ : lowJet (G 0) z.1 ∈ O) :
    (e.variations 0).eval G z = e.variation (G 0) (G 1) z := by
  have ha := differentiate_hasDerivAt hO hG (smoothCoeffs_ofExpression he) 0 z hQ
  have hb := variation_hasDerivAt hO (hG 0) (hG 1) he z hQ
  have ha' : HasDerivAt (fun s : ℝ => e.eval (fun p => G 0 p + s • G 1 p) z)
      ((e.variations 0).eval G z) 0 := by
    change HasDerivAt _ (((ofExpression e).differentiate 0).eval G z) 0
    simpa only [ofExpression_eval, varyBase_base, Fin.succ_zero_eq_one] using ha
  exact ha'.unique hb
theorem compact_three_variation_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Fin 4 → Base → Space) (s : ℝ), 0 < s → s ≤ 1 →
      (∀ i, ContDiff ℝ ∞ (G i)) → Set.MapsTo (lowJet (G 0)) U K →
      WeightedBound U s (m + e.order) B (lowJet (G 0)) →
      (∀ i : Fin 3, WeightedBound U s (m + e.order) 1 (G i.succ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3,
        WeightedBound U s m (D / s ^ (e.loss + 6))
          (fun p => (e.variations i).eval G (p, t)) := by
  classical
  have hex := fun i : Fin 3 => compact_mixed_bound hU hO hK hKO (e.variations i)
    (e.variations_smoothCoeffs hO he i) m B hB
  choose D hD hb using hex
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hD i), ?_⟩
  intro G s hs hs1 hG hGK hGb hHb t ht i
  have hi := hb i G s hs hs1 hG hGK
    (hGb.mono_order (Nat.add_le_add_left (e.variations_order i) m))
    (fun j => (hHb j).mono_order (Nat.add_le_add_left (e.variations_order i) m)) t ht
  apply hi.mono_const
  calc
    D i / s ^ (e.variations i).loss ≤ D i / s ^ (e.loss + 6) :=
      div_le_div_of_nonneg_left (hD i) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (e.variations_loss i))
    _ ≤ (∑ j, D j) / s ^ (e.loss + 6) :=
      div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i))
        (pow_nonneg hs.le _)
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
namespace MixedExpression
public def rescale (G : Fin 4 → Base → Space) (c : Fin 3 → ℝ) : Fin 4 → Base → Space :=
  ![G 0, fun p => c 0 • G 1 p, fun p => c 1 • G 2 p, fun p => c 2 • G 3 p]
lemma rescale_base (G : Fin 4 → Base → Space) (c : Fin 3 → ℝ) : rescale G c 0 = G 0 := rfl
lemma rescale_smooth {G : Fin 4 → Base → Space} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (c : Fin 3 → ℝ) : ∀ i, ContDiff ℝ ∞ (rescale G c i) := by
  intro i
  fin_cases i
  · exact hG 0
  · exact ContDiff.const_smul (c 0) (hG 1)
  · exact ContDiff.const_smul (c 1) (hG 2)
  · exact ContDiff.const_smul (c 2) (hG 3)
lemma rescale_eq (G : Fin 4 → Base → Space) (c : Fin 3 → ℝ) :
    rescale G c = scaleSlot (scaleSlot (scaleSlot G 0 (c 0)) 1 (c 1)) 2 (c 2) := by
  funext i p
  fin_cases i <;> simp [rescale, scaleSlot]
lemma eval_rescale {e : MixedExpression} {n : Fin 3 → ℕ}
    (he : ∀ j, DegreeIn j e (n j)) {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (c : Fin 3 → ℝ) (z : Base × ℝ) :
    e.eval (rescale G c) z =
      (c 0 ^ n 0 * c 1 ^ n 1 * c 2 ^ n 2) * e.eval G z := by
  rw [rescale_eq, (he 2).eval_scaleSlot
    (scaleSlot_smooth (scaleSlot_smooth hG 0 (c 0)) 1 (c 1)),
    (he 1).eval_scaleSlot (scaleSlot_smooth hG 0 (c 0)), (he 0).eval_scaleSlot hG]
  ring
end MixedExpression
namespace Expression
lemma variations_degree (e : Expression) (i j : Fin 3) :
    DegreeIn j (e.variations i) (if j ≤ i then 1 else 0) := by
  have h₀ := degree_ofExpression j e
  have h₁ := h₀.differentiate 0
  have h₂ := h₁.differentiate 1
  have h₃ := h₂.differentiate 2
  fin_cases i <;> fin_cases j <;> simp_all [variations]
lemma variations_rescale (e : Expression) {G : Fin 4 → Base → Space}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (c : Fin 3 → ℝ) (z : Base × ℝ) (i : Fin 3) :
    (e.variations i).eval (rescale G c) z =
      (c 0 * (if 1 ≤ i then c 1 else 1) * (if 2 ≤ i then c 2 else 1)) *
        (e.variations i).eval G z := by
  have h := eval_rescale (fun j => e.variations_degree i j) hG c z
  fin_cases i <;> simpa using h
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
public abbrev JetData := Fin 4 → List (Fin 2) → Fin 4 → Base → ℂ
public def evalComplex : MixedExpression → (Base → Space) → JetData → Base × ℝ → ℂ
  | .coeff c, G, _, z => (c (lowJet G z.1, z.2) : ℂ)
  | .atom i w a e, G, J, z => J i w a z.1 * e.evalComplex G J z
  | .add e f, G, J, z => e.evalComplex G J z + f.evalComplex G J z
public def scaleJetSlot (J : JetData) (j : Fin 3) (c : Base → ℂ) : JetData :=
  fun i w a p => if i = j.succ then c p * J i w a p else J i w a p
lemma DegreeIn.evalComplex_scaleSlot {j : Fin 3} {e : MixedExpression} {n : ℕ}
    (he : DegreeIn j e n) (G : Base → Space) (J : JetData) (c : Base → ℂ) (z : Base × ℝ) :
    e.evalComplex G (scaleJetSlot J j c) z = c z.1 ^ n * e.evalComplex G J z := by
  induction he with
  | coeff d => simp only [evalComplex, pow_zero, one_mul]
  | zero n => simp only [evalComplex, Complex.ofReal_zero, mul_zero]
  | other i w a hi h ih =>
    simp only [evalComplex, scaleJetSlot, hi, ↓reduceIte, ih]
    ring
  | same w a h ih =>
    simp only [evalComplex, scaleJetSlot, ↓reduceIte, ih, pow_succ]
    ring
  | add he hf ihe ihf => simp only [evalComplex, ihe, ihf, mul_add]
public def scaleJets (J : JetData) (c : Fin 3 → Base → ℂ) : JetData :=
  scaleJetSlot (scaleJetSlot (scaleJetSlot J 0 (c 0)) 1 (c 1)) 2 (c 2)
lemma evalComplex_scaleJets {e : MixedExpression} {n : Fin 3 → ℕ}
    (he : ∀ j, DegreeIn j e (n j)) (G : Base → Space) (J : JetData)
    (c : Fin 3 → Base → ℂ) (z : Base × ℝ) :
    e.evalComplex G (scaleJets J c) z =
      ((c 0 z.1) ^ n 0 * (c 1 z.1) ^ n 1 * (c 2 z.1) ^ n 2) * e.evalComplex G J z := by
  simp only [scaleJets, (he 2).evalComplex_scaleSlot, (he 1).evalComplex_scaleSlot,
    (he 0).evalComplex_scaleSlot]
  ring
lemma evalComplex_smooth {O : Set LowJet} {U : Set Base} {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    {J : JetData} (hJ : ∀ i w a, ContDiffOn ℝ ∞ (J i w a) U)
    {e : MixedExpression} (he : e.SmoothCoeffs O) :
    ContDiffOn ℝ ∞ (e.evalComplex G J) (U ×ˢ Set.univ) := by
  induction e with
  | coeff c =>
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (he.comp (((lowJet_smooth hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun z hz => ⟨hQ hz.1, hz.2⟩))
  | atom i w a e ih =>
    exact ((hJ i w a).comp contDiffOn_fst (fun _ hz => hz.1)).mul (ih he)
  | add e f ihe ihf => exact (ihe he.1).add (ihf he.2)
lemma evalComplex_parameter_smooth {O : Set LowJet} {U : Set Base} {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    {J : JetData} (hJ : ∀ i w a, ContDiffOn ℝ ∞ (J i w a) U)
    {e : MixedExpression} (he : e.SmoothCoeffs O) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun p => e.evalComplex G J (p, t)) U :=
  (evalComplex_smooth hG hQ hJ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp => ⟨hp, Set.mem_univ t⟩)
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
open WeightedEstimates
public def slotLoss (i : Fin 4) (w : List (Fin 2)) : ℕ :=
  if i = 0 then w.length - 2 else w.length
theorem compact_complex_mixed_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : MixedExpression) (he : e.SmoothCoeffs O) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (J : JetData) (s τ : ℝ),
      0 < s → 0 < τ → τ ≤ 1 → ContDiff ℝ ∞ G → Set.MapsTo (lowJet G) U K →
      WeightedBound U s m B (lowJet G) →
      (∀ i w a, ContDiffOn ℝ ∞ (J i w a) U) →
      (∀ i w a, w.length ≤ e.order →
        WeightedBound U s m (B / τ ^ slotLoss i w) (J i w a)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D / τ ^ e.loss) (fun p => e.evalComplex G J (p, t)) := by
  induction e with
  | coeff c =>
    have hc := Complex.ofRealCLM.contDiff.comp_contDiffOn he
    obtain ⟨D, hD, hd⟩ := compact_low_coefficient_vector hU hO hK hKO hc m B hB
    refine ⟨D, hD, ?_⟩
    intro G J s τ hs _ _ hG hGK hb _ _ t ht
    simpa only [loss, pow_zero, div_one, evalComplex, Function.comp_def,
      Complex.ofRealCLM_apply] using hd (lowJet G) s hs (lowJet_smooth hG).contDiffOn hGK hb t ht
  | atom i w a e ih =>
    obtain ⟨D, hD, hd⟩ := ih he
    refine ⟨2 ^ m * B * D, by positivity, ?_⟩
    intro G J s τ hs hτ hτ1 hG hGK hb hJ hJB t ht
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
    have htBound := hd G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun j v b hv => hJB j v b (hv.trans (le_max_right _ _))) t ht
    have hjBound := hJB i w a (le_max_left _ _)
    have hp := hjBound.mul hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (hJ i w a) (evalComplex_parameter_smooth hG hQ hJ (e := e) he t) htBound
    convert hp using 1 <;> first | rfl | simp only [loss, slotLoss, pow_add]; ring
  | add e f ihe ihf =>
    obtain ⟨D, hD, hd⟩ := ihe he.1
    obtain ⟨C, hC, hc⟩ := ihf he.2
    refine ⟨D + C, add_nonneg hD hC, ?_⟩
    intro G J s τ hs hτ hτ1 hG hGK hb hJ hJB t ht
    have hQ : Set.MapsTo (lowJet G) U O := fun _ hp => hKO (hGK hp)
    have hd' := hd G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun i w a hw => hJB i w a (hw.trans (le_max_left _ _))) t ht
    have hc' := hc G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun i w a hw => hJB i w a (hw.trans (le_max_right _ _))) t ht
    have hd'' : WeightedBound U s m (D / τ ^ max e.loss f.loss)
        (fun p => e.evalComplex G J (p, t)) :=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le hτ1 (le_max_left _ _)))
    have hc'' : WeightedBound U s m (C / τ ^ max e.loss f.loss)
        (fun p => f.evalComplex G J (p, t)) :=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le hτ1 (le_max_right _ _)))
    simpa only [loss, add_div, evalComplex] using hd''.add hU.uniqueDiffOn hs.le
      (evalComplex_parameter_smooth hG hQ hJ (e := e) he.1 t)
      (evalComplex_parameter_smooth hG hQ hJ (e := f) he.2 t) hc''
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.ModulatedJets
open WeightedEstimates
public def phase (τ : ℝ) (φ : Base → ℝ) (p : Base) : ℂ :=
  Complex.exp (Complex.I / (τ : ℂ) * (φ p : ℂ))
public def amplitudeDerivative (τ : ℝ) (φ : Base → ℝ) (v : Base) (Z : Base → ℂ) : Base → ℂ :=
  fun p => fderiv ℝ Z p v + (Complex.I / (τ : ℂ) * (fderiv ℝ φ p v : ℂ)) * Z p
public def amplitudeJet (τ : ℝ) (φ : Base → ℝ) : List Base → (Base → ℂ) → Base → ℂ
  | [], Z => Z
  | v :: w, Z => amplitudeDerivative τ φ v (amplitudeJet τ φ w Z)
lemma phase_smooth {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) :
    ContDiff ℝ ∞ (phase τ φ) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp)
lemma amplitudeDerivative_smooth {φ : Base → ℝ} {Z : Base → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z) (τ : ℝ) (v : Base) :
    ContDiff ℝ ∞ (amplitudeDerivative τ φ v Z) := by
  have hdZ := (hZ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  have hdφ := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  exact hdZ.add ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdφ)).mul hZ)
lemma amplitudeJet_smooth {φ : Base → ℝ} {Z : Base → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z) (τ : ℝ) (w : List Base) :
    ContDiff ℝ ∞ (amplitudeJet τ φ w Z) := by
  induction w with
  | nil => exact hZ
  | cons v w ih => exact amplitudeDerivative_smooth hφ ih τ v
lemma derivative_phase_product {φ : Base → ℝ} {Z : Base → ℂ} {p : Base}
    (hφ : DifferentiableAt ℝ φ p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) (v : Base) :
    fderiv ℝ (fun q => phase τ φ q * Z q) p v =
      phase τ φ p * amplitudeDerivative τ φ v Z p := by
  have hp := ((Complex.ofRealCLM.hasFDerivAt.comp p hφ.hasFDerivAt).const_mul
    (Complex.I / (τ : ℂ))).cexp
  have h := hp.mul hZ.hasFDerivAt
  have hfun : ((fun x => Complex.exp (Complex.I / (τ : ℂ) *
      (Complex.ofRealCLM ∘ φ) x)) * Z) = (fun q => phase τ φ q * Z q) := rfl
  rw [← hfun, h.fderiv]
  simp only [amplitudeDerivative, phase, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Function.comp_def]
  ring
theorem iterated_phase_product {φ : Base → ℝ} {Z : Base → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z) (τ : ℝ) (w : List Base) :
    iteratedDirectional w (fun p => phase τ φ p * Z p) =
      fun p => phase τ φ p * amplitudeJet τ φ w Z p := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    rw [iteratedDirectional, ih]
    funext p
    exact derivative_phase_product (hφ.differentiable (by simp) p)
      ((amplitudeJet_smooth hφ hZ τ w).differentiable (by simp) p) τ v
end ClosedSurfaceR4.JetPolynomial.ModulatedJets
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.ModulatedJets
open WeightedEstimates
lemma weighted_complexify {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {f : Base → ℝ} {s C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s m C f) :
    WeightedBound U s m C (fun p => (f p : ℂ)) := by
  have hh := hb.linear hU hs hf Complex.ofRealCLM
  have hn : ‖Complex.ofRealCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    hh.mono_const (mul_le_of_le_one_left hC hn)
lemma weighted_amplitudeDerivative {U : Set Base} (hU : IsOpen U)
    {φ : Base → ℝ} {Z : Base → ℂ} {τ s C P : ℝ} {m : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z)
    (hb : WeightedBound U s (m + 1) C Z) (v : Base) (hv : ‖v‖ ≤ 1)
    (hp : WeightedBound U s m P (fun p => fderiv ℝ φ p v)) :
    WeightedBound U s m ((1 + 2 ^ m * P) * C / τ) (amplitudeDerivative τ φ v Z) := by
  have hd := (hb.directional hU hs hZ.contDiffOn v).mono_const
    (mul_le_of_le_one_left (div_nonneg hC hs.le) hv)
  have hd' := hd.mono_const (div_le_div_of_nonneg_left hC hτ hτs)
  have hds : ContDiff ℝ ∞ (fun p => fderiv ℝ φ p v) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  have hc := weighted_complexify hU.uniqueDiffOn hs.le hP hds.contDiffOn hp
  have hcs := Complex.ofRealCLM.contDiff.comp hds
  have hc' := hc.const_mul hU.uniqueDiffOn hcs.contDiffOn (Complex.I / (τ : ℂ))
  have hn : ‖Complex.I / (τ : ℂ)‖ = 1 / τ := by
    simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  rw [hn] at hc'
  have hcm := (contDiff_const (c := Complex.I / (τ : ℂ))).mul hcs
  have hz := hc'.mul hU.uniqueDiffOn hs.le (by positivity) hC hcm.contDiffOn hZ.contDiffOn
    (hb.mono_order (Nat.le_succ m))
  have ha := hd'.add hU.uniqueDiffOn hs.le
    ((hZ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))).contDiffOn
    (hcm.mul hZ).contDiffOn hz
  convert ha using 1 <;> first | rfl | ring
public def jetConstant (P : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | m, r + 1 => (1 + 2 ^ m * P) * jetConstant P (m + 1) r
lemma jetConstant_nonneg {P : ℝ} (hP : 0 ≤ P) (m r : ℕ) : 0 ≤ jetConstant P m r := by
  induction r generalizing m with
  | zero => exact zero_le_one
  | succ r ih => exact mul_nonneg (by positivity) (ih (m + 1))
theorem weighted_amplitudeJet {U : Set Base} (hU : IsOpen U)
    {φ : Base → ℝ} {Z : Base → ℂ} {τ s C P : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z) (w : List Base)
    (hw : ∀ v ∈ w, ‖v‖ ≤ 1) (m : ℕ)
    (hb : WeightedBound U s (m + w.length) C Z)
    (hp : ∀ v ∈ w, WeightedBound U s (m + w.length) P (fun p => fderiv ℝ φ p v)) :
    WeightedBound U s m (jetConstant P m w.length * C / τ ^ w.length)
      (amplitudeJet τ φ w Z) := by
  induction w generalizing m with
  | nil => simpa only [amplitudeJet, List.length_nil, Nat.add_zero, jetConstant, one_mul, pow_zero, div_one] using hb
  | cons v w ih =>
    have hlen : m + (v :: w).length = (m + 1) + w.length := by simp; omega
    have hb' := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (m + 1)
      (hlen ▸ hb) (fun x hx => hlen ▸ hp x (List.mem_cons_of_mem _ hx))
    have hd := weighted_amplitudeDerivative hU hτ hs hτs
      (div_nonneg (mul_nonneg (jetConstant_nonneg hP _ _) hC) (pow_nonneg hτ.le _)) hP
      hφ (amplitudeJet_smooth hφ hZ τ w) hb' v (hw v (List.mem_cons_self ..))
      ((hp v (List.mem_cons_self ..)).mono_order (by simp))
    convert hd using 1
    · simp only [List.length_cons, jetConstant, pow_succ]
      ring
    · rfl
end ClosedSurfaceR4.JetPolynomial.ModulatedJets
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression
namespace MixedExpression
lemma scaleJets_base (J : JetData) (c : Fin 3 → Base → ℂ) (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    scaleJets J c 0 w a p = J 0 w a p := by
  simp [scaleJets, scaleJetSlot]
lemma scaleJets_succ (J : JetData) (c : Fin 3 → Base → ℂ) (j : Fin 3)
    (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    scaleJets J c j.succ w a p = c j p * J j.succ w a p := by
  fin_cases j <;> simp [scaleJets, scaleJetSlot]
end MixedExpression
namespace ModulatedJets
public abbrev DirectionFields := Fin 3 → Base → Fin 4 → ℂ
public def amplitudeData (G : Base → Space) (φ : Fin 3 → Base → ℝ)
    (H : DirectionFields) (τ : ℝ) : JetData :=
  Fin.cases (fun w a p => (jet G w a p : ℂ))
    (fun j w a => amplitudeJet τ (φ j) (w.map coordinateVector) (fun p => H j p a))
public def oscillatoryData (G : Base → Space) (φ : Fin 3 → Base → ℝ)
    (H : DirectionFields) (τ : ℝ) : JetData :=
  Fin.cases (fun w a p => (jet G w a p : ℂ))
    (fun j w a => iteratedDirectional (w.map coordinateVector)
      (fun p => phase τ (φ j) p * H j p a))
lemma amplitudeData_base (G : Base → Space) (φ : Fin 3 → Base → ℝ)
    (H : DirectionFields) (τ : ℝ) (w : List (Fin 2)) (a : Fin 4) :
    amplitudeData G φ H τ 0 w a = fun p => (jet G w a p : ℂ) := rfl
lemma amplitudeData_succ (G : Base → Space) (φ : Fin 3 → Base → ℝ)
    (H : DirectionFields) (τ : ℝ) (j : Fin 3) (w : List (Fin 2)) (a : Fin 4) :
    amplitudeData G φ H τ j.succ w a =
      amplitudeJet τ (φ j) (w.map coordinateVector) (fun p => H j p a) := rfl
lemma oscillatoryData_factor (G : Base → Space) {φ : Fin 3 → Base → ℝ}
    {H : DirectionFields} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (τ : ℝ) :
    oscillatoryData G φ H τ = scaleJets (amplitudeData G φ H τ) (fun j => phase τ (φ j)) := by
  funext i w a p
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (scaleJets_base (amplitudeData G φ H τ) (fun j => phase τ (φ j)) w a p).symm
  · rw [scaleJets_succ]
    exact congrFun (iterated_phase_product (hφ j) (contDiff_pi.mp (hH j) a)
      τ (w.map coordinateVector)) p
lemma amplitudeData_smooth {G : Base → Space} {φ : Fin 3 → Base → ℝ}
    {H : DirectionFields} (hG : ContDiff ℝ ∞ G) (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (τ : ℝ) :
    ∀ i w a, ContDiff ℝ ∞ (amplitudeData G φ H τ i w a) := by
  intro i w a
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Complex.ofRealCLM.contDiff.comp (jet_smooth hG w a)
  · exact amplitudeJet_smooth (hφ j) (contDiff_pi.mp (hH j) a) τ (w.map coordinateVector)
theorem variation_phase_factor (e : Expression) (G : Base → Space) {φ : Fin 3 → Base → ℝ}
    {H : DirectionFields} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (τ : ℝ) (z : Base × ℝ) (i : Fin 3) :
    (e.variations i).evalComplex G (oscillatoryData G φ H τ) z =
      (phase τ (φ 0) z.1 * (if 1 ≤ i then phase τ (φ 1) z.1 else 1) *
        (if 2 ≤ i then phase τ (φ 2) z.1 else 1)) *
      (e.variations i).evalComplex G (amplitudeData G φ H τ) z := by
  rw [oscillatoryData_factor G hφ hH τ]
  have h := evalComplex_scaleJets (fun j => e.variations_degree i j) G
    (amplitudeData G φ H τ) (fun j => phase τ (φ j)) z
  fin_cases i <;> simpa using h
end ModulatedJets
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.ModulatedJets
open WeightedEstimates MixedExpression
public def amplitudeBudget (N m : ℕ) (B P : ℝ) : ℝ :=
  1 + B + ∑ r ∈ Finset.range (N + 1), jetConstant P m r
lemma amplitudeBudget_ge_one {N m : ℕ} {B P : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) :
    1 ≤ amplitudeBudget N m B P := by
  have hsum := Finset.sum_nonneg (s := Finset.range (N + 1))
    (fun r _ => jetConstant_nonneg hP m r)
  dsimp only [amplitudeBudget]
  linarith
lemma le_amplitudeBudget {N m : ℕ} {B P : ℝ} (hP : 0 ≤ P) :
    B ≤ amplitudeBudget N m B P := by
  have hsum := Finset.sum_nonneg (s := Finset.range (N + 1))
    (fun r _ => jetConstant_nonneg hP m r)
  dsimp only [amplitudeBudget]
  linarith
lemma jetConstant_le_amplitudeBudget {N m r : ℕ} {B P : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hr : r ≤ N) :
    jetConstant P m r ≤ amplitudeBudget N m B P := by
  have h := Finset.single_le_sum (fun a _ => jetConstant_nonneg hP m a)
    (show r ∈ Finset.range (N + 1) from Finset.mem_range.mpr (by omega))
  dsimp only [amplitudeBudget]
  linarith
theorem weighted_amplitudeData {U : Set Base} (hU : IsOpen U)
    {G : Base → Space} {φ : Fin 3 → Base → ℝ} {H : DirectionFields}
    (hG : ContDiff ℝ ∞ G) (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) {τ s B P : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (m N : ℕ) (hGb : WeightedBound U s (m + N) B (lowJet G))
    (hHb : ∀ j, WeightedBound U s (m + N) 1 (H j))
    (hφb : ∀ j v, WeightedBound U s (m + N) P (fun p => fderiv ℝ (φ j) p (coordinateVector v)))
    (i : Fin 4) (w : List (Fin 2)) (a : Fin 4) (hw : w.length ≤ N) :
    WeightedBound U s m (amplitudeBudget N m B P / τ ^ slotLoss i w)
      (amplitudeData G φ H τ i w a) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hj := weighted_actual_jet hU hG hs hB m w a (hGb.mono_order (by omega))
    have hc := weighted_complexify hU.uniqueDiffOn hs.le (by positivity)
      (jet_smooth hG w a).contDiffOn hj
    apply hc.mono_const
    calc
      B / s ^ (w.length - 2) ≤ B / τ ^ (w.length - 2) :=
        div_le_div_of_nonneg_left hB (pow_pos hτ _) (pow_le_pow_left₀ hτ.le hτs _)
      _ ≤ _ := div_le_div_of_nonneg_right (le_amplitudeBudget hP) (pow_nonneg hτ.le _)
  · have hcomp := (hHb j).component hU.uniqueDiffOn hs.le zero_le_one (hH j).contDiffOn a
    have hc := weighted_amplitudeJet hU hτ hs hτs zero_le_one hP
      (hφ j) (contDiff_pi.mp (hH j) a) (w.map coordinateVector)
      (fun v hv => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
        exact norm_coordinateVector_le v) m
      (hcomp.mono_order (by simp only [List.length_map]; omega))
      (fun v hv => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
        exact (hφb j v).mono_order (by simp only [List.length_map]; omega))
    simp only [List.length_map, mul_one] at hc
    apply hc.mono_const
    exact div_le_div_of_nonneg_right (jetConstant_le_amplitudeBudget hB hP hw)
      (pow_nonneg hτ.le _)
end ClosedSurfaceR4.JetPolynomial.ModulatedJets
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.ModulatedJets
open WeightedEstimates MixedExpression
public def phaseProduct (φ : Fin 3 → Base → ℝ) (τ : ℝ) (i : Fin 3) (p : Base) : ℂ :=
  phase τ (φ 0) p * (if 1 ≤ i then phase τ (φ 1) p else 1) *
    (if 2 ≤ i then phase τ (φ 2) p else 1)
lemma phaseProduct_ne_zero (φ : Fin 3 → Base → ℝ) (τ : ℝ) (i : Fin 3) (p : Base) :
    phaseProduct φ τ i p ≠ 0 := by
  have h (j : Fin 3) : phase τ (φ j) p ≠ 0 := Complex.exp_ne_zero _
  apply mul_ne_zero
  · exact mul_ne_zero (h 0) (by split_ifs; exact h 1; exact one_ne_zero)
  · split_ifs
    · exact h 2
    · exact one_ne_zero
public def conjugatedVariation (e : Expression) (G : Base → Space)
    (φ : Fin 3 → Base → ℝ) (H : DirectionFields) (τ : ℝ) (i : Fin 3) (z : Base × ℝ) : ℂ :=
  (phaseProduct φ τ i z.1)⁻¹ * (e.variations i).evalComplex G (oscillatoryData G φ H τ) z
lemma conjugatedVariation_eq (e : Expression) (G : Base → Space) {φ : Fin 3 → Base → ℝ}
    {H : DirectionFields} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (τ : ℝ) (i : Fin 3) (z : Base × ℝ) :
    conjugatedVariation e G φ H τ i z =
      (e.variations i).evalComplex G (amplitudeData G φ H τ) z := by
  rw [conjugatedVariation, variation_phase_factor e G hφ hH τ z i]
  change (phaseProduct φ τ i z.1)⁻¹ *
    (phaseProduct φ τ i z.1 * (e.variations i).evalComplex G (amplitudeData G φ H τ) z) = _
  rw [← mul_assoc, inv_mul_cancel₀ (phaseProduct_ne_zero φ τ i z.1), one_mul]
theorem compact_conjugated_variation_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ) (B P : ℝ) (hB : 1 ≤ B) (hP : 0 ≤ P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Fin 3 → Base → ℝ)
      (H : DirectionFields) (s τ : ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 →
      ContDiff ℝ ∞ G → (∀ j, ContDiff ℝ ∞ (φ j)) → (∀ j, ContDiff ℝ ∞ (H j)) →
      Set.MapsTo (lowJet G) U K →
      WeightedBound U s (m + e.order) B (lowJet G) →
      (∀ j, WeightedBound U s (m + e.order) 1 (H j)) →
      (∀ j v, WeightedBound U s (m + e.order) P
        (fun p => fderiv ℝ (φ j) p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3,
        WeightedBound U s m (D / τ ^ (e.loss + 6))
          (fun p => conjugatedVariation e G φ H τ i (p, t)) := by
  classical
  let A := amplitudeBudget e.order m B P
  have hA : 1 ≤ A := amplitudeBudget_ge_one (zero_le_one.trans hB) hP
  have hex := fun i : Fin 3 => compact_complex_mixed_bound hU hO hK hKO (e.variations i)
    (e.variations_smoothCoeffs hO he i) m A hA
  choose D hD hb using hex
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hD i), ?_⟩
  intro G φ H s τ hτ hs hτs hs1 hG hφ hH hGK hGb hHb hφb t ht i
  have hdata := weighted_amplitudeData hU hG hφ hH hτ hs hτs (zero_le_one.trans hB) hP
    m e.order hGb hHb hφb
  have h := hb i G (amplitudeData G φ H τ) s τ hs hτ (hτs.trans hs1) hG hGK
    ((hGb.mono_order (by omega)).mono_const (le_amplitudeBudget hP))
    (fun j w a => (amplitudeData_smooth hG hφ hH τ j w a).contDiffOn)
    (fun j w a hw => hdata j w a (hw.trans (e.variations_order i))) t ht
  have hbound : D i / τ ^ (e.variations i).loss ≤ (∑ j, D j) / τ ^ (e.loss + 6) := by
    calc
      _ ≤ D i / τ ^ (e.loss + 6) := div_le_div_of_nonneg_left (hD i) (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (e.variations_loss i))
      _ ≤ _ := div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)) (pow_nonneg hτ.le _)
  apply (h.mono_const hbound).congr
  intro p _
  exact conjugatedVariation_eq e G hφ hH τ i (p, t)
end ClosedSurfaceR4.JetPolynomial.ModulatedJets
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.ModulatedJets
open WeightedEstimates MixedExpression
lemma amplitudeDerivative_real_smul {Z : Base → ℂ} (hZ : ContDiff ℝ ∞ Z)
    (φ : Base → ℝ) (τ c : ℝ) (v : Base) :
    amplitudeDerivative τ φ v (fun p => c • Z p) =
      fun p => c • amplitudeDerivative τ φ v Z p := by
  funext p
  have hd := congrArg (fun L : Base →L[ℝ] ℂ => L v)
    (((hZ.differentiable (by simp) p).hasFDerivAt.const_smul c).fderiv)
  change fderiv ℝ (fun q => c • Z q) p v = c • fderiv ℝ Z p v at hd
  change fderiv ℝ (fun q => c • Z q) p v + _ = _
  rw [hd]
  simp only [amplitudeDerivative, Complex.real_smul]
  ring
lemma amplitudeJet_real_smul {φ : Base → ℝ} {Z : Base → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z) (τ c : ℝ) (w : List Base) :
    amplitudeJet τ φ w (fun p => c • Z p) = fun p => c • amplitudeJet τ φ w Z p := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [amplitudeJet, ih]
    exact amplitudeDerivative_real_smul (amplitudeJet_smooth hφ hZ τ w) φ τ c v
public def scaleDirections (H : DirectionFields) (c : Fin 3 → ℝ) : DirectionFields :=
  fun j p => c j • H j p
lemma scaleDirections_smooth {H : DirectionFields} (hH : ∀ j, ContDiff ℝ ∞ (H j))
    (c : Fin 3 → ℝ) : ∀ j, ContDiff ℝ ∞ (scaleDirections H c j) :=
  fun j => ContDiff.const_smul (c j) (hH j)
lemma amplitudeData_scale (G : Base → Space) {φ : Fin 3 → Base → ℝ}
    {H : DirectionFields} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (τ : ℝ) (c : Fin 3 → ℝ) :
    amplitudeData G φ (scaleDirections H c) τ =
      scaleJets (amplitudeData G φ H τ) (fun j _ => (c j : ℂ)) := by
  funext i w a p
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (scaleJets_base (amplitudeData G φ H τ) (fun j _ => (c j : ℂ)) w a p).symm
  · rw [scaleJets_succ]
    change amplitudeJet τ (φ j) (w.map coordinateVector) (fun q => c j • H j q a) p = _
    rw [amplitudeJet_real_smul (hφ j) (contDiff_pi.mp (hH j) a)]
    rfl
lemma conjugatedVariation_scale (e : Expression) (G : Base → Space)
    {φ : Fin 3 → Base → ℝ} {H : DirectionFields}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hH : ∀ j, ContDiff ℝ ∞ (H j))
    (τ : ℝ) (c : Fin 3 → ℝ) (i : Fin 3) (z : Base × ℝ) :
    conjugatedVariation e G φ (scaleDirections H c) τ i z =
      (c 0 * (if 1 ≤ i then c 1 else 1) * (if 2 ≤ i then c 2 else 1)) •
        conjugatedVariation e G φ H τ i z := by
  rw [conjugatedVariation_eq e G hφ (scaleDirections_smooth hH c),
    conjugatedVariation_eq e G hφ hH, amplitudeData_scale G hφ hH τ c]
  have h := evalComplex_scaleJets (fun j => e.variations_degree i j) G
    (amplitudeData G φ H τ) (fun j _ => (c j : ℂ)) z
  fin_cases i <;> simpa [Complex.real_smul] using h
lemma scaleDirections_inverse (H : DirectionFields) (C : Fin 3 → ℝ) (hC : ∀ j, C j ≠ 0) :
    scaleDirections (scaleDirections H (fun j => (C j)⁻¹)) C = H := by
  funext j p
  simp only [scaleDirections, smul_smul, mul_inv_cancel₀ (hC j), one_smul]
end ClosedSurfaceR4.JetPolynomial.ModulatedJets
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.ModulatedJets
open WeightedEstimates MixedExpression
theorem compact_conjugated_multilinear_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ) (B P : ℝ) (hB : 1 ≤ B) (hP : 0 ≤ P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Fin 3 → Base → ℝ)
      (H : DirectionFields) (s τ : ℝ) (C : Fin 3 → ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → (∀ j, 0 < C j) →
      ContDiff ℝ ∞ G → (∀ j, ContDiff ℝ ∞ (φ j)) → (∀ j, ContDiff ℝ ∞ (H j)) →
      Set.MapsTo (lowJet G) U K →
      WeightedBound U s (m + e.order) B (lowJet G) →
      (∀ j, WeightedBound U s (m + e.order) (C j) (H j)) →
      (∀ j v, WeightedBound U s (m + e.order) P
        (fun p => fderiv ℝ (φ j) p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3,
        WeightedBound U s m
          (D * (C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)) /
            τ ^ (e.loss + 6)) (fun p => conjugatedVariation e G φ H τ i (p, t)) := by
  obtain ⟨D, hD, hb⟩ := compact_conjugated_variation_bound hU hO hK hKO e he m B P hB hP
  refine ⟨D, hD, ?_⟩
  intro G φ H s τ C hτ hs hτs hs1 hC hG hφ hH hGK hGb hHb hφb t ht i
  let V := scaleDirections H (fun j => (C j)⁻¹)
  have hV := scaleDirections_smooth hH (fun j => (C j)⁻¹)
  have hunit : ∀ j, WeightedBound U s (m + e.order) 1 (V j) := by
    intro j
    have h := (hHb j).const_smul hU.uniqueDiffOn (hH j).contDiffOn (C j)⁻¹
    change WeightedBound U s (m + e.order) 1 (fun p => (C j)⁻¹ • H j p)
    simpa only [abs_of_pos (inv_pos.mpr (hC j)),
      inv_mul_cancel₀ (ne_of_gt (hC j))] using h
  have hbound := hb G φ V s τ hτ hs hτs hs1 hG hφ hV hGK hGb hunit hφb t ht i
  let W : ℝ := C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)
  have hW : 0 < W := by
    have h₀ := hC 0
    have h₁ := hC 1
    have h₂ := hC 2
    dsimp only [W]
    split_ifs <;> positivity
  have heq : (fun p => conjugatedVariation e G φ H τ i (p, t)) =
      (fun p => W • conjugatedVariation e G φ V τ i (p, t)) := by
    funext p
    have h := conjugatedVariation_scale e G hφ hV τ C i (p, t)
    rw [scaleDirections_inverse H C (fun j => ne_of_gt (hC j))] at h
    exact h
  rw [heq]
  have hsmooth : ContDiffOn ℝ ∞ (fun p => conjugatedVariation e G φ V τ i (p, t)) U := by
    have h := evalComplex_parameter_smooth hG (fun p hp => hKO (hGK hp))
      (fun j w a => (amplitudeData_smooth hG hφ hV τ j w a).contDiffOn)
      (e := e.variations i) (e.variations_smoothCoeffs hO he i) t
    convert h using 1
    funext p
    exact conjugatedVariation_eq e G hφ hV τ i (p, t)
  have h := hbound.const_smul hU.uniqueDiffOn hsmooth W
  convert h using 1
  rw [abs_of_pos hW]
  ring
end ClosedSurfaceR4.JetPolynomial.ModulatedJets
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates MixedExpression ModulatedJets
variable {n : ℕ}
public def order (P : Fin n → Expression) : ℕ := Finset.univ.sup (fun l => (P l).order)
public def loss (P : Fin n → Expression) : ℕ := Finset.univ.sup (fun l => (P l).loss + 6)
public def conjugated (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : Fin 3 → Base → ℝ) (H : DirectionFields) (τ : ℝ) (i : Fin 3) (z : Base × ℝ) : ℂ :=
  ∑ l, ε ^ (l.val + 1) • conjugatedVariation (P l) G φ H τ i z
lemma conjugatedVariation_smooth {U : Set Base} {O : Set LowJet} {e : Expression}
    (he : e.SmoothCoeffs O) {G : Base → Space} {φ : Fin 3 → Base → ℝ} {H : DirectionFields}
    (hG : ContDiff ℝ ∞ G) (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (hO : IsOpen O)
    (hQ : Set.MapsTo (lowJet G) U O) (τ : ℝ) (i : Fin 3) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun p => conjugatedVariation e G φ H τ i (p, t)) U := by
  have h := evalComplex_parameter_smooth hG hQ
    (fun j w a => (amplitudeData_smooth hG hφ hH τ j w a).contDiffOn)
    (e := e.variations i) (e.variations_smoothCoeffs hO he i) t
  convert h using 1
  funext p
  exact conjugatedVariation_eq e G hφ hH τ i (p, t)
theorem compact_conjugated_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B Q : ℝ) (hB : 1 ≤ B) (hQ : 0 ≤ Q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Fin 3 → Base → ℝ)
      (H : DirectionFields) (s τ ε : ℝ) (C : Fin 3 → ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → (∀ j, 0 < C j) →
      ContDiff ℝ ∞ G → (∀ j, ContDiff ℝ ∞ (φ j)) → (∀ j, ContDiff ℝ ∞ (H j)) →
      Set.MapsTo (lowJet G) U K → WeightedBound U s (m + order P) B (lowJet G) →
      (∀ j, WeightedBound U s (m + order P) (C j) (H j)) →
      (∀ j v, WeightedBound U s (m + order P) Q
        (fun p => fderiv ℝ (φ j) p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3,
        WeightedBound U s m
          (D * ε * (C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)) /
            τ ^ loss P) (fun p => conjugated P ε G φ H τ i (p, t)) := by
  classical
  have hex := fun l => compact_conjugated_multilinear_bound hU hO hK hKO (P l) (hP l) m B Q hB hQ
  choose D hD hb using hex
  refine ⟨∑ l, D l, Finset.sum_nonneg (fun l _ => hD l), ?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGK hGb hHb hφb t ht i
  let W := C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)
  have hW : 0 ≤ W := by
    have h₀ := (hC 0).le
    have h₁ := (hC 1).le
    have h₂ := (hC 2).le
    dsimp only [W]
    split_ifs <;> positivity
  have hval (l : Fin n) : WeightedBound U s m (D l * ε * W / τ ^ loss P)
      (fun p => ε ^ (l.val + 1) • conjugatedVariation (P l) G φ H τ i (p, t)) := by
    have hl : (P l).order ≤ order P := Finset.le_sup (f := fun k => (P k).order) (Finset.mem_univ l)
    have hh := hb l G φ H s τ C hτ hs hτs hs1 hC hG hφ hH hGK
      (hGb.mono_order (Nat.add_le_add_left hl m))
      (fun j => (hHb j).mono_order (Nat.add_le_add_left hl m))
      (fun j v => (hφb j v).mono_order (Nat.add_le_add_left hl m)) t ht i
    have hsmooth := conjugatedVariation_smooth (hP l) hG hφ hH hO
      (fun p hp => hKO (hGK hp)) τ i t
    have hh' : WeightedBound U s m (D l * W / τ ^ loss P)
        (fun p => conjugatedVariation (P l) G φ H τ i (p, t)) :=
      hh.mono_const (div_le_div_of_nonneg_left (mul_nonneg (hD l) hW) (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
          (Finset.le_sup (f := fun k => (P k).loss + 6) (Finset.mem_univ l))))
    have hscaled := hh'.const_smul hU.uniqueDiffOn hsmooth (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have heps : ε ^ (l.val + 1) ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1 ≤ l.val + 1 by omega)
    calc
      _ ≤ ε * (D l * W / τ ^ loss P) :=
        mul_le_mul_of_nonneg_right heps
          (div_nonneg (mul_nonneg (hD l) hW) (pow_nonneg hτ.le _))
      _ = _ := by ring
  have hsum := WeightedBound.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l => D l * ε * W / τ ^ loss P)
    (fun l p => ε ^ (l.val + 1) • conjugatedVariation (P l) G φ H τ i (p, t))
    (fun l _ => (conjugatedVariation_smooth (hP l) hG hφ hH hO
      (fun p hp => hKO (hGK hp)) τ i t).const_smul _) (fun l _ => hval l)
  simpa only [conjugated, ← Finset.sum_div, ← Finset.sum_mul, W] using hsum
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℂ ℝ F]
public def multiplierLM (K : Compacts Base) (a : Base → ℂ) (ha : ContDiff ℝ ∞ a) :
    SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := F) K where
  toFun H := ⟨fun p => a p • H p, ha.smul H.contDiff, fun p hp => by
    change a p • H p = 0
    simp only [H.zero_on_compl hp, Pi.zero_apply, smul_zero]⟩
  map_add' H J := by
    apply DFunLike.ext
    intro p
    exact smul_add (a p) (H p) (J p)
  map_smul' c H := by
    apply DFunLike.ext
    intro p
    exact smul_comm (a p) c (H p)
lemma multiplierLM_apply (K : Compacts Base) (a : Base → ℂ) (ha : ContDiff ℝ ∞ a)
    (H : SupportedField (F := F) K) (p : Base) : multiplierLM K a ha H p = a p • H p := rfl
namespace ModulatedJets
lemma phase_neg_inv (τ : ℝ) (φ : Base → ℝ) (p : Base) :
    phase τ (fun q => -φ q) p = (phase τ φ p)⁻¹ := by
  simp only [phase, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
public def phaseLM (K : Compacts Base) {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) :
    SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := F) K :=
  multiplierLM K (phase τ φ) (phase_smooth hφ τ)
public def inversePhaseLM (K : Compacts Base) {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) :
    SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := F) K :=
  phaseLM K hφ.neg τ
lemma inversePhaseLM_phaseLM (K : Compacts Base) {φ : Base → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) (H : SupportedField (F := F) K) :
    inversePhaseLM K hφ τ (phaseLM K hφ τ H) = H := by
  apply DFunLike.ext
  intro p
  change phase τ (fun q => -φ q) p • (phase τ φ p • H p) = H p
  have hp : phase τ φ p ≠ 0 := Complex.exp_ne_zero _
  rw [phase_neg_inv, smul_smul, inv_mul_cancel₀ hp, one_smul]
end ModulatedJets
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
lemma variationLowJet_add {H K : Base → Space}
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) (p : Base) :
    variationLowJet (fun q => H q + K q) p = variationLowJet H p + variationLowJet K p := by
  funext i
  cases i with
  | inl i => simp [variationLowJet]
  | inr i => exact jet_add hH hK (lowWord i.1) i.2 p
lemma variationLowJet_smul {H : Base → Space} (hH : ContDiff ℝ ∞ H)
    (c : ℝ) (p : Base) :
    variationLowJet (fun q => c • H q) p = c • variationLowJet H p := by
  funext i
  cases i with
  | inl i => simp [variationLowJet]
  | inr i => exact jet_smul hH c (lowWord i.1) i.2 p
namespace Expression
lemma variation_add (e : Expression) (G : Base → Space) {H K : Base → Space}
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) (z : Base × ℝ) :
    e.variation G (fun q => H q + K q) z = e.variation G H z + e.variation G K z := by
  induction e with
  | coeff c =>
    simp only [variation, variationLowJet_add hH hK]
    have hp : (variationLowJet H z.1 + variationLowJet K z.1, (0 : ℝ)) =
        (variationLowJet H z.1, 0) + (variationLowJet K z.1, 0) := by simp
    rw [hp, map_add]
  | atom w a e ih =>
    simp only [variation, jet_add hH hK, ih]
    ring
  | add e f ihe ihf =>
    simp only [variation, ihe, ihf]
    ring
lemma variation_smul (e : Expression) (G : Base → Space) {H : Base → Space}
    (hH : ContDiff ℝ ∞ H) (c : ℝ) (z : Base × ℝ) :
    e.variation G (fun q => c • H q) z = c * e.variation G H z := by
  induction e with
  | coeff d =>
    simp only [variation, variationLowJet_smul hH]
    have hp : (c • variationLowJet H z.1, (0 : ℝ)) = c • (variationLowJet H z.1, (0 : ℝ)) := by simp
    rw [hp, map_smul]
    rfl
  | atom w a e ih =>
    simp only [variation, jet_smul hH, ih]
    ring
  | add e f ihe ihf =>
    simp only [variation, ihe, ihf]
    ring
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma tsupport_iteratedDirectional {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w : List A) (f : A → E) :
    tsupport (iteratedDirectional w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons v w ih => exact (tsupport_fderiv_apply_subset ℝ v).trans ih
lemma tsupport_jet (H : Base → Space) (w : List (Fin 2)) (a : Fin 4) :
    tsupport (jet H w a) ⊆ tsupport H :=
  (tsupport_iteratedDirectional (w.map coordinateVector) (fun p => H p a)).trans
    (tsupport_comp_subset (g := fun v : Space => v a) rfl H)
lemma variationLowJet_zero_of_notMem {H : Base → Space} {p : Base} (hp : p ∉ tsupport H) :
    variationLowJet H p = 0 := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change jet H (lowWord i.1) i.2 p = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_jet H (lowWord i.1) i.2 h))
namespace Expression
lemma variation_zero_of_notMem (e : Expression) (G : Base → Space) {H : Base → Space}
    {p : Base} (hp : p ∉ tsupport H) (t : ℝ) : e.variation G H (p, t) = 0 := by
  induction e with
  | coeff c =>
    simp only [variation, variationLowJet_zero_of_notMem hp]
    change fderiv ℝ c (lowJet G p, t) (0 : LowJet × ℝ) = 0
    exact map_zero _
  | atom w a e ih =>
    have hj : jet H w a p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_jet H w a h))
    simp only [variation, hj, ih, zero_mul, mul_zero, add_zero]
  | add e f ihe ihf => simp only [variation, ihe, ihf, add_zero]
lemma tsupport_variation (e : Expression) (G H : Base → Space) (t : ℝ) :
    tsupport (fun p => e.variation G H (p, t)) ⊆ tsupport H := by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra h
  exact hp (e.variation_zero_of_notMem G h t)
theorem variation_smooth_global {O : Set LowJet} (hO : IsOpen O) {U K : Set Base}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {e : Expression}
    (he : e.SmoothCoeffs O) {G H : Base → Space}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hQ : Set.MapsTo (lowJet G) U O) (hHsupp : tsupport H ⊆ K) (t : ℝ) :
    ContDiff ℝ ∞ (fun p => e.variation G H (p, t)) := by
  have hlocal := (variation_smooth hO hG hH hQ he).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => ⟨hp, Set.mem_univ t⟩)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ U
  · exact (hlocal p hp).contDiffAt (hU.mem_nhds hp)
  · have hpk : p ∉ K := fun hk => hp (hKU hk)
    have heq : (fun q => e.variation G H (q, t)) =ᶠ[nhds p] (fun _ => 0) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hpk] with q hq
      exact e.variation_zero_of_notMem G (fun hs => hq (hHsupp hs)) t
    exact contDiffAt_const.congr_of_eventuallyEq heq
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Expression
open WeightedEstimates
variable {O : Set LowJet} {U : Set Base} {G : Base → Space} {e : Expression}
public def variationLM (hO : IsOpen O) (hU : IsOpen U) (he : e.SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (t : ℝ) :
    SupportedField (F := Space) K →ₗ[ℝ] SupportedField (F := ℝ) K where
  toFun H := ContDiffMapSupportedIn.of_support_subset
    (e.variation_smooth_global hO hU K.isCompact.isClosed hKU he hG H.contDiff hQ H.tsupport_subset t)
    (subset_closure.trans ((e.tsupport_variation G H t).trans H.tsupport_subset))
  map_add' H J := by
    apply DFunLike.ext
    intro p
    exact e.variation_add G H.contDiff J.contDiff (p, t)
  map_smul' c H := by
    apply DFunLike.ext
    intro p
    exact e.variation_smul G H.contDiff c (p, t)
lemma variationLM_apply (hO : IsOpen O) (hU : IsOpen U) (he : e.SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (t : ℝ)
    (H : SupportedField (F := Space) K) (p : Base) :
    variationLM hO hU he hG hQ K hKU t H p = e.variation G H (p, t) := rfl
theorem variationLM_bound {Q : Set LowJet} (hO : IsOpen O) (hU : IsOpen U)
    (hQcompact : IsCompact Q) (hQO : Q ⊆ O) (he : e.SmoothCoeffs O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      WeightedBound U s (m + e.order) B (lowJet G) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H : SupportedField (F := Space) K,
        supportedWeightedSeminorm K s m
          (variationLM hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU t H) ≤
        D / (s : ℝ) ^ (e.loss + e.order) * supportedWeightedSeminorm K s (m + e.order) H := by
  obtain ⟨D, hD, hd⟩ := e.compact_variation_bound hU hO hQcompact hQO he m B hB
  refine ⟨D, hD, ?_⟩
  intro G hG hGQ s hs hs1 hGb t ht H
  let C := supportedWeightedSeminorm K s (m + e.order) H
  have hC : 0 ≤ C := apply_nonneg _ _
  have hHb := (weightedBound_of_supportedSeminorm s (m + e.order) H).restrict_open hU
  have hv := hd G H s C hs hs1 hC hG H.contDiff hGQ hGb hHb t ht
  have hglobal := hv.extend_support hU
    ((e.tsupport_variation G H t).trans (H.tsupport_subset.trans hKU)) (by positivity)
  have hresult := supportedSeminorm_le_of_weightedBound hs
    (show 0 ≤ D * C / (s : ℝ) ^ (e.loss + e.order) by positivity)
    (variationLM hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU t H) hglobal
  convert hresult using 1
  dsimp only [C]
  ring
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma directional_clm {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : A → E} (hf : ContDiff ℝ ∞ f) (w : List A) :
    iteratedDirectional w (L ∘ f) = L ∘ iteratedDirectional w f := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    rw [iteratedDirectional, ih]
    funext p
    have hs := contDiffOn_univ.mp (contDiffOn_iteratedDirectional isOpen_univ hf.contDiffOn w)
    exact congrArg (fun T : A →L[ℝ] F => T v)
      ((L.hasFDerivAt.comp p (hs.differentiable (by simp) p).hasFDerivAt).fderiv)
public def complexJet (H : Base → Fin 4 → ℂ) (w : List (Fin 2)) (a : Fin 4) : Base → ℂ :=
  iteratedDirectional (w.map coordinateVector) (fun p => H p a)
public def realField (H : Base → Fin 4 → ℂ) : Base → Space := fun p a => (H p a).re
public def imagField (H : Base → Fin 4 → ℂ) : Base → Space := fun p a => (H p a).im
lemma realField_smooth {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (realField H) := by
  apply contDiff_pi.mpr
  intro a
  exact Complex.reCLM.contDiff.comp (contDiff_pi.mp hH a)
lemma imagField_smooth {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (imagField H) := by
  apply contDiff_pi.mpr
  intro a
  exact Complex.imCLM.contDiff.comp (contDiff_pi.mp hH a)
lemma complexJet_re {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H)
    (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    (complexJet H w a p).re = jet (realField H) w a p := by
  exact (congrFun (directional_clm Complex.reCLM (contDiff_pi.mp hH a)
    (w.map coordinateVector)) p).symm
lemma complexJet_im {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H)
    (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    (complexJet H w a p).im = jet (imagField H) w a p := by
  exact (congrFun (directional_clm Complex.imCLM (contDiff_pi.mp hH a)
    (w.map coordinateVector)) p).symm
lemma complexJet_decompose {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H)
    (w : List (Fin 2)) (a : Fin 4) (p : Base) :
    complexJet H w a p = (jet (realField H) w a p : ℂ) +
      Complex.I * (jet (imagField H) w a p : ℂ) := by
  rw [← complexJet_re hH, ← complexJet_im hH]
  exact Complex.ext (by simp) (by simp)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
public def complexDirectionData (G : Base → Space) (H : Base → Fin 4 → ℂ) : JetData :=
  Fin.cases (fun w a p => (jet G w a p : ℂ))
    (fun j w a p => if j = 0 then complexJet H w a p else 0)
lemma evalComplex_sumList {ι : Type*} (l : List ι) (f : ι → MixedExpression)
    (G : Base → Space) (J : JetData) (z : Base × ℝ) :
    (sumList l f).evalComplex G J z = (l.map (fun i => (f i).evalComplex G J z)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [sumList, evalComplex, List.map_cons, List.sum_cons, ih]
lemma evalComplex_ofExpression (e : Expression) (G : Base → Space)
    (H : Base → Fin 4 → ℂ) (z : Base × ℝ) :
    (ofExpression e).evalComplex G (complexDirectionData G H) z = (e.eval G z : ℂ) := by
  induction e with
  | coeff c => rfl
  | atom w a e ih => simp only [ofExpression, evalComplex, complexDirectionData, Fin.cases_zero,
      ih, Expression.eval, Complex.ofReal_mul]
  | add e f ihe ihf => simp only [ofExpression, evalComplex, ihe, ihf, Expression.eval, Complex.ofReal_add]
lemma complex_coefficient_variation (c : LowJet × ℝ → ℝ) (G : Base → Space)
    (H : Base → Fin 4 → ℂ) (z : Base × ℝ) :
    ((coeff c).differentiate 0).evalComplex G (complexDirectionData G H) z =
      ∑ i : Fin 7 × Fin 4, complexJet H (lowWord i.1) i.2 z.1 *
        (coefficientDerivative c i (lowJet G z.1, z.2) : ℂ) := by
  simp only [differentiate, evalComplex_sumList, evalComplex, complexDirectionData,
    Fin.cases_succ, ↓reduceIte]
  exact Finset.sum_map_toList _ _
private lemma complex_sum_decompose {ι : Type*} [Fintype ι] (a b d : ι → ℝ) :
    (∑ i, ((a i : ℂ) + Complex.I * (b i : ℂ)) * (d i : ℂ)) =
      (∑ i, a i * d i : ℝ) + Complex.I * (∑ i, b i * d i : ℝ) := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
theorem complex_first_variation (e : Expression) (G : Base → Space)
    {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (z : Base × ℝ) :
    ((ofExpression e).differentiate 0).evalComplex G (complexDirectionData G H) z =
      (e.variation G (realField H) z : ℂ) +
        Complex.I * (e.variation G (imagField H) z : ℂ) := by
  induction e with
  | coeff c =>
    rw [ofExpression, complex_coefficient_variation]
    simp_rw [complexJet_decompose hH]
    rw [complex_sum_decompose]
    rw [Expression.variation, Expression.variation,
      coefficient_variation_sum, coefficient_variation_sum]
    rfl
  | atom w a e ih =>
    simp only [ofExpression, differentiate, ↓reduceIte, evalComplex,
      complexDirectionData, Fin.cases_zero, Fin.cases_succ, evalComplex_ofExpression, ih,
      Expression.variation]
    rw [complexJet_decompose hH]
    push_cast
    ring
  | add e f ihe ihf =>
    simp only [ofExpression, differentiate, evalComplex, ihe, ihf, Expression.variation,
      Complex.ofReal_add]
    ring
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
public def realFieldCLM : (Fin 4 → ℂ) →L[ℝ] Space :=
  ContinuousLinearMap.pi fun a => Complex.reCLM.comp (ContinuousLinearMap.proj a)
public def imagFieldCLM : (Fin 4 → ℂ) →L[ℝ] Space :=
  ContinuousLinearMap.pi fun a => Complex.imCLM.comp (ContinuousLinearMap.proj a)
namespace Expression
public def complexVariationLM {O : Set LowJet} {U : Set Base} {G : Base → Space} {e : Expression}
    (hO : IsOpen O) (hU : IsOpen U) (he : e.SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (t : ℝ) :
    SupportedField (F := Fin 4 → ℂ) K →ₗ[ℝ] SupportedField (F := ℂ) K :=
  let R := variationLM hO hU he hG hQ K hKU t
  (ContDiffMapSupportedIn.postcompLM Complex.ofRealCLM).comp
      (R.comp (ContDiffMapSupportedIn.postcompLM realFieldCLM)) +
    (ContDiffMapSupportedIn.postcompLM (Complex.I • Complex.ofRealCLM)).comp
      (R.comp (ContDiffMapSupportedIn.postcompLM imagFieldCLM))
lemma complexVariationLM_apply {O : Set LowJet} {U : Set Base} {G : Base → Space} {e : Expression}
    (hO : IsOpen O) (hU : IsOpen U) (he : e.SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (t : ℝ)
    (H : SupportedField (F := Fin 4 → ℂ) K) (p : Base) :
    complexVariationLM hO hU he hG hQ K hKU t H p =
      ((ofExpression e).differentiate 0).evalComplex G (complexDirectionData G H) (p, t) := by
  change (e.variation G (realField H) (p, t) : ℂ) +
    Complex.I * (e.variation G (imagField H) (p, t) : ℂ) = _
  exact (complex_first_variation e G H.contDiff (p, t)).symm
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression ModulatedJets
lemma iteratedDirectional_zero {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : List A) :
    iteratedDirectional w (fun _ : A => (0 : F)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons v w ih => simp [iteratedDirectional, ih]
public def singlePhase (φ : Base → ℝ) : Fin 3 → Base → ℝ := ![φ, 0, 0]
public def singleDirection (H : Base → Fin 4 → ℂ) : DirectionFields := ![H, 0, 0]
lemma singlePhase_smooth {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ i, ContDiff ℝ ∞ (singlePhase φ i) := by
  intro i
  fin_cases i
  · exact hφ
  · exact contDiff_const
  · exact contDiff_const
lemma singleDirection_smooth {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) :
    ∀ i, ContDiff ℝ ∞ (singleDirection H i) := by
  intro i
  fin_cases i
  · exact hH
  · exact contDiff_const
  · exact contDiff_const
lemma single_oscillatoryData (G : Base → Space) (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) (τ : ℝ) :
    oscillatoryData G (singlePhase φ) (singleDirection H) τ =
      complexDirectionData G (fun p => phase τ φ p • H p) := by
  funext i w a p
  fin_cases i
  · rfl
  · rfl
  · change iteratedDirectional (w.map coordinateVector)
      (fun q => phase τ (fun _ => 0) q * (0 : ℂ)) p = 0
    simp only [mul_zero, iteratedDirectional_zero]
  · change iteratedDirectional (w.map coordinateVector)
      (fun q => phase τ (fun _ => 0) q * (0 : ℂ)) p = 0
    simp only [mul_zero, iteratedDirectional_zero]
namespace Expression
public def conjugatedVariationLM {O : Set LowJet} {U : Set Base} {G : Base → Space} {e : Expression}
    (hO : IsOpen O) (hU : IsOpen U) (he : e.SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {φ : Base → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (τ t : ℝ) :
    SupportedField (F := Fin 4 → ℂ) K →ₗ[ℝ] SupportedField (F := ℂ) K :=
  (inversePhaseLM K hφ τ).comp
    ((complexVariationLM hO hU he hG hQ K hKU t).comp (phaseLM K hφ τ))
lemma conjugatedVariationLM_apply {O : Set LowJet} {U : Set Base} {G : Base → Space} {e : Expression}
    (hO : IsOpen O) (hU : IsOpen U) (he : e.SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {φ : Base → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (τ t : ℝ) (H : SupportedField (F := Fin 4 → ℂ) K) (p : Base) :
    conjugatedVariationLM hO hU he hG hQ K hKU hφ τ t H p =
      conjugatedVariation e G (singlePhase φ) (singleDirection H) τ 0 (p, t) := by
  change phase τ (fun q => -φ q) p *
    complexVariationLM hO hU he hG hQ K hKU t (phaseLM K hφ τ H) p = _
  rw [complexVariationLM_apply, phase_neg_inv]
  change (phase τ φ p)⁻¹ * ((ofExpression e).differentiate 0).evalComplex G
    (complexDirectionData G (fun q => phase τ φ q • H q)) (p, t) = _
  rw [← single_oscillatoryData]
  simp only [conjugatedVariation, phaseProduct, singlePhase, Matrix.cons_val_zero]
  simp only [show ¬ (1 : Fin 3) ≤ 0 by decide, show ¬ (2 : Fin 3) ≤ 0 by decide,
    ↓reduceIte, mul_one]
  rfl
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates MixedExpression ModulatedJets
lemma supportedField_eq_zero_of_seminorm_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Compacts Base} (s : ℝ≥0) (m : ℕ)
    {f : SupportedField (F := F) K} (hf : supportedWeightedSeminorm K s m f = 0) : f = 0 := by
  apply DFunLike.ext
  intro p
  have h := (weightedBound_of_supportedSeminorm s m f).norm_le (Set.mem_univ p)
  rw [hf] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
namespace Expression
theorem conjugatedVariationLM_bound {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQcompact : IsCompact Q) (hQO : Q ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (m : ℕ) (B P : ℝ) (hB : 1 ≤ B) (hP : 0 ≤ P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0) (τ : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      WeightedBound U s (m + e.order) B (lowJet G) →
      (∀ v, WeightedBound U s (m + e.order) P
        (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H : SupportedField (F := Fin 4 → ℂ) K,
        supportedWeightedSeminorm K s m
          (conjugatedVariationLM hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ t H) ≤
        D / τ ^ (e.loss + 6) * supportedWeightedSeminorm K s (m + e.order) H := by
  obtain ⟨D, hD, hd⟩ := compact_conjugated_multilinear_bound hU hO hQcompact hQO e he m B P hB hP
  refine ⟨D, hD, ?_⟩
  intro G φ hG hφ hGQ s τ hτ hs hτs hs1 hGb hφb t ht H
  let C := supportedWeightedSeminorm K s (m + e.order) H
  have hC : 0 ≤ C := apply_nonneg _ _
  by_cases hC0 : C = 0
  · have hH0 : H = 0 := supportedField_eq_zero_of_seminorm_eq_zero s (m + e.order) hC0
    simp only [hH0, map_zero, mul_zero, le_refl]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hCs : ∀ j : Fin 3, 0 < (![C, 1, 1] j) := by
      intro j
      fin_cases j <;> simp [hCpos]
    have hHb : ∀ j, WeightedBound U s (m + e.order) (![C, 1, 1] j) (singleDirection H j) := by
      intro j
      fin_cases j
      · exact (weightedBound_of_supportedSeminorm s (m + e.order) H).restrict_open hU
      · exact (weightedBound_zero U s (m + e.order)).mono_const zero_le_one
      · exact (weightedBound_zero U s (m + e.order)).mono_const zero_le_one
    have hΦb : ∀ j v, WeightedBound U s (m + e.order) P
        (fun p => fderiv ℝ (singlePhase φ j) p (coordinateVector v)) := by
      intro j v
      fin_cases j
      · exact hφb v
      · change WeightedBound U s (m + e.order) P
          (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
        simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
          (weightedBound_zero U s (m + e.order) (F := ℝ)).mono_const hP
      · change WeightedBound U s (m + e.order) P
          (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
        simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
          (weightedBound_zero U s (m + e.order) (F := ℝ)).mono_const hP
    have hv := hd G (singlePhase φ) (singleDirection H) s τ ![C, 1, 1]
      hτ hs hτs hs1 hCs hG (singlePhase_smooth hφ) (singleDirection_smooth H.contDiff)
      hGQ hGb hHb hΦb t ht 0
    have hl : WeightedBound U s m (D * C / τ ^ (e.loss + 6))
        (conjugatedVariationLM hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ t H) := by
      apply (show WeightedBound U s m (D * C / τ ^ (e.loss + 6))
        (fun p => conjugatedVariation e G (singlePhase φ) (singleDirection H) τ 0 (p, t)) by
          simpa using hv).congr
      intro p _
      exact conjugatedVariationLM_apply hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ t H p
    have hg := hl.extend_support hU
      ((conjugatedVariationLM hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ t H).tsupport_subset.trans hKU)
      (by positivity)
    have hn := supportedSeminorm_le_of_weightedBound hs (show 0 ≤ D * C / τ ^ (e.loss + 6) by positivity)
      (conjugatedVariationLM hO hU he hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ t H) hg
    convert hn using 1
    dsimp only [C]
    ring
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates ModulatedJets
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
public def conjugatedLM (hO : IsOpen O) (hU : IsOpen U) (P : Fin n → Expression)
    (hP : ∀ l, (P l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε t : ℝ) :
    SupportedField (F := Fin 4 → ℂ) K →ₗ[ℝ] SupportedField (F := ℂ) K :=
  ∑ l, ε ^ (l.val + 1) •
    (P l).conjugatedVariationLM hO hU (hP l) hG hQ K hKU hφ τ t
lemma conjugatedLM_apply (hO : IsOpen O) (hU : IsOpen U) (P : Fin n → Expression)
    (hP : ∀ l, (P l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε t : ℝ)
    (H : SupportedField (F := Fin 4 → ℂ) K) (p : Base) :
    conjugatedLM hO hU P hP hG hQ K hKU hφ τ ε t H p =
      conjugated P ε G (singlePhase φ) (singleDirection H) τ 0 (p, t) := by
  simp only [conjugatedLM, LinearMap.sum_apply, LinearMap.smul_apply]
  have hsum := congrArg (fun f : Base → ℂ => f p)
    (map_sum (FunLike.coeAddMonoidHom (SupportedField (F := ℂ) K) Base ℂ)
      (fun l : Fin n => ε ^ (l.val + 1) •
        (P l).conjugatedVariationLM hO hU (hP l) hG hQ K hKU hφ τ t H) Finset.univ)
  simp only [FunLike.coeAddMonoidHom_apply, Finset.sum_apply] at hsum
  rw [hsum]
  simp only [smul_apply, Expression.conjugatedVariationLM_apply, conjugated]
theorem conjugatedLM_bound {Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQcompact : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (m : ℕ) (B R : ℝ) (hB : 1 ≤ B) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0) (τ ε : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      WeightedBound U s (m + order P) B (lowJet G) →
      (∀ v, WeightedBound U s (m + order P) R
        (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H : SupportedField (F := Fin 4 → ℂ) K,
        supportedWeightedSeminorm K s m
          (conjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H) ≤
        D * ε / τ ^ loss P * supportedWeightedSeminorm K s (m + order P) H := by
  obtain ⟨D, hD, hd⟩ := compact_conjugated_bound hU hO hQcompact hQO P hP m B R hB hR
  refine ⟨D, hD, ?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb t ht H
  let C := supportedWeightedSeminorm K s (m + order P) H
  have hC : 0 ≤ C := apply_nonneg _ _
  by_cases hC0 : C = 0
  · have hH0 : H = 0 := supportedField_eq_zero_of_seminorm_eq_zero s (m + order P) hC0
    simp only [hH0, map_zero, mul_zero, le_refl]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hCs : ∀ j : Fin 3, 0 < (![C, 1, 1] j) := by
      intro j
      fin_cases j <;> simp [hCpos]
    have hHb : ∀ j, WeightedBound U s (m + order P) (![C, 1, 1] j) (singleDirection H j) := by
      intro j
      fin_cases j
      · exact (weightedBound_of_supportedSeminorm s (m + order P) H).restrict_open hU
      · exact (weightedBound_zero U s (m + order P)).mono_const zero_le_one
      · exact (weightedBound_zero U s (m + order P)).mono_const zero_le_one
    have hΦb : ∀ j v, WeightedBound U s (m + order P) R
        (fun p => fderiv ℝ (singlePhase φ j) p (coordinateVector v)) := by
      intro j v
      fin_cases j
      · exact hφb v
      · change WeightedBound U s (m + order P) R
          (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
        simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
          (weightedBound_zero U s (m + order P) (F := ℝ)).mono_const hR
      · change WeightedBound U s (m + order P) R
          (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
        simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
          (weightedBound_zero U s (m + order P) (F := ℝ)).mono_const hR
    have hv := hd G (singlePhase φ) (singleDirection H) s τ ε ![C, 1, 1]
      hτ hs hτs hs1 hε hε1 hCs hG (singlePhase_smooth hφ) (singleDirection_smooth H.contDiff)
      hGQ hGb hHb hΦb t ht 0
    have hl : WeightedBound U s m (D * ε * C / τ ^ loss P)
        (conjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H) := by
      apply (show WeightedBound U s m (D * ε * C / τ ^ loss P)
        (fun p => conjugated P ε G (singlePhase φ) (singleDirection H) τ 0 (p, t)) by
          simpa using hv).congr
      intro p _
      exact conjugatedLM_apply hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H p
    have hg := hl.extend_support hU
      ((conjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H).tsupport_subset.trans hKU)
      (by positivity)
    have hn := supportedSeminorm_le_of_weightedBound hs
      (show 0 ≤ D * ε * C / τ ^ loss P by positivity)
      (conjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H) hg
    convert hn using 1
    dsimp only [C]
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
public def tensorOrder (P : Fin 3 → Fin n → Expression) : ℕ := Finset.univ.sup (fun i => order (P i))
public def tensorLoss (P : Fin 3 → Fin n → Expression) : ℕ := Finset.univ.sup (fun i => loss (P i))
public def tensorConjugatedLM (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ i l, (P i l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε t : ℝ) :
    SupportedField (F := Fin 4 → ℂ) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K :=
  tupleSupportedLM K (fun i => conjugatedLM hO hU (P i) (hP i) hG hQ K hKU hφ τ ε t)
theorem tensorConjugatedLM_bound {Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQcompact : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ i l, (P i l).SmoothCoeffs O) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (m : ℕ) (B R : ℝ) (hB : 1 ≤ B) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Base → Space) (φ : Base → ℝ)
      (hG : ContDiff ℝ ∞ G) (hφ : ContDiff ℝ ∞ φ)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0) (τ ε : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      (∀ v, WeightedBound U s (m + tensorOrder P) R
        (fun p => fderiv ℝ φ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H : SupportedField (F := Fin 4 → ℂ) K,
        supportedWeightedSeminorm K s m
          (tensorConjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H) ≤
        D * ε / τ ^ tensorLoss P * supportedWeightedSeminorm K s (m + tensorOrder P) H := by
  classical
  have hex := fun i => conjugatedLM_bound hU hO hQcompact hQO (P i) (hP i) K hKU m B R hB hR
  choose D hD hd using hex
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hD i), ?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb t ht H
  have hiOrder (i : Fin 3) : order (P i) ≤ tensorOrder P :=
    Finset.le_sup (f := fun j => order (P j)) (Finset.mem_univ i)
  have hiLoss (i : Fin 3) : loss (P i) ≤ tensorLoss P :=
    Finset.le_sup (f := fun j => loss (P j)) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, supportedWeightedSeminorm K s m
        (conjugatedLM hO hU (P i) (hP i) hG (fun _ hp => hQO (hGQ hp)) K hKU hφ τ ε t H) :=
      tupleSupportedLM_bound K _ hs m H
    _ ≤ ∑ i, D i * ε / τ ^ tensorLoss P * supportedWeightedSeminorm K s (m + tensorOrder P) H := by
      apply Finset.sum_le_sum
      intro i _
      have hv := hd i G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1
        (hGb.mono_order (Nat.add_le_add_left (hiOrder i) m))
        (fun v => (hφb v).mono_order (Nat.add_le_add_left (hiOrder i) m)) t ht H
      apply hv.trans
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (mul_nonneg (hD i) hε) (pow_pos hτ _)
          (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (hiLoss i))
      · exact supportedWeightedSeminorm_mono s (Nat.add_le_add_left (hiOrder i) m) H
      · exact apply_nonneg _ _
      · exact div_nonneg (mul_nonneg (hD i) hε) (pow_nonneg hτ.le _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
public abbrev firstPhase : Base → ℝ := fun p => p 0
lemma firstPhase_smooth : ContDiff ℝ ∞ firstPhase :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
lemma firstPhase_derivative_bound (U : Set Base) (s : ℝ) (m : ℕ) (v : Fin 2) :
    WeightedBound U s m 1 (fun p => fderiv ℝ firstPhase p (coordinateVector v)) := by
  have he : (fun p => fderiv ℝ firstPhase p (coordinateVector v)) =
      fun _ : Base => coordinateVector v 0 := by
    funext p
    exact congrArg (fun L : Base →L[ℝ] ℝ => L (coordinateVector v))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).fderiv
  rw [he]
  apply (weightedBound_const U s m (coordinateVector v 0)).mono_const
  exact (norm_le_pi_norm (coordinateVector v) 0).trans (norm_coordinateVector_le v)
public def coordinateComplexField (G : Base → Space) : SmallModes.Field 4 :=
  fun p => RealModes.complexify (G (planeCoordinateIsometry.symm p))
lemma coordinateComplexField_smooth {G : Base → Space} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (coordinateComplexField G) :=
  (RealModes.complexifyCLM 4).contDiff.comp (hG.comp planeCoordinateIsometry.symm.contDiff)
namespace Perturbation
variable {n : ℕ} {U : Set Base} {O : Set LowJet} {G : Base → Space}
public def coordinatePolynomialOperator (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ i l, (P i l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (τ ε : ℝ) :
    SupportedField (F := Fin 4 → ℂ) (K.map planeCoordinateIsometry planeCoordinateIsometry.continuous) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (K.map planeCoordinateIsometry planeCoordinateIsometry.continuous) :=
  transportSupportedLM planeCoordinateIsometry K
    (tensorConjugatedLM hO hU P hP hG hQ K hKU firstPhase_smooth τ ε 0)
theorem coordinatePolynomialOperator_bounds {Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQcompact : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ i l, (P i l).SmoothCoeffs O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (B : ℕ → ℝ) (hB : ∀ m, 1 ≤ B m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧ ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G)
      (hGQ : Set.MapsTo (lowJet G) U Q) (s : ℝ≥0) (τ ε : ℝ),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      (∀ m, WeightedBound U s (m + tensorOrder P) (B m) (lowJet G)) →
      ∀ m H, supportedWeightedSeminorm
        (K.map planeCoordinateIsometry planeCoordinateIsometry.continuous) s m
        (coordinatePolynomialOperator hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU τ ε H) ≤
      ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
        (K.map planeCoordinateIsometry planeCoordinateIsometry.continuous) s (m + tensorOrder P) H := by
  have hex := fun m => tensorConjugatedLM_bound hU hO hQcompact hQO P hP K hKU m (B m) 1 (hB m) zero_le_one
  choose D hD hd using hex
  refine ⟨D, hD, ?_⟩
  intro G hG hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb m H
  have hlocal := hd m G firstPhase hG firstPhase_smooth hGQ s τ ε hτ hs hτs hs1 hε hε1
    (hGb m) (firstPhase_derivative_bound U s (m + tensorOrder P)) 0 (by simp)
  have htrans := transportSupportedLM_bound planeCoordinateIsometry K
    (tensorConjugatedLM hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU firstPhase_smooth τ ε 0)
    hs m (m + tensorOrder P) (D m * ε / τ ^ tensorLoss P) hlocal H
  change supportedWeightedSeminorm _ s m
    (transportSupportedLM planeCoordinateIsometry K _ H) ≤ _
  convert htrans using 1
  ring
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.FiniteParametrix
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma improve_sub_initial (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E) (j : ℕ) :
    improve A S b z j - z = -∑ i ∈ Finset.range j, S (residual A S b z i) := by
  induction j with
  | zero => simp [improve]
  | succ j ih =>
    rw [Finset.sum_range_succ, neg_add]
    have h := improve_difference A S b z j
    rw [← ih]
    rw [← h]
    abel
lemma improve_sub_initial_bound (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E)
    (p : ℕ → Seminorm ℝ F) (q : ℕ → Seminorm ℝ E) (L : ℕ) (K C B : ℕ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hK : ∀ m, 0 ≤ K m) (hB : ∀ m, 0 ≤ B m)
    (hdef : ∀ m f, p m (defect A S f) ≤ η * K m * p (m + L) f)
    (hS : ∀ m f, q m (S f) ≤ B m * p (m + L) f)
    (hinit : ∀ m, p m (A z - b) ≤ C m) (j m : ℕ) :
    q m (improve A S b z j - z) ≤
      ∑ i ∈ Finset.range j, B m * η ^ i * boundProfile L K C i (m + L) := by
  rw [improve_sub_initial, map_neg_eq_map]
  have hsum : q m (∑ i ∈ Finset.range j, S (residual A S b z i)) ≤
      ∑ i ∈ Finset.range j, q m (S (residual A S b z i)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (map_add_le_add _ _ _).trans (add_le_add ih le_rfl)
  apply hsum.trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ B m * p (m + L) (residual A S b z i) := hS m _
    _ ≤ B m * (η ^ i * boundProfile L K C i (m + L)) :=
      mul_le_mul_of_nonneg_left (residual_bound A S b z p L K C hη hK hdef hinit i (m + L)) (hB m)
    _ = _ := by ring
end ClosedSurfaceR4.FiniteParametrix
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.FiniteParametrix
lemma boundProfile_const_mul (L : ℕ) (K C : ℕ → ℝ) (a : ℝ) (j m : ℕ) :
    boundProfile L K (fun r => a * C r) j m = a * boundProfile L K C j m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih => rw [boundProfile, ih, boundProfile]; ring
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
theorem residual_bound_succ (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E)
    (p : ℕ → Seminorm ℝ F) (L : ℕ) (K C : ℕ → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hK : ∀ m, 0 ≤ K m)
    (hdef : ∀ m f, p m (defect A S f) ≤ η * K m * p (m + L) f)
    (hinit : ∀ m, p m (A z - b) ≤ η * C m) (j m : ℕ) :
    p m (residual A S b z j) ≤ η ^ (j + 1) * boundProfile L K C j m := by
  have hh := residual_bound A S b z p L K (fun r => η * C r) hη hK hdef hinit j m
  rw [boundProfile_const_mul] at hh
  convert hh using 1
  rw [pow_succ]
  ring
theorem improve_sub_initial_small (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (b : F) (z : E)
    (p : ℕ → Seminorm ℝ F) (q : ℕ → Seminorm ℝ E) (L : ℕ) (K C B : ℕ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hK : ∀ m, 0 ≤ K m)
    (hC : ∀ m, 0 ≤ C m) (hB : ∀ m, 0 ≤ B m)
    (hdef : ∀ m f, p m (defect A S f) ≤ η * K m * p (m + L) f)
    (hS : ∀ m f, q m (S f) ≤ B m * p (m + L) f)
    (hinit : ∀ m, p m (A z - b) ≤ η * C m) (j m : ℕ) :
    q m (improve A S b z j - z) ≤
      η * ∑ i ∈ Finset.range j, B m * boundProfile L K C i (m + L) := by
  have hh := improve_sub_initial_bound A S b z p q L K (fun r => η * C r) B
    hη hK hB hdef hS hinit j m
  apply hh.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [boundProfile_const_mul]
  calc
    _ = η * (B m * boundProfile L K C i (m + L)) * η ^ i := by ring
    _ ≤ η * (B m * boundProfile L K C i (m + L)) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hη hη1)
        (mul_nonneg hη (mul_nonneg (hB m) (boundProfile_nonneg hK hC i (m + L))))
    _ = _ := mul_one _
end ClosedSurfaceR4.FiniteParametrix
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
variable {n : ℕ} {U : Set Base} {O Q : Set LowJet} {G : Base → Space}
public abbrev modeSupport (K : Compacts Base) : Compacts SmallModes.Base :=
  K.map planeCoordinateIsometry planeCoordinateIsometry.continuous
lemma modeSupport_subset (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) :
    (modeSupport K : Set SmallModes.Base) ⊆ planeCoordinateIsometry '' U := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨x, hKU hx, rfl⟩
theorem polynomial_forced_mode_residual
    (hU : IsOpen U) (hO : IsOpen O) (hQcompact : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ i l, (P i l).SmoothCoeffs O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (hG : ContDiff ℝ ∞ G) (hGQ : Set.MapsTo (lowJet G) U Q)
    (hM : SmallModes.ModeDomain (coordinateComplexField G) (planeCoordinateIsometry '' U))
    {s : ℝ≥0} {τ ε : ℝ} (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s)
    (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (B C : ℕ → ℝ) (hB : ∀ m, 1 ≤ B m) (hC : ∀ m, 0 ≤ C m)
    (hGb : ∀ m, WeightedBound U s (m + tensorOrder P) (B m) (lowJet G))
    (hc : ∀ m, SmallModes.ReconstructionCoefficientBound (coordinateComplexField G)
      (planeCoordinateIsometry '' U) s (m + 1) (C m)) :
    let R := coordinatePolynomialOperator hO hU P hP hG
      (fun _ hp => hQO (hGQ hp)) K hKU τ ε
    let A := (SmallModes.conjugatedDLM τ (coordinateComplexField_smooth hG) (modeSupport K)).restrictScalars ℝ + R
    let S := (SmallModes.forcedModeLM τ (coordinateComplexField_smooth hG) hM
      (modeSupport K) (modeSupport_subset K hKU) 0).restrictScalars ℝ
    let η := τ / s + ε / τ ^ tensorLoss P
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧
      let κ := fun m => max (SmallModes.errorConstant m (C m))
        (D m * SmallModes.initialConstant 4 (m + tensorOrder P) (C (m + tensorOrder P)))
      ∀ (f : SupportedField (F := Fin 3 → ℂ) (modeSupport K)) (q m : ℕ),
        supportedWeightedSeminorm (modeSupport K) s m
          (A (FiniteParametrix.improve A S f (S f) q) - f) ≤
        η ^ (q + 1) * FiniteParametrix.boundProfile (tensorOrder P + 1) κ
          (fun r => κ r * supportedWeightedSeminorm (modeSupport K) s (r + (tensorOrder P + 1)) f) q m := by
  obtain ⟨D, hD, hd⟩ := coordinatePolynomialOperator_bounds hU hO hQcompact hQO P hP K hKU B hB
  dsimp only
  refine ⟨D, hD, ?_⟩
  intro f q m
  let R := coordinatePolynomialOperator hO hU P hP hG (fun _ hp => hQO (hGQ hp)) K hKU τ ε
  have hR := hd G hG hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb
  have hdef := SmallModes.perturbed_geometric_defect_bound τ (coordinateComplexField_smooth hG) hM
    (modeSupport K) (modeSupport_subset K hKU) hτ hs hτs hs1 hε C D hC hD hc R hR
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply FiniteParametrix.residual_bound_succ _ _ f _
    (fun r => supportedWeightedSeminorm (modeSupport K) s r) _ _ _ hη
  · intro r
    exact (SmallModes.errorConstant_nonneg _ (hC r)).trans (le_max_left _ _)
  · exact hdef
  · intro r
    simpa only [FiniteParametrix.defect, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, R, mul_assoc] using hdef r f
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
lemma initialAmplitude_tsupport (τ : ℝ) (G V : Field n) (f : Tensor) :
    tsupport (initialAmplitude τ G V f) ⊆ tsupport V ∪ tsupport f :=
  modeApprox_tsupport τ G V f 0
public def initialMode (τ : ℝ) (h : ModeDomain G U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (V : SupportedField (F := Ambient n) K)
    (f : SupportedField (F := Fin 3 → ℂ) K) : SupportedField (F := Ambient n) K :=
  let hs := (initialAmplitude_tsupport τ G V f).trans (Set.union_subset V.tsupport_subset f.tsupport_subset)
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset h.isOpen (hs.trans hKU)
      (contDiffOn_initialAmplitude τ h V.contDiff.contDiffOn f.contDiff.contDiffOn))
    (subset_closure.trans hs)
lemma initialMode_apply (τ : ℝ) (h : ModeDomain G U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (V : SupportedField (F := Ambient n) K)
    (f : SupportedField (F := Fin 3 → ℂ) K) (p : Base) :
    initialMode τ h K hKU V f p = initialAmplitude τ G V f p := rfl
lemma initialMode_free_bound (τ : ℝ) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {B : ℝ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hB : 0 ≤ B)
    (m : ℕ) (hc : ReconstructionCoefficientBound G U s (m + 1) B)
    (V : SupportedField (F := Ambient n) K) :
    supportedWeightedSeminorm K s m (initialMode τ h K hKU V 0) ≤
      initialConstant n m B * supportedWeightedSeminorm K s (m + 1) V := by
  let C := supportedWeightedSeminorm K s (m + 1) V
  have hC : 0 ≤ C := apply_nonneg _ _
  have hv := weighted_initialAmplitude hτ h hs hτs hs1 hB hC hc
    (f := fun _ => 0) contDiffOn_const V.contDiff.contDiffOn
    ((weightedBound_zero U s (m + 1)).mono_const hC)
    ((weightedBound_of_supportedSeminorm s (m + 1) V).restrict_open h.isOpen)
  have hglobal : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (initialConstant n m B * C)
      (initialMode τ h K hKU V 0) :=
    hv.extend_support h.isOpen ((initialMode τ h K hKU V 0).tsupport_subset.trans hKU)
      (mul_nonneg (initialConstant_nonneg _ _ hB) hC)
  exact supportedSeminorm_le_of_weightedBound hs
    (mul_nonneg (initialConstant_nonneg _ _ hB) hC) _ hglobal
lemma initialMode_free_difference (τ : ℝ) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {B : ℝ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hB : 0 ≤ B)
    (m : ℕ) (hc : ReconstructionCoefficientBound G U s (m + 1) B)
    (V : SupportedField (F := Ambient n) K) :
    supportedWeightedSeminorm K s m (initialMode τ h K hKU V 0 - V) ≤
      amplitudeConstant n m B * (τ / s) * supportedWeightedSeminorm K s (m + 1) V := by
  let C := supportedWeightedSeminorm K s (m + 1) V
  have hC : 0 ≤ C := apply_nonneg _ _
  have hv := weighted_initialAmplitude_free_sub hτ h hs hs1 hB hC hc V.contDiff.contDiffOn
    ((weightedBound_of_supportedSeminorm s (m + 1) V).restrict_open h.isOpen)
  have hn : 0 ≤ amplitudeConstant n m B * (τ / s) * C :=
    mul_nonneg (mul_nonneg (amplitudeConstant_nonneg _ _ hB) (div_nonneg hτ.le hs.le)) hC
  have hl : WeightedBound U s m (amplitudeConstant n m B * (τ / s) * C)
      (initialMode τ h K hKU V 0 - V) := hv
  have hg := hl.extend_support h.isOpen ((initialMode τ h K hKU V 0 - V).tsupport_subset.trans hKU) hn
  exact supportedSeminorm_le_of_weightedBound hs hn _ hg
lemma initialMode_free_residual (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {B : ℝ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hB : 0 ≤ B)
    (m : ℕ) (hc : FullModeCoefficientBound G U s (m + 1) B)
    (V : SupportedField (F := Ambient n) K)
    (hX : ∀ p ∈ U, coordDeriv dx G p ⬝ᵥ V p = 0)
    (hY : ∀ p ∈ U, coordDeriv dy G p ⬝ᵥ V p = 0)
    (hV : ∀ p ∈ U, goodSecond G p ⬝ᵥ V p = 0) :
    supportedWeightedSeminorm K s m (conjugatedDLM τ hG K (initialMode τ h K hKU V 0)) ≤
      fullErrorConstant n m B * (τ / s) * supportedWeightedSeminorm K s (m + 1) V := by
  let C := supportedWeightedSeminorm K s (m + 1) V
  have hC : 0 ≤ C := apply_nonneg _ _
  have hv := weighted_residual_modeApprox hτ hG h hs hs1 hB hC
    (f := fun _ => 0) contDiffOn_const V.contDiff.contDiffOn hX hY hV 0 m hc
    ((weightedBound_zero U s (m + 1)).mono_const hC)
    ((weightedBound_of_supportedSeminorm s (m + 1) V).restrict_open h.isOpen)
  have hn : 0 ≤ fullErrorConstant n m B * (τ / s) * C :=
    mul_nonneg (mul_nonneg (fullErrorConstant_nonneg _ _ hB) (div_nonneg hτ.le hs.le)) hC
  have hl : WeightedBound U s m (fullErrorConstant n m B * (τ / s) * C)
      (conjugatedDLM τ hG K (initialMode τ h K hKU V 0)) := by
    change WeightedBound U s m (fullErrorConstant n m B * (τ / s) * C)
      (conjugatedD τ G (initialAmplitude τ G V (fun _ => 0)))
    simp only [Nat.add_zero, zero_add, pow_one, modeApprox] at hv
    change WeightedBound U s m (fullErrorConstant n m B * (τ / s) * C)
      (fun p => conjugatedD τ G (initialAmplitude τ G V (fun _ => 0)) p - (0 : Fin 3 → ℂ)) at hv
    simpa only [sub_zero] using hv
  have hg := hl.extend_support h.isOpen
    ((conjugatedDLM τ hG K (initialMode τ h K hKU V 0)).tsupport_subset.trans hKU) hn
  exact supportedSeminorm_le_of_weightedBound hs hn _ hg
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
public def perturbedFreeMode (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (V : SupportedField (F := Ambient n) K) (q : ℕ) : SupportedField (F := Ambient n) K :=
  FiniteParametrix.improve ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) 0 (initialMode τ h K hKU V 0) q
lemma perturbed_initial_free_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (V : SupportedField (F := Ambient n) K)
    (hX : ∀ x ∈ U, coordDeriv dx G x ⬝ᵥ V x = 0)
    (hY : ∀ x ∈ U, coordDeriv dy G x ⬝ᵥ V x = 0)
    (hV : ∀ x ∈ U, goodSecond G x ⬝ᵥ V x = 0) (m : ℕ) :
    supportedWeightedSeminorm K s m
      (((conjugatedDLM τ hG K).restrictScalars ℝ + R) (initialMode τ h K hKU V 0)) ≤
      (τ / s + ε / τ ^ p) *
        max (fullErrorConstant n m (B m)) (D m * initialConstant n (m + L) (B (m + L))) *
        supportedWeightedSeminorm K s (m + (L + 1)) V := by
  have h0 := initialMode_free_residual τ hG h K hKU hτ hs hs1 (hB m) m
    (hc m).toFullModeCoefficientBound V hX hY hV
  have h1 := hR m (initialMode τ h K hKU V 0)
  have hS := initialMode_free_bound τ h K hKU hτ hs hτs hs1 (hB (m + L))
    (m + L) (hc (m + L)) V
  have hnon : 0 ≤ ε / τ ^ p * D m := mul_nonneg (div_nonneg hε (pow_nonneg hτ.le _)) (hD m)
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hS hnon)
  have h0' := h0.trans (mul_le_mul_of_nonneg_left
    (supportedWeightedSeminorm_mono s (show m + 1 ≤ m + (L + 1) by omega) V)
    (mul_nonneg (fullErrorConstant_nonneg _ _ (hB m)) (div_nonneg hτ.le hs.le)))
  change supportedWeightedSeminorm K s m
    (conjugatedDLM τ hG K (initialMode τ h K hKU V 0) + R (initialMode τ h K hKU V 0)) ≤ _
  calc
    _ ≤ supportedWeightedSeminorm K s m (conjugatedDLM τ hG K (initialMode τ h K hKU V 0)) +
        supportedWeightedSeminorm K s m (R (initialMode τ h K hKU V 0)) := map_add_le_add _ _ _
    _ ≤ fullErrorConstant n m (B m) * (τ / s) * supportedWeightedSeminorm K s (m + (L + 1)) V +
        (ε / τ ^ p * D m) * (initialConstant n (m + L) (B (m + L)) *
          supportedWeightedSeminorm K s (m + L + 1) V) := add_le_add h0' h1'
    _ ≤ (τ / s) * max (fullErrorConstant n m (B m)) (D m * initialConstant n (m + L) (B (m + L))) *
          supportedWeightedSeminorm K s (m + (L + 1)) V +
        (ε / τ ^ p) * max (fullErrorConstant n m (B m)) (D m * initialConstant n (m + L) (B (m + L))) *
          supportedWeightedSeminorm K s (m + (L + 1)) V := by
      rw [Nat.add_assoc]
      apply add_le_add
      · rw [mul_comm (fullErrorConstant n m (B m)) (τ / s)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hτ.le hs.le)) (apply_nonneg (supportedWeightedSeminorm K s (m + (L + 1))) V)
      · rw [mul_assoc, ← mul_assoc (D m), mul_assoc (ε / τ ^ p)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg (supportedWeightedSeminorm K s (m + (L + 1))) V))
          (div_nonneg hε (pow_nonneg hτ.le _))
    _ = _ := by ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
theorem perturbedFreeMode_residual_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (V : SupportedField (F := Ambient n) K)
    (hX : ∀ x ∈ U, coordDeriv dx G x ⬝ᵥ V x = 0)
    (hY : ∀ x ∈ U, coordDeriv dy G x ⬝ᵥ V x = 0)
    (hV : ∀ x ∈ U, goodSecond G x ⬝ᵥ V x = 0) (q m : ℕ) :
    let η := τ / s + ε / τ ^ p
    let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
    let C := fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L))) *
      supportedWeightedSeminorm K s (r + (L + 1)) V
    supportedWeightedSeminorm K s m
      (((conjugatedDLM τ hG K).restrictScalars ℝ + R) (perturbedFreeMode τ hG h K hKU R V q)) ≤
      η ^ (q + 1) * FiniteParametrix.boundProfile (L + 1) κ C q m := by
  dsimp only
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hdef := perturbed_geometric_defect_bound τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hinit := perturbed_initial_free_bound τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR V hX hY hV
  have hh := FiniteParametrix.residual_bound_succ
    ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) 0
    (initialMode τ h K hKU V 0) (fun r => supportedWeightedSeminorm K s r) (L + 1)
    (fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
    (fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L))) *
      supportedWeightedSeminorm K s (r + (L + 1)) V)
    hη (fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _)) hdef
    (fun r => by simpa only [sub_zero, mul_assoc] using hinit r) q m
  simpa only [FiniteParametrix.residual, sub_zero, perturbedFreeMode] using hh
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
theorem perturbedFreeMode_near_seed (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (V : SupportedField (F := Ambient n) K)
    (hX : ∀ x ∈ U, coordDeriv dx G x ⬝ᵥ V x = 0)
    (hY : ∀ x ∈ U, coordDeriv dy G x ⬝ᵥ V x = 0)
    (hV : ∀ x ∈ U, goodSecond G x ⬝ᵥ V x = 0) (q m : ℕ) :
    let η := τ / s + ε / τ ^ p
    let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
    let C := fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L))) *
      supportedWeightedSeminorm K s (r + (L + 1)) V
    supportedWeightedSeminorm K s m (perturbedFreeMode τ hG h K hKU R V q - V) ≤
      η * ((∑ i ∈ Finset.range q, initialConstant n m (B m) *
        FiniteParametrix.boundProfile (L + 1) κ C i (m + (L + 1))) +
        amplitudeConstant n m (B m) * supportedWeightedSeminorm K s (m + (L + 1)) V) := by
  let η := τ / s + ε / τ ^ p
  let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
  let C := fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L))) *
    supportedWeightedSeminorm K s (r + (L + 1)) V
  have hη : 0 ≤ η := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ : ∀ r, 0 ≤ κ r := fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _)
  have hC : ∀ r, 0 ≤ C r := fun r => mul_nonneg
    ((fullErrorConstant_nonneg _ _ (hB r)).trans (le_max_left _ _)) (apply_nonneg _ _)
  have hdef := perturbed_geometric_defect_bound τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hinit := perturbed_initial_free_bound τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR V hX hY hV
  have hS : ∀ r f, supportedWeightedSeminorm K s r (forcedModeLM τ hG h K hKU 0 f) ≤
      initialConstant n r (B r) * supportedWeightedSeminorm K s (r + (L + 1)) f := by
    intro r f
    apply (forcedModeLM_zero_bound τ hG h K hKU hτ hs hτs hs1 (hB r) r (hc r) f).trans
    exact mul_le_mul_of_nonneg_left (supportedWeightedSeminorm_mono s (by omega) f)
      (initialConstant_nonneg _ _ (hB r))
  have hfinite := FiniteParametrix.improve_sub_initial_small
    ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) 0 (initialMode τ h K hKU V 0)
    (fun r => supportedWeightedSeminorm K s r) (fun r => supportedWeightedSeminorm K s r)
    (L + 1) κ C (fun r => initialConstant n r (B r)) hη hsmall hκ hC
    (fun r => initialConstant_nonneg _ _ (hB r)) hdef hS
    (fun r => by simpa only [sub_zero, C, η, mul_assoc] using hinit r) q m
  have hseed := initialMode_free_difference τ h K hKU hτ hs hs1 (hB m) m (hc m) V
  have hseed' : supportedWeightedSeminorm K s m (initialMode τ h K hKU V 0 - V) ≤
      η * (amplitudeConstant n m (B m) * supportedWeightedSeminorm K s (m + (L + 1)) V) := by
    apply hseed.trans
    have hle : τ / s ≤ η := le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
    calc
      _ ≤ amplitudeConstant n m (B m) * η * supportedWeightedSeminorm K s (m + 1) V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
          (amplitudeConstant_nonneg _ _ (hB m))) (apply_nonneg _ _)
      _ ≤ amplitudeConstant n m (B m) * η * supportedWeightedSeminorm K s (m + (L + 1)) V :=
        mul_le_mul_of_nonneg_left (supportedWeightedSeminorm_mono s (by omega) V)
          (mul_nonneg (amplitudeConstant_nonneg _ _ (hB m)) hη)
      _ = _ := by ring
  change supportedWeightedSeminorm K s m (perturbedFreeMode τ hG h K hKU R V q - V) ≤ _
  have heq : perturbedFreeMode τ hG h K hKU R V q - V =
      (perturbedFreeMode τ hG h K hKU R V q - initialMode τ h K hKU V 0) +
        (initialMode τ h K hKU V 0 - V) := by abel
  rw [heq]
  calc
    _ ≤ supportedWeightedSeminorm K s m (perturbedFreeMode τ hG h K hKU R V q - initialMode τ h K hKU V 0) +
        supportedWeightedSeminorm K s m (initialMode τ h K hKU V 0 - V) := map_add_le_add _ _ _
    _ ≤ _ := (add_le_add hfinite hseed').trans_eq (by ring)
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4.FiniteParametrix
lemma boundProfile_terminal (L : ℕ) (K C f : ℕ → ℝ) (j m : ℕ) :
    boundProfile L K (fun r => C r * f (r + L)) j m =
      boundProfile L K C j m * f (m + (j + 1) * L) := by
  induction j generalizing m with
  | zero => simp only [boundProfile, zero_add, one_mul]
  | succ j ih =>
    rw [boundProfile, ih, boundProfile]
    have he : m + L + (j + 1) * L = m + (j + 1 + 1) * L := by ring
    rw [he, mul_assoc]
end ClosedSurfaceR4.FiniteParametrix
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
lemma finite_deviation_budget {n : ℕ} (K : Compacts Base) (s : ℝ≥0) (L q m : ℕ)
    (B κ γ : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r) (hκ : ∀ r, 0 ≤ κ r) (hγ : ∀ r, 0 ≤ γ r)
    (V : SupportedField (F := Ambient n) K) :
    (∑ i ∈ Finset.range q, B m * FiniteParametrix.boundProfile L κ
      (fun r => γ r * supportedWeightedSeminorm K s (r + L) V) i (m + L)) ≤
    (∑ i ∈ Finset.range q, B m * FiniteParametrix.boundProfile L κ γ i (m + L)) *
      supportedWeightedSeminorm K s (m + (q + 1) * L) V := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [FiniteParametrix.boundProfile_terminal L κ γ
    (fun r => supportedWeightedSeminorm K s r V), ← mul_assoc]
  apply mul_le_mul_of_nonneg_left
  · apply supportedWeightedSeminorm_mono s _ V
    have hi' := Finset.mem_range.mp hi
    have hmul := Nat.mul_le_mul_right L (show i + 2 ≤ q + 1 by omega)
    convert Nat.add_le_add_left hmul m using 1
    ring
  · exact mul_nonneg (hB m) (FiniteParametrix.boundProfile_nonneg hκ hγ i (m + L))
theorem perturbedFreeMode_near_seed_order (τ : ℝ) {n : ℕ} {G : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (V : SupportedField (F := Ambient n) K)
    (hX : ∀ x ∈ U, coordDeriv dx G x ⬝ᵥ V x = 0)
    (hY : ∀ x ∈ U, coordDeriv dy G x ⬝ᵥ V x = 0)
    (hV : ∀ x ∈ U, goodSecond G x ⬝ᵥ V x = 0) (q m : ℕ) :
    let η := τ / s + ε / τ ^ p
    let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
    let γ := fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
    supportedWeightedSeminorm K s m (perturbedFreeMode τ hG h K hKU R V q - V) ≤
      η * ((∑ i ∈ Finset.range q, initialConstant n m (B m) *
        FiniteParametrix.boundProfile (L + 1) κ γ i (m + (L + 1))) + amplitudeConstant n m (B m)) *
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := by
  dsimp only
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply (perturbedFreeMode_near_seed τ hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR V hX hY hV q m).trans
  have hsum := finite_deviation_budget K s (L + 1) q m
    (fun r => initialConstant n r (B r))
    (fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
    (fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
    (fun r => initialConstant_nonneg _ _ (hB r))
    (fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _))
    (fun r => (fullErrorConstant_nonneg _ _ (hB r)).trans (le_max_left _ _)) V
  have hseed := mul_le_mul_of_nonneg_left
    (supportedWeightedSeminorm_mono s (show m + (L + 1) ≤ m + (q + 1) * (L + 1) by
      have hh := Nat.mul_le_mul_right (L + 1) (show 1 ≤ q + 1 by omega)
      omega) V) (amplitudeConstant_nonneg n m (hB m))
  calc
    _ ≤ (τ / s + ε / τ ^ p) * (_ * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V +
        amplitudeConstant n m (B m) * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum hseed) hη
    _ = _ := by ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4.FiniteParametrix
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
public def homogeneousLM (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | j + 1 => (LinearMap.id - S.comp A).comp (homogeneousLM A S j)
lemma homogeneousLM_apply (A : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] E) (j : ℕ) (z : E) :
    homogeneousLM A S j z = improve A S 0 z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [homogeneousLM, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, ih, improve, sub_zero]
end ClosedSurfaceR4.FiniteParametrix
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial
variable {n : ℕ} {G : Field n} {U : Set Base}
public def initialFreeLM (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) :
    SupportedField (F := Ambient n) K →ₗ[ℂ] SupportedField (F := Ambient n) K where
  toFun V := initialMode τ h K hKU V 0
  map_add' V W := by
    apply DFunLike.ext
    intro p
    by_cases hp : p ∈ U
    · have hh := modeApprox_sub τ hG h (V.contDiff.add W.contDiff).contDiffOn W.contDiff.contDiffOn
        (f := fun _ => 0) (g := fun _ => 0) contDiffOn_const contDiffOn_const 0 hp
      change initialAmplitude τ G (fun x => V x + W x) (fun _ => 0) p =
        initialAmplitude τ G V (fun _ => 0) p + initialAmplitude τ G W (fun _ => 0) p
      simp only [modeApprox, add_sub_cancel_right, sub_self] at hh
      exact sub_eq_iff_eq_add.mp hh.symm
    · have hk : p ∉ (K : Set Base) := fun hk => hp (hKU hk)
      change initialMode τ h K hKU (V + W) 0 p =
        initialMode τ h K hKU V 0 p + initialMode τ h K hKU W 0 p
      rw [(initialMode τ h K hKU (V + W) 0).zero_on_compl hk,
        (initialMode τ h K hKU V 0).zero_on_compl hk,
        (initialMode τ h K hKU W 0).zero_on_compl hk]
      simp only [Pi.zero_apply, zero_add]
  map_smul' c V := by
    apply DFunLike.ext
    intro p
    by_cases hp : p ∈ U
    · have hh := modeApprox_smul τ c hG h V.contDiff.contDiffOn
        (f := fun _ => 0) contDiffOn_const 0 hp
      change initialAmplitude τ G (fun x => c • V x) (fun _ => 0) p =
        c • initialAmplitude τ G V (fun _ => 0) p
      simpa only [modeApprox, smul_zero] using hh
    · have hk : p ∉ (K : Set Base) := fun hk => hp (hKU hk)
      change initialMode τ h K hKU (c • V) 0 p = c • initialMode τ h K hKU V 0 p
      rw [(initialMode τ h K hKU (c • V) 0).zero_on_compl hk,
        (initialMode τ h K hKU V 0).zero_on_compl hk]
      simp only [Pi.zero_apply, smul_zero]
public def perturbedFreeLM (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (q : ℕ) : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K :=
  (FiniteParametrix.homogeneousLM ((conjugatedDLM τ hG K).restrictScalars ℝ + R)
    ((forcedModeLM τ hG h K hKU 0).restrictScalars ℝ) q).comp
    ((initialFreeLM τ hG h K hKU).restrictScalars ℝ)
lemma perturbedFreeLM_apply (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (q : ℕ) (V : SupportedField (F := Ambient n) K) :
    perturbedFreeLM τ hG h K hKU R q V = perturbedFreeMode τ hG h K hKU R V q := by
  exact FiniteParametrix.homogeneousLM_apply _ _ q _
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
public def freeModeBudget (n L : ℕ) (B D : ℕ → ℝ) (q m : ℕ) : ℝ :=
  (∑ i ∈ Finset.range q, initialConstant n m (B m) *
    FiniteParametrix.boundProfile (L + 1)
      (fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
      (fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L))))
      i (m + (L + 1))) + amplitudeConstant n m (B m)
lemma freeModeBudget_nonneg (n L : ℕ) (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (q m : ℕ) :
    0 ≤ freeModeBudget n L B D q m := by
  apply add_nonneg _ (amplitudeConstant_nonneg _ _ (hB m))
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (initialConstant_nonneg _ _ (hB m))
  exact FiniteParametrix.boundProfile_nonneg
    (fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _))
    (fun r => (fullErrorConstant_nonneg _ _ (hB r)).trans (le_max_left _ _)) _ _
theorem freeModeBudget_bound {n : ℕ} {G : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε τ : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (V : SupportedField (F := Ambient n) K) (hV : FreeCoefficient G U V) :
    supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V - V) ≤
      (τ / s + ε / τ ^ p) * freeModeBudget n L B D q m *
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := by
  rw [perturbedFreeLM_apply]
  exact perturbedFreeMode_near_seed_order τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR V hV.perpX hV.perpY hV.perpSecond q m
theorem freeModeBudget_size {n : ℕ} {G : Field n} {U : Set Base}
    (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε τ : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (V : SupportedField (F := Ambient n) K) (hV : FreeCoefficient G U V) :
    supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V) ≤
      (1 + freeModeBudget n L B D q m) *
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := by
  have hh := freeModeBudget_bound hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m V hV
  have hn : 0 ≤ freeModeBudget n L B D q m *
      supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V :=
    mul_nonneg (freeModeBudget_nonneg n L B D hB q m) (apply_nonneg _ _)
  have he : supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V - V) ≤
      freeModeBudget n L B D q m * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := by
    apply hh.trans
    simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hsmall hn
  have hmono := supportedWeightedSeminorm_mono s
    (show m ≤ m + (q + 1) * (L + 1) by omega) V
  calc
    _ = supportedWeightedSeminorm K s m ((perturbedFreeLM τ hG h K hKU R q V - V) + V) := by
      rw [sub_add_cancel]
    _ ≤ supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V - V) +
        supportedWeightedSeminorm K s m V := map_add_le_add _ _ _
    _ ≤ freeModeBudget n L B D q m * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V +
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := add_le_add he hmono
    _ = _ := by ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
theorem perturbedFreeLM_uniform_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z) (q m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : SupportedField (F := Ambient n) K),
      FreeCoefficient G U V →
      supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V - V) ≤
        (τ / s + ε / τ ^ p) * C * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V ∧
      supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V) ≤
        (1 + C) * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := by
  let κ := fun r => max (errorConstant r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
  let γ := fun r => max (fullErrorConstant n r (B r)) (D r * initialConstant n (r + L) (B (r + L)))
  let C := (∑ i ∈ Finset.range q, initialConstant n m (B m) *
    FiniteParametrix.boundProfile (L + 1) κ γ i (m + (L + 1))) + amplitudeConstant n m (B m)
  have hκ : ∀ r, 0 ≤ κ r := fun r => (errorConstant_nonneg _ (hB r)).trans (le_max_left _ _)
  have hγ : ∀ r, 0 ≤ γ r := fun r => (fullErrorConstant_nonneg _ _ (hB r)).trans (le_max_left _ _)
  have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (initialConstant_nonneg n m (hB m))
      (FiniteParametrix.boundProfile_nonneg hκ hγ i (m + (L + 1))))
    (amplitudeConstant_nonneg n m (hB m))
  refine ⟨C, hC, ?_⟩
  intro V hV
  have he := perturbedFreeMode_near_seed_order τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR V hV.perpX hV.perpY hV.perpSecond q m
  change supportedWeightedSeminorm K s m (perturbedFreeMode τ hG h K hKU R V q - V) ≤
    (τ / s + ε / τ ^ p) * C * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V at he
  rw [← perturbedFreeLM_apply] at he
  refine ⟨he, ?_⟩
  have hn : 0 ≤ C * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V :=
    mul_nonneg hC (apply_nonneg _ _)
  have hmono := supportedWeightedSeminorm_mono s
    (show m ≤ m + (q + 1) * (L + 1) by omega) V
  have he' : supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V - V) ≤
      C * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := by
    apply he.trans
    simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hsmall hn
  calc
    _ = supportedWeightedSeminorm K s m ((perturbedFreeLM τ hG h K hKU R q V - V) + V) := by
      rw [sub_add_cancel]
    _ ≤ supportedWeightedSeminorm K s m (perturbedFreeLM τ hG h K hKU R q V - V) +
        supportedWeightedSeminorm K s m V := map_add_le_add _ _ _
    _ ≤ C * supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V +
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) V := add_le_add he' hmono
    _ = _ := by ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial
variable {n : ℕ} {K : Compacts Base}
public def seedMeanError (τ : ℝ)
    (T : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K)
    (V W : SupportedField (F := Ambient n) K) (v w p : Base) : ℝ :=
  QuadraticMean.zeroPair (gradientAmplitude τ (T V) v p) (gradientAmplitude τ (T W) w p) -
    QuadraticMean.zeroPair (leadingDerivative τ V v p) (leadingDerivative τ W w p)
lemma seedMeanError_sub_left (τ : ℝ)
    (T : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K)
    (V W Z : SupportedField (F := Ambient n) K) (v w p : Base) :
    seedMeanError τ T (V - W) Z v w p =
      seedMeanError τ T V Z v w p - seedMeanError τ T W Z v w p := by
  have he : ((T (V - W)) : Field n) = fun x => T V x - T W x := by
    rw [map_sub]
    rfl
  simp only [seedMeanError, he]
  change QuadraticMean.zeroPair (gradientAmplitude τ (fun x => T V x - T W x) v p)
      (gradientAmplitude τ (T Z) w p) -
      QuadraticMean.zeroPair (leadingDerivative τ (fun x => V x - W x) v p) (leadingDerivative τ Z w p) = _
  rw [gradientAmplitude_sub τ ((T V).contDiff.differentiable (by simp) p)
    ((T W).contDiff.differentiable (by simp) p), leadingDerivative_sub,
    QuadraticMean.zeroPair_sub_left, QuadraticMean.zeroPair_sub_left]
  ring
lemma seedMeanError_sub_right (τ : ℝ)
    (T : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K)
    (V W Z : SupportedField (F := Ambient n) K) (v w p : Base) :
    seedMeanError τ T Z (V - W) v w p =
      seedMeanError τ T Z V v w p - seedMeanError τ T Z W v w p := by
  have he : ((T (V - W)) : Field n) = fun x => T V x - T W x := by
    rw [map_sub]
    rfl
  simp only [seedMeanError, he]
  change QuadraticMean.zeroPair (gradientAmplitude τ (T Z) v p)
      (gradientAmplitude τ (fun x => T V x - T W x) w p) -
      QuadraticMean.zeroPair (leadingDerivative τ Z v p) (leadingDerivative τ (fun x => V x - W x) w p) = _
  rw [gradientAmplitude_sub τ ((T V).contDiff.differentiable (by simp) p)
    ((T W).contDiff.differentiable (by simp) p), leadingDerivative_sub,
    QuadraticMean.zeroPair_sub_right, QuadraticMean.zeroPair_sub_right]
  ring
lemma seedMeanError_difference (τ : ℝ)
    (T : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K)
    (V W : SupportedField (F := Ambient n) K) (v w p : Base) :
    seedMeanError τ T V V v w p - seedMeanError τ T W W v w p =
      seedMeanError τ T (V - W) V v w p + seedMeanError τ T W (V - W) v w p := by
  rw [seedMeanError_sub_left, seedMeanError_sub_right]
  ring
lemma seedMeanError_smooth (τ : ℝ)
    (T : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Ambient n) K)
    (V W : SupportedField (F := Ambient n) K) (v w : Base) :
    ContDiff ℝ ∞ (seedMeanError τ T V W v w) := by
  apply contDiffOn_univ.mp
  exact (QuadraticMean.contDiffOn_zeroPair
    (contDiffOn_gradientAmplitude isOpen_univ (T V).contDiff.contDiffOn τ v)
    (contDiffOn_gradientAmplitude isOpen_univ (T W).contDiff.contDiffOn τ w)).sub
    (QuadraticMean.contDiffOn_zeroPair (contDiffOn_leadingDerivative τ V.contDiff.contDiffOn v)
      (contDiffOn_leadingDerivative τ W.contDiff.contDiffOn w))
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open WeightedEstimates
lemma weighted_gradient_seed_error {n : ℕ} {τ s C E : ℝ} {m : ℕ}
    {U : Set Base} (hU : IsOpen U) (hτ : 0 < τ) (hs : 0 < s)
    (hC : 0 ≤ C) (hE : 0 ≤ E) {Z V : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (hV : ContDiffOn ℝ ∞ V U)
    (hbZ : WeightedBound U s (m + 1) C Z)
    (he : WeightedBound U s m E (fun p => Z p - V p))
    (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m (C / s + E / τ)
      (fun p => gradientAmplitude τ Z v p - leadingDerivative τ V v p) := by
  have hd := hbZ.directional hU hs hZ v
  have hd' : WeightedBound U s m (C / s) (coordDeriv v Z) := by
    apply hd.mono_const
    exact mul_le_of_le_one_left (div_nonneg hC hs.le) hv
  have hl := weighted_leadingDerivative hτ hU.uniqueDiffOn hs hE (hZ.sub hV) he v hv
  have hh := hd'.add hU.uniqueDiffOn hs.le (contDiffOn_coordDeriv_vector hU hZ v)
    (contDiffOn_leadingDerivative τ (hZ.sub hV) v) hl
  apply hh.congr
  intro p _
  exact gradientAmplitude_sub_leading τ Z V v p
lemma weighted_gradient_from_seed {n : ℕ} {τ s C E D : ℝ} {m : ℕ}
    {U : Set Base} (hU : IsOpen U) (hτ : 0 < τ) (hs : 0 < s)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D) {Z V : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (hV : ContDiffOn ℝ ∞ V U)
    (hbZ : WeightedBound U s (m + 1) C Z)
    (he : WeightedBound U s m E (fun p => Z p - V p))
    (hbV : WeightedBound U s m D V)
    (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m (C / s + E / τ + D / τ) (gradientAmplitude τ Z v) := by
  have he' := weighted_gradient_seed_error hU hτ hs hC hE hZ hV hbZ he v hv
  have hl := weighted_leadingDerivative hτ hU.uniqueDiffOn hs hD hV hbV v hv
  have hh := he'.add hU.uniqueDiffOn hs.le
    ((contDiffOn_gradientAmplitude hU hZ τ v).sub (contDiffOn_leadingDerivative τ hV v))
    (contDiffOn_leadingDerivative τ hV v) hl
  exact hh.congr (fun _ _ => (sub_add_cancel _ _).symm)
lemma weighted_mean_from_seed {n : ℕ} {τ s C E D C' E' D' : ℝ} {m : ℕ}
    {U : Set Base} (hU : IsOpen U) (hτ : 0 < τ) (hs : 0 < s)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hC' : 0 ≤ C') (hE' : 0 ≤ E') (hD' : 0 ≤ D') {Z V W Y : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (hV : ContDiffOn ℝ ∞ V U)
    (hW : ContDiffOn ℝ ∞ W U) (hY : ContDiffOn ℝ ∞ Y U)
    (hbZ : WeightedBound U s (m + 1) C Z)
    (heZ : WeightedBound U s m E (fun p => Z p - V p))
    (hbV : WeightedBound U s m D V)
    (hbW : WeightedBound U s (m + 1) C' W)
    (heW : WeightedBound U s m E' (fun p => W p - Y p))
    (hbY : WeightedBound U s m D' Y)
    (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedBound U s m ((n : ℝ) * 2 ^ m *
      ((C / s + E / τ) * (C' / s + E' / τ + D' / τ) + D / τ * (C' / s + E' / τ)))
      (fun p => QuadraticMean.zeroPair (gradientAmplitude τ Z v p) (gradientAmplitude τ W w p) -
        QuadraticMean.zeroPair (leadingDerivative τ V v p) (leadingDerivative τ Y w p)) := by
  have hgZ := weighted_gradient_seed_error hU hτ hs hC hE hZ hV hbZ heZ v hv
  have hgW := weighted_gradient_seed_error hU hτ hs hC' hE' hW hY hbW heW w hw
  have hbGW := weighted_gradient_from_seed hU hτ hs hC' hE' hD' hW hY hbW heW hbY w hw
  have hbLV := weighted_leadingDerivative hτ hU.uniqueDiffOn hs hD hV hbV v hv
  exact QuadraticMean.weighted_zeroPair_error hU.uniqueDiffOn hs
    (div_nonneg hD hτ.le)
    (add_nonneg (add_nonneg (div_nonneg hC' hs.le) (div_nonneg hE' hτ.le)) (div_nonneg hD' hτ.le))
    (add_nonneg (div_nonneg hC hs.le) (div_nonneg hE hτ.le))
    (add_nonneg (div_nonneg hC' hs.le) (div_nonneg hE' hτ.le))
    (contDiffOn_leadingDerivative τ hV v) (contDiffOn_leadingDerivative τ hY w)
    (contDiffOn_gradientAmplitude hU hZ τ v) (contDiffOn_gradientAmplitude hU hW τ w)
    hbLV hbGW hgZ hgW
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open WeightedEstimates
lemma weighted_gradient_small_error {n : ℕ} {τ s η C D : ℝ} {m : ℕ}
    {U : Set Base} (hU : IsOpen U) (hτ : 0 < τ) (hs : 0 < s)
    (hη : 0 ≤ η) (hratio : τ / s ≤ η) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {Z V : Field n} (hZ : ContDiffOn ℝ ∞ Z U) (hV : ContDiffOn ℝ ∞ V U)
    (hbZ : WeightedBound U s (m + 1) C Z)
    (he : WeightedBound U s m (η * D) (fun p => Z p - V p))
    (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m (η * (C + D) / τ)
      (fun p => gradientAmplitude τ Z v p - leadingDerivative τ V v p) := by
  apply (weighted_gradient_seed_error hU hτ hs hC (mul_nonneg hη hD) hZ hV hbZ he v hv).mono_const
  have hc : C / s ≤ η * C / τ := by
    apply (le_div_iff₀ hτ).2
    calc
      C / s * τ = (τ / s) * C := by ring
      _ ≤ η * C := mul_le_mul_of_nonneg_right hratio hC
  calc
    C / s + η * D / τ ≤ η * C / τ + η * D / τ := add_le_add hc le_rfl
    _ = _ := by ring
lemma weighted_gradient_small {n : ℕ} {τ s η C D B : ℝ} {m : ℕ}
    {U : Set Base} (hU : IsOpen U) (hτ : 0 < τ) (hs : 0 < s)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hratio : τ / s ≤ η)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    {Z V : Field n} (hZ : ContDiffOn ℝ ∞ Z U) (hV : ContDiffOn ℝ ∞ V U)
    (hbZ : WeightedBound U s (m + 1) C Z)
    (he : WeightedBound U s m (η * D) (fun p => Z p - V p))
    (hbV : WeightedBound U s m B V) (v : Base) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m ((C + D + B) / τ) (gradientAmplitude τ Z v) := by
  have hg := weighted_gradient_small_error hU hτ hs hη hratio hC hD hZ hV hbZ he v hv
  have hl := weighted_leadingDerivative hτ hU.uniqueDiffOn hs hB hV hbV v hv
  have hh := hg.add hU.uniqueDiffOn hs.le
    ((contDiffOn_gradientAmplitude hU hZ τ v).sub (contDiffOn_leadingDerivative τ hV v))
    (contDiffOn_leadingDerivative τ hV v) hl
  apply (hh.congr (fun _ _ => (sub_add_cancel _ _).symm)).mono_const
  calc
    η * (C + D) / τ + B / τ ≤ (1 * (C + D)) / τ + B / τ :=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hη1 (add_nonneg hC hD)) hτ.le) le_rfl
    _ = _ := by ring
lemma weighted_mean_small_error {n : ℕ} {τ s η C D B C' D' B' : ℝ} {m : ℕ}
    {U : Set Base} (hU : IsOpen U) (hτ : 0 < τ) (hs : 0 < s)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hratio : τ / s ≤ η)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hC' : 0 ≤ C') (hD' : 0 ≤ D') (hB' : 0 ≤ B')
    {Z V W Y : Field n}
    (hZ : ContDiffOn ℝ ∞ Z U) (hV : ContDiffOn ℝ ∞ V U)
    (hW : ContDiffOn ℝ ∞ W U) (hY : ContDiffOn ℝ ∞ Y U)
    (hbZ : WeightedBound U s (m + 1) C Z)
    (heZ : WeightedBound U s m (η * D) (fun p => Z p - V p))
    (hbV : WeightedBound U s m B V)
    (hbW : WeightedBound U s (m + 1) C' W)
    (heW : WeightedBound U s m (η * D') (fun p => W p - Y p))
    (hbY : WeightedBound U s m B' Y)
    (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    WeightedBound U s m
      ((n : ℝ) * 2 ^ m * ((C + D) * (C' + D' + B') + B * (C' + D')) * η / τ ^ 2)
      (fun p => QuadraticMean.zeroPair (gradientAmplitude τ Z v p) (gradientAmplitude τ W w p) -
        QuadraticMean.zeroPair (leadingDerivative τ V v p) (leadingDerivative τ Y w p)) := by
  have he1 := weighted_gradient_small_error hU hτ hs hη hratio hC hD hZ hV hbZ heZ v hv
  have he2 := weighted_gradient_small_error hU hτ hs hη hratio hC' hD' hW hY hbW heW w hw
  have hw' := weighted_gradient_small hU hτ hs hη hη1 hratio hC' hD' hB' hW hY hbW heW hbY w hw
  have hv' := weighted_leadingDerivative hτ hU.uniqueDiffOn hs hB hV hbV v hv
  have hbound := QuadraticMean.weighted_zeroPair_error hU.uniqueDiffOn hs
    (div_nonneg hB hτ.le) (div_nonneg (add_nonneg (add_nonneg hC' hD') hB') hτ.le)
    (div_nonneg (mul_nonneg hη (add_nonneg hC hD)) hτ.le)
    (div_nonneg (mul_nonneg hη (add_nonneg hC' hD')) hτ.le)
    (contDiffOn_leadingDerivative τ hV v) (contDiffOn_leadingDerivative τ hY w)
    (contDiffOn_gradientAmplitude hU hZ τ v) (contDiffOn_gradientAmplitude hU hW τ w)
    hv' hw' he1 he2
  convert hbound using 1
  ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
theorem perturbedFreeLM_mean_bound (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z) (q m : ℕ) :
    let N := m + 1 + (q + 1) * (L + 1)
    let η := τ / s + ε / τ ^ p
    let T := perturbedFreeLM τ hG h K hKU R q
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V W : SupportedField (F := Ambient n) K),
      FreeCoefficient G U V → FreeCoefficient G U W →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
        (C * supportedWeightedSeminorm K s N V * supportedWeightedSeminorm K s N W * η / τ ^ 2)
        (seedMeanError τ T V W v w) := by
  dsimp only
  obtain ⟨A, hA, ha⟩ := perturbedFreeLM_uniform_bound τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q (m + 1)
  let η := τ / s + ε / τ ^ p
  let N := m + 1 + (q + 1) * (L + 1)
  let T := perturbedFreeLM τ hG h K hKU R q
  have hη : 0 ≤ η := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hratio : τ / s ≤ η := le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
  have hw (V : SupportedField (F := Ambient n) K) (hV : FreeCoefficient G U V) :
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (m + 1) ((1 + A) * supportedWeightedSeminorm K s N V) (T V) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (η * (A * supportedWeightedSeminorm K s N V)) (fun x => T V x - V x) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (supportedWeightedSeminorm K s N V) V := by
    obtain ⟨he, hz⟩ := ha V hV
    refine ⟨(weightedBound_of_supportedSeminorm s (m + 1) (T V)).mono_const hz, ?_, ?_⟩
    · have he' := ((weightedBound_of_supportedSeminorm s (m + 1) (T V - V)).mono_const he).mono_order
        (show m ≤ m + 1 by omega)
      exact (he'.congr (fun _ _ => rfl) : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (fun x => T V x - V x)).mono_const (by dsimp [η]; linarith)
    · exact (weightedBound_of_supportedSeminorm s N V).mono_order (by dsimp [N]; omega)
  let C := (n : ℝ) * 2 ^ m * ((1 + 2 * A) * (2 + 2 * A) + (1 + 2 * A))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V W hV hW v w hv hw'
  obtain ⟨hZ, hE, hVb⟩ := hw V hV
  obtain ⟨hZ', hE', hWb⟩ := hw W hW
  have hVN : 0 ≤ supportedWeightedSeminorm K s N V := apply_nonneg _ _
  have hWN : 0 ≤ supportedWeightedSeminorm K s N W := apply_nonneg _ _
  have hm := weighted_mean_small_error isOpen_univ hτ hs hη hsmall hratio
    (mul_nonneg (by linarith : 0 ≤ 1 + A) hVN) (mul_nonneg hA hVN) hVN
    (mul_nonneg (by linarith : 0 ≤ 1 + A) hWN) (mul_nonneg hA hWN) hWN
    (T V).contDiff.contDiffOn V.contDiff.contDiffOn (T W).contDiff.contDiffOn W.contDiff.contDiffOn
    hZ hE hVb hZ' hE' hWb v w hv hw'
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (seedMeanError τ T V W v w) at hm
  convert hm using 1
  dsimp [C]
  ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.SmallModes
open JetPolynomial WeightedEstimates
variable {n : ℕ} {G : Field n} {U : Set Base}
theorem perturbedFreeLM_mean_difference (τ : ℝ) (hG : ContDiff ℝ ∞ G) (h : ModeDomain G U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound G U s (m + 1) (B m))
    (R : SupportedField (F := Ambient n) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z) (q m : ℕ) :
    let N := m + 1 + (q + 1) * (L + 1)
    let η := τ / s + ε / τ ^ p
    let T := perturbedFreeLM τ hG h K hKU R q
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V W : SupportedField (F := Ambient n) K),
      FreeCoefficient G U V → FreeCoefficient G U W →
      ∀ a d : ℝ, 0 ≤ a → 0 ≤ d →
      supportedWeightedSeminorm K s N V ≤ a → supportedWeightedSeminorm K s N W ≤ a →
      supportedWeightedSeminorm K s N (V - W) ≤ d →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (C * a * d * η / τ ^ 2)
        (fun x => seedMeanError τ T V V v w x - seedMeanError τ T W W v w x) := by
  dsimp only
  obtain ⟨C, hC, hcmean⟩ := perturbedFreeLM_mean_bound τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro V W hV hW a d ha hd hVa hWa hDiff v w hv hw
  have hsub : FreeCoefficient G U (V - W : SupportedField (F := Ambient n) K) := hV.sub hW
  have h1 := hcmean (V - W) V hsub hV v w hv hw
  have h2 := hcmean W (V - W) hW hsub v w hv hw
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have h1' := h1.mono_const (show C * supportedWeightedSeminorm K s _ (V - W) *
      supportedWeightedSeminorm K s _ V * (τ / s + ε / τ ^ p) / τ ^ 2 ≤
      C * d * a * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have h2' := h2.mono_const (show C * supportedWeightedSeminorm K s _ W *
      supportedWeightedSeminorm K s _ (V - W) * (τ / s + ε / τ ^ p) / τ ^ 2 ≤
      C * a * d * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hadd := h1'.add isOpen_univ.uniqueDiffOn hs.le
    (seedMeanError_smooth τ _ (V - W) V v w).contDiffOn
    (seedMeanError_smooth τ _ W (V - W) v w).contDiffOn h2'
  have he := hadd.congr (fun x _ => seedMeanError_difference τ _ V W v w x)
  convert he using 1
  ring
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
open JetPolynomial (SupportedField supportedWeightedSeminorm weightedBound_of_supportedSeminorm
  supportedSeminorm_le_of_weightedBound)
lemma freeSeed_tsupport (δ τ : ℝ) (b : Base → ℝ) (F : RField 4) :
    tsupport (freeSeed δ τ b F) ⊆ tsupport b := by
  apply closure_mono
  intro p hp
  by_contra hn
  have hb : b p = 0 := by simpa only [Function.mem_support, not_not] using hn
  exact hp (by simp only [freeSeed, hb, mul_zero, Complex.ofReal_zero, zero_smul])
public def supportedFreeSeed (δ τ : ℝ) {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (b : SupportedField (F := ℝ) K) :
    SupportedField (F := Ambient 4) K :=
  let hs := (freeSeed_tsupport δ τ b F).trans b.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (contDiff_of_tsupport_subset h.isOpen (hs.trans hKU)
      (freeSeed_isFree hF h δ τ b.contDiff.contDiffOn).smooth)
    (subset_closure.trans hs)
lemma supportedFreeSeed_isFree (δ τ : ℝ) {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (b : SupportedField (F := ℝ) K) :
    FreeCoefficient (fun p => complexify (F p)) U (supportedFreeSeed δ τ hF h K hKU b) :=
  freeSeed_isFree hF h δ τ b.contDiff.contDiffOn
lemma supportedFreeSeed_bound {δ τ : ℝ} {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (b : SupportedField (F := ℝ) K)
    {s : ℝ≥0} {B D : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hs : 0 < (s : ℝ))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (m : ℕ)
    (hb : supportedWeightedSeminorm K s m b ≤ B)
    (hN : WeightedBound U s m D (freeNormal F)) :
    supportedWeightedSeminorm K s m (supportedFreeSeed δ τ hF h K hKU b) ≤
      (Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ) := by
  have hh := weighted_freeSeed hF h hδ hτ hs hB hD b.contDiff.contDiffOn
    (((weightedBound_of_supportedSeminorm s m b).mono_const hb).restrict_open h.isOpen) hN
  have hn : 0 ≤ (Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ) := by positivity
  have hl : WeightedBound U s m ((Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ))
      (supportedFreeSeed δ τ hF h K hKU b) := hh
  exact supportedSeminorm_le_of_weightedBound hs hn _
    (hl.extend_support h.isOpen ((supportedFreeSeed δ τ hF h K hKU b).tsupport_subset.trans hKU) hn)
lemma corrected_seed_mean (δ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) {F : RField 4} {U : Set Base}
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U) (K : Compacts Base)
    (hKU : (K : Set Base) ⊆ U) (b : SupportedField (F := ℝ) K)
    (T : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Ambient 4) K)
    (v w p : Base) (hp : p ∈ U) :
    let V := supportedFreeSeed δ τ hF h K hKU b
    QuadraticMean.zeroPair (gradientAmplitude τ (T V) v p) (gradientAmplitude τ (T V) w p) =
      δ ^ 2 * b p ^ 2 * v.1 * w.1 + seedMeanError τ T V V v w p := by
  dsimp only
  have hh := freeSeed_zeroPair h hτ δ b v w hp
  change QuadraticMean.zeroPair (leadingDerivative τ (supportedFreeSeed δ τ hF h K hKU b) v p)
      (leadingDerivative τ (supportedFreeSeed δ τ hF h K hKU b) w p) = _ at hh
  rw [seedMeanError, hh]
  ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
open JetPolynomial (SupportedField supportedWeightedSeminorm)
variable {F : RField 4} {U : Set Base}
public def normalizedPerturbedMean (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (q : ℕ) (b : SupportedField (F := ℝ) K) (v w p : Base) : ℝ :=
  let V := supportedFreeSeed δ τ hF h K hKU b
  let T := perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q
  δ⁻¹ ^ 2 * seedMeanError τ T V V v w p
lemma perturbed_seed_mean_identity (δ τ : ℝ) (hδ : δ ≠ 0) (hτ : τ ≠ 0)
    (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (q : ℕ) (b : SupportedField (F := ℝ) K) (v w p : Base) (hp : p ∈ U) :
    let V := supportedFreeSeed δ τ hF h K hKU b
    let T := perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q
    QuadraticMean.zeroPair (gradientAmplitude τ (T V) v p) (gradientAmplitude τ (T V) w p) =
      δ ^ 2 * (b p ^ 2 * v.1 * w.1 + normalizedPerturbedMean δ τ hF h K hKU R q b v w p) := by
  dsimp only
  rw [corrected_seed_mean δ hτ hF h K hKU b _ v w p hp, normalizedPerturbedMean]
  field_simp [hδ]
theorem normalizedPerturbedMean_bound (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + 1) (B m))
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hbN : WeightedBound U s (m + 1 + (q + 1) * (L + 1)) N (freeNormal F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : SupportedField (F := ℝ) K,
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) b ≤ A →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ p) * C)
        (normalizedPerturbedMean δ τ hF h K hKU R q b v w) := by
  obtain ⟨C, hC, hm⟩ := perturbedFreeLM_mean_bound τ (contDiff_complexify hF) (h.complexDomain hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r := m + 1 + (q + 1) * (L + 1)
  let S := Real.sqrt 2 * 2 ^ r * A * N
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨C * S ^ 2, mul_nonneg hC (sq_nonneg S), ?_⟩
  intro b hb v w hv hw
  let V := supportedFreeSeed δ τ hF h K hKU b
  have hV := supportedFreeSeed_isFree δ τ hF h K hKU b
  have hn := supportedFreeSeed_bound hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hh := hm V V hV hV v w hv hw
  have hη : 0 ≤ τ / s + ε / τ ^ p :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hh' := hh.mono_const (show C * supportedWeightedSeminorm K s r V *
      supportedWeightedSeminorm K s r V * (τ / s + ε / τ ^ p) / τ ^ 2 ≤
      C * (S * (δ * τ)) * (S * (δ * τ)) * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hsm := seedMeanError_smooth τ
    (perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q) V V v w
  have hscaled := hh'.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m _ (normalizedPerturbedMean δ τ hF h K hKU R q b v w) at hscaled
  convert hscaled using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  field_simp [hδ.ne', hτ.ne']
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
open JetPolynomial (SupportedField supportedWeightedSeminorm)
variable {F : RField 4} {U : Set Base}
lemma supportedFreeSeed_sub (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) (b c : SupportedField (F := ℝ) K) :
    supportedFreeSeed δ τ hF h K hKU (b - c) =
      supportedFreeSeed δ τ hF h K hKU b - supportedFreeSeed δ τ hF h K hKU c := by
  apply DFunLike.ext
  intro p
  exact congrFun (freeSeed_sub δ τ b c F) p
theorem normalizedPerturbedMean_difference (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + 1) (B m))
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hbN : WeightedBound U s (m + 1 + (q + 1) * (L + 1)) N (freeNormal F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b c : SupportedField (F := ℝ) K) (d : ℝ), 0 ≤ d →
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) b ≤ A →
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) c ≤ A →
      supportedWeightedSeminorm K s (m + 1 + (q + 1) * (L + 1)) (b - c) ≤ d →
      ∀ v w : Base, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (C * (τ / s + ε / τ ^ p) * d)
        (fun x => normalizedPerturbedMean δ τ hF h K hKU R q b v w x -
          normalizedPerturbedMean δ τ hF h K hKU R q c v w x) := by
  obtain ⟨C, hC, hm⟩ := perturbedFreeLM_mean_difference τ (contDiff_complexify hF) (h.complexDomain hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r := m + 1 + (q + 1) * (L + 1)
  let S := Real.sqrt 2 * 2 ^ r * N
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨C * S ^ 2 * A, mul_nonneg (mul_nonneg hC (sq_nonneg S)) hA, ?_⟩
  intro b c d hd hb hc' hbc v w hv hw
  let V := supportedFreeSeed δ τ hF h K hKU b
  let W := supportedFreeSeed δ τ hF h K hKU c
  have hV := supportedFreeSeed_isFree δ τ hF h K hKU b
  have hW := supportedFreeSeed_isFree δ τ hF h K hKU c
  have hvn := supportedFreeSeed_bound hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hwn := supportedFreeSeed_bound hF h K hKU c hδ.le hτ.le hs hA hN r hc' hbN
  have hdn := supportedFreeSeed_bound hF h K hKU (b - c) hδ.le hτ.le hs hd hN r hbc hbN
  rw [supportedFreeSeed_sub] at hdn
  have hva : supportedWeightedSeminorm K s r V ≤ S * A * (δ * τ) := by
    convert hvn using 1
    dsimp [S]
    ring
  have hwa : supportedWeightedSeminorm K s r W ≤ S * A * (δ * τ) := by
    convert hwn using 1
    dsimp [S]
    ring
  have hda : supportedWeightedSeminorm K s r (V - W) ≤ S * d * (δ * τ) := by
    convert hdn using 1
    dsimp [S]
    ring
  have hh := hm V W hV hW (S * A * (δ * τ)) (S * d * (δ * τ))
    (by positivity) (by positivity) hva hwa hda v w hv hw
  let T := perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q
  have hsm := (seedMeanError_smooth τ T V V v w).sub (seedMeanError_smooth τ T W W v w)
  have hh' := hh.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  have hcongr := hh'.congr (fun x _ => show
      normalizedPerturbedMean δ τ hF h K hKU R q b v w x -
        normalizedPerturbedMean δ τ hF h K hKU R q c v w x =
      δ⁻¹ ^ 2 • (seedMeanError τ T V V v w x - seedMeanError τ T W W v w x) by
    change δ⁻¹ ^ 2 * _ - δ⁻¹ ^ 2 * _ = δ⁻¹ ^ 2 * (_ - _)
    ring)
  convert hcongr using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  field_simp [hδ.ne', hτ.ne']
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
open JetPolynomial (SupportedField supportedWeightedSeminorm)
variable {F : RField 4} {U : Set Base}
public def correctedNormalSeed (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (q : ℕ) (b : SupportedField (F := ℝ) K) : SupportedField (F := Ambient 4) K :=
  perturbedFreeLM τ (contDiff_complexify hF) (h.complexDomain hF) K hKU R q
    (supportedFreeSeed δ τ hF h K hKU b)
public def correctedSeedBudget (L : ℕ) (B D : ℕ → ℝ) (q m : ℕ) (N : ℝ) : ℝ :=
  (1 + freeModeBudget 4 L B D q m) *
    (Real.sqrt 2 * 2 ^ (m + (q + 1) * (L + 1)) * N)
lemma correctedSeedBudget_nonneg (L : ℕ) (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (q m : ℕ) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ correctedSeedBudget L B D q m N := by
  have h := freeModeBudget_nonneg 4 L B D hB q m
  dsimp only [correctedSeedBudget]
  positivity
lemma correctedNormalSeed_sub (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (q : ℕ) (b c : SupportedField (F := ℝ) K) :
    correctedNormalSeed δ τ hF h K hKU R q (b - c) =
      correctedNormalSeed δ τ hF h K hKU R q b - correctedNormalSeed δ τ hF h K hKU R q c := by
  simp only [correctedNormalSeed, supportedFreeSeed_sub, map_sub]
theorem correctedNormalSeed_bound (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F U)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U) {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) U s (m + 1) (B m))
    (R : SupportedField (F := Ambient 4) K →ₗ[ℝ] SupportedField (F := Fin 3 → ℂ) K)
    (hR : ∀ m Z, supportedWeightedSeminorm K s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm K s (m + L) Z)
    (q m : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hbN : WeightedBound U s (m + (q + 1) * (L + 1)) N (freeNormal F))
    (b : SupportedField (F := ℝ) K)
    (hb : supportedWeightedSeminorm K s (m + (q + 1) * (L + 1)) b ≤ A) :
    supportedWeightedSeminorm K s m (correctedNormalSeed δ τ hF h K hKU R q b) ≤
      correctedSeedBudget L B D q m N * A * (δ * τ) := by
  have hv := supportedFreeSeed_bound hF h K hKU b hδ hτ.le hs hA hN
    (m + (q + 1) * (L + 1)) hb hbN
  have ht := freeModeBudget_size (contDiff_complexify hF) (h.complexDomain hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
    (supportedFreeSeed δ τ hF h K hKU b) (supportedFreeSeed_isFree δ τ hF h K hKU b)
  have hbudget := freeModeBudget_nonneg 4 L B D hB q m
  calc
    _ ≤ (1 + freeModeBudget 4 L B D q m) *
        supportedWeightedSeminorm K s (m + (q + 1) * (L + 1))
          (supportedFreeSeed δ τ hF h K hKU b) := ht
    _ ≤ (1 + freeModeBudget 4 L B D q m) *
        ((Real.sqrt 2 * 2 ^ (m + (q + 1) * (L + 1)) * A * N) * (δ * τ)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by dsimp only [correctedSeedBudget]; ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma inverse_supportedCoordinateEquiv_norm {A B F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : A ≃ₗᵢ[ℝ] B) (K : Compacts A) {s : ℝ≥0} (hs : 0 < (s : ℝ)) (m : ℕ)
    (f : SupportedField (F := F) (K.map e e.continuous)) :
    supportedWeightedSeminorm K s m ((supportedCoordinateEquiv e K).symm f) =
      supportedWeightedSeminorm (K.map e e.continuous) s m f := by
  have hh := supportedCoordinateEquiv_norm e K hs m ((supportedCoordinateEquiv e K).symm f)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh.symm
namespace Perturbation
open RealModes SmallModes
variable {F : RField 4} {V : Set SmallModes.Base}
public def coordinateCorrectedSeed (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b : SupportedField (F := ℝ) (modeSupport K)) : SupportedField (F := Fin 4 → ℂ) K :=
  (supportedCoordinateEquiv planeCoordinateIsometry K).symm
    (correctedNormalSeed δ τ hF h (modeSupport K) hKV R q b)
lemma coordinateCorrectedSeed_sub (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    (R : SupportedField (F := Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (q : ℕ) (b c : SupportedField (F := ℝ) (modeSupport K)) :
    coordinateCorrectedSeed δ τ hF h K hKV R q (b - c) =
      coordinateCorrectedSeed δ τ hF h K hKV R q b -
        coordinateCorrectedSeed δ τ hF h K hKV R q c := by
  simp only [coordinateCorrectedSeed, correctedNormalSeed_sub, map_sub]
lemma coordinateCorrectedSeed_bound (δ τ : ℝ) (hF : ContDiff ℝ ∞ F) (h : RealModeDomain F V)
    (K : Compacts Base) (hKV : (modeSupport K : Set SmallModes.Base) ⊆ V)
    {s : ℝ≥0} {ε : ℝ} {p L : ℕ}
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ p ≤ 1)
    (B D : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hD : ∀ m, 0 ≤ D m)
    (hc : ∀ m, ReconstructionCoefficientBound (fun p => complexify (F p)) V s (m + 1) (B m))
    (R : SupportedField (F := Ambient 4) (modeSupport K) →ₗ[ℝ]
      SupportedField (F := Fin 3 → ℂ) (modeSupport K))
    (hR : ∀ m Z, supportedWeightedSeminorm (modeSupport K) s m (R Z) ≤
      ε / τ ^ p * D m * supportedWeightedSeminorm (modeSupport K) s (m + L) Z)
    (q m : ℕ) (A N : ℝ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hbN : WeightedBound V s (m + (q + 1) * (L + 1)) N (freeNormal F))
    (b : SupportedField (F := ℝ) (modeSupport K))
    (hb : supportedWeightedSeminorm (modeSupport K) s (m + (q + 1) * (L + 1)) b ≤ A) :
    supportedWeightedSeminorm K s m (coordinateCorrectedSeed δ τ hF h K hKV R q b) ≤
      correctedSeedBudget L B D q m N * A * (δ * τ) := by
  rw [coordinateCorrectedSeed, inverse_supportedCoordinateEquiv_norm _ _ hs]
  exact correctedNormalSeed_bound δ τ hF h (modeSupport K) hKV hδ hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m A N hA hN hbN b hb
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open WeightedEstimates
lemma real_pullbackField_inverse {χ e : SmallModes.Base → SmallModes.Base} {x : SmallModes.Base}
    (hχ : DifferentiableAt ℝ χ x) (he : DifferentiableAt ℝ e (χ x))
    (hi : e ∘ χ =ᶠ[nhds x] id) (A : Tensor) :
    pullbackField χ x (pullbackField e (χ x) A) = A := by
  have hc := congrArg QuadraticMean.realPart
    (complexPullbackField_inverse hχ he hi (RealModes.complexify A))
  simpa only [complexPullbackField, realPart_complexPullback, realPart_complexify, pullbackField] using hc
lemma weighted_residual_from_chart
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {R : SmallModes.Base → Tensor} (hRs : tsupport R ⊆ e.source)
    {τ C J D : ℝ} {m : ℕ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hC : 0 ≤ C) (hJ : 1 ≤ J) (hD : 0 ≤ D)
    (hcoords : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield : ∀ v, ‖v‖ ≤ 1 → WeightedBound e.source τ m D (SmallModes.coordDeriv v e))
    (hsm : ContDiffOn ℝ ∞ (fun y => pullbackField e.symm y (R (e.symm y))) e.target)
    (hb : WeightedBound e.target τ m C (fun y => pullbackField e.symm y (R (e.symm y)))) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (JetPolynomial.tensorChartBudget m J D * C) R := by
  have hc := hb.comp_coordinates e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hτ hτ1 hJ hC
    he hsm (fun _ hx => e.map_source hx) hcoords
  have hp := weighted_pullbackField_apply e.open_source hτ (by positivity) hD
    (hsm.comp he (fun _ hx => e.map_source hx)) he hc hfield
  have hid (x : SmallModes.Base) (hx : x ∈ e.source) :
      pullbackField e x (pullbackField e.symm (e x) (R (e.symm (e x)))) = R x := by
    rw [e.left_inv hx]
    apply real_pullbackField_inverse
    · exact (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    · exact (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
    · filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  have hl : WeightedBound e.source τ m (JetPolynomial.tensorChartBudget m J D * C) R := by
    have hh := hp.congr (fun x hx => (hid x hx).symm)
    convert hh using 1
    unfold JetPolynomial.tensorChartBudget
    ring
  exact hl.extend_support e.open_source hRs
    (mul_nonneg (JetPolynomial.tensorChartBudget_nonneg m (zero_le_one.trans hJ) hD) hC)
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ModulatedJets
lemma first_variation_phase_factor (e : Expression) (G : Base → Space)
    (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) (τ : ℝ) (z : Base × ℝ) :
    phase τ φ z.1 * conjugatedVariation e G (singlePhase φ) (singleDirection H) τ 0 z =
      ((ofExpression e).differentiate 0).evalComplex G
        (complexDirectionData G (fun p => phase τ φ p • H p)) z := by
  have hp : phaseProduct (singlePhase φ) τ 0 z.1 = phase τ φ z.1 := by
    simp [phaseProduct, singlePhase]
  rw [conjugatedVariation, hp, ← mul_assoc,
    mul_inv_cancel₀ (show phase τ φ z.1 ≠ 0 from Complex.exp_ne_zero _), one_mul,
    single_oscillatoryData]
  rfl
namespace Perturbation
public def linearized {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G H : Base → Space)
    (t : ℝ) (p : Base) : ℝ := ∑ l, ε ^ (l.val + 1) * (P l).variation G H (p,t)
lemma linearized_real_mode {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) {φ : Base → ℝ} {H : Base → Fin 4 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hH : ContDiff ℝ ∞ H) (τ t : ℝ) (p : Base) :
    linearized P ε G (realField (fun x => phase τ φ x • H x)) t p =
      (phase τ φ p * conjugated P ε G (singlePhase φ) (singleDirection H) τ 0 (p,t)).re := by
  have hs : ContDiff ℝ ∞ (fun x => phase τ φ x • H x) := (phase_smooth hφ τ).smul hH
  unfold linearized conjugated
  simp only [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show phase τ φ p * (ε ^ (l.val + 1) •
      conjugatedVariation (P l) G (singlePhase φ) (singleDirection H) τ 0 (p,t)) =
      ε ^ (l.val + 1) • (phase τ φ p *
        conjugatedVariation (P l) G (singlePhase φ) (singleDirection H) τ 0 (p,t)) by
    simp only [Complex.real_smul]; ring]
  rw [first_variation_phase_factor (P l) G φ H τ (p,t), complex_first_variation (P l) G hs]
  simp [-Complex.ofReal_pow]
lemma conjugatedLM_realization {n : ℕ} {O : Set LowJet} {U : Set Base}
    {G : Base → Space} (hO : IsOpen O) (hU : IsOpen U) (P : Fin n → Expression)
    (hP : ∀ l, (P l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ ε t : ℝ)
    (H : SupportedField (F := Fin 4 → ℂ) K) (p : Base) :
    linearized P ε G (realField (fun x => phase τ φ x • H x)) t p =
      (phase τ φ p * conjugatedLM hO hU P hP hG hQ K hKU hφ τ ε t H p).re := by
  rw [conjugatedLM_apply]
  exact linearized_real_mode P ε G hφ H.contDiff τ t p
lemma linearized_add {n : ℕ} (P : Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {H K : Base → Space} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (t : ℝ) (p : Base) :
    linearized P ε G (fun x => H x + K x) t p =
      linearized P ε G H t p + linearized P ε G K t p := by
  simp only [linearized, Expression.variation_add _ G hH hK, mul_add, Finset.sum_add_distrib]
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open ModulatedJets
public def coordinateRealLinearized {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (X : RealModes.RField 4) (t : ℝ) : SmallModes.Base → Fin 3 → ℝ :=
  fun p i => linearized (P i) ε G (X ∘ planeCoordinateIsometry) t (planeCoordinateIsometry.symm p)
lemma coordinatePolynomialOperator_realization {n : ℕ} {O : Set LowJet} {U : Set Base}
    {G : Base → Space} (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ i l, (P i l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (τ ε : ℝ) (Z : SupportedField (F := Fin 4 → ℂ) (modeSupport K)) :
    coordinateRealLinearized P ε G (RealModes.realOsc τ Z) 0 =
      RealModes.realOsc τ (coordinatePolynomialOperator hO hU P hP hG hQ K hKU τ ε Z) := by
  let H := (supportedCoordinateEquiv planeCoordinateIsometry K).symm Z
  have hf : RealModes.realOsc τ Z ∘ planeCoordinateIsometry =
      realField (fun x => phase τ firstPhase x • H x) := by
    funext x a
    rfl
  funext p i
  change linearized (P i) ε G (RealModes.realOsc τ Z ∘ planeCoordinateIsometry) 0
      (planeCoordinateIsometry.symm p) =
    (SmallModes.unitMode τ p * conjugatedLM hO hU (P i) (hP i) hG hQ K hKU
      firstPhase_smooth τ ε 0 H (planeCoordinateIsometry.symm p)).re
  rw [hf, conjugatedLM_realization hO hU (P i) (hP i) hG hQ K hKU firstPhase_smooth τ ε 0 H]
  rfl
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open SmallModes
public def coordinateFullLinearized {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G : Base → Space) (X : RealModes.RField 4) : SmallModes.Base → Fin 3 → ℝ :=
  RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
    coordinateRealLinearized P ε G X 0
lemma coordinateFullLinearized_residual {n : ℕ} {O : Set LowJet} {U : Set Base}
    {G : Base → Space} (hO : IsOpen O) (hU : IsOpen U) (P : Fin 3 → Fin n → Expression)
    (hP : ∀ i l, (P i l).SmoothCoeffs O) (hG : ContDiff ℝ ∞ G)
    (hQ : Set.MapsTo (lowJet G) U O) (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (τ ε : ℝ) (Z : SupportedField (F := Fin 4 → ℂ) (modeSupport K))
    (f : SupportedField (F := Fin 3 → ℂ) (modeSupport K)) :
    let R := coordinatePolynomialOperator hO hU P hP hG hQ K hKU τ ε
    let A := (conjugatedDLM τ (coordinateComplexField_smooth hG) (modeSupport K)).restrictScalars ℝ + R
    coordinateFullLinearized P ε G (RealModes.realOsc τ Z) - RealModes.realOsc τ f =
      RealModes.realOsc τ (A Z - f) := by
  dsimp only
  have hF : ContDiff ℝ ∞ (G ∘ planeCoordinateIsometry.symm) :=
    hG.comp planeCoordinateIsometry.symm.contDiff
  have hp := coordinatePolynomialOperator_realization hO hU P hP hG hQ K hKU τ ε Z
  funext p
  have hm := RealModes.realLinearized_residual (hF.differentiable (by simp) p)
    (Z.contDiff.differentiable (by simp) p) τ f
  change RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm)
      (RealModes.realOsc τ Z) p + coordinateRealLinearized P ε G (RealModes.realOsc τ Z) 0 p -
      RealModes.realOsc τ f p = _
  rw [hp]
  have ha : RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm)
        (RealModes.realOsc τ Z) p +
      RealModes.realOsc τ (coordinatePolynomialOperator hO hU P hP hG hQ K hKU τ ε Z) p -
      RealModes.realOsc τ f p =
      (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm)
        (RealModes.realOsc τ Z) p - RealModes.realOsc τ f p) +
      RealModes.realOsc τ (coordinatePolynomialOperator hO hU P hP hG hQ K hKU τ ε Z) p := by abel
  rw [ha, hm]
  funext i
  change (unitMode τ p * (conjugatedD τ (coordinateComplexField G) Z p i - f p i)).re +
      (unitMode τ p * (coordinatePolynomialOperator hO hU P hP hG hQ K hKU τ ε Z p i)).re =
    (unitMode τ p * (conjugatedD τ (coordinateComplexField G) Z p i +
      coordinatePolynomialOperator hO hU P hP hG hQ K hKU τ ε Z p i - f p i)).re
  simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.JetPolynomial.MixedExpression
private theorem degree_addition {j : Fin 3} {e : MixedExpression} {n : ℕ}
    (he : DegreeIn j e n) (G : Base → Space) (J₁ J₂ J₃ : JetData) (z : Base × ℝ)
    (h₂ : ∀ i, i ≠ j.succ → ∀ w a, J₂ i w a z.1 = J₁ i w a z.1)
    (h₃ : ∀ i, i ≠ j.succ → ∀ w a, J₃ i w a z.1 = J₁ i w a z.1)
    (hadd : ∀ w a, J₃ j.succ w a z.1 = J₁ j.succ w a z.1 + J₂ j.succ w a z.1) :
    (n = 0 → e.evalComplex G J₁ z = e.evalComplex G J₂ z ∧
      e.evalComplex G J₃ z = e.evalComplex G J₁ z) ∧
    (n = 1 → e.evalComplex G J₃ z = e.evalComplex G J₁ z + e.evalComplex G J₂ z) := by
  induction he with
  | coeff c =>
    constructor
    · intro _; exact ⟨rfl, rfl⟩
    · intro hn; omega
  | zero k => simp [evalComplex]
  | other i w a hi h ih =>
    constructor
    · intro hn
      obtain ⟨h12, h31⟩ := ih.1 hn
      simp only [evalComplex, h₂ i hi, h₃ i hi, h12, h31, and_self]
    · intro hn
      simp only [evalComplex, h₂ i hi, h₃ i hi, ih.2 hn, mul_add]
  | @same e k w a h ih =>
    constructor
    · intro hn; omega
    · intro hn
      have hk : k = 0 := by omega
      obtain ⟨h12, h31⟩ := ih.1 hk
      simp only [evalComplex, hadd, h31, ← h12, add_mul]
  | add he hf ihe ihf =>
    constructor
    · intro hn
      obtain ⟨he12, he31⟩ := ihe.1 hn
      obtain ⟨hf12, hf31⟩ := ihf.1 hn
      simp only [evalComplex, he12, he31, hf12, hf31, and_self]
    · intro hn
      simp only [evalComplex, ihe.2 hn, ihf.2 hn]
      ring
theorem DegreeIn.evalComplex_add {j : Fin 3} {e : MixedExpression}
    (he : DegreeIn j e 1) (G : Base → Space) (J₁ J₂ J₃ : JetData) (z : Base × ℝ)
    (h₂ : ∀ i, i ≠ j.succ → ∀ w a, J₂ i w a z.1 = J₁ i w a z.1)
    (h₃ : ∀ i, i ≠ j.succ → ∀ w a, J₃ i w a z.1 = J₁ i w a z.1)
    (hadd : ∀ w a, J₃ j.succ w a z.1 = J₁ j.succ w a z.1 + J₂ j.succ w a z.1) :
    e.evalComplex G J₃ z = e.evalComplex G J₁ z + e.evalComplex G J₂ z :=
  (degree_addition he G J₁ J₂ J₃ z h₂ h₃ hadd).2 rfl
theorem DegreeIn.evalComplex_independent {j : Fin 3} {e : MixedExpression}
    (he : DegreeIn j e 0) (G : Base → Space) (J₁ J₂ : JetData) (z : Base × ℝ)
    (h₂ : ∀ i, i ≠ j.succ → ∀ w a, J₂ i w a z.1 = J₁ i w a z.1) :
    e.evalComplex G J₁ z = e.evalComplex G J₂ z := by
  let J₃ : JetData := fun i w a p => if i = j.succ then J₁ i w a p + J₂ i w a p else J₁ i w a p
  exact ((degree_addition he G J₁ J₂ J₃ z h₂
    (fun i hi w a => by simp only [J₃, hi, ↓reduceIte])
    (fun w a => by simp only [J₃, ↓reduceIte])).1 rfl).1
end ClosedSurfaceR4.JetPolynomial.MixedExpression
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression
public abbrev DirectionJets := List (Fin 2) → Fin 4 → Base → ℂ
public def pairJetData (G : Base → Space) (J K : DirectionJets) : JetData :=
  ![fun w a p => (jet G w a p : ℂ), J, K, 0]
public def quadraticComplex (e : Expression) (G : Base → Space)
    (J K : DirectionJets) (z : Base × ℝ) : ℂ :=
  (e.variations 1).evalComplex G (pairJetData G J K) z
lemma quadraticComplex_add_left (e : Expression) (G : Base → Space)
    (J K L : DirectionJets) (z : Base × ℝ) :
    quadraticComplex e G (J + K) L z = quadraticComplex e G J L z + quadraticComplex e G K L z := by
  apply DegreeIn.evalComplex_add (j := 0)
    (show DegreeIn 0 (e.variations 1) 1 by simpa using e.variations_degree 1 0)
  · intro i hi w a
    fin_cases i <;> simp_all [pairJetData]
  · intro i hi w a
    fin_cases i <;> simp_all [pairJetData]
  · intro w a
    rfl
lemma quadraticComplex_add_right (e : Expression) (G : Base → Space)
    (J K L : DirectionJets) (z : Base × ℝ) :
    quadraticComplex e G J (K + L) z = quadraticComplex e G J K z + quadraticComplex e G J L z := by
  apply DegreeIn.evalComplex_add (j := 1)
    (show DegreeIn 1 (e.variations 1) 1 by simpa using e.variations_degree 1 1)
  · intro i hi w a
    fin_cases i <;> simp_all [pairJetData]
  · intro i hi w a
    fin_cases i <;> simp_all [pairJetData]
  · intro w a
    rfl
lemma quadraticComplex_smul_left (e : Expression) (G : Base → Space)
    (J K : DirectionJets) (c : ℂ) (z : Base × ℝ) :
    quadraticComplex e G (c • J) K z = c * quadraticComplex e G J K z := by
  have hh := (show DegreeIn 0 (e.variations 1) 1 by simpa using e.variations_degree 1 0).evalComplex_scaleSlot
    G (pairJetData G J K) (fun _ => c) z
  have he : scaleJetSlot (pairJetData G J K) 0 (fun _ => c) = pairJetData G (c • J) K := by
    funext i w a p
    fin_cases i <;> simp [scaleJetSlot, pairJetData]
  rw [he, pow_one] at hh
  exact hh
lemma quadraticComplex_smul_right (e : Expression) (G : Base → Space)
    (J K : DirectionJets) (c : ℂ) (z : Base × ℝ) :
    quadraticComplex e G J (c • K) z = c * quadraticComplex e G J K z := by
  have hh := (show DegreeIn 1 (e.variations 1) 1 by simpa using e.variations_degree 1 1).evalComplex_scaleSlot
    G (pairJetData G J K) (fun _ => c) z
  have he : scaleJetSlot (pairJetData G J K) 1 (fun _ => c) = pairJetData G J (c • K) := by
    funext i w a p
    fin_cases i <;> simp [scaleJetSlot, pairJetData]
  rw [he, pow_one] at hh
  exact hh
public def starDirectionJets (J : DirectionJets) : DirectionJets := fun w a p => star (J w a p)
lemma evalComplex_star (e : MixedExpression) (G : Base → Space) (J : JetData) (z : Base × ℝ) :
    e.evalComplex G (fun i w a p => star (J i w a p)) z = star (e.evalComplex G J z) := by
  induction e with
  | coeff c => simp only [evalComplex, Complex.star_def, Complex.conj_ofReal]
  | atom i w a e ih => simp only [evalComplex, ih, star_mul']
  | add e f ihe ihf => simp only [evalComplex, ihe, ihf, star_add]
lemma quadraticComplex_star (e : Expression) (G : Base → Space)
    (J K : DirectionJets) (z : Base × ℝ) :
    quadraticComplex e G (starDirectionJets J) (starDirectionJets K) z =
      star (quadraticComplex e G J K z) := by
  have he : pairJetData G (starDirectionJets J) (starDirectionJets K) =
      fun i w a p => star (pairJetData G J K i w a p) := by
    funext i w a p
    fin_cases i <;> simp [pairJetData, starDirectionJets]
  change (e.variations 1).evalComplex G _ z = _
  rw [he]
  exact evalComplex_star (e.variations 1) G (pairJetData G J K) z
end ClosedSurfaceR4.JetPolynomial
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m3 : Prop := ∀ {j : Fin 3} {e : OAI.ClosedSurfaceR4.JetPolynomial.MixedExpression}, OAI.ClosedSurfaceR4.JetPolynomial.MixedExpression.DegreeIn j e 1 → ∀ (G : OAI.ClosedSurfaceR4.JetPolynomial.Base → OAI.ClosedSurfaceR4.JetPolynomial.Space) (J₁ J₂ J₃ : OAI.ClosedSurfaceR4.JetPolynomial.MixedExpression.JetData) (z : OAI.ClosedSurfaceR4.JetPolynomial.Base × ℝ), (∀ (i : Fin (3 + 1)), i ≠ j.succ → ∀ (w : List (Fin 2)) (a : Fin 4), J₂ i w a z.1 = J₁ i w a z.1) → (∀ (i : Fin (3 + 1)), i ≠ j.succ → ∀ (w : List (Fin 2)) (a : Fin 4), J₃ i w a z.1 = J₁ i w a z.1) → (∀ (w : List (Fin 2)) (a : Fin 4), J₃ j.succ w a z.1 = J₁ j.succ w a z.1 + J₂ j.succ w a z.1) → e.evalComplex G J₃ z = e.evalComplex G J₁ z + e.evalComplex G J₂ z
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m3
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1.H2 :=
  fun hk h a0 a1 => h a0 a1 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1
end
