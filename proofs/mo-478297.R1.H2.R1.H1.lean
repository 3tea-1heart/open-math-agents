import OMAReductions.R_mo_478297_R1_H2_R1
import Mathlib

-- Step mo-478297.R1.H2.R1.H1
-- Credit: @chrisneeley
-- Adapted from proofs/mo-478297.R2.H1.lean

/-
本文件改编自 OpenAI Math，Apache-2.0，版本 0364b3e06d1c3b91010358658966a9ae79491f15。
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis
已按定理依赖精简、整合源码，并适配 Lean 4.33.1。
-/
/- 取中心投影的有限符号平均，再在直积分的几乎所有纤维上应用因子界 C，
得到 3C + 2。最后在有限个矩阵系数和测试向量生成的可分空间上应用此界。 -/

-- KadisonSimilarity/Representation/VectorSpectralMeasure
namespace OAI
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace KadisonSimilarity.VectorSpectralMeasure
variable {X H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
def realCM (f : C(X,ℝ)) : C(X,ℂ) := ⟨fun x => (f x : ℂ),by fun_prop⟩
@[simp] lemma realCM_apply (f : C(X,ℝ)) (x : X) : realCM f x = (f x : ℂ) := rfl
@[simp] lemma realCM_add (f g : C(X,ℝ)) : realCM (f+g) = realCM f+realCM g := by ext; simp
@[simp] lemma realCM_sub (f g : C(X,ℝ)) : realCM (f-g) = realCM f-realCM g := by ext; simp
@[simp] lemma realCM_smul (c : ℝ) (f : C(X,ℝ)) : realCM (c • f) = (c:ℂ) • realCM f := by ext; simp
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in lemma real_nonneg (f : C(X,ℝ)) (hf : 0 ≤ f) : 0 ≤ (⟪v, Φ (realCM f) v⟫_ℂ).re := by
  let g : C(X,ℂ) := realCM ⟨fun x => Real.sqrt (f x),by fun_prop⟩
  have he : star g * g = realCM f := by
    ext x
    simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,realCM_apply,g,ContinuousMap.coe_mk,Complex.star_def,Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (show 0 ≤ f x from hf x))
  rw [← he,map_mul,map_star]
  change 0 ≤ (⟪v, (star (Φ g)) ((Φ g) v)⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := (Φ g) v)
def functional : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ where
  toFun f := (⟪v,Φ (realCM f.toContinuousMap) v⟫_ℂ).re
  map_add' f g := by
    change (⟪v,Φ (realCM (f.toContinuousMap+g.toContinuousMap)) v⟫_ℂ).re = _
    simp [inner_add_right]
  map_smul' c f := by
    change (⟪v,Φ (realCM (c • f.toContinuousMap)) v⟫_ℂ).re = c * _
    rw [realCM_smul,map_smul]
    simp only [FunLike.coe_smul,Pi.smul_apply,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  monotone' f g hfg := by
    have he := real_nonneg Φ v (g.toContinuousMap-f.toContinuousMap) (sub_nonneg.mpr hfg)
    simpa [inner_sub_right] using he
def measure : Measure X := RealRMK.rieszMeasure (functional Φ v)
instance : IsFiniteMeasure (measure Φ v) := by dsimp [measure]; infer_instance
instance : (measure Φ v).Regular := by dsimp [measure]; infer_instance
lemma integral_real (f : C(X,ℝ)) : ∫ x, f x ∂measure Φ v = (⟪v,Φ (realCM f) v⟫_ℂ).re := by
  exact RealRMK.integral_rieszMeasure (functional Φ v) (CompactlySupportedContinuousMap.continuousMapEquiv f)
lemma integral_complex (f : C(X,ℂ)) : ∫ x, f x ∂measure Φ v = ⟪v,Φ f v⟫_ℂ := by
  let fr : C(X,ℝ) := ⟨fun x => (f x).re,by fun_prop⟩
  let fi : C(X,ℝ) := ⟨fun x => (f x).im,by fun_prop⟩
  have he : f = realCM fr + Complex.I • realCM fi := by
    ext x
    simpa [fr,fi,smul_eq_mul,mul_comm] using (Complex.re_add_im (f x)).symm
  have hi_real (g : C(X,ℝ)) : (⟪v,Φ (realCM g) v⟫_ℂ).im = 0 := by
    have hs : star (Φ (realCM g)) = Φ (realCM g) := by
      rw [← map_star]; congr 1; ext x; simp
    have ht := inner_conj_symm (𝕜 := ℂ) v (Φ (realCM g) v)
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hs] at ht
    have hh := congrArg Complex.im ht
    simp only [Complex.conj_im] at hh
    linarith
  have hb (g : C(X,ℝ)) : ∫ x, (g x : ℂ) ∂measure Φ v = ⟪v,Φ (realCM g) v⟫_ℂ := by
    rw [integral_complex_ofReal,integral_real]
    exact Complex.ext (by simp) (by simp [hi_real])
  rw [he,map_add,map_smul]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,realCM_apply,add_apply,
    smul_apply,inner_add_right,inner_smul_right]
  have hir : Integrable (fun x => (fr x : ℂ)) (measure Φ v) :=
    (Complex.continuous_ofReal.comp fr.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hii : Integrable (fun x => (fi x : ℂ)) (measure Φ v) :=
    (Complex.continuous_ofReal.comp fi.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ x, (fr x : ℂ) ∂measure Φ v) +
        (∫ x, Complex.I • (fi x : ℂ) ∂measure Φ v) := integral_add hir (hii.smul Complex.I)
    _ = _ := by rw [integral_smul,hb,hb]; rfl
end KadisonSimilarity.VectorSpectralMeasure
end
end OAI
-- KadisonSimilarity/Derivation/CyclicSpectralIsometry
namespace OAI
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace KadisonSimilarity.VectorSpectralMeasure
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
lemma inner_toLp (f g : C(X,ℂ)) :
    ⟪ContinuousMap.toLp 2 (measure Φ v) ℂ f, ContinuousMap.toLp 2 (measure Φ v) ℂ g⟫_ℂ =
      ⟪Φ f v,Φ g v⟫_ℂ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, (star f*g) x ∂measure Φ v := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (μ := measure Φ v) (p := 2) (𝕜 := ℂ) f,
        ContinuousMap.coeFn_toLp (μ := measure Φ v) (p := 2) (𝕜 := ℂ) g] with x hx hy
      simp only [hx,hy,RCLike.inner_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,Complex.star_def]
      ring
    _ = ⟪v,Φ (star f*g) v⟫_ℂ := integral_complex Φ v _
    _ = _ := by
      rw [map_mul,map_star]
      change ⟪v,star (Φ f) (Φ g v)⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
def vectorLinear : C(X,ℂ) →ₗ[ℂ] H where
  toFun f := Φ f v
  map_add' f g := by simp
  map_smul' c f := by simp
lemma norm_toLp (f : C(X,ℂ)) :
    ‖ContinuousMap.toLp 2 (measure Φ v) ℂ f‖ = ‖vectorLinear Φ v f‖ := by
  have he := congrArg Complex.re (inner_toLp Φ v f f)
  change RCLike.re (⟪ContinuousMap.toLp 2 (measure Φ v) ℂ f,ContinuousMap.toLp 2 (measure Φ v) ℂ f⟫_ℂ) =
    RCLike.re (⟪Φ f v,Φ f v⟫_ℂ) at he
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
def cyclicMap : Lp ℂ 2 (measure Φ v) →L[ℂ] H :=
  (vectorLinear Φ v).extendOfNorm (ContinuousMap.toLp 2 (measure Φ v) ℂ).toLinearMap
lemma cyclicMap_toLp (f : C(X,ℂ)) :
    cyclicMap Φ v (ContinuousMap.toLp 2 (measure Φ v) ℂ f) = Φ f v := by
  apply LinearMap.extendOfNorm_eq
  · exact ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := measure Φ v) (𝕜 := ℂ) (by norm_num)
  · exact ⟨1,fun g => by simp only [one_mul]; exact le_of_eq (norm_toLp Φ v g).symm⟩
lemma norm_cyclicMap (f : Lp ℂ 2 (measure Φ v)) : ‖cyclicMap Φ v f‖ = ‖f‖ := by
  refine (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := measure Φ v) (𝕜 := ℂ) (by norm_num)).induction
    (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) f
  obtain ⟨g,rfl⟩ := hy
  rw [cyclicMap_toLp]
  exact (norm_toLp Φ v g).symm
def cyclicIsometry : Lp ℂ 2 (measure Φ v) →ₗᵢ[ℂ] H :=
  ⟨(cyclicMap Φ v).toLinearMap,norm_cyclicMap Φ v⟩
lemma cyclicMap_range : Set.range (cyclicMap Φ v) =
    closure (Set.range (fun f : C(X, ℂ) => Φ f v)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ξ, rfl⟩
    have hξ := (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
      (μ := measure Φ v) (𝕜 := ℂ) (by norm_num)) ξ
    exact map_mem_closure (cyclicMap Φ v).continuous hξ (by
      rintro _ ⟨f, rfl⟩
      exact ⟨f, (cyclicMap_toLp Φ v f).symm⟩)
  · apply closure_minimal
    · rintro _ ⟨f, rfl⟩
      exact ⟨ContinuousMap.toLp 2 (measure Φ v) ℂ f, cyclicMap_toLp Φ v f⟩
    · exact (cyclicIsometry Φ v).isometry.isClosedEmbedding.isClosed_range
end KadisonSimilarity.VectorSpectralMeasure
end
end OAI
-- KadisonSimilarity/Representation/SpectralBaseTopology
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable (A : Type*) [CommCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
theorem characterSpace_metrizable :
    TopologicalSpace.MetrizableSpace (WeakDual.characterSpace ℂ A) := by
  apply WeakDual.metrizable_of_isCompact ℂ A
  exact isCompact_iff_compactSpace.mpr inferInstance
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CyclicCommutativeModel
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A H : Type*} [CommCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance spectralMeasurableSpace : MeasurableSpace (WeakDual.characterSpace ℂ A) :=
  borel (WeakDual.characterSpace ℂ A)
local instance spectralBorelSpace : BorelSpace (WeakDual.characterSpace ℂ A) := ⟨rfl⟩
def commutativeSpectralCalculus (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    C(WeakDual.characterSpace ℂ A, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  π.comp (gelfandStarTransform A).symm.toStarAlgHom
def commutativeVectorMeasure (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    Measure (WeakDual.characterSpace ℂ A) :=
  VectorSpectralMeasure.measure (commutativeSpectralCalculus π) ξ
instance commutativeVectorMeasure_finite (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsFiniteMeasure (commutativeVectorMeasure π ξ) :=
  inferInstanceAs (IsFiniteMeasure (VectorSpectralMeasure.measure (commutativeSpectralCalculus π) ξ))
instance commutativeVectorMeasure_regular (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    (commutativeVectorMeasure π ξ).Regular :=
  inferInstanceAs ((VectorSpectralMeasure.measure (commutativeSpectralCalculus π) ξ).Regular)
def commutativeCyclicIsometry (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    Lp ℂ 2 (commutativeVectorMeasure π ξ) →ₗᵢ[ℂ] H :=
  VectorSpectralMeasure.cyclicIsometry (commutativeSpectralCalculus π) ξ
theorem commutativeCyclicIsometry_range
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    Set.range (commutativeCyclicIsometry π ξ) = closure (Set.range (fun a : A => π a ξ)) := by
  change Set.range (VectorSpectralMeasure.cyclicMap (commutativeSpectralCalculus π) ξ) = _
  rw [VectorSpectralMeasure.cyclicMap_range]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    exact ⟨(gelfandStarTransform A).symm f, rfl⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨gelfandStarTransform A a, ?_⟩
    change π ((gelfandStarTransform A).symm (gelfandStarTransform A a)) ξ = π a ξ
    rw [StarAlgEquiv.symm_apply_apply]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/OperatorAlgebra
namespace OAI
noncomputable section
namespace KadisonSimilarity
section Homomorphisms
variable (A H : Type*) [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Homomorphisms
section Commutators
variable {R : Type*} [NormedRing R]
def commutator (S T : R) : R := S * T - T * S
theorem commutator_sub_left (S T U : R) :
    commutator (S - T) U = commutator S U - commutator T U := by
  simp only [commutator, sub_mul, mul_sub]
  abel
theorem norm_commutator_le (S T : R) :
    ‖commutator S T‖ ≤ 2 * ‖S‖ * ‖T‖ := by
  calc
    ‖commutator S T‖ ≤ ‖S * T‖ + ‖T * S‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖T‖ + ‖T‖ * ‖S‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖S‖ * ‖T‖ := by ring
theorem norm_commutator_sub_le (S T U : R) :
    ‖commutator S U - commutator T U‖ ≤ 2 * ‖S - T‖ * ‖U‖ := by
  rw [← commutator_sub_left]
  exact norm_commutator_le _ _
theorem norm_commutator_le_of_approx (S T U : R) {a d : ℝ}
    (hT : ‖commutator T U‖ ≤ a) (hST : ‖S - T‖ ≤ d) :
    ‖commutator S U‖ ≤ a + 2 * d * ‖U‖ := by
  calc
    ‖commutator S U‖ ≤ ‖commutator T U‖ + ‖commutator S U - commutator T U‖ :=
      norm_le_insert' _ _
    _ ≤ a + 2 * ‖S - T‖ * ‖U‖ := add_le_add hT (norm_commutator_sub_le _ _ _)
    _ ≤ a + 2 * d * ‖U‖ := by gcongr
end Commutators
section Compression
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
open ContinuousLinearMap
end Compression
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/Amplification
namespace OAI
noncomputable section
universe u v
namespace KadisonSimilarity
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev HilbertCopies (H : Type u) (n : ℕ) := PiLp 2 (fun _ : Fin n => H)
def matrixOperator {n : ℕ} (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    HilbertCopies H n →L[ℂ] HilbertCopies H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin n, (X i j).comp (PiLp.proj 2 (fun _ : Fin n => H) j))
@[simp] theorem matrixOperator_apply {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) (ξ : HilbertCopies H n) (i : Fin n) :
    matrixOperator X ξ i = ∑ j : Fin n, X i j (ξ j) := by
  simp [matrixOperator]
def amplify (Y : H →L[ℂ] H) (n : ℕ) :
    HilbertCopies H n →L[ℂ] HilbertCopies H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Y.comp (PiLp.proj 2 (fun _ : Fin n => H) i))
@[simp] theorem amplify_apply (Y : H →L[ℂ] H) (n : ℕ)
    (ξ : HilbertCopies H n) (i : Fin n) : amplify Y n ξ i = Y (ξ i) := by
  simp [amplify]
theorem norm_amplify_le (Y : H →L[ℂ] H) (n : ℕ) : ‖amplify Y n‖ ≤ ‖Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y)
  intro ξ
  have hs : ‖amplify Y n ξ‖ ^ 2 ≤ (‖Y‖ * ‖ξ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin n, ‖amplify Y n ξ i‖ ^ 2 ≤
          ∑ i : Fin n, (‖Y‖ * ‖ξ i‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [amplify_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (Y.le_opNorm _) 2
      _ = ‖Y‖ ^ 2 * (∑ i : Fin n, ‖ξ i‖ ^ 2) := by
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
      _ = (‖Y‖ * ‖ξ‖) ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Y) (norm_nonneg ξ))).mp hs
theorem commutator_amplify_matrixOperator (Y : H →L[ℂ] H) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    commutator (amplify Y n) (matrixOperator X) =
      matrixOperator (fun i j => commutator Y (X i j)) := by
  ext ξ i
  simp [commutator, matrixOperator, amplify, map_sum, Finset.sum_sub_distrib]
def innerDerivation (Y : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Y -
    (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Y
@[simp] theorem innerDerivation_apply (Y T : H →L[ℂ] H) :
    innerDerivation Y T = commutator Y T := rfl
variable [CompleteSpace H]
def scalarCommutatorNorm (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H) : ℝ := by
  let : SeminormedAddCommGroup P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  let : NormedSpace ℂ P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  exact ‖(innerDerivation Y).comp P.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL‖
theorem scalarCommutatorNorm_nonneg (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H) :
    0 ≤ scalarCommutatorNorm P Y := by
  let : SeminormedAddCommGroup P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  let : NormedSpace ℂ P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  exact norm_nonneg ((innerDerivation Y).comp
    P.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL)
theorem norm_commutator_le_scalarCommutatorNorm (P : VonNeumannAlgebra H)
    (Y T : H →L[ℂ] H) (hT : T ∈ P) :
    ‖commutator Y T‖ ≤ scalarCommutatorNorm P Y * ‖T‖ := by
  let : SeminormedAddCommGroup P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  let : NormedSpace ℂ P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  exact ((innerDerivation Y).comp
    P.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL).le_opNorm ⟨T, hT⟩
theorem scalarCommutatorNorm_le_iff (P : VonNeumannAlgebra H)
    (Y : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) :
    scalarCommutatorNorm P Y ≤ c ↔
      ∀ T : H →L[ℂ] H, T ∈ P → ‖commutator Y T‖ ≤ c * ‖T‖ := by
  let : SeminormedAddCommGroup P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  let : NormedSpace ℂ P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  constructor
  · intro h T hT
    exact (norm_commutator_le_scalarCommutatorNorm P Y T hT).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg T))
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro a
    exact h a a.property
def CommutatorEstimate (P : VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ (Y : H →L[ℂ] H) (n : ℕ) (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
    (∀ i j, X i j ∈ P) →
    ‖commutator (amplify Y n) (matrixOperator X)‖ ≤
      C * scalarCommutatorNorm P Y * ‖matrixOperator X‖
def UniformCommutatorEstimate (C : ℝ) : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : VonNeumannAlgebra K), CommutatorEstimate P C
theorem norm_projection_le_one (e : H →L[ℂ] H) (hstar : star e = e)
    (hsq : e * e = e) : ‖e‖ ≤ 1 := by
  have hnorm : ‖e‖ * ‖e‖ = ‖e‖ := by
    rw [← CStarRing.norm_star_mul_self, hstar, hsq]
  nlinarith [norm_nonneg e]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Similarity/CompletelyBounded
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def operatorMatrixRepresentation (n : ℕ) :
    Matrix (Fin n) (Fin n) (H →L[ℂ] H) →⋆ₐ[ℂ]
      (HilbertCopies H n →L[ℂ] HilbertCopies H n) where
  toFun X := matrixOperator X
  map_zero' := by ext ξ i; simp [matrixOperator]
  map_one' := by
    ext ξ i
    simp [matrixOperator, Matrix.one_apply]
    have hentry (j : Fin n) :
        (if i = j then (1 : H →L[ℂ] H) else 0) (ξ j) =
          if i = j then ξ j else 0 := by split_ifs <;> simp
    simp_rw [hentry]
    simp
  map_add' X Y := by ext ξ i; simp [matrixOperator, Finset.sum_add_distrib]
  commutes' c := by
    ext ξ i
    simp [matrixOperator, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    have hentry (j : Fin n) :
        (if i = j then c • (1 : H →L[ℂ] H) else 0) (ξ j) =
          if i = j then c • ξ j else 0 := by split_ifs <;> simp
    simp_rw [hentry]
    simp
  map_mul' X Y := by
    ext ξ i
    simp only [matrixOperator, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, sum_apply, PiLp.proj_apply,
      Matrix.mul_apply, mul_apply_eq_comp, map_sum]
    rw [Finset.sum_comm]
  map_star' X := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro ξ η
    simp only [PiLp.inner_apply, matrixOperator_apply, Matrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint,
      sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left]
    rw [Finset.sum_comm]
theorem operatorMatrixRepresentation_injective (n : ℕ) :
    Function.Injective (operatorMatrixRepresentation (H := H) n) := by
  intro X Y h
  apply Matrix.ext
  intro i j
  ext ξ
  have he := congrArg
    (fun T : HilbertCopies H n →L[ℂ] HilbertCopies H n => T (PiLp.single 2 j ξ) i) h
  simpa [operatorMatrixRepresentation, matrixOperator, PiLp.single_apply, apply_ite] using he
section CompletelyBounded
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
end CompletelyBounded
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/RectangularDerivations
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {A F K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def mapCopies (T : K →L[ℂ] F) (n : ℕ) : HilbertCopies K n →L[ℂ] HilbertCopies F n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => K) i))
@[simp] theorem mapCopies_apply (T : K →L[ℂ] F) (n : ℕ)
    (ξ : HilbertCopies K n) (i : Fin n) : mapCopies T n ξ i = T (ξ i) := by
  simp [mapCopies]
theorem norm_mapCopies_le (T : K →L[ℂ] F) (n : ℕ) : ‖mapCopies T n‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro ξ
  have hs : ‖mapCopies T n ξ‖ ^ 2 ≤ (‖T‖ * ‖ξ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin n, ‖mapCopies T n ξ i‖ ^ 2 ≤
          ∑ i : Fin n, (‖T‖ * ‖ξ i‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [mapCopies_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      _ = ‖T‖ ^ 2 * (∑ i : Fin n, ‖ξ i‖ ^ 2) := by
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
      _ = (‖T‖ * ‖ξ‖) ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg ξ))).mp hs
variable [CompleteSpace F] [CompleteSpace K]
open scoped CStarAlgebra
section RowColumn
variable [PartialOrder A] [StarOrderedRing A]
end RowColumn
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Tracial/FullColumns
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem mapCopies_intertwines_matrix (T : K →L[ℂ] F) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (Y : Matrix (Fin n) (Fin n) (F →L[ℂ] F))
    (hXY : ∀ i j, T.comp (X i j) = (Y i j).comp T) :
    (mapCopies T n).comp (matrixOperator X) =
      (matrixOperator Y).comp (mapCopies T n) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, mapCopies_apply, matrixOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun L : K →L[ℂ] F => L (x j)) (hXY i j)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/FiniteDerivationColumns
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter
open scoped Topology
variable {A H I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def ScalarKaplanskyClosure (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : VonNeumannAlgebra H) : Prop :=
  ∀ (V : H →L[ℂ] H) (d : ℝ), 0 ≤ d →
    (∀ a, ‖commutator V (σ a)‖ ≤ d * ‖a‖) → scalarCommutatorNorm P V ≤ d
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CyclicSummandColumns
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter
open scoped Topology
variable {I : Type*} {K : I → Type*} {H : Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, CompleteSpace (K i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure OrthogonalSummandDecomposition (K : I → Type*)
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  inclusion : ∀ i, K i →ₗᵢ[ℂ] H
  orthogonal : ∀ i j, i ≠ j → ∀ x y,
    inner ℂ (inclusion i x) (inclusion j y) = 0
  dense_span : (Submodule.span ℂ (⋃ i, Set.range (inclusion i))).topologicalClosure = ⊤
namespace OrthogonalSummandDecomposition
variable (U : OrthogonalSummandDecomposition K H)
end OrthogonalSummandDecomposition
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CyclicFactorization
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def orbitLinearMap (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ζ : K) : N →ₗ[ℂ] K where
  toFun a := (a : K →L[ℂ] K) ζ
  map_add' a b := by simp
  map_smul' c a := by simp
@[simp] theorem orbitLinearMap_apply (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ζ : K) (a : N) :
    orbitLinearMap N ζ a = (a : K →L[ℂ] K) ζ := rfl
def orbitClosure (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ζ : K) : ClosedSubmodule ℂ K :=
  (LinearMap.range (orbitLinearMap N ζ)).closure
theorem orbitClosure_invariant (N : StarSubalgebra ℂ (K →L[ℂ] K)) (ζ : K)
    (a : N) (x : K) (hx : x ∈ orbitClosure N ζ) :
    (a : K →L[ℂ] K) x ∈ orbitClosure N ζ := by
  have hmap : Set.MapsTo (a : K →L[ℂ] K)
      (LinearMap.range (orbitLinearMap N ζ) : Set K)
      (LinearMap.range (orbitLinearMap N ζ) : Set K) := by
    rintro y ⟨b, rfl⟩
    refine ⟨a * b, ?_⟩
    simp [mul_apply_eq_comp]
  exact hmap.closure (a : K →L[ℂ] K).continuous hx
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CyclicApproximation
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter
open scoped Topology Pointwise
variable {A K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [PartialOrder A] [StarOrderedRing A]
def starSubalgebraCommutant (N : StarSubalgebra ℂ (K →L[ℂ] K)) : VonNeumannAlgebra K where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (N : Set (K →L[ℂ] K))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _
@[simp] theorem coe_starSubalgebraCommutant (N : StarSubalgebra ℂ (K →L[ℂ] K)) :
    (starSubalgebraCommutant N : Set (K →L[ℂ] K)) = Set.centralizer (N : Set (K →L[ℂ] K)) := by
  change Set.centralizer ((N : Set (K →L[ℂ] K)) ∪ star (N : Set (K →L[ℂ] K))) = _
  rw [StarMemClass.star_coe_eq, Set.union_self]
def representationVonNeumannAlgebra (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) : VonNeumannAlgebra K :=
  (starSubalgebraCommutant σ.range).commutant
omit [PartialOrder A] [StarOrderedRing A] in @[simp] theorem coe_representationVonNeumannAlgebra (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    (representationVonNeumannAlgebra σ : Set (K →L[ℂ] K)) =
      Set.centralizer (Set.centralizer (σ.range : Set (K →L[ℂ] K))) := by
  simp [representationVonNeumannAlgebra]
omit [PartialOrder A] [StarOrderedRing A] in theorem mem_representationVonNeumannAlgebra (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A) :
    σ a ∈ representationVonNeumannAlgebra σ := by
  rw [← SetLike.mem_coe, coe_representationVonNeumannAlgebra]
  exact Set.subset_centralizer_centralizer ⟨a, rfl⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Tracial/FullColumnTheorem
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped CStarAlgebra
section CornerCommutator
variable {C F K : Type*} [CStarAlgebra C]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [PartialOrder C] [StarOrderedRing C]
end CornerCommutator
section ScalarMatrixUnits
variable {F K : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def copyInsert {n : ℕ} (i : Fin n) : K →L[ℂ] HilbertCopies K n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin n => K) i)
@[simp] theorem copyInsert_apply {n : ℕ} (i : Fin n) (x : K) :
    copyInsert i x = PiLp.single 2 i x := rfl
def copyMatrixUnit {n : ℕ} (i j : Fin n) :
    HilbertCopies K n →L[ℂ] HilbertCopies K n :=
  (copyInsert i).comp (PiLp.proj 2 (fun _ : Fin n => K) j)
@[simp] theorem copyMatrixUnit_apply {n : ℕ} (i j : Fin n) (x : HilbertCopies K n) :
    copyMatrixUnit i j x = PiLp.single 2 i (x j) := rfl
def copyCorner {n : ℕ} (i : Fin n) (W : HilbertCopies K n →L[ℂ] HilbertCopies F n) :
    K →L[ℂ] F :=
  (PiLp.proj 2 (fun _ : Fin n => F) i).comp (W.comp (copyInsert i))
@[simp] theorem copyCorner_apply {n : ℕ} (i : Fin n)
    (W : HilbertCopies K n →L[ℂ] HilbertCopies F n) (x : K) :
    copyCorner i W x = W (PiLp.single 2 i x) i := rfl
theorem eq_mapCopies_of_matrixUnit_intertwining {n : ℕ} (i : Fin n)
    (W : HilbertCopies K n →L[ℂ] HilbertCopies F n)
    (hW : ∀ j : Fin n, W.comp (copyMatrixUnit i j) = (copyMatrixUnit i j).comp W) :
    W = mapCopies (copyCorner i W) n := by
  ext x j
  have h := congrArg (fun T : HilbertCopies K n →L[ℂ] HilbertCopies F n => T x i) (hW j)
  simpa only [ContinuousLinearMap.comp_apply, copyMatrixUnit_apply,
    PiLp.single_eq_same, mapCopies_apply, copyCorner_apply] using h.symm
end ScalarMatrixUnits
section MatrixCoordinates
variable {P C H D F K : Type*} [CStarAlgebra P] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
structure FullColumnCoordinates
    (L : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (Lr : P →⋆ₐ[ℂ] (D →L[ℂ] D))
    (ρ : C →⋆ₐ[ℂ] (F →L[ℂ] F)) (σ : C →⋆ₐ[ℂ] (K →L[ℂ] K)) (n : ℕ) where
  domain : D ≃ₗᵢ[ℂ] HilbertCopies K n
  codomain : H ≃ₗᵢ[ℂ] HilbertCopies F n
  entry : P → Matrix (Fin n) (Fin n) C
  domain_action : ∀ a x, domain (Lr a x) =
    matrixOperator (fun i j => σ (entry a i j)) (domain x)
  codomain_action : ∀ a x, codomain (L a x) =
    matrixOperator (fun i j => ρ (entry a i j)) (codomain x)
namespace FullColumnCoordinates
variable {L : P →⋆ₐ[ℂ] (H →L[ℂ] H)} {Lr : P →⋆ₐ[ℂ] (D →L[ℂ] D)}
  {ρ : C →⋆ₐ[ℂ] (F →L[ℂ] F)} {σ : C →⋆ₐ[ℂ] (K →L[ℂ] K)} {n : ℕ}
def extend (c : FullColumnCoordinates L Lr ρ σ n) (T : K →L[ℂ] F) : D →L[ℂ] H :=
  c.codomain.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mapCopies T n).comp c.domain.toContinuousLinearEquiv.toContinuousLinearMap)
end FullColumnCoordinates
end MatrixCoordinates
section RightMultipliers
variable {P H D : Type*} [CStarAlgebra P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
end RightMultipliers
section CyclicCornerData
variable {P C K Q : Type*} [CStarAlgebra P] [CStarAlgebra C]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
end CyclicCornerData
section FullColumn
variable {P C H D F K : Type*} [CStarAlgebra P] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [PartialOrder C] [StarOrderedRing C]
end FullColumn
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CyclicDecomposition
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem self_mem_orbitClosure (N : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H) :
    ξ ∈ orbitClosure N ξ := by
  apply (LinearMap.range (orbitLinearMap N ξ)).le_topologicalClosure
  exact ⟨1, by simp⟩
theorem orbitClosure_le_orthogonal (N : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ η : H)
    (hξ : ξ ∈ (orbitClosure N η).toSubmodule.orthogonal) :
    (orbitClosure N ξ).toSubmodule ≤ (orbitClosure N η).toSubmodule.orthogonal := by
  apply (LinearMap.range (orbitLinearMap N ξ)).topologicalClosure_minimal ?_
    (Submodule.isClosed_orthogonal _)
  rintro x ⟨a, rfl⟩
  intro y hy
  change inner ℂ y ((a : H →L[ℂ] H) ξ) = 0
  rw [← ContinuousLinearMap.adjoint_inner_left]
  apply hξ
  exact orbitClosure_invariant N η (star a) y hy
def CyclicOrbitOrthogonal (N : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ η : H) : Prop :=
  ∀ x ∈ orbitClosure N ξ, ∀ y ∈ orbitClosure N η, inner ℂ x y = 0
theorem cyclicOrbitOrthogonal_symm (N : StarSubalgebra ℂ (H →L[ℂ] H)) {ξ η : H}
    (h : CyclicOrbitOrthogonal N ξ η) : CyclicOrbitOrthogonal N η ξ := by
  intro x hx y hy
  exact inner_eq_zero_symm.mp (h y hy x hx)
def OrthogonalCyclicFamily (N : StarSubalgebra ℂ (H →L[ℂ] H)) (S : Set H) : Prop :=
  (∀ ξ ∈ S, ξ ≠ 0) ∧ S.Pairwise (CyclicOrbitOrthogonal N)
def cyclicFamilySpan (N : StarSubalgebra ℂ (H →L[ℂ] H)) (S : Set H) : Submodule ℂ H :=
  Submodule.span ℂ (⋃ ξ ∈ S, (orbitClosure N ξ : Set H))
theorem orbitClosure_le_cyclicFamilySpan (N : StarSubalgebra ℂ (H →L[ℂ] H))
    {S : Set H} {ξ : H} (hξ : ξ ∈ S) : (orbitClosure N ξ).toSubmodule ≤ cyclicFamilySpan N S := by
  intro x hx
  apply Submodule.subset_span
  exact Set.mem_iUnion.mpr ⟨ξ, Set.mem_iUnion.mpr ⟨hξ, hx⟩⟩
theorem exists_maximal_orthogonalCyclicFamily (N : StarSubalgebra ℂ (H →L[ℂ] H)) :
    ∃ S : Set H, Maximal (OrthogonalCyclicFamily N) S := by
  apply zorn_subset
  intro c hc hchain
  refine ⟨⋃₀ c, ?_, ?_⟩
  · constructor
    · intro ξ hξ
      obtain ⟨S, hS, hξ⟩ := Set.mem_sUnion.mp hξ
      exact (hc hS).1 ξ hξ
    · exact hchain.pairwise_sUnion.mpr (fun S hS => (hc hS).2)
  · intro S hS
    exact Set.subset_sUnion_of_mem hS
theorem maximal_orthogonalCyclicFamily_dense
    (N : StarSubalgebra ℂ (H →L[ℂ] H)) {S : Set H}
    (hS : Maximal (OrthogonalCyclicFamily N) S) :
    (cyclicFamilySpan N S).topologicalClosure = ⊤ := by
  classical
  let M := (cyclicFamilySpan N S).closure
  change M.toSubmodule = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro ξ hξ
  change ξ = 0
  by_contra hne
  have hξold (η : H) (hη : η ∈ S) :
      ξ ∈ (orbitClosure N η).toSubmodule.orthogonal := by
    apply Submodule.orthogonal_le (show (orbitClosure N η).toSubmodule ≤ M.toSubmodule from
      (orbitClosure_le_cyclicFamilySpan N hη).trans (Submodule.le_topologicalClosure _))
    exact hξ
  have hnew (η : H) (hη : η ∈ S) : CyclicOrbitOrthogonal N ξ η := by
    intro x hx y hy
    exact inner_eq_zero_symm.mp (orbitClosure_le_orthogonal N ξ η (hξold η hη) hx y hy)
  have hnot : ξ ∉ S := by
    intro hmem
    exact hne (inner_self_eq_zero.mp (hnew ξ hmem ξ (self_mem_orbitClosure N ξ)
      ξ (self_mem_orbitClosure N ξ)))
  have hins : OrthogonalCyclicFamily N (insert ξ S) := by
    constructor
    · intro η hη
      rcases Set.mem_insert_iff.mp hη with rfl | hη
      · exact hne
      · exact hS.prop.1 η hη
    · intro η hη ζ hζ hηζ
      rcases Set.mem_insert_iff.mp hη with hηeq | hηS
      · rcases Set.mem_insert_iff.mp hζ with hζeq | hζS
        · exact (hηζ (hηeq.trans hζeq.symm)).elim
        · simpa only [hηeq] using hnew ζ hζS
      · rcases Set.mem_insert_iff.mp hζ with hζeq | hζS
        · simpa only [hζeq] using cyclicOrbitOrthogonal_symm N (hnew η hηS)
        · exact hS.prop.2 hηS hζS hηζ
  have heq : S = insert ξ S := hS.eq_of_subset hins (Set.subset_insert ξ S)
  exact hnot (heq.symm ▸ Set.mem_insert ξ S)
structure CyclicDecompositionData (N : StarSubalgebra ℂ (H →L[ℂ] H)) where
  generators : Set H
  nonzero : ∀ ξ ∈ generators, ξ ≠ 0
  orthogonal : generators.Pairwise (CyclicOrbitOrthogonal N)
  dense_span : (cyclicFamilySpan N generators).topologicalClosure = ⊤
def cyclicDecompositionData (N : StarSubalgebra ℂ (H →L[ℂ] H)) : CyclicDecompositionData N := by
  let S := (exists_maximal_orthogonalCyclicFamily N).choose
  have hS := (exists_maximal_orthogonalCyclicFamily N).choose_spec
  exact ⟨S, hS.prop.1, hS.prop.2, maximal_orthogonalCyclicFamily_dense N hS⟩
namespace CyclicDecompositionData
variable {N : StarSubalgebra ℂ (H →L[ℂ] H)} (D : CyclicDecompositionData N)
end CyclicDecompositionData
variable {A : Type*} [CStarAlgebra A]
namespace CyclicDecompositionData
variable (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData σ.range)
end CyclicDecompositionData
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CountableCyclicDecomposition
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {N : StarSubalgebra ℂ (H →L[ℂ] H)}
namespace CyclicDecompositionData
theorem generators_countable (D : CyclicDecompositionData N) : Countable D.generators := by
  let v : D.generators → H := fun i => (‖(i : H)‖⁻¹ : ℂ) • (i : H)
  have hn (i : D.generators) : ‖v i‖ = 1 := by
    have hi := norm_ne_zero_iff.mpr (D.nonzero i i.property)
    simp only [v, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hi]
  have ho (i j : D.generators) (hij : i ≠ j) : inner ℂ (v i) (v j) = 0 := by
    have h := D.orthogonal i.property j.property (fun he => hij (Subtype.ext he))
      i (self_mem_orbitClosure N i) j (self_mem_orbitClosure N j)
    simp only [v, inner_smul_left, inner_smul_right, h, mul_zero]
  have hd (i j : D.generators) (hij : i ≠ j) : 1 ≤ dist (v i) (v j) := by
    have h := norm_sub_sq (𝕜 := ℂ) (v i) (v j)
    rw [hn i, hn j, ho i j hij] at h
    norm_num at h
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  exact Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (v i) (1 / 2))
    (fun i j hij => Metric.ball_disjoint_ball (by linarith [hd i j hij]))
    (fun _ => Metric.isOpen_ball) (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
end CyclicDecompositionData
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/WeakOperatorLimits
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter ContinuousLinearMapWOT
open scoped Topology
variable {H K ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem norm_le_of_matrix_coefficients (T : H →L[ℂ] K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, ‖inner ℂ y (T x)‖ ≤ c * ‖y‖ * ‖x‖) : ‖T‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hx := h x (T x)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hx
  by_cases hz : ‖T x‖ = 0
  · rw [hz]
    positivity
  · have hp : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith
variable [CompleteSpace K]
variable [CompleteSpace H]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/OrthogonalColumns
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Finset ContinuousLinearMap
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def sumColumns {N : ℕ} (U : Fin N → H →L[ℂ] K) : HilbertCopies H N →L[ℂ] K :=
  ∑ i : Fin N, (U i).comp (PiLp.proj 2 (fun _ : Fin N => H) i)
@[simp] theorem sumColumns_apply {N : ℕ} (U : Fin N → H →L[ℂ] K)
    (x : HilbertCopies H N) : sumColumns U x = ∑ i : Fin N, U i (x i) := by
  simp [sumColumns]
theorem norm_sum_sq_of_pairwise_orthogonal {N : ℕ} (v : Fin N → K)
    (horth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i : Fin N, v i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hin (i : Fin N) : ∑ j : Fin N, inner ℂ (v j) (v i) = inner ℂ (v i) (v i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact horth j i hji
    · simp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, hin, map_sum]
variable [CompleteSpace H] [CompleteSpace K]
theorem adjoint_amplify (B : H →L[ℂ] H) (N : ℕ) :
    (amplify B N).adjoint = amplify B.adjoint N := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  simp only [adjoint_inner_right, PiLp.inner_apply, amplify_apply]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SquareArrayPadding
namespace OAI
noncomputable section
namespace KadisonSimilarity
section Coordinates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {r m : ℕ}
end Coordinates
section ContractiveRetraction
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem norm_split_extension (J : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hJ : ‖J‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (hRJ : R.comp J = ContinuousLinearMap.id ℂ E) (T : E →L[ℂ] E) :
    ‖J.comp (T.comp R)‖ = ‖T‖ := by
  have hbound (S : E →L[ℂ] E) : ‖J.comp (S.comp R)‖ ≤ ‖S‖ := by
    calc
      _ ≤ ‖J‖ * (‖S‖ * ‖R‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * (‖S‖ * 1) := by gcongr
      _ = ‖S‖ := by ring
  apply le_antisymm (hbound T)
  have hrecover : R.comp ((J.comp (T.comp R)).comp J) = T := by
    simp only [← ContinuousLinearMap.comp_assoc, hRJ, ContinuousLinearMap.id_comp]
    simp only [ContinuousLinearMap.comp_assoc, hRJ, ContinuousLinearMap.comp_id]
  calc
    ‖T‖ = ‖R.comp ((J.comp (T.comp R)).comp J)‖ := congrArg norm hrecover.symm
    _ ≤ ‖R‖ * (‖J.comp (T.comp R)‖ * ‖J‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _))
    _ ≤ 1 * (‖J.comp (T.comp R)‖ * 1) := by gcongr
    _ = ‖J.comp (T.comp R)‖ := by ring
end ContractiveRetraction
section Padding
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {r m : ℕ}
end Padding
section MatrixMultiplicities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {r m : ℕ}
theorem mapCopies_comp_eq {E F K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : F →L[ℂ] K) (T : E →L[ℂ] F) (n : ℕ) :
    mapCopies (S.comp T) n = (mapCopies S n).comp (mapCopies T n) := by
  ext x i
  simp
@[simp] theorem mapCopies_id_eq (n : ℕ) :
    mapCopies (ContinuousLinearMap.id ℂ H) n =
      ContinuousLinearMap.id ℂ (HilbertCopies H n) := by
  ext x i
  simp
end MatrixMultiplicities
section MatrixIndices
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {r m : ℕ}
end MatrixIndices
end KadisonSimilarity
end
end OAI
-- BoundedHochschild/MatrixDilation
namespace OAI
noncomputable section
open scoped ComplexOrder
open Filter Topology
namespace HochschildMatrixDilation
noncomputable section
open scoped Matrix ComplexOrder
open Complex
variable {A : Type*} [CStarAlgebra A]
abbrev Mat (A : Type*) := CStarMatrix (Fin 2) (Fin 2) A
def diag (a b : A) : Mat A := CStarMatrix.ofMatrix !![a,0;0,b]
def offdiag (a b : A) : Mat A := CStarMatrix.ofMatrix !![0,a;b,0]
@[simp] lemma diag_zero_zero : diag (0:A) 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma diag_one_one : diag (1:A) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma diag_add (a b c d : A) : diag (a+c) (b+d) = diag a b + diag c d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag]
@[simp] lemma diag_mul (a b c d : A) : diag a b * diag c d = diag (a*c) (b*d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag, CStarMatrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma star_diag (a b : A) : star (diag a b) = diag (star a) (star b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag, CStarMatrix.star_eq_conjTranspose]
@[simp] lemma star_offdiag (a b : A) : star (offdiag a b) = offdiag (star b) (star a) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [offdiag, CStarMatrix.star_eq_conjTranspose]
@[simp] lemma offdiag_mul (a b c d : A) :
    offdiag a b * offdiag c d = diag (a*d) (b*c) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag, offdiag, CStarMatrix.mul_apply, Fin.sum_univ_two]
def diagHom : A × A →⋆ₐ[ℂ] Mat A where
  toFun a := diag a.1 a.2
  map_one' := diag_one_one
  map_mul' a b := (diag_mul _ _ _ _).symm
  map_zero' := diag_zero_zero
  map_add' a b := diag_add _ _ _ _
  commutes' z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      rfl
  map_star' a := (star_diag _ _).symm
variable [PartialOrder A] [StarOrderedRing A]
lemma norm_diag_le (a b : A) : ‖diag a b‖ ≤ max ‖a‖ ‖b‖ := by
  exact NonUnitalStarAlgHom.norm_apply_le diagHom (a,b)
omit [PartialOrder A] [StarOrderedRing A] in lemma offdiag_selfAdjoint (a : A) : IsSelfAdjoint (offdiag a (star a)) := by
  change star (offdiag a (star a)) = _
  simp
lemma offdiag_norm_le_one (a : A) (ha : ‖a‖ ≤ 1) : ‖offdiag a (star a)‖ ≤ 1 := by
  have hsq : ‖offdiag a (star a)‖^2 ≤ 1 := by
    rw [← (offdiag_selfAdjoint a).norm_mul_self, offdiag_mul]
    refine (norm_diag_le _ _).trans (max_le ?_ ?_)
    · calc
        ‖a * star a‖ ≤ ‖a‖ * ‖star a‖ := norm_mul_le _ _
        _ ≤ 1 := by rw [norm_star]; nlinarith [norm_nonneg a]
    · calc
        ‖star a * a‖ ≤ ‖star a‖ * ‖a‖ := norm_mul_le _ _
        _ ≤ 1 := by rw [norm_star]; nlinarith [norm_nonneg a]
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq
local instance : NonUnitalContinuousFunctionalCalculus ℝ (Mat A) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
local instance : NonnegSpectrumClass ℝ (Mat A) :=
  CStarAlgebra.instNonnegSpectrumClass
open scoped Matrix.Norms.Elementwise in
end
end HochschildMatrixDilation
end
end OAI
-- KadisonSimilarity/FreeProduct/TracialSymmetryExtraction
namespace OAI
noncomputable section
namespace KadisonSimilarity
open HochschildMatrixDilation
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def matrixEntryCompression {n m : ℕ} (i : Fin m) (j : Fin n)
    (T : HilbertCopies H n →L[ℂ] HilbertCopies K m) : H →L[ℂ] K :=
  (PiLp.proj 2 (fun _ : Fin m => K) i).comp (T.comp (copyInsert j))
@[simp] theorem matrixEntryCompression_apply {n m : ℕ} (i : Fin m) (j : Fin n)
    (T : HilbertCopies H n →L[ℂ] HilbertCopies K m) (x : H) :
    matrixEntryCompression i j T x = T (PiLp.single 2 j x) i := rfl
@[simp] theorem matrixEntryCompression_matrixOperator {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) (i j : Fin n) :
    matrixEntryCompression i j (matrixOperator X) = X i j := by
  ext x
  simp [matrixEntryCompression_apply, matrixOperator_apply, PiLp.single_apply, apply_ite]
variable [CompleteSpace H]
variable {A : Type*} [CStarAlgebra A]
def representedMatrix (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) A) :
    HilbertCopies H n →L[ℂ] HilbertCopies H n :=
  matrixOperator (fun i j => σ (X i j))
def entryMatrixHom (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    Matrix (Fin n) (Fin n) A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) (H →L[ℂ] H) where
  toAlgHom := σ.toAlgHom.mapMatrix
  map_star' X := by
    apply Matrix.ext
    intro i j
    change σ (star (X j i)) = star (σ (X j i))
    exact map_star σ (X j i)
def representedMatrixHom (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₐ[ℂ]
      (HilbertCopies H n →L[ℂ] HilbertCopies H n) :=
  ((operatorMatrixRepresentation n).comp (entryMatrixHom σ n)).comp
    CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom
@[simp] theorem representedMatrixHom_apply (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) A) :
    representedMatrixHom σ n X = representedMatrix σ X := rfl
variable [PartialOrder A] [StarOrderedRing A]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CyclicSpectralSum
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type*} [CommCStarAlgebra A]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
local instance spectralSumMeasurable : MeasurableSpace (WeakDual.characterSpace ℂ A) :=
  borel (WeakDual.characterSpace ℂ A)
local instance spectralSumBorel : BorelSpace (WeakDual.characterSpace ℂ A) := ⟨rfl⟩
variable (D : CyclicDecompositionData π.range)
abbrev CyclicSpectralSpace (i : D.generators) : Type _ :=
  Lp ℂ 2 (commutativeVectorMeasure π (i : H))
theorem cyclic_spectral_range (ξ : H) :
    Set.range (commutativeCyclicIsometry π ξ) = (orbitClosure π.range ξ : Set H) := by
  rw [commutativeCyclicIsometry_range]
  change closure (Set.range (fun a : A => π a ξ)) =
    closure (Set.range (fun a : π.range => (a : H →L[ℂ] H) ξ))
  congr 1
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨π.rangeRestrict a, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := a.property
    exact ⟨b, congrArg (fun T : H →L[ℂ] H => T ξ) hb⟩
def cyclicSpectralSummands : OrthogonalSummandDecomposition (CyclicSpectralSpace π D) H where
  inclusion i := commutativeCyclicIsometry π (i : H)
  orthogonal i j hij x y := by
    apply D.orthogonal i.property j.property (fun h => hij (Subtype.ext h))
    · have hx := Set.mem_range_self (f := commutativeCyclicIsometry π (i : H)) x
      rw [cyclic_spectral_range π] at hx
      exact hx
    · have hy := Set.mem_range_self (f := commutativeCyclicIsometry π (j : H)) y
      rw [cyclic_spectral_range π] at hy
      exact hy
  dense_span := by
    change (Submodule.span ℂ (⋃ i : D.generators,
      Set.range (commutativeCyclicIsometry π (i : H)))).topologicalClosure = ⊤
    have hs : (⋃ i : D.generators,
        Set.range (commutativeCyclicIsometry π (i : H))) =
        ⋃ ξ ∈ D.generators, (orbitClosure π.range ξ : Set H) := by
      simp only [cyclic_spectral_range π, Set.iUnion_coe_set]
    rw [hs]
    exact D.dense_span
theorem cyclicSpectral_isHilbertSum : IsHilbertSum ℂ (CyclicSpectralSpace π D)
    (cyclicSpectralSummands π D).inclusion := by
  apply IsHilbertSum.mk (cyclicSpectralSummands π D).orthogonal
  have heq : (⨆ i, LinearMap.range ((cyclicSpectralSummands π D).inclusion i).toLinearMap) =
      Submodule.span ℂ (⋃ i, Set.range ((cyclicSpectralSummands π D).inclusion i)) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro x ⟨y, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      intro x hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      exact Submodule.mem_iSup_of_mem i ⟨y, rfl⟩
  rw [heq, (cyclicSpectralSummands π D).dense_span]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonSpectralMeasure
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped ENNReal
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (ν : ι → Measure Ω)
  [∀ n, IsFiniteMeasure (ν n)]
def commonSpectralMeasure : Measure Ω := (Measure.sum ν).toFinite
instance commonSpectralMeasure_finite : IsFiniteMeasure (commonSpectralMeasure ν) :=
  inferInstanceAs (IsFiniteMeasure (Measure.sum ν).toFinite)
theorem component_absolutelyContinuous_common (n : ι) :
    ν n ≪ commonSpectralMeasure ν :=
  (Measure.absolutelyContinuous_sum_right n (Measure.AbsolutelyContinuous.refl (ν n))).trans
    (absolutelyContinuous_toFinite (Measure.sum ν))
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/LocalizedL2Bound
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in lemma l2_norm_sq_eq_integral (f : Lp H 2 μ) :
    ‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  congr 1
  funext a
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f a)).symm
variable [IsFiniteMeasure μ]
omit [CompleteSpace H] in theorem ae_norm_le_of_localized_square_bound (f : Lp H 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ (s : Set Ω), MeasurableSet s →
      ∃ g : Lp H 2 μ, g =ᵐ[μ] s.indicator f ∧ ‖g‖ ^ 2 ≤ C ^ 2 * μ.real s) :
    ∀ᵐ a ∂μ, ‖f a‖ ≤ C := by
  have hf : Integrable (fun a => ‖f a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hsquares : ∀ᵐ a ∂μ, ‖f a‖ ^ 2 ≤ C ^ 2 := by
    apply ae_le_of_forall_setIntegral_le hf (integrable_const (C ^ 2))
    intro s hs _
    obtain ⟨g, hg, hbound⟩ := hlocal s hs
    have he : ‖g‖ ^ 2 = ∫ a in s, ‖f a‖ ^ 2 ∂μ := by
      rw [l2_norm_sq_eq_integral]
      have heq : (fun a => ‖g a‖ ^ 2) =ᵐ[μ] s.indicator (fun a => ‖f a‖ ^ 2) := by
        filter_upwards [hg] with a ha
        rw [ha]
        by_cases h : a ∈ s <;> simp [h]
      rw [integral_congr_ae heq, integral_indicator hs]
    rw [← he]
    simpa [measureReal_def, mul_comm] using hbound
  filter_upwards [hsquares] with a ha
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp ha
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SpectralDensityIsometry
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped NNReal ENNReal Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  (u : X → ℝ≥0) (hu : Measurable u)
  (hL2 : MemLp (fun x => (u x : ℂ)) 2 μ)
def squaredDensityMeasure : Measure X := μ.withDensity (fun x => ((u x) ^ 2 : ℝ≥0))
omit [T2Space X] in include hu hL2 in theorem weightedContinuous_memLp (f : C(X, ℂ)) :
    MemLp (fun x => (u x : ℂ) * f x) 2 μ := by
  apply hL2.of_le_mul (c := ‖f‖)
  · exact (hu.coe_nnreal_real.complex_ofReal.mul f.continuous.measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)
def weightedContinuousVector (f : C(X, ℂ)) : Lp ℂ 2 μ :=
  (weightedContinuous_memLp μ u hu hL2 f).toLp (fun x => (u x : ℂ) * f x)
omit [T2Space X] in theorem weightedContinuousVector_ae (f : C(X, ℂ)) :
    weightedContinuousVector μ u hu hL2 f =ᵐ[μ] (fun x => (u x : ℂ) * f x) :=
  MemLp.coeFn_toLp _
def weightedContinuousLinear : C(X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := weightedContinuousVector μ u hu hL2
  map_add' f g := by
    apply Lp.ext
    filter_upwards [weightedContinuousVector_ae μ u hu hL2 (f + g),
      weightedContinuousVector_ae μ u hu hL2 f, weightedContinuousVector_ae μ u hu hL2 g,
      Lp.coeFn_add (weightedContinuousVector μ u hu hL2 f)
        (weightedContinuousVector μ u hu hL2 g)] with x hfg hf hg hs
    rw [hfg, hs]
    change _ = weightedContinuousVector μ u hu hL2 f x + weightedContinuousVector μ u hu hL2 g x
    rw [hf, hg, ContinuousMap.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [weightedContinuousVector_ae μ u hu hL2 (c • f),
      weightedContinuousVector_ae μ u hu hL2 f,
      Lp.coeFn_smul c (weightedContinuousVector μ u hu hL2 f)] with x hcf hf hs
    change weightedContinuousVector μ u hu hL2 (c • f) x =
      (c • weightedContinuousVector μ u hu hL2 f) x
    rw [hcf, hs]
    change _ = c * weightedContinuousVector μ u hu hL2 f x
    rw [hf, ContinuousMap.smul_apply]
    simp only [smul_eq_mul]
    ring
variable [IsFiniteMeasure (squaredDensityMeasure μ u)]
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in include hu in theorem weight_memLp_of_finite_squareDensity :
    MemLp (fun x => (u x : ℂ)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  have h1 : Integrable (fun _ : X => (1 : ℝ)) (squaredDensityMeasure μ u) := integrable_const 1
  have hw := (integrable_withDensity_iff_integrable_smul (hu.pow_const 2)).mp h1
  simpa only [NNReal.smul_def, smul_eq_mul, mul_one, NNReal.coe_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using hw
omit [T2Space X] in include hu in theorem weightedContinuous_norm (f : C(X, ℂ)) :
    ‖weightedContinuousVector μ u hu hL2 f‖ =
      ‖ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
  have ha := weightedContinuousVector_ae μ u hu hL2 f
  have hb := ContinuousMap.coeFn_toLp (μ := squaredDensityMeasure μ u) (p := 2) (𝕜 := ℂ) f
  rw [integral_congr_ae (ha.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx),
    integral_congr_ae (hb.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)]
  rw [squaredDensityMeasure, integral_withDensity_eq_integral_smul (hu.pow_const 2)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [norm_mul, mul_pow, NNReal.smul_def, NNReal.coe_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (u x).coe_nonneg, smul_eq_mul]
def spectralDensityIsometry [ (squaredDensityMeasure μ u).WeaklyRegular] :
    Lp ℂ 2 (squaredDensityMeasure μ u) →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let F := weightedContinuousLinear μ u hu hL2
  let J := F.extendOfNorm (ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ).toLinearMap
  refine ⟨J.toLinearMap, ?_⟩
  intro ξ
  refine (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
    (μ := squaredDensityMeasure μ u) (𝕜 := ℂ) (by norm_num)).induction
      (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  obtain ⟨f, rfl⟩ := hy
  have he : J (ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ f) = F f := by
    apply LinearMap.extendOfNorm_eq
    · exact ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
        (μ := squaredDensityMeasure μ u) (𝕜 := ℂ) (by norm_num)
    · exact ⟨1, fun g => by
        change ‖weightedContinuousVector μ u hu hL2 g‖ ≤
          1 * ‖ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ g‖
        simpa only [one_mul] using (weightedContinuous_norm μ u hu hL2 g).le⟩
  change ‖J (ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ f)‖ = _
  rw [he]
  exact weightedContinuous_norm μ u hu hL2 f
theorem spectralDensityIsometry_toLp [(squaredDensityMeasure μ u).WeaklyRegular]
    (f : C(X, ℂ)) :
    spectralDensityIsometry μ u hu hL2
      (ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ f) =
        weightedContinuousVector μ u hu hL2 f := by
  change (weightedContinuousLinear μ u hu hL2).extendOfNorm
    (ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ).toLinearMap
      (ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ f) = _
  apply LinearMap.extendOfNorm_eq
  · exact ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
      (μ := squaredDensityMeasure μ u) (𝕜 := ℂ) (by norm_num)
  · refine ⟨1, fun g => ?_⟩
    change ‖weightedContinuousVector μ u hu hL2 g‖ ≤
      1 * ‖ContinuousMap.toLp 2 (squaredDensityMeasure μ u) ℂ g‖
    simpa only [one_mul] using (weightedContinuous_norm μ u hu hL2 g).le
section MeasureTransport
variable (ν : Measure X) [IsFiniteMeasure ν] [ν.WeaklyRegular]
omit [IsFiniteMeasure (squaredDensityMeasure μ u)] in def spectralDensityIsometryOfEq (heq : squaredDensityMeasure μ u = ν) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  subst ν
  exact spectralDensityIsometry μ u hu hL2
end MeasureTransport
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/RadonNikodymCoordinates
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped NNReal ENNReal
variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
def squareRootDensity (x : X) : ℝ≥0 := NNReal.sqrt ((ν.rnDeriv μ x).toNNReal)
theorem squareRootDensity_measurable : Measurable (squareRootDensity μ ν) :=
  NNReal.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv ν μ).ennreal_toNNReal
theorem squareRootDensity_sq_ae [SigmaFinite μ] [SigmaFinite ν] :
    (fun x => ((squareRootDensity μ ν x) ^ 2 : ℝ≥0∞)) =ᵐ[μ] ν.rnDeriv μ := by
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
  simp only [squareRootDensity, ← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_toNNReal hx.ne]
theorem squaredDensityMeasure_eq [SigmaFinite μ] [SigmaFinite ν] (hν : ν ≪ μ) :
    squaredDensityMeasure μ (squareRootDensity μ ν) = ν := by
  calc
    _ = μ.withDensity (ν.rnDeriv μ) :=
      withDensity_congr_ae (squareRootDensity_sq_ae μ ν)
    _ = ν := Measure.withDensity_rnDeriv_eq _ _ hν
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
theorem squareRootDensity_memLp (hν : ν ≪ μ) :
    MemLp (fun x => (squareRootDensity μ ν x : ℂ)) 2 μ := by
  have he := squaredDensityMeasure_eq μ ν hν
  have hνfin : IsFiniteMeasure ν := inferInstance
  let : IsFiniteMeasure (squaredDensityMeasure μ (squareRootDensity μ ν)) := he.symm ▸ hνfin
  exact weight_memLp_of_finite_squareDensity μ (squareRootDensity μ ν)
    (squareRootDensity_measurable μ ν)
section Topology
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [ν.WeaklyRegular]
end Topology
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/L2HilbertSum
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
def l2MapIsometry (J : E →ₗᵢ[ℂ] F) : Lp E 2 μ →ₗᵢ[ℂ] Lp F 2 μ where
  toLinearMap := (J.toContinuousLinearMap.compLpL 2 μ).toLinearMap
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [J.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) f] with x hx
    change ‖(J.toContinuousLinearMap.compLpL 2 μ) f x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hx]
    change ‖J (f x)‖ ^ 2 = ‖f x‖ ^ 2
    rw [J.norm_map]
theorem l2MapIsometry_ae (J : E →ₗᵢ[ℂ] F) (f : Lp E 2 μ) :
    l2MapIsometry μ J f =ᵐ[μ] (fun x => J (f x)) :=
  J.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) f
variable {ι : Type*} [DecidableEq ι]
abbrev ScalarHilbertCoordinates (ι : Type*) : Type _ := lp (fun _ : ι => ℂ) 2
def scalarCoordinateIsometry (i : ι) : ℂ →ₗᵢ[ℂ] ScalarHilbertCoordinates ι where
  toLinearMap := (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i).toLinearMap
  norm_map' z := by
    change ‖lp.single (E := fun _ : ι => ℂ) 2 i z‖ = ‖z‖
    exact lp.norm_single (p := 2) (E := fun _ : ι => ℂ) (by norm_num) i z
def l2CoordinateIsometry (i : ι) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp (ScalarHilbertCoordinates ι) 2 μ :=
  l2MapIsometry μ (scalarCoordinateIsometry i)
def l2CoordinateProjection (i : ι) : Lp (ScalarHilbertCoordinates ι) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i).compLpL 2 μ
omit [DecidableEq ι] in theorem l2CoordinateProjection_ae (i : ι) (f : Lp (ScalarHilbertCoordinates ι) 2 μ) :
    l2CoordinateProjection μ i f =ᵐ[μ] (fun x => f x i) :=
  (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i).coeFn_compLpL (p := 2) (μ := μ) f
theorem l2Coordinate_inner (i : ι) (f : Lp ℂ 2 μ)
    (g : Lp (ScalarHilbertCoordinates ι) 2 μ) :
    ⟪l2CoordinateIsometry μ i f, g⟫_ℂ = ⟪f, l2CoordinateProjection μ i g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2MapIsometry_ae μ (scalarCoordinateIsometry i) f,
    l2CoordinateProjection_ae μ i g] with x hf hg
  change inner ℂ (l2MapIsometry μ (scalarCoordinateIsometry i) f x) (g x) = _
  rw [hf, hg]
  exact lp.inner_single_left (𝕜 := ℂ) i (f x) (g x)
theorem l2Coordinate_orthogonal : OrthogonalFamily ℂ (fun _ : ι => Lp ℂ 2 μ)
    (l2CoordinateIsometry μ) := by
  intro i j hij f g
  rw [l2Coordinate_inner, L2.inner_def]
  have hz : l2CoordinateProjection μ i (l2CoordinateIsometry μ j g) =ᵐ[μ] 0 := by
    filter_upwards [l2CoordinateProjection_ae μ i (l2CoordinateIsometry μ j g),
      l2MapIsometry_ae μ (scalarCoordinateIsometry j) g] with x hp hi
    rw [hp]
    change (l2MapIsometry μ (scalarCoordinateIsometry j) g x) i = 0
    rw [hi]
    change lp.single (E := fun _ : ι => ℂ) 2 j (g x) i = 0
    simp [lp.single_apply, hij.symm]
  calc
    _ = ∫ _x : Ω, (0 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp only [hx, Pi.zero_apply, inner_zero_right]
    _ = 0 := integral_zero _ _
variable [Countable ι]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/HilbertSumIsometries
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {ι : Type*} {E F : ι → Type*} {H : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem orthogonalFamily_comp_isometries (V : ∀ i, F i →ₗᵢ[ℂ] H)
    (hV : OrthogonalFamily ℂ F V) (J : ∀ i, E i →ₗᵢ[ℂ] F i) :
    OrthogonalFamily ℂ E (fun i => (V i).comp (J i)) := by
  intro i j hij x y
  exact hV hij (J i x) (J j y)
def hilbertSumTransport [∀ i, CompleteSpace (E i)] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : ∀ i, E i →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ E V)
    (W : ∀ i, E i →ₗᵢ[ℂ] K) (hW : OrthogonalFamily ℂ E W) : H →ₗᵢ[ℂ] K :=
  hW.linearIsometry.comp hV.linearIsometryEquiv.toLinearIsometry
theorem hilbertSum_transport_component [∀ i, CompleteSpace (E i)] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : ∀ i, E i →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ E V)
    (W : ∀ i, E i →ₗᵢ[ℂ] K) (hW : OrthogonalFamily ℂ E W)
    (i : ι) (x : E i) :
    hilbertSumTransport V hV W hW (V i x) = W i x := by
  classical
  rw [← hV.linearIsometryEquiv_symm_apply_single x]
  change hW.linearIsometry
    (hV.linearIsometryEquiv (hV.linearIsometryEquiv.symm
      (lp.single (E := E) 2 i x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, hW.linearIsometry_apply_single]
def hilbertSumTransportWithComponents [∀ i, CompleteSpace (E i)] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : ∀ i, E i →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ E V)
    (W : ∀ i, E i →ₗᵢ[ℂ] K) (hW : OrthogonalFamily ℂ E W) :
    {J : H →ₗᵢ[ℂ] K // ∀ i x, J (V i x) = W i x} :=
  ⟨hilbertSumTransport V hV W hW, hilbertSum_transport_component V hV W hW⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/VectorL2Multiplication
namespace OAI
noncomputable section
namespace KadisonSimilarity.VectorL2
open MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
theorem continuousL2Mul_memLp (f : C(X, ℂ)) (ξ : Lp H 2 μ) :
    MemLp (fun x => f x • ξ x) 2 μ := by
  apply (Lp.memLp ξ).of_le_mul (c := ‖f‖)
  · exact f.continuous.measurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ξ)
  · exact Filter.Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)
def continuousL2MulVector (f : C(X, ℂ)) (ξ : Lp H 2 μ) : Lp H 2 μ :=
  (continuousL2Mul_memLp μ f ξ).toLp (fun x => f x • ξ x)
theorem continuousL2MulVector_ae (f : C(X, ℂ)) (ξ : Lp H 2 μ) :
    continuousL2MulVector μ f ξ =ᵐ[μ] (fun x => f x • ξ x) := MemLp.coeFn_toLp _
def continuousL2MulLinear (f : C(X, ℂ)) : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ where
  toFun := continuousL2MulVector μ f
  map_add' ξ η := by
    apply Lp.ext
    filter_upwards [continuousL2MulVector_ae μ f (ξ + η),
      continuousL2MulVector_ae μ f ξ, continuousL2MulVector_ae μ f η,
      Lp.coeFn_add ξ η, Lp.coeFn_add (continuousL2MulVector μ f ξ)
        (continuousL2MulVector μ f η)] with x hsum hξ hη hin hout
    rw [hsum, hout]
    simp only [Pi.add_apply]
    rw [hξ, hη, hin]
    simp only [Pi.add_apply, smul_add]
  map_smul' c ξ := by
    apply Lp.ext
    filter_upwards [continuousL2MulVector_ae μ f (c • ξ),
      continuousL2MulVector_ae μ f ξ, Lp.coeFn_smul c ξ,
      Lp.coeFn_smul c (continuousL2MulVector μ f ξ)] with x hsmul hξ hin hout
    change continuousL2MulVector μ f (c • ξ) x = (c • continuousL2MulVector μ f ξ) x
    rw [hsmul, hout]
    simp only [Pi.smul_apply]
    rw [hξ, hin]
    simp only [Pi.smul_apply]
    exact smul_comm _ _ _
theorem continuousL2MulVector_norm (f : C(X, ℂ)) (ξ : Lp H 2 μ) :
    ‖continuousL2MulVector μ f ξ‖ ≤ ‖f‖ * ‖ξ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousL2MulVector_ae μ f ξ] with x hx
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)
def continuousL2Mul (f : C(X, ℂ)) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (continuousL2MulLinear μ f).mkContinuous ‖f‖ (continuousL2MulVector_norm μ f)
theorem continuousL2Mul_ae (f : C(X, ℂ)) (ξ : Lp H 2 μ) :
    continuousL2Mul μ f ξ =ᵐ[μ] (fun x => f x • ξ x) := continuousL2MulVector_ae μ f ξ
end KadisonSimilarity.VectorL2
end
end OAI
-- KadisonSimilarity/Representation/ContinuousL2Multiplication
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
theorem continuousL2Mul_memLp (f : C(X, ℂ)) (ξ : Lp ℂ 2 μ) :
    MemLp (fun x => f x * ξ x) 2 μ := by
  apply (Lp.memLp ξ).of_le_mul (c := ‖f‖)
  · exact f.continuous.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ξ)
  · exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)
def continuousL2MulVector (f : C(X, ℂ)) (ξ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (continuousL2Mul_memLp μ f ξ).toLp (fun x => f x * ξ x)
theorem continuousL2MulVector_ae (f : C(X, ℂ)) (ξ : Lp ℂ 2 μ) :
    continuousL2MulVector μ f ξ =ᵐ[μ] (fun x => f x * ξ x) := MemLp.coeFn_toLp _
def continuousL2MulLinear (f : C(X, ℂ)) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := continuousL2MulVector μ f
  map_add' ξ η := by
    apply Lp.ext
    filter_upwards [continuousL2MulVector_ae μ f (ξ + η),
      continuousL2MulVector_ae μ f ξ, continuousL2MulVector_ae μ f η,
      Lp.coeFn_add ξ η, Lp.coeFn_add (continuousL2MulVector μ f ξ)
        (continuousL2MulVector μ f η)] with x hsum hξ hη hin hout
    rw [hsum, hout]
    simp only [Pi.add_apply]
    rw [hξ, hη, hin]
    simp only [Pi.add_apply, mul_add]
  map_smul' c ξ := by
    apply Lp.ext
    filter_upwards [continuousL2MulVector_ae μ f (c • ξ),
      continuousL2MulVector_ae μ f ξ, Lp.coeFn_smul c ξ,
      Lp.coeFn_smul c (continuousL2MulVector μ f ξ)] with x hsmul hξ hin hout
    change continuousL2MulVector μ f (c • ξ) x = (c • continuousL2MulVector μ f ξ) x
    rw [hsmul, hout]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hξ, hin]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem continuousL2MulVector_norm (f : C(X, ℂ)) (ξ : Lp ℂ 2 μ) :
    ‖continuousL2MulVector μ f ξ‖ ≤ ‖f‖ * ‖ξ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousL2MulVector_ae μ f ξ] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)
def continuousL2Mul (f : C(X, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (continuousL2MulLinear μ f).mkContinuous ‖f‖ (continuousL2MulVector_norm μ f)
theorem continuousL2Mul_ae (f : C(X, ℂ)) (ξ : Lp ℂ 2 μ) :
    continuousL2Mul μ f ξ =ᵐ[μ] (fun x => f x * ξ x) := continuousL2MulVector_ae μ f ξ
variable [IsFiniteMeasure μ]
theorem continuousL2Mul_toLp (f g : C(X, ℂ)) :
    continuousL2Mul μ f (ContinuousMap.toLp 2 μ ℂ g) =
      ContinuousMap.toLp 2 μ ℂ (f * g) := by
  apply Lp.ext
  filter_upwards [continuousL2Mul_ae μ f (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℂ) g,
    ContinuousMap.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℂ) (f * g)] with x hm hg hfg
  rw [hm, hg, hfg, ContinuousMap.mul_apply]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SpectralIntertwining
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped NNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
namespace VectorSpectralMeasure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (Φ : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
theorem cyclicMap_intertwines (f : C(X, ℂ)) (ξ : Lp ℂ 2 (measure Φ v)) :
    cyclicMap Φ v (continuousL2Mul (measure Φ v) f ξ) = Φ f (cyclicMap Φ v ξ) := by
  refine (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
    (μ := measure Φ v) (𝕜 := ℂ) (by norm_num)).induction
      (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  obtain ⟨g, rfl⟩ := hy
  rw [continuousL2Mul_toLp, cyclicMap_toLp, cyclicMap_toLp, map_mul]
  rfl
end VectorSpectralMeasure
variable (μ : Measure X) (u : X → ℝ≥0) (hu : Measurable u)
  (hL2 : MemLp (fun x => (u x : ℂ)) 2 μ)
omit [T2Space X] in theorem weightedContinuousVector_mul (f g : C(X, ℂ)) :
    continuousL2Mul μ f (weightedContinuousVector μ u hu hL2 g) =
      weightedContinuousVector μ u hu hL2 (f * g) := by
  apply Lp.ext
  filter_upwards [continuousL2Mul_ae μ f (weightedContinuousVector μ u hu hL2 g),
    weightedContinuousVector_ae μ u hu hL2 g,
    weightedContinuousVector_ae μ u hu hL2 (f * g)] with x hm hg hfg
  rw [hm, hg, hfg, ContinuousMap.mul_apply]
  ring
variable [IsFiniteMeasure (squaredDensityMeasure μ u)]
  [(squaredDensityMeasure μ u).WeaklyRegular]
theorem spectralDensityIsometry_intertwines (f : C(X, ℂ))
    (ξ : Lp ℂ 2 (squaredDensityMeasure μ u)) :
    spectralDensityIsometry μ u hu hL2
      (continuousL2Mul (squaredDensityMeasure μ u) f ξ) =
        continuousL2Mul μ f (spectralDensityIsometry μ u hu hL2 ξ) := by
  refine (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
    (μ := squaredDensityMeasure μ u) (𝕜 := ℂ) (by norm_num)).induction
      (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  obtain ⟨g, rfl⟩ := hy
  rw [continuousL2Mul_toLp, spectralDensityIsometry_toLp, spectralDensityIsometry_toLp,
    weightedContinuousVector_mul]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/L2ScalarIntertwining
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped NNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem l2MapIsometry_scalar_intertwines (J : ℂ →ₗᵢ[ℂ] H) (f : C(X, ℂ)) (ξ : Lp ℂ 2 μ) :
    l2MapIsometry μ J (continuousL2Mul μ f ξ) =
      VectorL2.continuousL2Mul μ f (l2MapIsometry μ J ξ) := by
  apply Lp.ext
  filter_upwards [l2MapIsometry_ae μ J (continuousL2Mul μ f ξ),
    continuousL2Mul_ae μ f ξ,
    VectorL2.continuousL2Mul_ae μ f (l2MapIsometry μ J ξ),
    l2MapIsometry_ae μ J ξ] with x hJ hm hV hξ
  rw [hJ, hm, hV, hξ]
  change J (f x • ξ x) = f x • J (ξ x)
  exact J.map_smul (f x) (ξ x)
def coordinateIntertwinerData (ν : Measure X) (V : ℂ →ₗᵢ[ℂ] H)
    (d : {J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ //
      ∀ (f : C(X, ℂ)) (ξ : Lp ℂ 2 ν),
        J (continuousL2Mul ν f ξ) = continuousL2Mul μ f (J ξ)}) :
    {J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp H 2 μ //
      ∀ (f : C(X, ℂ)) (ξ : Lp ℂ 2 ν),
        J (continuousL2Mul ν f ξ) = VectorL2.continuousL2Mul μ f (J ξ)} := by
  refine ⟨(l2MapIsometry μ V).comp d.val, ?_⟩
  intro f ξ
  change l2MapIsometry μ V (d.val (continuousL2Mul ν f ξ)) = _
  rw [d.property f ξ]
  exact l2MapIsometry_scalar_intertwines μ V f _
section Density
variable [T2Space X] (ν : Measure X) [IsFiniteMeasure ν] [ν.WeaklyRegular]
  (u : X → ℝ≥0) (hu : Measurable u) (hL2 : MemLp (fun x => (u x : ℂ)) 2 μ)
theorem spectralDensityIsometryOfEq_intertwines (heq : squaredDensityMeasure μ u = ν)
    (f : C(X, ℂ)) (ξ : Lp ℂ 2 ν) :
    spectralDensityIsometryOfEq μ u hu hL2 ν heq (continuousL2Mul ν f ξ) =
      continuousL2Mul μ f (spectralDensityIsometryOfEq μ u hu hL2 ν heq ξ) := by
  subst ν
  exact spectralDensityIsometry_intertwines μ u hu hL2 f ξ
def spectralDensityIntertwinerData (heq : squaredDensityMeasure μ u = ν) :
    {J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ //
      ∀ (f : C(X, ℂ)) (ξ : Lp ℂ 2 ν),
        J (continuousL2Mul ν f ξ) = continuousL2Mul μ f (J ξ)} :=
  ⟨spectralDensityIsometryOfEq μ u hu hL2 ν heq,
    spectralDensityIsometryOfEq_intertwines μ ν u hu hL2 heq⟩
end Density
section Cyclic
variable [T2Space X] [CompleteSpace H]
  {A : Type*} [CommCStarAlgebra A]
local instance scalarIntertwiningMeasurable : MeasurableSpace (WeakDual.characterSpace ℂ A) :=
  borel (WeakDual.characterSpace ℂ A)
local instance scalarIntertwiningBorel : BorelSpace (WeakDual.characterSpace ℂ A) := ⟨rfl⟩
theorem commutativeCyclicIsometry_intertwines
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (a : A)
    (ξ : Lp ℂ 2 (commutativeVectorMeasure π v)) :
    commutativeCyclicIsometry π v
      (continuousL2Mul (commutativeVectorMeasure π v) (gelfandStarTransform A a) ξ) =
        π a (commutativeCyclicIsometry π v ξ) := by
  change Lp ℂ 2 (VectorSpectralMeasure.measure (commutativeSpectralCalculus π) v) at ξ
  change VectorSpectralMeasure.cyclicMap (commutativeSpectralCalculus π) v
    (continuousL2Mul (VectorSpectralMeasure.measure (commutativeSpectralCalculus π) v)
      (gelfandStarTransform A a) ξ) =
        π a (VectorSpectralMeasure.cyclicMap (commutativeSpectralCalculus π) v ξ)
  rw [VectorSpectralMeasure.cyclicMap_intertwines]
  change π ((gelfandStarTransform A).symm (gelfandStarTransform A a)) _ = π a _
  rw [StarAlgEquiv.symm_apply_apply]
end Cyclic
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CommonCyclicEmbedding
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A H : Type*} [CommCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
instance commonCyclicMeasurable : MeasurableSpace (WeakDual.characterSpace ℂ A) :=
  borel (WeakDual.characterSpace ℂ A)
instance commonCyclicBorel : BorelSpace (WeakDual.characterSpace ℂ A) := ⟨rfl⟩
instance commonCyclicCountable : Countable D.generators := D.generators_countable
def cyclicCommonBaseMeasure : Measure (WeakDual.characterSpace ℂ A) :=
  commonSpectralMeasure (fun i : D.generators => commutativeVectorMeasure π (i : H))
instance cyclicCommonBaseMeasure_finite : IsFiniteMeasure (cyclicCommonBaseMeasure π D) :=
  inferInstanceAs (IsFiniteMeasure (commonSpectralMeasure
    (fun i : D.generators => commutativeVectorMeasure π (i : H))))
instance cyclicCommonBaseMeasure_regular [TopologicalSpace.SeparableSpace A] :
    (cyclicCommonBaseMeasure π D).Regular := by
  let : TopologicalSpace.MetrizableSpace (WeakDual.characterSpace ℂ A) :=
    characterSpace_metrizable A
  infer_instance
abbrev CommonCyclicHilbert : Type _ :=
  Lp (ScalarHilbertCoordinates D.generators) 2 (cyclicCommonBaseMeasure π D)
def cyclicDensityIsometryData (i : D.generators) :
    {J : CyclicSpectralSpace π D i →ₗᵢ[ℂ] Lp ℂ 2 (cyclicCommonBaseMeasure π D) //
      ∀ (f : C(WeakDual.characterSpace ℂ A, ℂ)) (ξ : CyclicSpectralSpace π D i),
        J (continuousL2Mul (commutativeVectorMeasure π (i : H)) f ξ) =
          continuousL2Mul (cyclicCommonBaseMeasure π D) f (J ξ)} :=
  spectralDensityIntertwinerData (cyclicCommonBaseMeasure π D)
    (commutativeVectorMeasure π (i : H))
    (squareRootDensity (cyclicCommonBaseMeasure π D) (commutativeVectorMeasure π (i : H)))
    (squareRootDensity_measurable _ _)
    (squareRootDensity_memLp _ _ (component_absolutelyContinuous_common
      (fun j : D.generators => commutativeVectorMeasure π (j : H)) i))
    (squaredDensityMeasure_eq _ _ (component_absolutelyContinuous_common
      (fun j : D.generators => commutativeVectorMeasure π (j : H)) i))
def cyclicCommonFamilyData (i : D.generators) :
    {J : CyclicSpectralSpace π D i →ₗᵢ[ℂ] CommonCyclicHilbert π D //
      ∀ (f : C(WeakDual.characterSpace ℂ A, ℂ)) (ξ : CyclicSpectralSpace π D i),
        J (continuousL2Mul (commutativeVectorMeasure π (i : H)) f ξ) =
          VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) f (J ξ)} := by
  classical
  exact coordinateIntertwinerData (cyclicCommonBaseMeasure π D)
    (commutativeVectorMeasure π (i : H)) (scalarCoordinateIsometry i)
    (cyclicDensityIsometryData π D i)
def cyclicCommonFamily (i : D.generators) : CyclicSpectralSpace π D i →ₗᵢ[ℂ]
    CommonCyclicHilbert π D := (cyclicCommonFamilyData π D i).val
theorem cyclicCommonFamily_orthogonal : OrthogonalFamily ℂ (CyclicSpectralSpace π D)
    (cyclicCommonFamily π D) := by
  classical
  change OrthogonalFamily ℂ _ (fun i =>
    (l2CoordinateIsometry (cyclicCommonBaseMeasure π D) i).comp
      (cyclicDensityIsometryData π D i).val)
  exact orthogonalFamily_comp_isometries _ (l2Coordinate_orthogonal _)
    (fun i => (cyclicDensityIsometryData π D i).val)
def cyclicCommonEmbeddingData :
    {J : H →ₗᵢ[ℂ] CommonCyclicHilbert π D //
      ∀ (i : D.generators) (ξ : CyclicSpectralSpace π D i),
        J ((cyclicSpectralSummands π D).inclusion i ξ) = cyclicCommonFamily π D i ξ} :=
  Classical.choice (show Nonempty _ from ⟨
  hilbertSumTransportWithComponents (cyclicSpectralSummands π D).inclusion
    (cyclicSpectral_isHilbertSum π D) (cyclicCommonFamily π D)
    (cyclicCommonFamily_orthogonal π D)⟩)
def cyclicCommonEmbedding : H →ₗᵢ[ℂ] CommonCyclicHilbert π D :=
  (cyclicCommonEmbeddingData π D).val
theorem cyclicCommonEmbedding_component (i : D.generators) (ξ : CyclicSpectralSpace π D i) :
    cyclicCommonEmbedding π D ((cyclicSpectralSummands π D).inclusion i ξ) =
      cyclicCommonFamily π D i ξ :=
  (cyclicCommonEmbeddingData π D).property i ξ
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/CommonCyclicIntertwining
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A H : Type*} [CommCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
theorem cyclicCommonFamily_intertwines (i : D.generators)
    (f : C(WeakDual.characterSpace ℂ A, ℂ)) (ξ : CyclicSpectralSpace π D i) :
    cyclicCommonFamily π D i (continuousL2Mul (commutativeVectorMeasure π (i : H)) f ξ) =
      VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) f (cyclicCommonFamily π D i ξ) := by
  unfold cyclicCommonFamily
  exact (cyclicCommonFamilyData π D i).property f ξ
theorem cyclicCommonEmbedding_intertwines (a : A) (x : H) :
    cyclicCommonEmbedding π D (π a x) =
      VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) (gelfandStarTransform A a)
        (cyclicCommonEmbedding π D x) := by
  have hdense : Dense (Submodule.span ℂ
      (⋃ i, Set.range ((cyclicSpectralSummands π D).inclusion i)) : Set H) := by
    intro y
    change y ∈ (Submodule.span ℂ
      (⋃ i, Set.range ((cyclicSpectralSummands π D).inclusion i))).topologicalClosure
    rw [(cyclicSpectralSummands π D).dense_span]
    trivial
  have hS (i : D.generators) (ξ : CyclicSpectralSpace π D i) :
      π a ((cyclicSpectralSummands π D).inclusion i ξ) =
        (cyclicSpectralSummands π D).inclusion i
          (continuousL2Mul (commutativeVectorMeasure π (i : H)) (gelfandStarTransform A a) ξ) := by
    change π a (commutativeCyclicIsometry π (i : H) ξ) =
      commutativeCyclicIsometry π (i : H)
        (continuousL2Mul (commutativeVectorMeasure π (i : H)) (gelfandStarTransform A a) ξ)
    exact (commutativeCyclicIsometry_intertwines π (i : H) a ξ).symm
  have hsubset : (Submodule.span ℂ
      (⋃ i, Set.range ((cyclicSpectralSummands π D).inclusion i)) : Set H) ⊆
      {y | cyclicCommonEmbedding π D (π a y) =
        VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) (gelfandStarTransform A a)
          (cyclicCommonEmbedding π D y)} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, ξ, rfl⟩ := Set.mem_iUnion.mp hy
        change cyclicCommonEmbedding π D (π a ((cyclicSpectralSummands π D).inclusion i ξ)) = _
        rw [hS, cyclicCommonEmbedding_component, cyclicCommonEmbedding_component]
        exact cyclicCommonFamily_intertwines π D i (gelfandStarTransform A a) ξ
    | zero => simp
    | add y z _ _ hy hz =>
        simp only [Set.mem_ofPred_eq] at hy hz ⊢
        simp only [map_add, hy, hz]
    | smul c y _ hy =>
        simp only [Set.mem_ofPred_eq] at hy ⊢
        simp only [map_smul, hy]
  have hclosed : IsClosed {y | cyclicCommonEmbedding π D (π a y) =
      VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) (gelfandStarTransform A a)
        (cyclicCommonEmbedding π D y)} :=
    isClosed_eq ((cyclicCommonEmbedding π D).continuous.comp (π a).continuous)
      ((VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D)
        (gelfandStarTransform A a)).continuous.comp (cyclicCommonEmbedding π D).continuous)
  exact closure_minimal hsubset hclosed (hdense x)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/VectorL2Representation
namespace OAI
noncomputable section
namespace KadisonSimilarity.VectorL2
open MeasureTheory
open scoped InnerProductSpace
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem continuousL2Mul_star (f : C(X, ℂ)) :
    continuousL2Mul (H := H) μ (star f) = (continuousL2Mul μ f).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro ξ η
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousL2Mul_ae μ (star f) ξ, continuousL2Mul_ae μ f η] with x hx hy
  rw [hx, hy]
  simp [inner_smul_left, inner_smul_right]
def continuousRepresentation : C(X, ℂ) →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) where
  toFun := continuousL2Mul μ
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply Lp.ext
    filter_upwards [continuousL2Mul_ae μ 0 ξ, Lp.coeFn_zero H 2 μ] with x hm hz
    change continuousL2Mul μ 0 ξ x = (0 : Lp H 2 μ) x
    rw [hm, hz]
    simp
  map_one' := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply Lp.ext
    filter_upwards [continuousL2Mul_ae μ 1 ξ] with x hm
    rw [hm]
    simp
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro ξ
    change continuousL2Mul μ (f + g) ξ = continuousL2Mul μ f ξ + continuousL2Mul μ g ξ
    apply Lp.ext
    filter_upwards [continuousL2Mul_ae μ (f + g) ξ, continuousL2Mul_ae μ f ξ,
      continuousL2Mul_ae μ g ξ,
      Lp.coeFn_add (continuousL2Mul μ f ξ) (continuousL2Mul μ g ξ)] with x hfg hf hg ha
    rw [hfg, ha]
    simp only [Pi.add_apply]
    rw [hf, hg, ContinuousMap.add_apply, add_smul]
  map_mul' f g := by
    apply ContinuousLinearMap.ext
    intro ξ
    change continuousL2Mul μ (f * g) ξ = continuousL2Mul μ f (continuousL2Mul μ g ξ)
    apply Lp.ext
    filter_upwards [continuousL2Mul_ae μ (f * g) ξ,
      continuousL2Mul_ae μ f (continuousL2Mul μ g ξ),
      continuousL2Mul_ae μ g ξ] with x hfg hf hg
    rw [hfg, hf, hg, ContinuousMap.mul_apply, mul_smul]
  commutes' z := by
    apply ContinuousLinearMap.ext
    intro ξ
    change continuousL2Mul μ (algebraMap ℂ C(X, ℂ) z) ξ = z • ξ
    apply Lp.ext
    filter_upwards [continuousL2Mul_ae μ (algebraMap ℂ C(X, ℂ) z) ξ,
      Lp.coeFn_smul z ξ] with x hm hz
    rw [hm, hz]
    rfl
  map_star' f := continuousL2Mul_star μ f
end KadisonSimilarity.VectorL2
end
end OAI
-- KadisonSimilarity/Representation/ScalarLocalizationApproximation
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Set
open scoped ENNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] [μ.Regular]
theorem exists_continuous_indicator_eLpNorm_approx (s : Set X) (hs : MeasurableSet s)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ f : C(X, ℂ), (∀ x, ‖f x‖ ≤ 1) ∧
      eLpNorm (fun x => f x - s.indicator (fun _ => (1 : ℂ)) x) 2 μ ≤ ε := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_Lp_half ℂ μ 2 hε
  obtain ⟨η, hηpos, hη⟩ := exists_eLpNorm_indicator_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (1 : ℂ) hδpos.ne'
  have hηpos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hηpos
  obtain ⟨F, hFs, _, hFc, hμF⟩ :=
    hs.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ s) hηpos'.ne'
  have hI : eLpNorm ((F.indicator fun _ => (1 : ℂ)) -
      s.indicator (fun _ => (1 : ℂ))) 2 μ ≤ δ := by
    rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hFs]
    exact hη _ hμF.le
  obtain ⟨g, hgc, hgd, hgb, _, _⟩ := exists_continuous_eLpNorm_sub_le_of_closed
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hFc isOpen_univ (subset_univ F)
    (measure_ne_top μ F) (1 : ℂ) hδpos.ne'
  refine ⟨⟨g, hgc⟩, ?_, ?_⟩
  · intro x
    change ‖g x‖ ≤ 1
    simpa only [norm_one] using hgb x
  · convert! (hδ _ _ (hgc.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator hFc.measurableSet))
      ((aestronglyMeasurable_const.indicator hFc.measurableSet).sub
        (aestronglyMeasurable_const.indicator hs)) hgd hI).le using 2
    ext x
    simp
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DecomposableColumns
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in theorem indicatorConstL2_norm_sq (s : Set Ω) (hs : MeasurableSet s) (x : H) :
    ‖indicatorConstLp 2 hs (measure_ne_top μ s) x‖ ^ 2 = ‖x‖ ^ 2 * μ.real s := by
  rw [l2_norm_sq_eq_integral]
  have heq : (fun a => ‖indicatorConstLp 2 hs (measure_ne_top μ s) x a‖ ^ 2) =ᵐ[μ]
      s.indicator (fun _ => ‖x‖ ^ 2) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
      (hμs := measure_ne_top μ s) (c := x)] with a ha
    rw [ha]
    by_cases h : a ∈ s <;> simp [h]
  rw [integral_congr_ae heq, integral_indicator hs]
  simp [measureReal_def, mul_comm]
omit [CompleteSpace H] in theorem decomposable_column_ae_bound
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hlocal : ∀ (s : Set Ω) (hs : MeasurableSet s) (x : H),
      T (indicatorConstLp 2 hs (measure_ne_top μ s) x) =ᵐ[μ]
        s.indicator (T (Lp.const 2 μ x)))
    (x : H) :
    ∀ᵐ a ∂μ, ‖T (Lp.const 2 μ x) a‖ ≤ ‖T‖ * ‖x‖ := by
  apply ae_norm_le_of_localized_square_bound μ (T (Lp.const 2 μ x)) (C := ‖T‖ * ‖x‖)
    (mul_nonneg (norm_nonneg T) (norm_nonneg x))
  intro s hs
  let f := indicatorConstLp 2 hs (measure_ne_top μ s) x
  refine ⟨T f, hlocal s hs x, ?_⟩
  calc
    ‖T f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (T.le_opNorm f)
    _ = (‖T‖ * ‖x‖) ^ 2 * μ.real s := by
      rw [mul_pow, indicatorConstL2_norm_sq]
      ring
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/L2Localization
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (s : Set Ω) (hs : MeasurableSet s)
def l2Localize (f : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)
omit [InnerProductSpace ℂ H] [CompleteSpace H] in theorem l2Localize_ae (f : Lp H 2 μ) :
    l2Localize μ s hs f =ᵐ[μ] s.indicator f := MemLp.coeFn_toLp _
def l2LocalizationLinear : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ where
  toFun := l2Localize μ s hs
  map_add' f g := by
    apply Lp.ext
    filter_upwards [l2Localize_ae μ s hs (f + g), l2Localize_ae μ s hs f,
      l2Localize_ae μ s hs g, Lp.coeFn_add f g,
      Lp.coeFn_add (l2Localize μ s hs f) (l2Localize μ s hs g)] with a hfg hf hg hadd hout
    rw [hfg, hout]
    simp only [Pi.add_apply]
    rw [hf, hg]
    by_cases h : a ∈ s
    · simp only [Set.indicator_of_mem h]
      exact hadd
    · simp [h]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [l2Localize_ae μ s hs (c • f), l2Localize_ae μ s hs f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (l2Localize μ s hs f)] with a hcf hf hsmul hout
    change l2Localize μ s hs (c • f) a = (c • l2Localize μ s hs f) a
    rw [hcf, hout]
    simp only [Pi.smul_apply]
    rw [hf]
    by_cases h : a ∈ s <;> simp [h, hsmul]
omit [InnerProductSpace ℂ H] [CompleteSpace H] in theorem norm_l2Localize_le (f : Lp H 2 μ) : ‖l2Localize μ s hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [l2Localize_ae μ s hs f] with a ha
  rw [ha]
  by_cases h : a ∈ s <;> simp [h]
def l2Localization : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (l2LocalizationLinear μ s hs).mkContinuous 1 (fun f => by
    change ‖l2Localize μ s hs f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_l2Localize_le μ s hs f)
omit [CompleteSpace H] in theorem l2Localization_ae (f : Lp H 2 μ) :
    l2Localization μ s hs f =ᵐ[μ] s.indicator f := l2Localize_ae μ s hs f
variable [IsFiniteMeasure μ]
omit [CompleteSpace H] in theorem l2Localization_const (x : H) :
    l2Localization μ s hs (Lp.const 2 μ x) = indicatorConstLp 2 hs (measure_ne_top μ s) x := by
  apply Lp.ext
  filter_upwards [l2Localization_ae μ s hs (Lp.const 2 μ x), Lp.coeFn_const 2 μ x,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top μ s) (c := x)]
    with a hloc hc hi
  rw [hloc, hi]
  by_cases h : a ∈ s
  · simp only [Set.indicator_of_mem h]
    exact hc
  · simp [h]
omit [CompleteSpace H] in theorem diagonal_commutant_column_bound
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T)
    (x : H) : ∀ᵐ a ∂μ, ‖T (Lp.const 2 μ x) a‖ ≤ ‖T‖ * ‖x‖ := by
  apply decomposable_column_ae_bound μ T ?_ x
  intro r hr y
  have h := congrArg (fun S : Lp H 2 μ →L[ℂ] Lp H 2 μ => S (Lp.const 2 μ y)) (hT r hr)
  change T (l2Localization μ r hr (Lp.const 2 μ y)) =
    l2Localization μ r hr (T (Lp.const 2 μ y)) at h
  rw [l2Localization_const] at h
  rw [h]
  exact l2Localization_ae μ r hr (T (Lp.const 2 μ y))
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ScalarLocalizationLimit
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] [μ.Regular]
theorem exists_continuous_indicator_ae_sequence (s : Set X) (hs : MeasurableSet s) :
    ∃ f : ℕ → C(X, ℂ), (∀ n x, ‖f n x‖ ≤ 1) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
        (𝓝 (s.indicator (fun _ => (1 : ℂ)) x)) := by
  have hex (n : ℕ) := exists_continuous_indicator_eLpNorm_approx μ s hs
    (ε := (2 : ℝ≥0∞)⁻¹ ^ n) (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num)))
  choose f hf he using hex
  have ht : Tendsto
      (fun n => eLpNorm (fun x => f n x - s.indicator (fun _ => (1 : ℂ)) x) 2 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
      (fun _ => bot_le) he
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun n => (f n).continuous.aestronglyMeasurable)
    (aestronglyMeasurable_const.indicator hs) ht).exists_seq_tendsto_ae
  exact ⟨fun n => f (u n), fun n => hf (u n), hu⟩
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [T2Space X] [IsFiniteMeasure μ] [μ.Regular] [CompleteSpace H] in theorem continuous_scalar_tendsto_localization
    (s : Set X) (hs : MeasurableSet s) (f : ℕ → C(X, ℂ))
    (hf : ∀ n x, ‖f n x‖ ≤ 1)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
      (𝓝 (s.indicator (fun _ => (1 : ℂ)) x))) (ξ : Lp H 2 μ) :
    Tendsto (fun n => VectorL2.continuousL2Mul μ (f n) ξ) atTop
      (𝓝 (l2Localization μ s hs ξ)) := by
  let d (n : ℕ) : Lp H 2 μ :=
    VectorL2.continuousL2Mul μ (f n) ξ - l2Localization μ s hs ξ
  have hda (n : ℕ) : ∀ᵐ x ∂μ,
      d n x = (f n x - s.indicator (fun _ => (1 : ℂ)) x) • ξ x := by
    filter_upwards [Lp.coeFn_sub (VectorL2.continuousL2Mul μ (f n) ξ)
      (l2Localization μ s hs ξ), VectorL2.continuousL2Mul_ae μ (f n) ξ,
      l2Localization_ae μ s hs ξ] with x hd hm hl
    change (VectorL2.continuousL2Mul μ (f n) ξ - l2Localization μ s hs ξ) x = _
    rw [hd, Pi.sub_apply, hm, hl]
    by_cases hx : x ∈ s <;> simp [hx, sub_smul]
  have hint : Integrable (fun x => 4 * ‖ξ x‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ξ)).mp
      (Lp.memLp ξ)).const_mul 4
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖‖d n x‖ ^ 2‖ ≤ 4 * ‖ξ x‖ ^ 2 := by
    filter_upwards [hda n] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hi : ‖s.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
      by_cases hx : x ∈ s <;> simp [hx]
    have hh : ‖f n x - s.indicator (fun _ => (1 : ℂ)) x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hf n x])
    have hm := mul_le_mul_of_nonneg_right hh (norm_nonneg (ξ x))
    nlinarith [norm_nonneg (f n x - s.indicator (fun _ => (1 : ℂ)) x),
      sq_nonneg (2 * ‖ξ x‖ - ‖f n x - s.indicator (fun _ => (1 : ℂ)) x‖ * ‖ξ x‖)]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖d n x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ht, eventually_countable_forall.mpr hda] with x hx hd
    have hzero : Tendsto
        (fun n => (f n x - s.indicator (fun _ => (1 : ℂ)) x) • ξ x) atTop (𝓝 0) := by
      simpa only [sub_self, zero_smul] using (hx.sub (tendsto_const_nhds (x := s.indicator (fun _ => (1 : ℂ)) x))).smul_const (ξ x)
    simpa only [hd, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hzero.norm.pow 2
  have hsq : Tendsto (fun n => ‖d n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Pi.pow_apply, ← l2_norm_sq_eq_integral, integral_zero] using
      (tendsto_integral_of_dominated_convergence (fun x => 4 * ‖ξ x‖ ^ 2)
        (fun n => (Lp.aestronglyMeasurable (d n)).norm.pow 2) hint hb hlim)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun n => Real.sqrt (‖d n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at h
  have he : (fun n => Real.sqrt (‖d n‖ ^ 2)) = (fun n => ‖d n‖) :=
    funext fun n => Real.sqrt_sq (norm_nonneg (d n))
  rw [he, Real.sqrt_zero] at h
  exact h
omit [CompleteSpace H] in theorem commutes_localizations_of_continuous
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ f : C(X, ℂ),
      T * VectorL2.continuousL2Mul μ f = VectorL2.continuousL2Mul μ f * T)
    (s : Set X) (hs : MeasurableSet s) :
    T * l2Localization μ s hs = l2Localization μ s hs * T := by
  obtain ⟨f, hf, ht⟩ := exists_continuous_indicator_ae_sequence μ s hs
  apply ContinuousLinearMap.ext
  intro ξ
  have h₁ := T.continuous.continuousAt.tendsto.comp
    (continuous_scalar_tendsto_localization μ s hs f hf ht ξ)
  have h₂ := continuous_scalar_tendsto_localization μ s hs f hf ht (T ξ)
  have he (n : ℕ) : T (VectorL2.continuousL2Mul μ (f n) ξ) =
      VectorL2.continuousL2Mul μ (f n) (T ξ) :=
    congrArg (fun S : Lp H 2 μ →L[ℂ] Lp H 2 μ => S ξ) (hT (f n))
  exact tendsto_nhds_unique h₁ (h₂.congr (fun n => (he n).symm))
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/IntertwinerExtension
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (J : H →ₗᵢ[ℂ] K)
def isometricExtension (T : H →L[ℂ] H) : K →L[ℂ] K :=
  (J.toContinuousLinearMap.comp T).comp J.toContinuousLinearMap.adjoint
theorem isometricExtension_on_range (T : H →L[ℂ] H) (x : H) :
    isometricExtension J T (J x) = J (T x) := by
  have h := congrArg (fun S : H →L[ℂ] H => S x) J.adjoint_comp_self
  change J.toContinuousLinearMap.adjoint (J x) = x at h
  change J (T (J.toContinuousLinearMap.adjoint (J x))) = _
  rw [h]
theorem isometricExtension_sub (T U : H →L[ℂ] H) :
    isometricExtension J (T - U) = isometricExtension J T - isometricExtension J U := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [isometricExtension, ContinuousLinearMap.comp_apply, sub_apply,
    map_sub, LinearIsometry.coe_toContinuousLinearMap]
theorem isometricExtension_add (T U : H →L[ℂ] H) :
    isometricExtension J (T + U) = isometricExtension J T + isometricExtension J U := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [isometricExtension, ContinuousLinearMap.comp_apply, add_apply,
    map_add, LinearIsometry.coe_toContinuousLinearMap]
theorem isometricExtension_mul (T U : H →L[ℂ] H) :
    isometricExtension J (T * U) = isometricExtension J T * isometricExtension J U := by
  apply ContinuousLinearMap.ext
  intro x
  change J (T (U (J.toContinuousLinearMap.adjoint x))) =
    isometricExtension J T (J (U (J.toContinuousLinearMap.adjoint x)))
  exact (isometricExtension_on_range J T _).symm
theorem isometricExtension_star (T : H →L[ℂ] H) :
    isometricExtension J (star T) = star (isometricExtension J T) := by
  simp only [isometricExtension, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]
theorem isometricExtension_norm (T : H →L[ℂ] H) : ‖isometricExtension J T‖ = ‖T‖ := by
  have hJ : ‖J.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [LinearIsometry.coe_toContinuousLinearMap, J.norm_map, one_mul] using
      (le_rfl : ‖x‖ ≤ ‖x‖)
  have hJa : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hJ
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖J (T (J.toContinuousLinearMap.adjoint x))‖ ≤ _
    rw [J.norm_map]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((J.toContinuousLinearMap.adjoint.le_opNorm x).trans
        (by simpa using mul_le_mul_of_nonneg_right hJa (norm_nonneg x))) (norm_nonneg T))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    calc
      ‖T x‖ = ‖isometricExtension J T (J x)‖ := by
        rw [isometricExtension_on_range, J.norm_map]
      _ ≤ ‖isometricExtension J T‖ * ‖J x‖ := (isometricExtension J T).le_opNorm _
      _ = ‖isometricExtension J T‖ * ‖x‖ := by rw [J.norm_map]
theorem isometricExtension_compression
    (Q : K →L[ℂ] K)
    (hleft : isometricExtension J 1 * Q = Q)
    (hright : Q * isometricExtension J 1 = Q) :
    isometricExtension J
      ((J.toContinuousLinearMap.adjoint.comp Q).comp J.toContinuousLinearMap) = Q := by
  have hl (x : K) : J (J.toContinuousLinearMap.adjoint (Q x)) = Q x :=
    congrArg (fun L : K →L[ℂ] K => L x) hleft
  have hr (x : K) : Q (J (J.toContinuousLinearMap.adjoint x)) = Q x :=
    congrArg (fun L : K →L[ℂ] K => L x) hright
  apply ContinuousLinearMap.ext
  intro x
  change J (J.toContinuousLinearMap.adjoint
    (Q (J (J.toContinuousLinearMap.adjoint x)))) = Q x
  rw [hr, hl]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonSpectralCommutant
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A H : Type*} [CommCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
def commonScalarRepresentation :
    A →⋆ₐ[ℂ] (CommonCyclicHilbert π D →L[ℂ] CommonCyclicHilbert π D) :=
  (VectorL2.continuousRepresentation (H := ScalarHilbertCoordinates D.generators)
    (cyclicCommonBaseMeasure π D)).comp (gelfandStarTransform A).toStarAlgHom
omit [TopologicalSpace.SeparableSpace A] in theorem commonScalarRepresentation_apply (a : A) :
    commonScalarRepresentation π D a =
      VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) (gelfandStarTransform A a) := rfl
omit [TopologicalSpace.SeparableSpace A] in theorem commonScalarRepresentation_intertwines (a : A) (x : H) :
    cyclicCommonEmbedding π D (π a x) =
      commonScalarRepresentation π D a (cyclicCommonEmbedding π D x) := by
  rw [commonScalarRepresentation_apply]
  exact cyclicCommonEmbedding_intertwines π D a x
omit [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace H] in
private theorem auxAdjointIntertwines {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (J : H →ₗᵢ[ℂ] L)
    (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (h : ∀ a x, J (π a x) = σ a (J x)) (a : A) (y : L) :
    π a (J.toContinuousLinearMap.adjoint y) = J.toContinuousLinearMap.adjoint (σ a y) := by
  have hJs (x : H) : J ((π a).adjoint x) = (σ a).adjoint (J x) := by
    simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using h (star a) x
  apply ext_inner_left ℂ
  intro x
  calc
    inner ℂ x (π a (J.toContinuousLinearMap.adjoint y)) =
        inner ℂ ((π a).adjoint x) (J.toContinuousLinearMap.adjoint y) :=
      (ContinuousLinearMap.adjoint_inner_left (π a) _ _).symm
    _ = inner ℂ (J ((π a).adjoint x)) y :=
      ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap _ _
    _ = inner ℂ ((σ a).adjoint (J x)) y :=
      congrArg (fun z : L => inner ℂ z y) (hJs x)
    _ = inner ℂ (J x) (σ a y) := ContinuousLinearMap.adjoint_inner_left (σ a) _ _
    _ = inner ℂ x (J.toContinuousLinearMap.adjoint (σ a y)) :=
      (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap _ _).symm
set_option maxHeartbeats 550000 in
omit [TopologicalSpace.SeparableSpace A] in theorem commonScalarRepresentation_adjoint_intertwines (a : A)
    (y : CommonCyclicHilbert π D) :
    π a ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint y) =
      (cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint
        (commonScalarRepresentation π D a y) :=
  auxAdjointIntertwines π (cyclicCommonEmbedding π D) (commonScalarRepresentation π D)
    (commonScalarRepresentation_intertwines π D) a y
set_option maxHeartbeats 550000 in
omit [TopologicalSpace.SeparableSpace A] in theorem commonExtension_commutes_representation
    (T : H →L[ℂ] H) (hT : ∀ a, T * π a = π a * T) (a : A) :
    isometricExtension (cyclicCommonEmbedding π D) T * commonScalarRepresentation π D a =
      commonScalarRepresentation π D a * isometricExtension (cyclicCommonEmbedding π D) T := by
  have hJ (x : H) : (cyclicCommonEmbedding π D) (π a x) = (commonScalarRepresentation π D) a ((cyclicCommonEmbedding π D) x) :=
    commonScalarRepresentation_intertwines π D a x
  have ha := commonScalarRepresentation_adjoint_intertwines π D a
  have hTa (x : H) : T (π a x) = π a (T x) :=
    congrArg (fun L : H →L[ℂ] H => L x) (hT a)
  have he : isometricExtension (cyclicCommonEmbedding π D) T * (commonScalarRepresentation π D) a = (commonScalarRepresentation π D) a * isometricExtension (cyclicCommonEmbedding π D) T := by
    apply ContinuousLinearMap.ext
    intro y
    change (cyclicCommonEmbedding π D) (T ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint ((commonScalarRepresentation π D) a y))) =
      (commonScalarRepresentation π D) a ((cyclicCommonEmbedding π D) (T ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint y)))
    exact (congrArg (fun z : H => (cyclicCommonEmbedding π D) (T z)) (ha y).symm).trans
      ((congrArg (cyclicCommonEmbedding π D) (hTa ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint y))).trans
        (hJ (T ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint y))))
  exact he
set_option maxHeartbeats 550000 in
omit [TopologicalSpace.SeparableSpace A] in theorem commonCompression_commutes_representation
    (Q : CommonCyclicHilbert π D →L[ℂ] CommonCyclicHilbert π D)
    (hQ : ∀ a, Q * commonScalarRepresentation π D a =
      commonScalarRepresentation π D a * Q) (a : A) :
    (((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint.comp Q).comp
      (cyclicCommonEmbedding π D).toContinuousLinearMap) * π a =
    π a * (((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint.comp Q).comp
      (cyclicCommonEmbedding π D).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  change (cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint
      (Q (cyclicCommonEmbedding π D (π a x))) =
    π a ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint
      (Q (cyclicCommonEmbedding π D x)))
  have hq := congrArg (fun L : CommonCyclicHilbert π D →L[ℂ] CommonCyclicHilbert π D =>
    L (cyclicCommonEmbedding π D x)) (hQ a)
  change Q (commonScalarRepresentation π D a (cyclicCommonEmbedding π D x)) =
    commonScalarRepresentation π D a (Q (cyclicCommonEmbedding π D x)) at hq
  rw [commonScalarRepresentation_intertwines, hq,
    ← commonScalarRepresentation_adjoint_intertwines]
set_option maxHeartbeats 550000 in
omit [TopologicalSpace.SeparableSpace A] in theorem commonExtension_commutes_continuous
    (T : H →L[ℂ] H) (hT : ∀ a, T * π a = π a * T)
    (f : C(WeakDual.characterSpace ℂ A, ℂ)) :
    isometricExtension (cyclicCommonEmbedding π D) T *
        VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) f =
      VectorL2.continuousL2Mul (cyclicCommonBaseMeasure π D) f *
        isometricExtension (cyclicCommonEmbedding π D) T := by
  have h := commonExtension_commutes_representation π D T hT ((gelfandStarTransform A).symm f)
  simpa only [commonScalarRepresentation_apply, StarAlgEquiv.apply_symm_apply] using h
set_option maxHeartbeats 550000 in
theorem commonExtension_commutes_localizations
    (T : H →L[ℂ] H) (hT : ∀ a, T * π a = π a * T)
    (s : Set (WeakDual.characterSpace ℂ A)) (hs : MeasurableSet s) :
    isometricExtension (cyclicCommonEmbedding π D) T *
        l2Localization (cyclicCommonBaseMeasure π D) s hs =
      l2Localization (cyclicCommonBaseMeasure π D) s hs *
        isometricExtension (cyclicCommonEmbedding π D) T :=
  commutes_localizations_of_continuous (cyclicCommonBaseMeasure π D) _
    (commonExtension_commutes_continuous π D T hT) s hs
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/WeakOperatorCompactness
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology
open ContinuousLinearMapWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
def IsOperatorForm (f : H → H → ℂ) : Prop :=
  (∀ x y z, f (x + y) z = f x z + f y z) ∧
  (∀ c x y, f (c • x) y = star c * f x y) ∧
  (∀ x y z, f x (y + z) = f x y + f x z) ∧
  (∀ c x y, f x (c • y) = c * f x y)
private def operatorFormLinear (f : H → H → ℂ) (hf : IsOperatorForm f) :
    H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := f x
      map_add' := hf.2.2.1 x
      map_smul' := fun c y => hf.2.2.2 c x y }
  map_add' x y := by ext z; exact hf.1 x y z
  map_smul' c x := by ext y; exact hf.2.1 c x y
def operatorOfForm (f : H → H → ℂ) (hf : IsOperatorForm f) (R : ℝ)
    (hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin
    ((operatorFormLinear f hf).mkContinuous₂ R hb)
@[simp] theorem operatorOfForm_inner (f : H → H → ℂ) (hf : IsOperatorForm f) (R : ℝ)
    (hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖) (x y : H) :
    inner ℂ (operatorOfForm f hf R hb x) y = f x y := by
  apply InnerProductSpace.continuousLinearMapOfBilin_apply
theorem norm_operatorOfForm_le (f : H → H → ℂ) (hf : IsOperatorForm f) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖) :
    ‖operatorOfForm f hf R hb‖ ≤ R := by
  apply norm_le_of_matrix_coefficients _ hR
  intro x y
  rw [← norm_inner_symm, operatorOfForm_inner]
  convert hb x y using 1
  ring
omit [CompleteSpace H] in private theorem isClosed_operatorForms : IsClosed {f : H → H → ℂ | IsOperatorForm f} := by
  have hc (x y : H) : Continuous (fun f : H → H → ℂ => f x y) :=
    (continuous_apply y).comp (continuous_apply x)
  unfold IsOperatorForm
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact isClosed_eq (hc (x + y) z) ((hc x z).add (hc y z))
  · refine isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (hc (c • x) y) (continuous_const.mul (hc x y))
  · refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact isClosed_eq (hc x (y + z)) ((hc x y).add (hc x z))
  · refine isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (hc x (c • y)) (continuous_const.mul (hc x y))
private def boundedOperatorForms (R : ℝ) : Set (H → H → ℂ) :=
  {f | IsOperatorForm f ∧ ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖}
omit [CompleteSpace H] in private theorem isCompact_boundedOperatorForms (R : ℝ) :
    IsCompact (boundedOperatorForms (H := H) R) := by
  have hd : IsCompact {f : H → H → ℂ | ∀ x y, f x y ∈ Metric.closedBall 0 (R * ‖x‖ * ‖y‖)} :=
    isCompact_pi_infinite fun x => isCompact_pi_infinite fun y => isCompact_closedBall _ _
  have he : boundedOperatorForms (H := H) R =
      {f | IsOperatorForm f} ∩ {f : H → H → ℂ | ∀ x y,
        f x y ∈ Metric.closedBall 0 (R * ‖x‖ * ‖y‖)} := by
    ext f
    simp [boundedOperatorForms, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact hd.inter_left isClosed_operatorForms
private def boundedFormOperator (R : ℝ) (f : boundedOperatorForms (H := H) R) :
    H →WOT[ℂ] H :=
  ofCLM (operatorOfForm f.val f.property.1 R f.property.2)
private theorem continuous_boundedFormOperator (R : ℝ) :
    Continuous (boundedFormOperator (H := H) R) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  have he : (fun f : boundedOperatorForms (H := H) R =>
      inner ℂ y (boundedFormOperator R f x)) =
      fun f => star (f.val x y) := by
    funext f
    change inner ℂ y (operatorOfForm f.val f.property.1 R f.property.2 x) = _
    rw [← inner_conj_symm, operatorOfForm_inner]
    rfl
  rw [he]
  have hc : Continuous (fun f : H → H → ℂ => f x y) :=
    (continuous_apply y).comp (continuous_apply x)
  exact (hc.comp continuous_subtype_val).star
theorem isCompact_weakOperator_ball (R : ℝ) (hR : 0 ≤ R) :
    IsCompact {T : H →WOT[ℂ] H | ‖toCLM T‖ ≤ R} := by
  let : CompactSpace (boundedOperatorForms (H := H) R) :=
    isCompact_iff_compactSpace.mp (isCompact_boundedOperatorForms R)
  have himage : Set.range (boundedFormOperator (H := H) R) =
      {T : H →WOT[ℂ] H | ‖toCLM T‖ ≤ R} := by
    ext T
    constructor
    · rintro ⟨f, rfl⟩
      exact norm_operatorOfForm_le f.val f.property.1 R hR f.property.2
    · intro hT
      let f : H → H → ℂ := fun x y => inner ℂ (T x) y
      have hf : IsOperatorForm f := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x y z; simp [f, inner_add_left]
        · intro c x y; simp [f, inner_smul_left, mul_comm]
        · intro x y z; simp [f, inner_add_right]
        · intro c x y; simp [f, inner_smul_right]
      have hb : ∀ x y, ‖f x y‖ ≤ R * ‖x‖ * ‖y‖ := by
        intro x y
        calc
          ‖f x y‖ ≤ ‖T x‖ * ‖y‖ := norm_inner_le_norm _ _
          _ ≤ (‖toCLM T‖ * ‖x‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((toCLM T).le_opNorm x) (norm_nonneg y)
          _ ≤ R * ‖x‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hT (norm_nonneg x)) (norm_nonneg y)
      refine ⟨⟨f, hf, hb⟩, ?_⟩
      apply ContinuousLinearMapWOT.ext_inner
      intro x y
      change inner ℂ y (operatorOfForm f hf R hb x) = inner ℂ y (T x)
      rw [← inner_conj_symm, operatorOfForm_inner]
      exact inner_conj_symm _ _
  rw [← himage]
  exact isCompact_range (continuous_boundedFormOperator R)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CountableFiberTests
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMapWOT MeasureTheory Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem commutator_bound_of_weak_closure (Y T : H →L[ℂ] H)
    (S : Set (H →L[ℂ] H)) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ X ∈ S, ‖commutator Y X‖ ≤ c)
    (hT : ofCLM T ∈ closure (ofCLM '' S)) : ‖commutator Y T‖ ≤ c := by
  have hclosed : IsClosed {X : H →WOT[ℂ] H | ‖commutator Y (toCLM X)‖ ≤ c} := by
    exact (isCompact_weakOperator_ball (H := H) c hc).isClosed.preimage
      ((continuous_const_mul (ofCLM Y)).sub (continuous_mul_const (ofCLM Y)))
  apply closure_minimal _ hclosed hT
  rintro X ⟨X, hX, rfl⟩
  exact hbound X hX
theorem scalarCommutatorNorm_le_of_weak_dense_tests
    (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H)
    (test : ℕ → H →L[ℂ] H)
    (hdense : ∀ X : H →L[ℂ] H, X ∈ P → ‖X‖ ≤ 1 →
      ofCLM X ∈ closure (Set.range fun n => ofCLM (test n)))
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ n, ‖commutator Y (test n)‖ ≤ c) :
    scalarCommutatorNorm P Y ≤ c := by
  let : SeminormedAddCommGroup P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  let : NormedSpace ℂ P.toStarSubalgebra.toSubalgebra.toSubmodule := inferInstance
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro x hx
  change ‖commutator Y (x : H →L[ℂ] H)‖ ≤ c
  apply commutator_bound_of_weak_closure Y x (Set.range test) hc
  · rintro _ ⟨n, rfl⟩
    exact hbound n
  · simpa only [Set.range_comp'] using hdense x x.property (le_of_eq hx)
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type*) [∀ a, NormedAddCommGroup (K a)]
  [∀ a, InnerProductSpace ℂ (K a)] [∀ a, CompleteSpace (K a)]
theorem ae_scalarCommutatorNorm_le_of_countable_tests
    (P : ∀ a, VonNeumannAlgebra (K a))
    (Y : ∀ a, K a →L[ℂ] K a) (test : ∀ a, ℕ → K a →L[ℂ] K a)
    (hdense : ∀ᵐ a ∂μ, ∀ X : K a →L[ℂ] K a, X ∈ P a → ‖X‖ ≤ 1 →
      ofCLM X ∈ closure (Set.range fun n => ofCLM (test a n)))
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ n, ∀ᵐ a ∂μ, ‖commutator (Y a) (test a n)‖ ≤ c) :
    ∀ᵐ a ∂μ, scalarCommutatorNorm (P a) (Y a) ≤ c := by
  have hall : ∀ᵐ a ∂μ, ∀ n, ‖commutator (Y a) (test a n)‖ ≤ c :=
    eventually_countable_forall.mpr hbound
  filter_upwards [hdense, hall] with a ha hb
  exact scalarCommutatorNorm_le_of_weak_dense_tests (P a) (Y a) (test a) ha hc hb
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SeparableContractionTests
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMapWOT
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
abbrev WeakOperatorUnitBall (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :=
  {T : H →WOT[ℂ] H // ‖toCLM T‖ ≤ 1}
theorem secondCountable_weakOperatorUnitBall :
    SecondCountableTopology (WeakOperatorUnitBall H) := by
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  let f : WeakOperatorUnitBall H → ℕ → ℕ → ℂ :=
    fun T i j => inner ℂ (d i) ((T : H →WOT[ℂ] H) (d j))
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ContinuousLinearMapWOT.continuous_inner_apply continuous_subtype_val (d j) (d i)
  have hinj : Function.Injective f := by
    intro S T h
    apply Subtype.ext
    apply ContinuousLinearMapWOT.ext_inner
    intro x y
    apply hd.induction_on₂ (p := fun x y =>
      inner ℂ y ((S : H →WOT[ℂ] H) x) = inner ℂ y ((T : H →WOT[ℂ] H) x))
      (isClosed_eq (by fun_prop) (by fun_prop)) _ x y
    intro i j
    exact congrFun (congrFun h j) i
  let : CompactSpace (WeakOperatorUnitBall H) :=
    isCompact_iff_compactSpace.mp (isCompact_weakOperator_ball (H := H) 1 zero_le_one)
  exact (hf.isClosedEmbedding hinj).isEmbedding.secondCountableTopology
theorem exists_separable_contraction_tests (P : VonNeumannAlgebra H) :
    ∃ test : ℕ → P.toStarSubalgebra,
      (∀ n, ‖test n‖ ≤ 1) ∧
      ∀ T : H →L[ℂ] H, T ∈ P → ‖T‖ ≤ 1 →
        ofCLM T ∈ closure (Set.range fun n => ofCLM (test n : H →L[ℂ] H)) := by
  let : SecondCountableTopology (WeakOperatorUnitBall H) :=
    secondCountable_weakOperatorUnitBall
  let B := {T : WeakOperatorUnitBall H // toCLM T.val ∈ P}
  let : SecondCountableTopology B :=
    (show Topology.IsEmbedding (Subtype.val : B → WeakOperatorUnitBall H) from
      Topology.IsEmbedding.subtypeVal).secondCountableTopology
  let : TopologicalSpace.SeparableSpace B := inferInstance
  let : Nonempty B := ⟨⟨⟨ofCLM 0, by simp⟩, P.zero_mem⟩⟩
  let d : ℕ → B := TopologicalSpace.denseSeq B
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq B
  let test : ℕ → P.toStarSubalgebra :=
    fun n => ⟨toCLM (d n).val.val, (d n).property⟩
  refine ⟨test, fun n => (d n).val.property, ?_⟩
  intro T hT hn
  let t : B := ⟨⟨ofCLM T, hn⟩, hT⟩
  let inclusion : B → H →WOT[ℂ] H := fun x => x.val.val
  have hc : Continuous inclusion := continuous_subtype_val.comp continuous_subtype_val
  change inclusion t ∈ _
  exact map_mem_closure (f := inclusion) hc (hd t) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SpectralSteps
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def spectralStep {n : ℕ} (r : ℝ) (c : Fin n → ℝ) (e : Fin n → H →L[ℂ] H) :
    H →L[ℂ] H := (r : ℂ) • 1 + ∑ i, (c i : ℂ) • e i
def SpectralStepApproximation (P : VonNeumannAlgebra H) : Prop :=
  ∀ A : H →L[ℂ] H, A ∈ P → star A = A → ∀ δ : ℝ, 0 < δ →
    ∃ (n : ℕ) (r : ℝ) (c : Fin n → ℝ) (e : Fin n → H →L[ℂ] H),
      (∀ i, e i ∈ P ∧ star (e i) = e i ∧ e i * e i = e i) ∧
      (∑ i, |c i|) ≤ 2 * ‖A‖ ∧ ‖A - spectralStep r c e‖ ≤ δ
omit [CompleteSpace H] in theorem commutator_spectralStep (T : H →L[ℂ] H) {n : ℕ}
    (r : ℝ) (c : Fin n → ℝ) (e : Fin n → H →L[ℂ] H) :
    commutator T (spectralStep r c e) = ∑ i, (c i : ℂ) • commutator T (e i) := by
  change innerDerivation T (spectralStep r c e) = _
  simp [spectralStep, map_add, map_sum, innerDerivation_apply, commutator]
end KadisonSimilarity
end
end OAI
-- FactorGeneration/Bicommutant
namespace OAI
noncomputable section
namespace Generator
section
open scoped BigOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]
abbrev FiniteHilbert (ι : Type*) (H : Type*) := PiLp 2 (fun _ : ι => H)
def diagonalOperator (T : H →L[ℂ] H) : FiniteHilbert ι H →L[ℂ] FiniteHilbert ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => T.comp (PiLp.proj 2 (fun _ : ι => H) i)))
omit [CompleteSpace H] [Fintype ι] in @[simp] theorem diagonalOperator_apply (T : H →L[ℂ] H) (x : FiniteHilbert ι H) (i : ι) :
    diagonalOperator T x i=T (x i) := rfl
theorem diagonalOperator_star (T : H →L[ℂ] H) :
    diagonalOperator (ι := ι) (star T)=star (diagonalOperator (ι := ι) T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply,diagonalOperator_apply,
    ContinuousLinearMap.adjoint_inner_right]
def tupleOrbitMap (S : StarSubalgebra ℂ (H →L[ℂ] H)) (x : FiniteHilbert ι H) :
    S →ₗ[ℂ] FiniteHilbert ι H where
  toFun a := diagonalOperator a.val x
  map_add' a b := by ext i; rfl
  map_smul' c a := by ext i; rfl
def tupleOrbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) (x : FiniteHilbert ι H) :
    Submodule ℂ (FiniteHilbert ι H) := (tupleOrbitMap S x).range.topologicalClosure
instance tupleOrbitClosure_complete (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (x : FiniteHilbert ι H) : CompleteSpace (tupleOrbitClosure S x) :=
  inferInstanceAs (CompleteSpace (tupleOrbitMap S x).range.topologicalClosure)
theorem mem_tupleOrbitClosure (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (x : FiniteHilbert ι H) : x ∈ tupleOrbitClosure S x := by
  apply Submodule.le_topologicalClosure
  refine ⟨1,?_⟩
  ext i
  rfl
theorem tupleOrbitClosure_invariant (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (x : FiniteHilbert ι H) (a : S) {y : FiniteHilbert ι H}
    (hy : y ∈ tupleOrbitClosure S x) : diagonalOperator a.val y ∈ tupleOrbitClosure S x := by
  have h : (tupleOrbitMap S x).range.topologicalClosure ≤
      (tupleOrbitClosure S x).comap (diagonalOperator a.val).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rintro z ⟨b,rfl⟩
      apply Submodule.le_topologicalClosure
      refine ⟨a*b,?_⟩
      ext i
      rfl
    · exact (Submodule.isClosed_topologicalClosure _).preimage (diagonalOperator a.val).continuous
  exact h hy
theorem starProjection_commutes_of_invariant (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (hT : ∀ x ∈ K,T x ∈ K) (hstar : ∀ x ∈ K,star T x ∈ K) :
    K.starProjection*T=T*K.starProjection := by
  ext x
  apply K.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hT _ (K.starProjection_apply_mem x)
  · intro y hy
    change inner ℂ (T x-T (K.starProjection x)) y=0
    rw [← map_sub]
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact K.starProjection_inner_eq_zero x _ (hstar y hy)
theorem tupleOrbitProjection_commutes (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (x : FiniteHilbert ι H) (a : S) :
    (tupleOrbitClosure S x).starProjection*diagonalOperator a.val=
      diagonalOperator a.val*(tupleOrbitClosure S x).starProjection := by
  apply starProjection_commutes_of_invariant
  · exact fun y hy => tupleOrbitClosure_invariant S x a hy
  · rw [← diagonalOperator_star]
    exact fun y hy => tupleOrbitClosure_invariant S x (star a) hy
variable [DecidableEq ι]
def tupleSingle (i : ι) : H →L[ℂ] FiniteHilbert ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : ι => H) i)
omit [CompleteSpace H] [Fintype ι] in @[simp] theorem tupleSingle_apply (i j : ι) (x : H) :
    tupleSingle i x j=(Pi.single i x : ι → H) j := rfl
omit [CompleteSpace H] in theorem tuple_eq_sum_single (x : FiniteHilbert ι H) :
    x=∑ i,tupleSingle i (x i) := by
  ext j
  simp [WithLp.ofLp_sum,tupleSingle_apply,Pi.single_apply]
omit [CompleteSpace H] [Fintype ι] in theorem diagonalOperator_single (T : H →L[ℂ] H) (i : ι) (x : H) :
    diagonalOperator T (tupleSingle i x)=tupleSingle i (T x) := by
  ext j
  by_cases h : j=i <;> simp [h]
def operatorEntry (Q : FiniteHilbert ι H →L[ℂ] FiniteHilbert ι H) (i j : ι) : H →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : ι => H) i).comp (Q.comp (tupleSingle j))
omit [Fintype ι] in theorem operatorEntry_mem_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (Q : FiniteHilbert ι H →L[ℂ] FiniteHilbert ι H)
    (hQ : ∀ a : S,Q*diagonalOperator a.val=diagonalOperator a.val*Q) (i j : ι) :
    operatorEntry Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
  intro a ha
  ext z
  change a (Q (tupleSingle j z) i)=Q (tupleSingle j (a z)) i
  have h := congrArg (fun T : FiniteHilbert ι H →L[ℂ] FiniteHilbert ι H =>
    T (tupleSingle j z) i) (hQ ⟨a,ha⟩)
  simpa only [mul_apply_eq_comp,diagonalOperator_apply,
    diagonalOperator_single] using h.symm
omit [CompleteSpace H] in theorem diagonalOperator_commutes_of_entries (T : H →L[ℂ] H)
    (Q : FiniteHilbert ι H →L[ℂ] FiniteHilbert ι H)
    (h : ∀ i j,operatorEntry Q i j*T=T*operatorEntry Q i j) :
    Q*diagonalOperator T=diagonalOperator T*Q := by
  ext x i
  rw [tuple_eq_sum_single x]
  simp only [map_sum,mul_apply_eq_comp,diagonalOperator_single]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,diagonalOperator_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun a : H →L[ℂ] H => a (x j)) (h i j)
theorem bicommutant_tuple_mem_closure (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (x : FiniteHilbert ι H) : diagonalOperator T x ∈ tupleOrbitClosure S x := by
  let Q := (tupleOrbitClosure S x).starProjection
  have hcomm : Q*diagonalOperator T=diagonalOperator T*Q :=
    diagonalOperator_commutes_of_entries T Q (fun i j => hT _
      (operatorEntry_mem_centralizer S Q (tupleOrbitProjection_commutes S x) i j))
  apply Submodule.starProjection_eq_self_iff.mp
  have h := congrArg (fun a : FiniteHilbert ι H →L[ℂ] FiniteHilbert ι H => a x) hcomm
  change Q (diagonalOperator T x)=diagonalOperator T (Q x) at h
  rw [show Q x=x from Submodule.starProjection_eq_self_iff.mpr (mem_tupleOrbitClosure S x)] at h
  exact h
end
section
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem bicommutant_finite_strong_approximation (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (s : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : S,∀ x ∈ s,‖T x-a.val x‖ < ε := by
  classical
  let x : FiniteHilbert s H := WithLp.toLp 2 (fun i : s => i.val)
  have h := bicommutant_tuple_mem_closure S T hT x
  obtain ⟨z,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨a,?_⟩
  intro y hy
  have hb := PiLp.norm_apply_le (diagonalOperator T x-tupleOrbitMap S x a) (⟨y,hy⟩ : s)
  exact hb.trans_lt (by simpa only [dist_eq_norm] using ha)
theorem bicommutant_exists_strong_net (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    ∃ a : Finset H × ℕ → S,∀ x : H,
      Tendsto (fun d => (a d).val x) atTop (𝓝 (T x)) := by
  classical
  have hex (d : Finset H × ℕ) := bicommutant_finite_strong_approximation S T hT d.1
    (1/((d.2 : ℝ)+1)) (by positivity)
  choose a ha using hex
  refine ⟨a,?_⟩
  intro x
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have hsnd : Tendsto (fun d : Finset H × ℕ => d.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  apply squeeze_zero' (Eventually.of_forall (fun d => dist_nonneg)) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd)
  filter_upwards [eventually_ge_atTop (({x} : Finset H),0)] with d hd
  rw [dist_comm,dist_eq_norm]
  exact (ha d x (hd.1 (Finset.mem_singleton_self x))).le
end
end Generator
end
end OAI
-- KadisonSimilarity/Representation/SpectralStepDischarge
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped ComplexOrder Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def operatorRangeClosure (B : H →L[ℂ] H) : Submodule ℂ H :=
  B.range.topologicalClosure
instance operatorRangeClosure_complete (B : H →L[ℂ] H) :
    CompleteSpace (operatorRangeClosure B) :=
  inferInstanceAs (CompleteSpace B.range.topologicalClosure)
def rangeSupport (B : H →L[ℂ] H) : H →L[ℂ] H :=
  (operatorRangeClosure B).starProjection
theorem rangeSupport_isStarProjection (B : H →L[ℂ] H) :
    IsStarProjection (rangeSupport B) :=
  ⟨Submodule.isIdempotentElem_starProjection _, isSelfAdjoint_starProjection _⟩
theorem rangeSupport_mul (B : H →L[ℂ] H) : rangeSupport B * B = B := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
theorem mul_rangeSupport (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) :
    B * rangeSupport B = B := by
  have h := congrArg star (rangeSupport_mul B)
  simpa only [star_mul, hB.star_eq, (rangeSupport_isStarProjection B).isSelfAdjoint.star_eq]
    using h
omit [CompleteSpace H] in theorem operatorRangeClosure_invariant (B T : H →L[ℂ] H) (h : Commute B T)
    {x : H} (hx : x ∈ operatorRangeClosure B) : T x ∈ operatorRangeClosure B := by
  have hh : B.range.topologicalClosure ≤
      (operatorRangeClosure B).comap T.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨y, rfl⟩
      apply Submodule.le_topologicalClosure
      refine ⟨T y, ?_⟩
      exact congrArg (fun S : H →L[ℂ] H => S y) h.eq
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact hh hx
theorem rangeSupport_commutes (B T : H →L[ℂ] H)
    (h : Commute B T) (hs : Commute B (star T)) : Commute (rangeSupport B) T := by
  exact Generator.starProjection_commutes_of_invariant _ T
    (fun _ hx => operatorRangeClosure_invariant B T h hx)
    (fun _ hx => operatorRangeClosure_invariant B (star T) hs hx)
theorem rangeSupport_mem (P : VonNeumannAlgebra H) (B : H →L[ℂ] H) (hB : B ∈ P) :
    rangeSupport B ∈ P := by
  suffices rangeSupport B ∈ P.commutant.commutant by simpa using this
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T hT
  have h : Commute B T := VonNeumannAlgebra.mem_commutant_iff.mp hT B hB
  have hs : Commute B (star T) := VonNeumannAlgebra.mem_commutant_iff.mp
    (star_mem hT) B hB
  exact (rangeSupport_commutes B T h hs).eq.symm
theorem mul_rangeSupport_eq_zero (B C : H →L[ℂ] H) (h : C * B = 0) :
    C * rangeSupport B = 0 := by
  have hh : operatorRangeClosure B ≤ C.ker := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      exact congrArg (fun S : H →L[ℂ] H => S x) h
    · exact C.isClosed_ker
  ext x
  exact hh ((operatorRangeClosure B).starProjection_apply_mem x)
def upperSpectralCut (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  rangeSupport ((A - t • 1)⁺)
theorem upperSpectralCut_mem (P : VonNeumannAlgebra H) (A : H →L[ℂ] H)
    (hA : A ∈ P) (t : ℝ) : upperSpectralCut A t ∈ P := by
  apply rangeSupport_mem P
  let : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    change IsClosed P.carrier
    rw [← P.centralizer_centralizer']
    exact Set.isClosed_centralizer _
  apply cfcₙ_mem (𝕜' := ℂ) (s := P.toStarSubalgebra) (fun x : ℝ => x⁺)
  apply P.toStarSubalgebra.sub_mem hA
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact P.toStarSubalgebra.smul_mem P.one_mem (t : ℂ)
theorem nonneg_le_norm_smul_support (B p : H →L[ℂ] H)
    (hB : 0 ≤ B) (hp : IsStarProjection p) (hpB : p * B = B) (hBp : B * p = B) :
    B ≤ ‖B‖ • p := by
  simpa only [hp.isSelfAdjoint.star_eq, hpB, hBp, hp.isIdempotentElem.eq] using
    CStarAlgebra.star_left_conjugate_le_norm_smul (a := p) hB.isSelfAdjoint
def binarySpectralCorrection (B : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  r • rangeSupport B⁺ - (r / 2) • 1
theorem norm_sub_binarySpectralCorrection_le (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) {r : ℝ} (hr : 0 ≤ r) (hBr : ‖B‖ ≤ r) :
    ‖B - binarySpectralCorrection B r‖ ≤ r / 2 := by
  let p := rangeSupport B⁺
  have hp : IsStarProjection p := rangeSupport_isStarProjection _
  have hq : IsStarProjection (1 - p) := hp.one_sub
  have hpos : 0 ≤ B⁺ := CFC.posPart_nonneg B
  have hneg : 0 ≤ B⁻ := CFC.negPart_nonneg B
  have hpn : B⁻ * p = 0 := mul_rangeSupport_eq_zero B⁺ B⁻ (CFC.negPart_mul_posPart B)
  have hnp : p * B⁻ = 0 := by
    have h := congrArg star hpn
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hneg.isSelfAdjoint.star_eq,
      star_zero] using h
  have hposBound : B⁺ ≤ r • p :=
    (nonneg_le_norm_smul_support B⁺ p hpos hp
      (rangeSupport_mul _) (mul_rangeSupport _ hpos.isSelfAdjoint)).trans
      (smul_le_smul_of_nonneg_right
        ((CStarAlgebra.norm_posPart_le B).trans hBr) hp.nonneg)
  have hnegBound : B⁻ ≤ r • (1 - p) := by
    apply (nonneg_le_norm_smul_support B⁻ (1 - p) hneg hq
      (by simp only [sub_mul, one_mul, hnp, sub_zero])
      (by simp only [mul_sub, mul_one, hpn, sub_zero])).trans
    exact smul_le_smul_of_nonneg_right
      ((CStarAlgebra.norm_negPart_le B).trans hBr) hq.nonneg
  have hupper : B ≤ r • p := by
    calc
      B = B⁺ - B⁻ := (CFC.posPart_sub_negPart B hB).symm
      _ ≤ B⁺ := sub_le_self _ hneg
      _ ≤ r • p := hposBound
  have hlower : r • p - r • 1 ≤ B := by
    calc
      r • p - r • 1 = -(r • (1 - p)) := by module
      _ ≤ -B⁻ := neg_le_neg hnegBound
      _ ≤ B⁺ - B⁻ := by simpa only [zero_sub] using sub_le_sub_right hpos B⁻
      _ = B := CFC.posPart_sub_negPart B hB
  have hlo : -((r / 2) • (1 : H →L[ℂ] H)) ≤ B - binarySpectralCorrection B r := by
    have h := add_le_add_right (sub_le_sub_right hlower (r • p)) ((r / 2) • 1)
    convert h using 1 <;> dsimp [binarySpectralCorrection, p] <;> module
  have hhi : B - binarySpectralCorrection B r ≤ (r / 2) • (1 : H →L[ℂ] H) := by
    have h := add_le_add_right (sub_le_sub_right hupper (r • p)) ((r / 2) • 1)
    convert h using 1 <;> dsimp [binarySpectralCorrection, p] <;> module
  have hself : IsSelfAdjoint (B - binarySpectralCorrection B r) :=
    hB.sub (((IsSelfAdjoint.all r).smul hp.isSelfAdjoint).sub
      ((IsSelfAdjoint.all (r / 2)).smul (IsSelfAdjoint.one (H →L[ℂ] H))))
  let D := B - binarySpectralCorrection B r
  have hh : D ≤ algebraMap ℝ (H →L[ℂ] H) (r / 2) := by
    rw [Algebra.algebraMap_eq_smul_one]; exact hhi
  have hl : algebraMap ℝ (H →L[ℂ] H) (-(r / 2)) ≤ D := by
    rw [map_neg, Algebra.algebraMap_eq_smul_one]; exact hlo
  rcases subsingleton_or_nontrivial (H →L[ℂ] H) with hs | hn
  · change ‖D‖ ≤ _
    rw [Subsingleton.elim D 0, norm_zero]; positivity
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hself with hx | hx
  · exact (le_algebraMap_iff_spectrum_le (r := r / 2) hself).mp hh _ hx
  · exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum (r := -(r / 2)) hself).mp hl _ hx)
def binarySpectralRadius (A : H →L[ℂ] H) (k : ℕ) : ℝ := ‖A‖ * (1 / 2 : ℝ) ^ k
omit [CompleteSpace H] in theorem binarySpectralRadius_nonneg (A : H →L[ℂ] H) (k : ℕ) :
    0 ≤ binarySpectralRadius A k := by unfold binarySpectralRadius; positivity
omit [CompleteSpace H] in theorem binarySpectralRadius_succ (A : H →L[ℂ] H) (k : ℕ) :
    binarySpectralRadius A (k + 1) = binarySpectralRadius A k / 2 := by
  simp only [binarySpectralRadius, pow_succ]
  ring
def binarySpectralResidual (A : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => A
  | k + 1 => binarySpectralResidual A k -
      binarySpectralCorrection (binarySpectralResidual A k) (binarySpectralRadius A k)
theorem binarySpectralResidual_selfAdjoint (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (k : ℕ) : IsSelfAdjoint (binarySpectralResidual A k) := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    exact ih.sub (((IsSelfAdjoint.all _).smul
      (rangeSupport_isStarProjection _).isSelfAdjoint).sub
      ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one (H →L[ℂ] H))))
theorem binarySpectralResidual_norm_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (k : ℕ) : ‖binarySpectralResidual A k‖ ≤ binarySpectralRadius A k := by
  induction k with
  | zero => simp [binarySpectralResidual, binarySpectralRadius]
  | succ k ih =>
    rw [binarySpectralRadius_succ]
    exact norm_sub_binarySpectralCorrection_le _
      (binarySpectralResidual_selfAdjoint A hA k) (binarySpectralRadius_nonneg A k) ih
theorem real_smul_mem_vonNeumann (P : VonNeumannAlgebra H) (r : ℝ)
    (T : H →L[ℂ] H) (hT : T ∈ P) : r • T ∈ P := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact P.toStarSubalgebra.smul_mem hT (r : ℂ)
theorem positive_rangeSupport_mem (P : VonNeumannAlgebra H)
    (A : H →L[ℂ] H) (hA : A ∈ P) : rangeSupport A⁺ ∈ P := by
  simpa only [upperSpectralCut, zero_smul, sub_zero] using upperSpectralCut_mem P A hA 0
theorem binarySpectralResidual_mem (P : VonNeumannAlgebra H)
    (A : H →L[ℂ] H) (hA : A ∈ P) (k : ℕ) : binarySpectralResidual A k ∈ P := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    exact P.toStarSubalgebra.sub_mem ih (P.toStarSubalgebra.sub_mem
      (real_smul_mem_vonNeumann P _ _ (positive_rangeSupport_mem P _ ih))
      (real_smul_mem_vonNeumann P _ _ P.one_mem))
theorem binarySpectralResidual_eq_sub_sum (A : H →L[ℂ] H) (n : ℕ) :
    binarySpectralResidual A n = A - ∑ k ∈ Finset.range n,
      binarySpectralCorrection (binarySpectralResidual A k) (binarySpectralRadius A k) := by
  induction n with
  | zero => simp [binarySpectralResidual]
  | succ n ih =>
    change binarySpectralResidual A n -
      binarySpectralCorrection (binarySpectralResidual A n) (binarySpectralRadius A n) = _
    rw [Finset.sum_range_succ]
    exact (congrArg (fun T => T -
      binarySpectralCorrection (binarySpectralResidual A n) (binarySpectralRadius A n)) ih).trans
      (by abel)
omit [CompleteSpace H] in theorem sum_binarySpectralRadius_le (A : H →L[ℂ] H) (n : ℕ) :
    ∑ i : Fin n, |binarySpectralRadius A i| ≤ 2 * ‖A‖ := by
  simp_rw [abs_of_nonneg (binarySpectralRadius_nonneg A _)]
  unfold binarySpectralRadius
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖A‖ * (1 / 2 : ℝ) ^ i) n, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (norm_nonneg A)
  simpa only [mul_comm] using h
omit [CompleteSpace H] in theorem binarySpectralRadius_tendsto_zero (A : H →L[ℂ] H) :
    Filter.Tendsto (binarySpectralRadius A) Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun k : ℕ => ‖A‖ * (1 / 2 : ℝ) ^ k) _ _
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul ‖A‖
theorem spectralStep_binary_eq_sum (A : H →L[ℂ] H) (n : ℕ) :
    spectralStep (-(∑ i : Fin n, binarySpectralRadius A i / 2))
      (fun i : Fin n => binarySpectralRadius A i)
      (fun i : Fin n => rangeSupport (binarySpectralResidual A i)⁺) =
      ∑ k ∈ Finset.range n,
        binarySpectralCorrection (binarySpectralResidual A k) (binarySpectralRadius A k) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [spectralStep, binarySpectralCorrection, Finset.sum_sub_distrib,
    RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.ofReal_neg, Complex.ofReal_sum,
    neg_smul, ← Finset.sum_smul]
  module
theorem spectralStepApproximation (P : VonNeumannAlgebra H) : SpectralStepApproximation P := by
  intro A hAP hA δ hδ
  have hself : IsSelfAdjoint A := hA
  obtain ⟨n, hn⟩ := ((binarySpectralRadius_tendsto_zero A).eventually
    (gt_mem_nhds hδ)).exists
  refine ⟨n, -(∑ i : Fin n, binarySpectralRadius A i / 2),
    (fun i : Fin n => binarySpectralRadius A i),
    (fun i : Fin n => rangeSupport (binarySpectralResidual A i)⁺), ?_,
    sum_binarySpectralRadius_le A n, ?_⟩
  · intro i
    exact ⟨positive_rangeSupport_mem P _ (binarySpectralResidual_mem P A hAP i),
      (rangeSupport_isStarProjection _).isSelfAdjoint.star_eq,
      (rangeSupport_isStarProjection _).isIdempotentElem.eq⟩
  · rw [spectralStep_binary_eq_sum, ← binarySpectralResidual_eq_sub_sum]
    exact (binarySpectralResidual_norm_le A hself n).trans hn.le
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/KaplanskyTransform
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMap
open scoped CStarAlgebra
variable {B : Type*} [CStarAlgebra B]
def kaplanskyReciprocal (A : B) : B :=
  cfc (fun t : ℝ => (1 + t ^ 2)⁻¹) A
def kaplanskyTransform (A : B) : B :=
  (2 : ℝ) • (A * kaplanskyReciprocal A)
private theorem reciprocal_continuous : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) := by
  apply Continuous.inv₀
  · fun_prop
  · intro t
    positivity
theorem kaplanskyReciprocal_norm_le (A : B) :
    ‖kaplanskyReciprocal A‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  have ht : 0 < 1 + t ^ 2 := by positivity
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
theorem kaplanskyReciprocal_mul_norm_le (A : B) (hA : IsSelfAdjoint A) :
    ‖A * kaplanskyReciprocal A‖ ≤ 1 / 2 := by
  have hf := reciprocal_continuous.continuousOn (s := spectrum ℝ A)
  change ‖A * cfc (fun t : ℝ => (1 + t ^ 2)⁻¹) A‖ ≤ _
  conv_lhs => arg 1; arg 1; rw [← cfc_id' ℝ A hA]
  rw [← cfc_mul (fun t : ℝ => t) (fun t : ℝ => (1 + t ^ 2)⁻¹) A continuousOn_id hf]
  apply norm_cfc_le (by norm_num)
  intro t _
  have ht : 0 < 1 + t ^ 2 := by positivity
  have habs : |t| ≤ (1 + t ^ 2) / 2 := by
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht]
  change |t| / (1 + t ^ 2) ≤ 1 / 2
  apply (div_le_iff₀ ht).mpr
  linarith
theorem kaplanskyTransform_norm_le (A : B) (hA : IsSelfAdjoint A) :
    ‖kaplanskyTransform A‖ ≤ 1 := by
  rw [kaplanskyTransform, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [kaplanskyReciprocal_mul_norm_le A hA]
theorem kaplanskyReciprocal_right_inverse (A : B) (hA : IsSelfAdjoint A) :
    kaplanskyReciprocal A * (1 + A ^ 2) = 1 := by
  have hf := reciprocal_continuous.continuousOn (s := spectrum ℝ A)
  have hg : ContinuousOn (fun t : ℝ => 1 + t ^ 2) (spectrum ℝ A) := by fun_prop
  have he : cfc (fun t : ℝ => 1 + t ^ 2) A = 1 + A ^ 2 := by
    rw [cfc_add A (fun _ : ℝ => 1) (fun t : ℝ => t ^ 2) continuousOn_const (by fun_prop),
      cfc_const_one ℝ A hA, cfc_pow (fun t : ℝ => t) 2 A continuousOn_id hA, cfc_id' ℝ A hA]
  rw [kaplanskyReciprocal, ← he, ← cfc_mul _ _ A hf hg]
  have hone : (fun t : ℝ => (1 + t ^ 2)⁻¹ * (1 + t ^ 2)) = fun _ => 1 := by
    funext t
    exact inv_mul_cancel₀ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  rw [hone, cfc_const_one ℝ A hA]
theorem kaplanskyReciprocal_commute (A : B) :
    Commute (kaplanskyReciprocal A) A :=
  (Commute.refl A).cfc_real _
theorem kaplanskyReciprocal_left_inverse (A : B) (hA : IsSelfAdjoint A) :
    (1 + A ^ 2) * kaplanskyReciprocal A = 1 := by
  calc
    (1 + A ^ 2) * kaplanskyReciprocal A = kaplanskyReciprocal A * (1 + A ^ 2) := by
      calc
        _ = kaplanskyReciprocal A + A ^ 2 * kaplanskyReciprocal A := by noncomm_ring
        _ = kaplanskyReciprocal A + kaplanskyReciprocal A * A ^ 2 := by
          rw [((kaplanskyReciprocal_commute A).symm.pow_left 2).eq]
        _ = _ := by noncomm_ring
    _ = 1 := kaplanskyReciprocal_right_inverse A hA
theorem kaplanskyReciprocal_difference (A D : B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint D) :
    A * kaplanskyReciprocal A - D * kaplanskyReciprocal D =
      kaplanskyReciprocal A *
        ((A - D) - A * (A - D) * D) * kaplanskyReciprocal D := by
  let G := kaplanskyReciprocal A
  let F := kaplanskyReciprocal D
  have hG : G * (1 + A ^ 2) = 1 := kaplanskyReciprocal_right_inverse A hA
  have hF : (1 + D ^ 2) * F = 1 := kaplanskyReciprocal_left_inverse D hB
  have hGA : G * A = A * G := (kaplanskyReciprocal_commute A).eq
  change A * G - D * F = G * ((A - D) - A * (A - D) * D) * F
  calc
    A * G - D * F = (G * A) * ((1 + D ^ 2) * F) -
        (G * (1 + A ^ 2)) * (D * F) := by rw [hF, hG, mul_one, one_mul, hGA]
    _ = G * ((A - D) - A * (A - D) * D) * F := by noncomm_ring
def kaplanskyFunction (t : ℝ) : ℝ := 2 * (t * (1 + t ^ 2)⁻¹)
private theorem kaplanskyFunction_continuous : Continuous kaplanskyFunction := by
  exact continuous_const.mul (continuous_id.mul reciprocal_continuous)
theorem kaplanskyTransform_eq_cfc (A : B) (hA : IsSelfAdjoint A) :
    kaplanskyTransform A = cfc kaplanskyFunction A := by
  change kaplanskyTransform A = cfc (fun t : ℝ => 2 * (t * (1 + t ^ 2)⁻¹)) A
  rw [cfc_const_mul (2 : ℝ) (fun t : ℝ => t * (1 + t ^ 2)⁻¹) A
    (continuous_id.mul reciprocal_continuous).continuousOn,
    cfc_mul (fun t : ℝ => t) (fun t : ℝ => (1 + t ^ 2)⁻¹) A
      continuousOn_id reciprocal_continuous.continuousOn,
    cfc_id' ℝ A hA]
  rfl
private def kaplanskyInverseFunction (t : ℝ) : ℝ :=
  t / (1 + Real.sqrt (1 - t ^ 2))
private theorem kaplanskyInverseFunction_continuous :
    Continuous kaplanskyInverseFunction := by
  apply Continuous.div continuous_id
  · fun_prop
  · intro t
    positivity
private theorem kaplanskyFunction_inverse (t : ℝ) (ht : |t| ≤ 1) :
    kaplanskyFunction (kaplanskyInverseFunction t) = t := by
  have hts := abs_le.mp ht
  have hs : 0 ≤ 1 - t ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 1 + t)]
  have he := Real.sq_sqrt hs
  have hp : 0 < 1 + Real.sqrt (1 - t ^ 2) := by positivity
  have hq : 0 < 1 + (t / (1 + Real.sqrt (1 - t ^ 2))) ^ 2 := by positivity
  unfold kaplanskyFunction kaplanskyInverseFunction
  field_simp
  nlinarith
def kaplanskyPreimage (T : B) : B := cfc kaplanskyInverseFunction T
theorem kaplanskyPreimage_selfAdjoint (T : B) : IsSelfAdjoint (kaplanskyPreimage T) :=
  cfc_predicate _ T
theorem kaplanskyPreimage_mem (S : StarSubalgebra ℂ B) (hS : IsClosed (S : Set B))
    (T : B) (hT : T ∈ S) : kaplanskyPreimage T ∈ S := by
  let := hS
  exact cfc_mem (𝕜' := ℂ) (s := S) kaplanskyInverseFunction hT
theorem kaplanskyTransform_preimage (T : B) (hT : IsSelfAdjoint T)
    (hn : ‖T‖ ≤ 1) : kaplanskyTransform (kaplanskyPreimage T) = T := by
  let D := kaplanskyPreimage T
  have hD : IsSelfAdjoint D := kaplanskyPreimage_selfAdjoint T
  change kaplanskyTransform D = T
  rw [kaplanskyTransform_eq_cfc D hD]
  change cfc kaplanskyFunction (cfc kaplanskyInverseFunction T) = T
  rw [← cfc_comp _ _ T hT kaplanskyFunction_continuous.continuousOn
    kaplanskyInverseFunction_continuous.continuousOn]
  calc
    cfc (kaplanskyFunction ∘ kaplanskyInverseFunction) T = cfc id T := by
      apply cfc_congr
      intro t ht
      apply kaplanskyFunction_inverse
      by_cases hnt : Nontrivial B
      · let : Nontrivial B := hnt
        exact (show |t| ≤ ‖T‖ from spectrum.norm_le_norm_of_mem ht).trans hn
      · let : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
        have he : spectrum ℝ T = ∅ := spectrum.of_subsingleton T
        exact False.elim ((Set.notMem_empty t) (he ▸ ht))
    _ = T := cfc_id' ℝ T hT
theorem map_kaplanskyTransform {C : Type*} [CStarAlgebra C]
    (σ : B →⋆ₐ[ℂ] C) (A : B) (hA : IsSelfAdjoint A) :
    σ (kaplanskyTransform A) = kaplanskyTransform (σ A) := by
  rw [kaplanskyTransform_eq_cfc A hA,
    σ.map_cfc kaplanskyFunction A kaplanskyFunction_continuous.continuousOn,
    kaplanskyTransform_eq_cfc (σ A) (hA.map σ)]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem kaplanskyReciprocal_difference_apply_le (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (x : H) :
    ‖(A * kaplanskyReciprocal A - B * kaplanskyReciprocal B) x‖ ≤
      ‖(A - B) (kaplanskyReciprocal B x)‖ +
        (1 / 2) * ‖(A - B) (B (kaplanskyReciprocal B x))‖ := by
  rw [kaplanskyReciprocal_difference A B hA hB]
  have he : (kaplanskyReciprocal A *
      ((A - B) - A * (A - B) * B) * kaplanskyReciprocal B) x =
      kaplanskyReciprocal A ((A - B) (kaplanskyReciprocal B x)) -
        (kaplanskyReciprocal A * A) ((A - B) (B (kaplanskyReciprocal B x))) := by
    simp only [mul_apply_eq_comp, sub_apply, map_sub]
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (le_opNorm _ _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (kaplanskyReciprocal_norm_le A) (norm_nonneg _))
  · exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [(kaplanskyReciprocal_commute A).eq] using
        kaplanskyReciprocal_mul_norm_le A hA) (norm_nonneg _))
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SelfAdjointStrongDensity
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter ContinuousLinearMap
open scoped Topology BigOperators
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]
private def symmetrize (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 2 : ℝ) • (A + star A)
private theorem symmetrize_selfAdjoint (A : H →L[ℂ] H) :
    IsSelfAdjoint (symmetrize A) := (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (IsSelfAdjoint.add_star_self A)
private def realTupleOrbitMap (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (x : Generator.FiniteHilbert ι H) : S →ₗ[ℝ] Generator.FiniteHilbert ι H where
  toFun a := Generator.diagonalOperator (symmetrize a.val) x
  map_add' a b := by
    apply PiLp.ext
    intro i
    change (1 / 2 : ℝ) • (((a : H →L[ℂ] H) + b + star ((a : H →L[ℂ] H) + b)) (x i)) = _
    simp only [star_add, add_apply, smul_apply, PiLp.add_apply,
      Generator.diagonalOperator_apply, symmetrize]
    module
  map_smul' c a := by
    apply PiLp.ext
    intro i
    change (1 / 2 : ℝ) • (((c • (a : H →L[ℂ] H)) + star (c • (a : H →L[ℂ] H))) (x i)) =
      c • ((1 / 2 : ℝ) • (((a : H →L[ℂ] H) + star (a : H →L[ℂ] H)) (x i)))
    simp only [star_smul, star_trivial, smul_apply, add_apply]
    module
theorem selfAdjoint_bicommutant_tuple_mem_closure
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hTs : IsSelfAdjoint T) (x : Generator.FiniteHilbert ι H) :
    Generator.diagonalOperator T x ∈ (realTupleOrbitMap S x).range.topologicalClosure := by
  classical
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  obtain ⟨a, ha⟩ := Generator.bicommutant_exists_strong_net S T hT
  have hlim (i : ι) : Tendsto
      (fun d => inner ℝ (symmetrize (a d).val (x i)) (y i)) atTop
      (𝓝 (inner ℝ (T (x i)) (y i))) := by
    have h₁ := (ha (x i)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := y i))
    have h₂ := (tendsto_const_nhds (x := x i)).inner (𝕜 := ℝ) (ha (y i))
    have hadj (A : H →L[ℂ] H) :
        inner ℝ (star A (x i)) (y i) = inner ℝ (x i) (A (y i)) := by
      simp only [real_inner_eq_re_inner (𝕜 := ℂ), star_eq_adjoint,
        adjoint_inner_left]
    have htadj : inner ℝ (x i) (T (y i)) = inner ℝ (T (x i)) (y i) := by
      rw [← hadj, hTs.star_eq]
    have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h₁.add h₂)
    convert hlim using 1
    · funext d
      simp only [symmetrize, smul_apply, add_apply, real_inner_smul_left,
        inner_add_left, hadj]
    · congr 1
      rw [htadj]
      ring
  have hsum : Tendsto
      (fun d : Finset H × ℕ => ∑ i, inner ℝ (symmetrize (a d).val (x i)) (y i))
      atTop (𝓝 (∑ i, inner ℝ (T (x i)) (y i))) :=
    tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  have hz (d : Finset H × ℕ) :
      (∑ i, inner ℝ (symmetrize (a d).val (x i)) (y i)) = 0 := by
    have hh := (Submodule.mem_orthogonal _ _).mp hy _
      (show realTupleOrbitMap S x (a d) ∈ (realTupleOrbitMap S x).range from ⟨a d, rfl⟩)
    simpa only [PiLp.inner_apply, realTupleOrbitMap, LinearMap.coe_mk,
      AddHom.coe_mk, Generator.diagonalOperator_apply] using hh
  have heq : (∑ i, inner ℝ (T (x i)) (y i)) = 0 :=
    tendsto_nhds_unique hsum (by simpa only [hz] using tendsto_const_nhds)
  rw [real_inner_comm, PiLp.inner_apply]
  simpa only [Generator.diagonalOperator_apply] using heq
theorem selfAdjoint_bicommutant_finite_approximation
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hTs : IsSelfAdjoint T) (s : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : S, IsSelfAdjoint a.val ∧ ∀ x ∈ s, ‖T x - a.val x‖ < ε := by
  classical
  let x : Generator.FiniteHilbert s H := WithLp.toLp 2 (fun i : s => i.val)
  have h := selfAdjoint_bicommutant_tuple_mem_closure S T hT hTs x
  obtain ⟨z, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨⟨symmetrize a.val, S.smul_mem (S.add_mem a.property
    (S.star_mem' a.property)) _⟩, symmetrize_selfAdjoint _, ?_⟩
  intro y hy
  have hb := PiLp.norm_apply_le
    (Generator.diagonalOperator T x - realTupleOrbitMap S x a) (⟨y, hy⟩ : s)
  exact hb.trans_lt (by simpa only [dist_eq_norm] using ha)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/KaplanskySelfAdjoint
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMap
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem lift_selfAdjoint_range (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (b : σ.range) (hb : IsSelfAdjoint b.val) :
    ∃ a : A, IsSelfAdjoint a ∧ σ a = b.val := by
  obtain ⟨c, hc⟩ := b.property
  change σ c = b.val at hc
  refine ⟨(1 / 2 : ℝ) • (c + star c),
    (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (IsSelfAdjoint.add_star_self c), ?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add, map_star, hc, hb.star_eq]
  norm_num only [map_div₀, map_one]
  module
theorem selfAdjoint_kaplansky_approximation
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ representationVonNeumannAlgebra σ) (hTs : IsSelfAdjoint T)
    (hTn : ‖T‖ ≤ 1) (s : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ ∀ x ∈ s, ‖σ a x - T x‖ < ε := by
  classical
  let P := representationVonNeumannAlgebra σ
  let D := kaplanskyPreimage T
  have hD : IsSelfAdjoint D := kaplanskyPreimage_selfAdjoint T
  have hDP : D ∈ P := by
    apply kaplanskyPreimage_mem P.toStarSubalgebra _ T hT
    change IsClosed P.carrier
    rw [← P.centralizer_centralizer']
    exact Set.isClosed_centralizer _
  have hDb : D ∈ Set.centralizer (Set.centralizer (σ.range : Set (H →L[ℂ] H))) := by
    simpa only [P, ← SetLike.mem_coe, coe_representationVonNeumannAlgebra] using hDP
  let s' : Finset H := s.image (fun x => kaplanskyReciprocal D x) ∪
    s.image (fun x => D (kaplanskyReciprocal D x))
  obtain ⟨b, hb, happrox⟩ := selfAdjoint_bicommutant_finite_approximation
    σ.range D hDb hD s' (ε / 4) (by positivity)
  obtain ⟨a, ha, hab⟩ := lift_selfAdjoint_range σ b hb
  refine ⟨kaplanskyTransform a, ?_, kaplanskyTransform_norm_le a ha, ?_⟩
  · rw [kaplanskyTransform_eq_cfc a ha]
    exact cfc_predicate _ a
  · intro x hx
    have h₁ : ‖(b.val - D) (kaplanskyReciprocal D x)‖ < ε / 4 := by
      simpa only [sub_apply, norm_sub_rev] using
        happrox _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have h₂ : ‖(b.val - D) (D (kaplanskyReciprocal D x))‖ < ε / 4 := by
      simpa only [sub_apply, norm_sub_rev] using
        happrox _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    rw [map_kaplanskyTransform σ a ha, hab, ← kaplanskyTransform_preimage T hTs hTn]
    have he : kaplanskyTransform b.val x - kaplanskyTransform D x =
        (2 : ℝ) • ((b.val * kaplanskyReciprocal b.val - D * kaplanskyReciprocal D) x) := by
      simp only [kaplanskyTransform, smul_apply, sub_apply, smul_sub]
    rw [he, norm_smul]
    have hbound := kaplanskyReciprocal_difference_apply_le b.val D hb hD x
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/KaplanskyGeneral
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMap HochschildMatrixDilation
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def kaplanskyOffDiagonal (T : H →L[ℂ] H) : HilbertCopies H 2 →L[ℂ] HilbertCopies H 2 :=
  representedMatrix (StarAlgHom.id ℂ (H →L[ℂ] H)) (offdiag T (star T))
set_option maxHeartbeats 1500000 in
theorem kaplansky_contraction_of_offDiagonal_mem
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (hmem : kaplanskyOffDiagonal T ∈
      representationVonNeumannAlgebra (representedMatrixHom σ 2))
    (s : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ 1 ∧ ∀ x ∈ s, ‖σ a x - T x‖ < ε := by
  classical
  have hsa : IsSelfAdjoint (kaplanskyOffDiagonal T) :=
    (offdiag_selfAdjoint T).map (representedMatrixHom (StarAlgHom.id ℂ (H →L[ℂ] H)) 2)
  have hnorm : ‖kaplanskyOffDiagonal T‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le
      (representedMatrixHom (StarAlgHom.id ℂ (H →L[ℂ] H)) 2) _).trans
        (offdiag_norm_le_one T hT)
  let s' : Finset (HilbertCopies H 2) := s.image (PiLp.single 2 (1 : Fin 2))
  obtain ⟨X, -, hX, happrox⟩ := selfAdjoint_kaplansky_approximation
    (representedMatrixHom σ 2) (kaplanskyOffDiagonal T) hmem hsa hnorm s' ε hε
  refine ⟨X 0 1, CStarMatrix.norm_entry_le_norm.trans hX, ?_⟩
  intro x hx
  have happ := happrox (PiLp.single 2 (1 : Fin 2) x)
    (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hcoordinate := PiLp.norm_apply_le
    (representedMatrixHom σ 2 X (PiLp.single 2 (1 : Fin 2) x) -
      kaplanskyOffDiagonal T (PiLp.single 2 (1 : Fin 2) x)) (0 : Fin 2)
  have he : (representedMatrixHom σ 2 X (PiLp.single 2 (1 : Fin 2) x) -
      kaplanskyOffDiagonal T (PiLp.single 2 (1 : Fin 2) x)) 0 = σ (X 0 1) x - T x := by
    let M₁ : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H) := Matrix.of (fun i j => σ (X i j))
    let M₂ : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
      Matrix.of (fun i j => (StarAlgHom.id ℂ (H →L[ℂ] H)) (offdiag T (star T) i j))
    change (matrixEntryCompression 0 1 (matrixOperator M₁)) x -
      (matrixEntryCompression 0 1 (matrixOperator M₂)) x = _
    rw [matrixEntryCompression_matrixOperator M₁, matrixEntryCompression_matrixOperator M₂]
    rfl
  rw [he] at hcoordinate
  exact hcoordinate.trans_lt happ
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Tracial/MatrixVonNeumannRange
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped ComplexOrder Pointwise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def matrixOfOperator {n : ℕ} (T : HilbertCopies H n →L[ℂ] HilbertCopies H n) :
    Matrix (Fin n) (Fin n) (H →L[ℂ] H) :=
  Matrix.of (fun i j => matrixEntryCompression i j T)
omit [CompleteSpace H] in @[simp] theorem matrixOfOperator_apply {n : ℕ}
    (T : HilbertCopies H n →L[ℂ] HilbertCopies H n) (i j : Fin n) :
    matrixOfOperator T i j = matrixEntryCompression i j T := rfl
omit [CompleteSpace H] in theorem matrixOperator_entryCompressions {n : ℕ}
    (T : HilbertCopies H n →L[ℂ] HilbertCopies H n) :
    matrixOperator (matrixOfOperator T) = T := by
  have hdecompose (x : HilbertCopies H n) :
      (∑ j : Fin n, PiLp.single 2 j (x j)) = x := by
    ext i
    simp
  ext x i
  change (matrixOperator (matrixOfOperator T) x) i = (T x) i
  rw [matrixOperator_apply]
  change (∑ j : Fin n, T (PiLp.single 2 j (x j)) i) = T x i
  have ht := congrArg ((PiLp.proj 2 (fun _ : Fin n => H) i).comp T) (hdecompose x)
  simpa only [map_sum, ContinuousLinearMap.comp_apply, PiLp.proj_apply] using ht
omit [CompleteSpace H] in theorem amplify_single {n : ℕ} (T : H →L[ℂ] H) (j : Fin n) (x : H) :
    amplify T n (PiLp.single 2 j x) = PiLp.single 2 j (T x) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp only [amplify_apply, PiLp.single_eq_same]
  · simp only [amplify_apply, PiLp.single_apply, if_neg hij, map_zero]
omit [CompleteSpace H] in theorem amplify_commutes_iff_entries {n : ℕ} (A : H →L[ℂ] H)
    (T : HilbertCopies H n →L[ℂ] HilbertCopies H n) :
    amplify A n * T = T * amplify A n ↔
      ∀ i j, A * matrixEntryCompression i j T = matrixEntryCompression i j T * A := by
  constructor
  · intro h i j
    apply ContinuousLinearMap.ext
    intro x
    have hi := congrArg (fun S : HilbertCopies H n →L[ℂ] HilbertCopies H n =>
      S (PiLp.single 2 j x) i) h
    simpa only [mul_apply_eq_comp, amplify_apply, amplify_single,
      matrixEntryCompression_apply] using hi
  · intro h
    conv_lhs => rw [← matrixOperator_entryCompressions T]
    conv_rhs => rw [← matrixOperator_entryCompressions T]
    apply ContinuousLinearMap.ext
    intro x
    ext i
    change A ((matrixOperator (matrixOfOperator T) x) i) =
      (matrixOperator (matrixOfOperator T) (amplify A n x)) i
    simp only [matrixOperator_apply, matrixOfOperator_apply, map_sum, amplify_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun S : H →L[ℂ] H => S (x j)) (h i j)
def amplifiedCommutantSet (P : VonNeumannAlgebra H) (n : ℕ) :
    Set (HilbertCopies H n →L[ℂ] HilbertCopies H n) :=
  (fun T => amplify T n) '' (P.commutant : Set (H →L[ℂ] H))
def matrixVonNeumann (P : VonNeumannAlgebra H) (n : ℕ) :
    VonNeumannAlgebra (HilbertCopies H n) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (amplifiedCommutantSet P n)
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      (Set.centralizer (amplifiedCommutantSet P n ∪ star (amplifiedCommutantSet P n)))) = _
    exact Set.centralizer_centralizer_centralizer _
theorem mem_matrixVonNeumann_iff_commutes (P : VonNeumannAlgebra H) {n : ℕ}
    (T : HilbertCopies H n →L[ℂ] HilbertCopies H n) :
    T ∈ matrixVonNeumann P n ↔ ∀ A ∈ P.commutant, amplify A n * T = T * amplify A n := by
  change T ∈ StarSubalgebra.centralizer ℂ (amplifiedCommutantSet P n) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h A hA
    exact (h (amplify A n) ⟨A, hA, rfl⟩).1
  · intro h B hB
    obtain ⟨A, hA, rfl⟩ := hB
    refine ⟨h A hA, ?_⟩
    simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_amplify] using h (star A) (star_mem hA)
theorem mem_matrixVonNeumann_iff_entries (P : VonNeumannAlgebra H) {n : ℕ}
    (T : HilbertCopies H n →L[ℂ] HilbertCopies H n) :
    T ∈ matrixVonNeumann P n ↔ ∀ i j, matrixEntryCompression i j T ∈ P := by
  rw [mem_matrixVonNeumann_iff_commutes]
  simp only [amplify_commutes_iff_entries]
  constructor
  · intro h i j
    rw [← P.commutant_commutant]
    exact VonNeumannAlgebra.mem_commutant_iff.mpr (fun A hA => h A hA i j)
  · intro h A hA i j
    exact VonNeumannAlgebra.mem_commutant_iff.mp
      (show matrixEntryCompression i j T ∈ P.commutant.commutant by
        rw [P.commutant_commutant]
        exact h i j) A hA
theorem matrixOperator_mem_matrixVonNeumann_iff (P : VonNeumannAlgebra H) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    matrixOperator X ∈ matrixVonNeumann P n ↔ ∀ i j, X i j ∈ P := by
  rw [mem_matrixVonNeumann_iff_entries]
  simp only [matrixEntryCompression_matrixOperator]
section Represented
variable {A : Type*} [CStarAlgebra A]
theorem representedMatrixHom_single_one (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    {n : ℕ} (i j : Fin n) :
    representedMatrixHom σ n (CStarMatrix.ofMatrix (Matrix.single i j (1 : A))) =
      copyMatrixUnit i j := by
  ext x k
  change (matrixOperator (Matrix.of (fun k l => σ ((CStarMatrix.ofMatrix
    (Matrix.single i j (1 : A))) k l))) x) k = (PiLp.single 2 i (x j) : HilbertCopies H n) k
  rw [matrixOperator_apply]
  by_cases hki : k = i
  · subst k
    rw [Finset.sum_eq_single j]
    · simp [Matrix.single_apply]
    · intro l _ hlj
      simp [Matrix.single_apply, Ne.symm hlj]
    · simp
  · simp [Matrix.single_apply, hki, Ne.symm hki, apply_ite]
theorem representedMatrixHom_diagonal (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (n : ℕ) (a : A) :
    representedMatrixHom σ n (CStarMatrix.ofMatrix (Matrix.diagonal (fun _ : Fin n => a))) =
      amplify (σ a) n := by
  ext x i
  change (matrixOperator (Matrix.of (fun k l => σ ((CStarMatrix.ofMatrix
    (Matrix.diagonal (fun _ : Fin n => a))) k l))) x) i = (σ a) (x i)
  rw [matrixOperator_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply, Ne.symm hji]
  · simp
theorem matrixRange_commutant_is_diagonal
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} [NeZero n]
    (T : HilbertCopies H n →L[ℂ] HilbertCopies H n)
    (hT : T ∈ Set.centralizer ((representedMatrixHom σ n).range :
      Set (HilbertCopies H n →L[ℂ] HilbertCopies H n))) :
    ∃ B : H →L[ℂ] H, T = amplify B n ∧
      B ∈ Set.centralizer (σ.range : Set (H →L[ℂ] H)) := by
  let i : Fin n := 0
  let B := copyCorner i T
  have hTi (j : Fin n) : T.comp (copyMatrixUnit i j) = (copyMatrixUnit i j).comp T := by
    have h := hT
      (representedMatrixHom σ n (CStarMatrix.ofMatrix (Matrix.single i j (1 : A))))
      ⟨_, rfl⟩
    rw [representedMatrixHom_single_one] at h
    exact h.symm
  have hdiag : T = amplify B n := eq_mapCopies_of_matrixUnit_intertwining i T hTi
  refine ⟨B, hdiag, ?_⟩
  rintro C ⟨a, rfl⟩
  have h := hT
    (representedMatrixHom σ n (CStarMatrix.ofMatrix (Matrix.diagonal (fun _ : Fin n => a))))
    ⟨_, rfl⟩
  rw [representedMatrixHom_diagonal] at h
  exact (amplify_commutes_iff_entries (σ a) T).mp h i i
theorem amplify_mem_matrixRange_commutant
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) (B : H →L[ℂ] H)
    (hB : B ∈ Set.centralizer (σ.range : Set (H →L[ℂ] H))) :
    amplify B n ∈ Set.centralizer ((representedMatrixHom σ n).range :
      Set (HilbertCopies H n →L[ℂ] HilbertCopies H n)) := by
  rintro T ⟨X, rfl⟩
  apply Eq.symm
  apply (amplify_commutes_iff_entries B (representedMatrixHom σ n X)).mpr
  intro i j
  have he : matrixEntryCompression i j (representedMatrixHom σ n X) = σ (X i j) :=
    matrixEntryCompression_matrixOperator (Matrix.of (fun k l => σ (X k l))) i j
  rw [he]
  exact (hB (σ (X i j)) ⟨_, rfl⟩).symm
theorem mem_representation_commutant_iff (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (B : H →L[ℂ] H) :
    B ∈ (representationVonNeumannAlgebra σ).commutant ↔
      B ∈ Set.centralizer (σ.range : Set (H →L[ℂ] H)) := by
  change B ∈ (starSubalgebraCommutant σ.range).commutant.commutant ↔ _
  rw [VonNeumannAlgebra.commutant_commutant]
  rw [← SetLike.mem_coe, coe_starSubalgebraCommutant]
variable [PartialOrder A] [StarOrderedRing A]
theorem representationVonNeumannAlgebra_matrix (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (n : ℕ) [NeZero n] :
    representationVonNeumannAlgebra (representedMatrixHom σ n) =
      matrixVonNeumann (representationVonNeumannAlgebra σ) n := by
  apply VonNeumannAlgebra.ext
  intro T
  rw [← SetLike.mem_coe, coe_representationVonNeumannAlgebra]
  constructor
  · intro hT
    apply (mem_matrixVonNeumann_iff_commutes _ T).mpr
    intro B hB
    exact hT (amplify B n) (amplify_mem_matrixRange_commutant σ n B
      ((mem_representation_commutant_iff σ B).mp hB))
  · intro hT S hS
    obtain ⟨B, rfl, hB⟩ := matrixRange_commutant_is_diagonal σ S hS
    exact (mem_matrixVonNeumann_iff_commutes _ T).mp hT B
      ((mem_representation_commutant_iff σ B).mpr hB)
theorem matrixOperator_mem_representationVonNeumannAlgebra_iff
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    matrixOperator X ∈ representationVonNeumannAlgebra (representedMatrixHom σ n) ↔
      ∀ i j, X i j ∈ representationVonNeumannAlgebra σ := by
  rw [representationVonNeumannAlgebra_matrix, matrixOperator_mem_matrixVonNeumann_iff]
end Represented
section Concrete
variable (P : VonNeumannAlgebra H)
end Concrete
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ScalarKaplansky
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def TwoVectorKaplanskyInput (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : VonNeumannAlgebra H) : Prop :=
  ∀ b ∈ P, ∀ x y : H, ∀ ε : ℝ, 0 < ε → ∃ a : A,
    ‖a‖ ≤ ‖b‖ + ε ∧ ‖σ a x - b x‖ ≤ ε ∧ ‖σ a y - b y‖ ≤ ε
theorem scalarKaplanskyClosure_of_twoVector
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : VonNeumannAlgebra H)
    (kaplansky : TwoVectorKaplanskyInput σ P) : ScalarKaplanskyClosure σ P := by
  intro V d hd hV
  apply (scalarCommutatorNorm_le_iff P V hd).mpr
  intro b hb
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd (norm_nonneg b))
  intro x
  apply le_of_forall_pos_le_add
  intro η hη
  let K := ‖V‖ + 1 + d * ‖x‖
  have hK : 0 < K := by dsimp [K]; positivity
  let ε := η / K
  have hε : 0 < ε := div_pos hη hK
  obtain ⟨a, ha, hx, hVx⟩ := kaplansky b hb x (V x) ε hε
  have herr : ‖commutator V b x - commutator V (σ a) x‖ ≤ ‖V‖ * ε + ε := by
    have heq : commutator V b x - commutator V (σ a) x =
        V (b x - σ a x) - (b (V x) - σ a (V x)) := by
      simp only [commutator, sub_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖V (b x - σ a x)‖ + ‖b (V x) - σ a (V x)‖ := norm_sub_le _ _
      _ ≤ ‖V‖ * ‖b x - σ a x‖ + ‖b (V x) - σ a (V x)‖ :=
        add_le_add (V.le_opNorm _) le_rfl
      _ ≤ ‖V‖ * ε + ε := by
        rw [norm_sub_rev (b x), norm_sub_rev (b (V x))]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg V)) hVx
  have hmain : ‖commutator V (σ a) x‖ ≤ d * (‖b‖ + ε) * ‖x‖ := by
    calc
      _ ≤ ‖commutator V (σ a)‖ * ‖x‖ := (commutator V (σ a)).le_opNorm x
      _ ≤ (d * ‖a‖) * ‖x‖ := mul_le_mul_of_nonneg_right (hV a) (norm_nonneg x)
      _ ≤ d * (‖b‖ + ε) * ‖x‖ := by gcongr
  calc
    ‖commutator V b x‖ ≤ ‖commutator V (σ a) x‖ +
        ‖commutator V b x - commutator V (σ a) x‖ := by
      simpa only [add_sub_cancel] using norm_add_le
        (commutator V (σ a) x) (commutator V b x - commutator V (σ a) x)
    _ ≤ d * (‖b‖ + ε) * ‖x‖ + (‖V‖ * ε + ε) := add_le_add hmain herr
    _ = d * ‖b‖ * ‖x‖ + η := by
      have hcancel : ε * K = η := div_mul_cancel₀ η (ne_of_gt hK)
      dsimp [K] at hcancel
      nlinarith
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/KaplanskyDischarge
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMap HochschildMatrixDilation
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
section Ordered
variable [PartialOrder A] [StarOrderedRing A]
theorem kaplanskyOffDiagonal_mem (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ) :
    kaplanskyOffDiagonal T ∈ representationVonNeumannAlgebra (representedMatrixHom σ 2) := by
  let M : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
    Matrix.of (fun i j => (StarAlgHom.id ℂ (H →L[ℂ] H)) (offdiag T (star T) i j))
  change matrixOperator M ∈ _
  apply (matrixOperator_mem_representationVonNeumannAlgebra_iff σ M).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact (representationVonNeumannAlgebra σ).zero_mem
  · exact hT
  · exact star_mem hT
  · exact (representationVonNeumannAlgebra σ).zero_mem
theorem kaplansky_contraction_approximation (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ) (hn : ‖T‖ ≤ 1)
    (s : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ 1 ∧ ∀ x ∈ s, ‖σ a x - T x‖ < ε :=
  kaplansky_contraction_of_offDiagonal_mem σ T hn (kaplanskyOffDiagonal_mem σ T hT) s ε hε
theorem kaplansky_finite_approximation (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ)
    (s : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧ ∀ x ∈ s, ‖σ a x - T x‖ < ε := by
  by_cases hzero : T = 0
  · subst T
    refine ⟨0, by simp, ?_⟩
    intro x _
    simpa using hε
  let d : ℝ := ‖T‖
  have hd : 0 < d := norm_pos_iff.mpr hzero
  let D : H →L[ℂ] H := d⁻¹ • T
  have hD : D ∈ representationVonNeumannAlgebra σ := by
    change d⁻¹ • T ∈ _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (representationVonNeumannAlgebra σ).toStarSubalgebra.smul_mem hT _
  have hDn : ‖D‖ ≤ 1 := by
    rw [show D = d⁻¹ • T from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd]
    change d⁻¹ * d ≤ 1
    rw [inv_mul_cancel₀ (ne_of_gt hd)]
  obtain ⟨a, ha, happrox⟩ := kaplansky_contraction_approximation σ D hD hDn s
    (ε / d) (div_pos hε hd)
  refine ⟨d • a, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left ha hd.le).trans_eq (mul_one d)
  · intro x hx
    have hscale : σ (d • a) = d • σ a := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
      rfl
    have hrecover : d • D = T := by
      dsimp [D]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hd), one_smul]
    have hTx : T x = d • D x := congrArg (fun R : H →L[ℂ] H => R x) hrecover.symm
    rw [hscale, smul_apply, hTx, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]
    calc
      d * ‖σ a x - D x‖ < d * (ε / d) := mul_lt_mul_of_pos_left (happrox x hx) hd
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hd)
end Ordered
theorem twoVectorKaplanskyInput (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    TwoVectorKaplanskyInput σ (representationVonNeumannAlgebra σ) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  classical
  intro T hT x y ε hε
  obtain ⟨a, ha, happrox⟩ := kaplansky_finite_approximation σ T hT {x, y} ε hε
  exact ⟨a, ha.trans (le_add_of_nonneg_right hε.le),
    (happrox x (by simp)).le, (happrox y (by simp)).le⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SeparableRepresentationTests
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMapWOT Filter
open scoped Topology CStarAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem mem_weak_closure_of_finite_strong_approximation
    (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (happrox : ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ R ∈ S, ∀ x ∈ s, ‖R x - T x‖ < ε) :
    ofCLM T ∈ closure (ofCLM '' S) := by
  classical
  have hex (j : Finset H × ℕ) :
      ∃ R ∈ S, ∀ x ∈ j.1, ‖R x - T x‖ < 1 / (j.2 + 1 : ℝ) :=
    happrox j.1 _ (by positivity)
  choose R hR hclose using hex
  have hstrong (x : H) : Tendsto (fun j => R j x) atTop (𝓝 (T x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨({x}, N), ?_⟩
    intro j hj
    have hx : x ∈ j.1 := hj.1 (by simp)
    rw [dist_eq_norm]
    apply (hclose j x hx).trans_le
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hj.2 1)).trans hN.le
  have hweak : Tendsto (fun j => ofCLM (R j)) atTop (𝓝 (ofCLM T)) := by
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact tendsto_const_nhds.inner (hstrong x)
  exact mem_closure_of_tendsto hweak (Eventually.of_forall fun j => ⟨R j, hR j, rfl⟩)
variable {A : Type*} [CStarAlgebra A] [TopologicalSpace.SeparableSpace A]
theorem exists_norm_dense_contraction_tests :
    ∃ test : ℕ → A, (∀ n, ‖test n‖ ≤ 1) ∧
      ∀ a : A, ‖a‖ ≤ 1 → a ∈ closure (Set.range test) := by
  let B := {a : A // ‖a‖ ≤ 1}
  let : Nonempty B := ⟨⟨0, by simp⟩⟩
  let : SecondCountableTopology B :=
    (show Topology.IsEmbedding (Subtype.val : B → A) from
      Topology.IsEmbedding.subtypeVal).secondCountableTopology
  let : TopologicalSpace.SeparableSpace B := inferInstance
  let d : ℕ → B := TopologicalSpace.denseSeq B
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq B
  refine ⟨fun n => (d n).val, fun n => (d n).property, ?_⟩
  intro a ha
  exact map_mem_closure (f := (Subtype.val : B → A)) continuous_subtype_val
    (hd ⟨a, ha⟩) (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
omit [TopologicalSpace.SeparableSpace A] in theorem represented_contraction_mem_test_closure
    (test : ℕ → A)
    (hdense : ∀ a : A, ‖a‖ ≤ 1 → a ∈ closure (Set.range test))
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ) (hn : ‖T‖ ≤ 1) :
    ofCLM T ∈ closure (Set.range fun n => ofCLM (σ (test n))) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hsource := mem_weak_closure_of_finite_strong_approximation
    {R | ∃ a : A, ‖a‖ ≤ 1 ∧ σ a = R} T (by
      intro s ε hε
      obtain ⟨a, ha, happrox⟩ := kaplansky_contraction_approximation σ T hT hn s ε hε
      exact ⟨σ a, ⟨a, ha, rfl⟩, happrox⟩)
  apply closure_minimal _ isClosed_closure hsource
  rintro _ ⟨R, ⟨a, ha, rfl⟩, rfl⟩
  exact map_mem_closure (f := fun a => ofCLM (σ a))
    (continuous_ofCLM.comp (map_continuous σ)) (hdense a ha)
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
theorem exists_common_fiber_contraction_tests
    {Ω : Type*} (K : Ω → Type*) [∀ a, NormedAddCommGroup (K a)]
    [∀ a, InnerProductSpace ℂ (K a)] [∀ a, CompleteSpace (K a)]
    (σ : ∀ a, A →⋆ₐ[ℂ] (K a →L[ℂ] K a)) :
    ∃ test : ℕ → A, (∀ n, ‖test n‖ ≤ 1) ∧
      ∀ a (T : K a →L[ℂ] K a), T ∈ representationVonNeumannAlgebra (σ a) → ‖T‖ ≤ 1 →
        ofCLM T ∈ closure (Set.range fun n => ofCLM (σ a (test n))) := by
  obtain ⟨test, hnorm, hdense⟩ := exists_norm_dense_contraction_tests (A := A)
  exact ⟨test, hnorm, fun a T hT hn =>
    represented_contraction_mem_test_closure test hdense (σ a) T hT hn⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DenseStarRepresentation
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology CStarAlgebra
variable {A : Type*} [CStarAlgebra A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in private theorem denseSubring_uniformContinuous
    (S : Subring A) (f : S →+* (H →L[ℂ] H))
    (hnorm : ∀ a : S, ‖f a‖ ≤ ‖a‖) : UniformContinuous f := by
  apply (AddMonoidHomClass.lipschitz_of_bound f 1 ?_).uniformContinuous
  intro a
  simpa only [one_mul] using hnorm a
def denseSubringRepresentation (S : Subring A) (hdense : Dense (S : Set A))
    (f : S →+* (H →L[ℂ] H)) (hnorm : ∀ a : S, ‖f a‖ ≤ ‖a‖) :
    A →+* (H →L[ℂ] H) :=
  IsDenseInducing.extendRingHom (i := S.subtype)
    isUniformEmbedding_subtype_val.isUniformInducing hdense.denseRange_val
    (denseSubring_uniformContinuous S f hnorm)
theorem denseSubringRepresentation_continuous
    (S : Subring A) (hdense : Dense (S : Set A))
    (f : S →+* (H →L[ℂ] H)) (hnorm : ∀ a : S, ‖f a‖ ≤ ‖a‖) :
    Continuous (denseSubringRepresentation S hdense f hnorm) := by
  exact (uniformContinuous_uniformly_extend
    isUniformEmbedding_subtype_val.isUniformInducing hdense.denseRange_val
    (denseSubring_uniformContinuous S f hnorm)).continuous
@[simp] theorem denseSubringRepresentation_apply
    (S : Subring A) (hdense : Dense (S : Set A))
    (f : S →+* (H →L[ℂ] H)) (hnorm : ∀ a : S, ‖f a‖ ≤ ‖a‖) (a : S) :
    denseSubringRepresentation S hdense f hnorm a = f a :=
  IsDenseInducing.extend_eq
    (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing hdense.denseRange_val)
    (denseSubring_uniformContinuous S f hnorm).continuous a
omit [CompleteSpace H] in theorem continuousRingHom_commutes_complex
    (F : A →+* (H →L[ℂ] H)) (hF : Continuous F)
    (hI : F (algebraMap ℂ A Complex.I) = algebraMap ℂ (H →L[ℂ] H) Complex.I) :
    ∀ z : ℂ, F (algebraMap ℂ A z) = algebraMap ℂ (H →L[ℂ] H) z := by
  have hr (r : ℝ) : F (algebraMap ℂ A (r : ℂ)) =
      algebraMap ℂ (H →L[ℂ] H) (r : ℂ) := by
    calc
      F (algebraMap ℂ A (r : ℂ)) = F (r • (1 : A)) := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Algebra.algebraMap_eq_smul_one]
        rfl
      _ = r • F 1 := map_real_smul F hF r 1
      _ = algebraMap ℂ (H →L[ℂ] H) (r : ℂ) := by
        rw [map_one, RCLike.real_smul_eq_coe_smul (K := ℂ),
          Algebra.algebraMap_eq_smul_one]
        rfl
  intro z
  calc
    F (algebraMap ℂ A z) =
        F (algebraMap ℂ A ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) := by
      rw [Complex.re_add_im]
    _ = algebraMap ℂ (H →L[ℂ] H) ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
      simp only [map_add, map_mul, hr, hI]
    _ = algebraMap ℂ (H →L[ℂ] H) z := by rw [Complex.re_add_im]
theorem exists_starRepresentation_of_ring_extension
    (S : Subring A) (hdense : Dense (S : Set A))
    (hstarS : ∀ a ∈ S, star a ∈ S) (hIS : algebraMap ℂ A Complex.I ∈ S)
    (f : S →+* (H →L[ℂ] H)) (F : A →+* (H →L[ℂ] H))
    (hF : Continuous F) (hext : ∀ a : S, F a = f a)
    (hstar : ∀ a : S, f ⟨star a.val, hstarS a.val a.property⟩ = star (f a))
    (hI : f ⟨algebraMap ℂ A Complex.I, hIS⟩ = algebraMap ℂ (H →L[ℂ] H) Complex.I) :
    ∃ σ : A →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ a : S, σ a = f a := by
  have hFstar : ∀ a : A, F (star a) = star (F a) := by
    intro a
    refine hdense.denseRange_val.induction_on
      (p := fun a => F (star a) = star (F a)) a
      (isClosed_eq (hF.comp continuous_star) (continuous_star.comp hF)) ?_
    intro b
    calc
      F (star (b : A)) = f ⟨star b.val, hstarS b.val b.property⟩ :=
        hext ⟨star b.val, hstarS b.val b.property⟩
      _ = star (f b) := hstar b
      _ = star (F (b : A)) :=
        congrArg star (hext b).symm
  have hFI : F (algebraMap ℂ A Complex.I) = algebraMap ℂ (H →L[ℂ] H) Complex.I := by
    exact (hext ⟨algebraMap ℂ A Complex.I, hIS⟩).trans hI
  let σ : A →⋆ₐ[ℂ] (H →L[ℂ] H) := {
    F with
    commutes' := continuousRingHom_commutes_complex F hF hFI
    map_star' := hFstar }
  exact ⟨σ, hext⟩
theorem exists_starRepresentation_of_dense_subring
    (S : Subring A) (hdense : Dense (S : Set A))
    (hstarS : ∀ a ∈ S, star a ∈ S) (hIS : algebraMap ℂ A Complex.I ∈ S)
    (f : S →+* (H →L[ℂ] H)) (hnorm : ∀ a : S, ‖f a‖ ≤ ‖a‖)
    (hstar : ∀ a : S, f ⟨star a.val, hstarS a.val a.property⟩ = star (f a))
    (hI : f ⟨algebraMap ℂ A Complex.I, hIS⟩ = algebraMap ℂ (H →L[ℂ] H) Complex.I) :
    ∃ σ : A →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ a : S, σ a = f a :=
  exists_starRepresentation_of_ring_extension S hdense hstarS hIS f
    (denseSubringRepresentation S hdense f hnorm)
    (denseSubringRepresentation_continuous S hdense f hnorm)
    (denseSubringRepresentation_apply S hdense f hnorm) hstar hI
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DenseLinearOperator
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology Pointwise NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
omit [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F] in private theorem denseAdditive_uniformContinuous (S : AddSubgroup E)
    (f : S →+ F) (C : ℝ≥0) (hnorm : ∀ x : S, ‖f x‖ ≤ C * ‖x‖) :
    UniformContinuous f :=
  (AddMonoidHomClass.lipschitz_of_bound f C hnorm).uniformContinuous
def denseAdditiveExtension (S : AddSubgroup E) (hdense : Dense (S : Set E))
    (f : S →+ F) (C : ℝ≥0) (hnorm : ∀ x : S, ‖f x‖ ≤ C * ‖x‖) : E →+ F where
  toFun := (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing
    hdense.denseRange_val).extend f
  map_zero' := by
    convert! IsDenseInducing.extend_eq
      (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing hdense.denseRange_val)
      (denseAdditive_uniformContinuous S f C hnorm).continuous (0 : S) using 1
    exact f.map_zero.symm
  map_add' := by
    have hc := (uniformContinuous_uniformly_extend
      isUniformEmbedding_subtype_val.isUniformInducing hdense.denseRange_val
      (denseAdditive_uniformContinuous S f C hnorm)).continuous
    refine fun x y => hdense.denseRange_val.induction_on₂ ?_ (fun a b => ?_) x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [← AddSubgroup.coe_add]
      simp only [IsDenseInducing.extend_eq _
        (denseAdditive_uniformContinuous S f C hnorm).continuous, map_add]
omit [NormedSpace ℂ E] [NormedSpace ℂ F] in theorem denseAdditiveExtension_continuous (S : AddSubgroup E)
    (hdense : Dense (S : Set E)) (f : S →+ F) (C : ℝ≥0)
    (hnorm : ∀ x : S, ‖f x‖ ≤ C * ‖x‖) :
    Continuous (denseAdditiveExtension S hdense f C hnorm) :=
  (uniformContinuous_uniformly_extend
    isUniformEmbedding_subtype_val.isUniformInducing hdense.denseRange_val
    (denseAdditive_uniformContinuous S f C hnorm)).continuous
omit [NormedSpace ℂ E] [NormedSpace ℂ F] in @[simp] theorem denseAdditiveExtension_apply (S : AddSubgroup E)
    (hdense : Dense (S : Set E)) (f : S →+ F) (C : ℝ≥0)
    (hnorm : ∀ x : S, ‖f x‖ ≤ C * ‖x‖) (x : S) :
    denseAdditiveExtension S hdense f C hnorm x = f x :=
  IsDenseInducing.extend_eq
    (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing hdense.denseRange_val)
    (denseAdditive_uniformContinuous S f C hnorm).continuous x
omit [CompleteSpace F] in def continuousAdditiveToComplexLinear (f : E →+ F) (hf : Continuous f)
    (hI : ∀ x, f (Complex.I • x) = Complex.I • f x) : E →L[ℂ] F where
  toFun := f
  map_add' := f.map_add
  map_smul' z x := by
    change f (z • x) = z • f x
    have hr (r : ℝ) (y : E) : f ((r : ℂ) • y) = (r : ℂ) • f y := by
      calc
        f ((r : ℂ) • y) = f (r • y) :=
          congrArg f (RCLike.real_smul_eq_coe_smul (K := ℂ) r y).symm
        _ = r • f y := map_real_smul f hf r y
        _ = (r : ℂ) • f y := RCLike.real_smul_eq_coe_smul (K := ℂ) r (f y)
    rw [← Complex.re_add_im z]
    simp only [add_smul, map_add, mul_smul, hr, hI]
  cont := hf
theorem exists_operator_of_dense_additive
    (S : AddSubgroup E) (hdense : Dense (S : Set E))
    (hIS : ∀ x ∈ S, Complex.I • x ∈ S) (f : S →+ F) (C : ℝ≥0)
    (hnorm : ∀ x : S, ‖f x‖ ≤ C * ‖x‖)
    (hI : ∀ x : S, f ⟨Complex.I • x.val, hIS x.val x.property⟩ = Complex.I • f x) :
    ∃ T : E →L[ℂ] F, ‖T‖ ≤ C ∧ ∀ x : S, T x = f x := by
  let g := denseAdditiveExtension S hdense f C hnorm
  have hg : Continuous g := denseAdditiveExtension_continuous S hdense f C hnorm
  have hext : ∀ x : S, g x = f x := denseAdditiveExtension_apply S hdense f C hnorm
  have hgI : ∀ x, g (Complex.I • x) = Complex.I • g x := by
    intro x
    refine hdense.denseRange_val.induction_on
      (p := fun y => g (Complex.I • y) = Complex.I • g y) x
      (isClosed_eq (hg.comp (continuous_const.smul continuous_id))
        (continuous_const.smul hg)) ?_
    intro y
    calc
      g (Complex.I • (y : E)) = f ⟨Complex.I • y.val, hIS y.val y.property⟩ :=
        hext ⟨Complex.I • y.val, hIS y.val y.property⟩
      _ = Complex.I • f y := hI y
      _ = Complex.I • g (y : E) := congrArg (Complex.I • ·) (hext y).symm
  let T := continuousAdditiveToComplexLinear g hg hgI
  refine ⟨T, ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg ?_, hext⟩
  intro x
  refine hdense.denseRange_val.induction_on
    (p := fun y => ‖T y‖ ≤ C * ‖y‖) x
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro y
  change ‖g (y : E)‖ ≤ C * ‖(y : E)‖
  rw [hext y]
  exact hnorm y
theorem countable_addSubgroupClosure {G : Type*} [AddCommGroup G] {s : Set G}
    (hs : s.Countable) : (AddSubgroup.closure s : Set G).Countable := by
  let : Countable s := hs.to_subtype
  let f : FreeAbelianGroup s →+ G := FreeAbelianGroup.lift (fun x : s => (x : G))
  have hle : AddSubgroup.closure s ≤ f.range := (AddSubgroup.closure_le f.range).2 fun x hx => by
    exact ⟨FreeAbelianGroup.of ⟨x, hx⟩, FreeAbelianGroup.lift_apply_of _ _⟩
  exact (Set.countable_range f).mono hle
theorem exists_countable_dense_complex_addSubgroup
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ S : AddSubgroup E, (S : Set E).Countable ∧ Dense (S : Set E) ∧
      ∀ x ∈ S, Complex.I • x ∈ S := by
  let s := Set.range (TopologicalSpace.denseSeq E)
  let t := s ∪ (fun x : E => Complex.I • x) '' s
  let S := AddSubgroup.closure t
  have hs : s.Countable := Set.countable_range _
  refine ⟨S, countable_addSubgroupClosure (hs.union (hs.image _)), ?_, ?_⟩
  · exact (TopologicalSpace.denseRange_denseSeq E).mono fun x hx =>
      AddSubgroup.subset_closure (Or.inl hx)
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact AddSubgroup.subset_closure (Or.inr ⟨x, hx, rfl⟩)
        · simpa only [smul_smul, Complex.I_mul_I, neg_one_smul] using
            (AddSubgroup.closure t).neg_mem (AddSubgroup.subset_closure (Or.inl hy))
    | zero => simpa only [smul_zero] using S.zero_mem
    | add x y _ _ hx hy => simpa only [smul_add] using S.add_mem hx hy
    | neg x _ hx => simpa only [smul_neg] using S.neg_mem hx
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/AEColumnOperator
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type*) [∀ a, NormedAddCommGroup (K a)]
  [∀ a, NormedSpace ℂ (K a)] [∀ a, CompleteSpace (K a)]
theorem ae_exists_operator_of_countable_additive
    (S : AddSubgroup E) [Countable S] (hdense : Dense (S : Set E))
    (hIS : ∀ x ∈ S, Complex.I • x ∈ S) (C : ℝ≥0)
    (f : ∀ _x : S, ∀ a, K a)
    (hzero : ∀ᵐ a ∂μ, f 0 a = 0)
    (hadd : ∀ x y : S, ∀ᵐ a ∂μ, f (x + y) a = f x a + f y a)
    (hI : ∀ x : S, ∀ᵐ a ∂μ,
      f ⟨Complex.I • x.val, hIS x.val x.property⟩ a = Complex.I • f x a)
    (hnorm : ∀ x : S, ∀ᵐ a ∂μ, ‖f x a‖ ≤ C * ‖x‖) :
    ∀ᵐ a ∂μ, ∃ T : E →L[ℂ] K a, ‖T‖ ≤ C ∧ ∀ x : S, T x = f x a := by
  have ha : ∀ᵐ a ∂μ, ∀ x y : S, f (x + y) a = f x a + f y a :=
    eventually_countable_forall.mpr fun x => eventually_countable_forall.mpr (hadd x)
  have hi : ∀ᵐ a ∂μ, ∀ x : S,
      f ⟨Complex.I • x.val, hIS x.val x.property⟩ a = Complex.I • f x a :=
    eventually_countable_forall.mpr hI
  have hn : ∀ᵐ a ∂μ, ∀ x : S, ‖f x a‖ ≤ C * ‖x‖ :=
    eventually_countable_forall.mpr hnorm
  filter_upwards [hzero, ha, hi, hn] with a hz ha hi hn
  let g : S →+ K a := { toFun := fun x => f x a, map_zero' := hz, map_add' := ha }
  exact exists_operator_of_dense_additive S hdense hIS g C hn hi
omit [∀ a, CompleteSpace (K a)] in theorem ae_columnOperator_agrees_at
    (S : AddSubgroup E) (hdense : Dense (S : Set E)) (C : ℝ≥0)
    (f : ∀ _x : E, ∀ a, K a)
    (hsub : ∀ x y : E, ∀ᵐ a ∂μ, f (x - y) a = f x a - f y a)
    (hnorm : ∀ x : E, ∀ᵐ a ∂μ, ‖f x a‖ ≤ C * ‖x‖) (x : E) :
    ∀ᵐ a ∂μ, ∀ T : E →L[ℂ] K a, ‖T‖ ≤ C →
      (∀ y : S, T y = f y a) → T x = f x a := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense x)
  have hs : ∀ᵐ a ∂μ, ∀ n : ℕ, f (x - y n) a = f x a - f (y n) a :=
    eventually_countable_forall.mpr (fun n => hsub x (y n))
  have hn : ∀ᵐ a ∂μ, ∀ n : ℕ, ‖f (x - y n) a‖ ≤ C * ‖x - y n‖ :=
    eventually_countable_forall.mpr (fun n => hnorm (x - y n))
  filter_upwards [hs, hn] with a hs hn
  intro T hT hext
  have hbound (n : ℕ) : ‖T x - f x a‖ ≤ C * ‖x - y n‖ + C * ‖x - y n‖ := by
    calc
      _ ≤ ‖T x - T (y n)‖ + ‖T (y n) - f x a‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * ‖x - y n‖ + C * ‖x - y n‖ := add_le_add
        (by
          rw [← map_sub]
          exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
        (by
          rw [hext ⟨y n, hy n⟩, norm_sub_rev, ← hs n]
          exact hn n)
  have hzero : Tendsto (fun n => ‖x - y n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub hlim).norm
  have hC := hzero.const_mul (C : ℝ)
  have hle : ‖T x - f x a‖ ≤ 0 := by
    simpa only [mul_zero, zero_add] using ge_of_tendsto' (hC.add hC) hbound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
theorem exists_conull_columnOperators
    [TopologicalSpace.SeparableSpace E] (C : ℝ≥0)
    (f : ∀ _x : E, ∀ a, K a)
    (hzero : ∀ᵐ a ∂μ, f 0 a = 0)
    (hadd : ∀ x y : E, ∀ᵐ a ∂μ, f (x + y) a = f x a + f y a)
    (hI : ∀ x : E, ∀ᵐ a ∂μ, f (Complex.I • x) a = Complex.I • f x a)
    (hnorm : ∀ x : E, ∀ᵐ a ∂μ, ‖f x a‖ ≤ C * ‖x‖) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ sᶜ = 0 ∧
      ∃ T : ∀ a : s, E →L[ℂ] K a,
        (∀ a, ‖T a‖ ≤ C) ∧
        ∀ x : E, ∀ᵐ a ∂Measure.comap ((↑) : s → Ω) μ, T a x = f x a := by
  classical
  obtain ⟨S, hcount, hdense, hIS⟩ := exists_countable_dense_complex_addSubgroup E
  let : Countable S := hcount.to_subtype
  have hex := ae_exists_operator_of_countable_additive μ K S hdense hIS C
    (fun x a => f x a) hzero (fun x y => hadd x y) (fun x => hI x) (fun x => hnorm x)
  obtain ⟨s, hs, hsm, hsexists⟩ := hex.exists_measurable_mem
  choose T hT hext using fun a : s => hsexists a a.property
  refine ⟨s, hsm, mem_ae_iff.mp hs, T, hT, ?_⟩
  intro x
  have hsub (u v : E) : ∀ᵐ a ∂μ, f (u - v) a = f u a - f v a := by
    filter_upwards [hadd (u - v) v] with a ha
    exact eq_sub_iff_add_eq.mpr (by simpa only [sub_add_cancel] using ha.symm)
  have h := ae_columnOperator_agrees_at μ K S hdense C f hsub hnorm x
  have hr := (ae_restrict_iff_subtype hsm).mp (ae_restrict_of_ae h)
  exact hr.mono fun a ha => ha (T a) (hT a) (hext a)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DiagonalOperatorField
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem exists_conull_diagonal_operator_field
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ sᶜ = 0 ∧
      ∃ field : ∀ _a : s, H →L[ℂ] H,
        (∀ a, ‖field a‖ ≤ ‖T‖) ∧
        ∀ x : H, ∀ᵐ a ∂Measure.comap ((↑) : s → Ω) μ,
          field a x = T (Lp.const 2 μ x) a := by
  let U : H →L[ℂ] Lp H 2 μ := T.comp (Lp.constL 2 μ ℂ)
  apply exists_conull_columnOperators μ (fun _ => H) ‖T‖₊ (fun x a => U x a)
  · filter_upwards [Lp.coeFn_zero H 2 μ] with a ha
    simpa only [map_zero, Pi.zero_apply] using ha
  · intro x y
    filter_upwards [Lp.coeFn_add (U x) (U y)] with a ha
    simpa only [map_add, Pi.add_apply] using ha
  · intro x
    filter_upwards [Lp.coeFn_smul Complex.I (U x)] with a ha
    simpa only [map_smul, Pi.smul_apply] using ha
  · intro x
    exact diagonal_commutant_column_bound μ T hT x
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DiagonalFieldAction
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [IsFiniteMeasure μ] [CompleteSpace H] in theorem isClosed_pointwise_operator_action
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (field : Ω → H →L[ℂ] H) :
    IsClosed {f : Lp H 2 μ | ∀ᵐ a ∂μ, T f a = field a (f a)} := by
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  obtain ⟨s, hs, hsae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have ht : Tendsto (fun n => T (f (s n))) atTop (𝓝 (T g)) :=
    (T.continuous.tendsto g).comp (hlim.comp hs.tendsto_atTop)
  obtain ⟨t, htmono, htae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have heq : ∀ᵐ a ∂μ, ∀ n : ℕ,
      T (f (s (t n))) a = field a (f (s (t n)) a) :=
    eventually_countable_forall.mpr (fun n => hf (s (t n)))
  filter_upwards [hsae, htae, heq] with a ha hta he
  have hr := ((field a).continuous.tendsto (g a)).comp (ha.comp htmono.tendsto_atTop)
  have hefun : (fun n => T (f (s (t n))) a) =
      (fun n => field a (f (s (t n)) a)) := funext he
  rw [hefun] at hta
  exact tendsto_nhds_unique hta hr
omit [CompleteSpace H] in theorem diagonal_operator_action_of_columns
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T)
    (field : Ω → H →L[ℂ] H)
    (hcolumns : ∀ x : H, ∀ᵐ a ∂μ, T (Lp.const 2 μ x) a = field a x)
    (f : Lp H 2 μ) : ∀ᵐ a ∂μ, T f a = field a (f a) := by
  apply Lp.induction (by simp : (2 : ℝ≥0∞) ≠ ∞)
    (motive := fun f => ∀ᵐ a ∂μ, T f a = field a (f a))
    ?_ ?_ (isClosed_pointwise_operator_action μ T field) f
  · intro c r hr hμr
    change ∀ᵐ a ∂μ, T (indicatorConstLp 2 hr hμr.ne c) a =
      field a (indicatorConstLp 2 hr hμr.ne c a)
    have heq := congrArg (fun S : Lp H 2 μ →L[ℂ] Lp H 2 μ => S (Lp.const 2 μ c))
      (hT r hr)
    change T (l2Localization μ r hr (Lp.const 2 μ c)) =
      l2Localization μ r hr (T (Lp.const 2 μ c)) at heq
    rw [l2Localization_const] at heq
    filter_upwards [hcolumns c, l2Localization_ae μ r hr (T (Lp.const 2 μ c)),
      indicatorConstLp_coeFn (p := 2) (hs := hr) (hμs := hμr.ne) (c := c)]
      with a hc hl hi
    rw [heq, hl, hi]
    by_cases ha : a ∈ r
    · simpa only [Set.indicator_of_mem ha] using hc
    · simp only [Set.indicator_of_notMem ha, map_zero]
  · intro f g hf hg _ hfa hga
    filter_upwards [hfa, hga, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      Lp.coeFn_add (T (hf.toLp f)) (T (hg.toLp g))] with a hfa hga hfg hout
    rw [map_add, hout, hfg, Pi.add_apply, Pi.add_apply, map_add, hfa, hga]
variable [TopologicalSpace.SeparableSpace H]
theorem exists_conull_diagonal_field_action
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ sᶜ = 0 ∧
      ∃ field : ∀ _a : s, H →L[ℂ] H,
        (∀ a, ‖field a‖ ≤ ‖T‖) ∧
        ∀ f : Lp H 2 μ, ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ,
          T f a = field a (f a) := by
  classical
  obtain ⟨s, hsm, hsnull, field, hnorm, hcols⟩ :=
    exists_conull_diagonal_operator_field μ T hT
  let R : Ω → H →L[ℂ] H := fun a => if ha : a ∈ s then field ⟨a, ha⟩ else 0
  have hs : ∀ᵐ a ∂μ, a ∈ s := mem_ae_iff.mpr hsnull
  have hc (x : H) : ∀ᵐ a ∂μ, T (Lp.const 2 μ x) a = R a x := by
    have hr : ∀ᵐ a ∂μ.restrict s, T (Lp.const 2 μ x) a = R a x := by
      apply (ae_restrict_iff_subtype hsm).mpr
      filter_upwards [hcols x] with a ha
      simpa only [R, dif_pos a.property] using ha.symm
    filter_upwards [hs, (ae_restrict_iff' hsm).mp hr] with a ha h
    exact h ha
  refine ⟨s, hsm, hsnull, field, hnorm, ?_⟩
  intro f
  have hf := diagonal_operator_action_of_columns μ T hT R hc f
  have hr := (ae_restrict_iff_subtype hsm).mp (ae_restrict_of_ae hf)
  filter_upwards [hr] with a ha
  simpa only [R, dif_pos a.property] using ha
omit [IsFiniteMeasure μ] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in theorem norm_le_of_conull_pointwise_action
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (s : Set Ω) (hsm : MeasurableSet s) (hsnull : μ sᶜ = 0)
    (field : ∀ _a : s, H →L[ℂ] H)
    (haction : ∀ f : Lp H 2 μ, ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ,
      T f a = field a (f a))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ, ‖field a‖ ≤ C) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  have hs : ∀ᵐ a ∂μ, a ∈ s := mem_ae_iff.mpr hsnull
  have hsub : ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ, ‖T f a‖ ≤ C * ‖f a‖ := by
    filter_upwards [haction f, hbound] with a he hb
    rw [he]
    exact ((field a).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hglobal : ∀ᵐ a ∂μ, ‖T f a‖ ≤ C * ‖f a‖ := by
    have hr : ∀ᵐ a ∂μ.restrict s, ‖T f a‖ ≤ C * ‖f a‖ :=
      (ae_restrict_iff_subtype (μ := μ)
        (p := fun a : Ω => ‖T f a‖ ≤ C * ‖f a‖) hsm).mpr hsub
    filter_upwards [hs, (ae_restrict_iff' hsm).mp hr] with a ha h
    exact h ha
  calc
    ‖T f‖ ≤ ‖(C : ℂ) • f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hglobal, Lp.coeFn_smul (C : ℂ) f] with a ha he
      rw [he, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hC]
      exact ha
    _ = C * ‖f‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DiagonalFieldAlgebra
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem exists_global_diagonal_field
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) :
    ∃ field : Ω → H →L[ℂ] H, (∀ a, ‖field a‖ ≤ ‖T‖) ∧
      ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = field a (f a) := by
  classical
  obtain ⟨s, hsm, hsnull, R, hnorm, haction⟩ :=
    exists_conull_diagonal_field_action μ T hT
  let field : Ω → H →L[ℂ] H := fun a => if ha : a ∈ s then R ⟨a, ha⟩ else 0
  refine ⟨field, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ s
    · simpa only [field, dif_pos ha] using hnorm ⟨a, ha⟩
    · simpa only [field, dif_neg ha, norm_zero] using norm_nonneg T
  · intro f
    have hr : ∀ᵐ a ∂μ.restrict s, T f a = field a (f a) := by
      apply (ae_restrict_iff_subtype hsm).mpr
      filter_upwards [haction f] with a ha
      simpa only [field, dif_pos a.property] using ha
    have hs : ∀ᵐ a ∂μ, a ∈ s := mem_ae_iff.mpr hsnull
    filter_upwards [hs, (ae_restrict_iff' hsm).mp hr] with a ha h
    exact h ha
def diagonalField
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) : Ω → H →L[ℂ] H :=
  Classical.choose (exists_global_diagonal_field μ T hT)
theorem diagonalField_norm
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) (a : Ω) :
    ‖diagonalField μ T hT a‖ ≤ ‖T‖ :=
  (Classical.choose_spec (exists_global_diagonal_field μ T hT)).1 a
theorem diagonalField_action
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) (f : Lp H 2 μ) :
    ∀ᵐ a ∂μ, T f a = diagonalField μ T hT a (f a) :=
  (Classical.choose_spec (exists_global_diagonal_field μ T hT)).2 f
omit [IsFiniteMeasure μ] [CompleteSpace H] in theorem ae_operator_eq_of_forall_vectors
    (R S : Ω → H →L[ℂ] H)
    (h : ∀ x : H, ∀ᵐ a ∂μ, R a x = S a x) : ∀ᵐ a ∂μ, R a = S a := by
  have hall : ∀ᵐ a ∂μ, ∀ n : ℕ,
      R a (TopologicalSpace.denseSeq H n) = S a (TopologicalSpace.denseSeq H n) :=
    eventually_countable_forall.mpr fun n => h (TopologicalSpace.denseSeq H n)
  filter_upwards [hall] with a ha
  apply DFunLike.coe_injective
  exact (TopologicalSpace.denseRange_denseSeq H).equalizer
    (R a).continuous (S a).continuous (funext ha)
omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in theorem pointwise_action_column
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (R : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a)) (x : H) :
    ∀ᵐ a ∂μ, T (Lp.const 2 μ x) a = R a x := by
  filter_upwards [hR (Lp.const 2 μ x), Lp.coeFn_const 2 μ x] with a ha hc
  simpa only [hc, Function.const_apply] using ha
omit [CompleteSpace H] in theorem pointwise_field_zero (R : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, (0 : Lp H 2 μ →L[ℂ] Lp H 2 μ) f a = R a (f a)) :
    ∀ᵐ a ∂μ, R a = 0 := by
  apply ae_operator_eq_of_forall_vectors
  intro x
  filter_upwards [pointwise_action_column μ 0 R hR x, Lp.coeFn_zero H 2 μ] with a ha hz
  simpa only [zero_apply, hz, Pi.zero_apply] using ha.symm
omit [CompleteSpace H] in theorem pointwise_field_one (R : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, (1 : Lp H 2 μ →L[ℂ] Lp H 2 μ) f a = R a (f a)) :
    ∀ᵐ a ∂μ, R a = 1 := by
  apply ae_operator_eq_of_forall_vectors
  intro x
  filter_upwards [pointwise_action_column μ 1 R hR x, Lp.coeFn_const 2 μ x] with a ha hc
  simpa only [one_apply_eq_self, hc, Function.const_apply] using ha.symm
omit [CompleteSpace H] in theorem pointwise_field_add
    (T S : Lp H 2 μ →L[ℂ] Lp H 2 μ) (R Q U : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (hQ : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, S f a = Q a (f a))
    (hU : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, (T + S) f a = U a (f a)) :
    ∀ᵐ a ∂μ, U a = R a + Q a := by
  apply ae_operator_eq_of_forall_vectors
  intro x
  filter_upwards [pointwise_action_column μ T R hR x,
    pointwise_action_column μ S Q hQ x, pointwise_action_column μ (T + S) U hU x,
    Lp.coeFn_add (T (Lp.const 2 μ x)) (S (Lp.const 2 μ x))] with a hr hq hu hadd
  simpa only [add_apply, hadd, Pi.add_apply, hr, hq] using hu.symm
omit [CompleteSpace H] in theorem pointwise_field_mul
    (T S : Lp H 2 μ →L[ℂ] Lp H 2 μ) (R Q U : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (hQ : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, S f a = Q a (f a))
    (hU : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, (T * S) f a = U a (f a)) :
    ∀ᵐ a ∂μ, U a = R a * Q a := by
  apply ae_operator_eq_of_forall_vectors
  intro x
  filter_upwards [hR (S (Lp.const 2 μ x)), pointwise_action_column μ S Q hQ x,
    pointwise_action_column μ (T * S) U hU x] with a hr hq hu
  simpa only [mul_apply_eq_comp, hr, hq] using hu.symm
omit [CompleteSpace H] in theorem pointwise_field_smul
    (c : ℂ) (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (R U : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (hU : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, (c • T) f a = U a (f a)) :
    ∀ᵐ a ∂μ, U a = c • R a := by
  apply ae_operator_eq_of_forall_vectors
  intro x
  filter_upwards [pointwise_action_column μ T R hR x,
    pointwise_action_column μ (c • T) U hU x,
    Lp.coeFn_smul c (T (Lp.const 2 μ x))] with a hr hu hsmul
  simpa only [smul_apply, hsmul, Pi.smul_apply, hr] using hu.symm
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DiagonalFieldAdjoint
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in theorem l2Localization_inner (s : Set Ω) (hs : MeasurableSet s)
    (f g : Lp H 2 μ) :
    inner ℂ (l2Localization μ s hs f) g = inner ℂ f (l2Localization μ s hs g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2Localization_ae μ s hs f, l2Localization_ae μ s hs g]
    with a hf hg
  rw [hf, hg]
  by_cases ha : a ∈ s
  · simp only [Set.indicator_of_mem ha]
  · simp only [Set.indicator_of_notMem ha, inner_zero_left, inner_zero_right]
omit [CompleteSpace H] in theorem inner_indicatorConstLp_right (f : Lp H 2 μ)
    (s : Set Ω) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (y : H) :
    inner ℂ f (indicatorConstLp 2 hs hμs y) = ∫ a in s, inner ℂ (f a) y ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := y)]
    with a ha
  rw [ha]
  by_cases h : a ∈ s
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, inner_zero_right]
variable [IsFiniteMeasure μ]
theorem diagonal_adjoint_columns
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T) (x y : H) :
    ∀ᵐ a ∂μ, inner ℂ x (T (Lp.const 2 μ y) a) =
      inner ℂ ((star T) (Lp.const 2 μ x) a) y := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hμs
    exact (integrableOn_Lp_of_measure_ne_top (T (Lp.const 2 μ y))
      fact_one_le_two_ennreal.elim hμs.ne).const_inner x
  · intro s _ hμs
    exact (integrableOn_Lp_of_measure_ne_top ((star T) (Lp.const 2 μ x))
      fact_one_le_two_ennreal.elim hμs.ne).inner_const y
  · intro s hs hμs
    have hcomm := congrArg (fun A : Lp H 2 μ →L[ℂ] Lp H 2 μ => A (Lp.const 2 μ y))
      (hT s hs)
    change T (l2Localization μ s hs (Lp.const 2 μ y)) =
      l2Localization μ s hs (T (Lp.const 2 μ y)) at hcomm
    calc
      (∫ a in s, inner ℂ x (T (Lp.const 2 μ y) a) ∂μ) =
          inner ℂ (indicatorConstLp 2 hs hμs.ne x) (T (Lp.const 2 μ y)) :=
        (L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ _ hs x hμs.ne).symm
      _ = inner ℂ (l2Localization μ s hs (Lp.const 2 μ x)) (T (Lp.const 2 μ y)) := by
        rw [l2Localization_const]
      _ = inner ℂ (Lp.const 2 μ x) (l2Localization μ s hs (T (Lp.const 2 μ y))) :=
        l2Localization_inner μ s hs _ _
      _ = inner ℂ (Lp.const 2 μ x) (T (l2Localization μ s hs (Lp.const 2 μ y))) := by
        rw [hcomm]
      _ = inner ℂ ((star T) (Lp.const 2 μ x)) (l2Localization μ s hs (Lp.const 2 μ y)) :=
        (ContinuousLinearMap.adjoint_inner_left T _ _).symm
      _ = inner ℂ ((star T) (Lp.const 2 μ x)) (indicatorConstLp 2 hs hμs.ne y) := by
        rw [l2Localization_const]
      _ = ∫ a in s, inner ℂ ((star T) (Lp.const 2 μ x) a) y ∂μ :=
        inner_indicatorConstLp_right μ _ s hs hμs.ne y
variable [TopologicalSpace.SeparableSpace H]
theorem pointwise_field_star
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hT : ∀ (r : Set Ω) (hr : MeasurableSet r),
      T * l2Localization μ r hr = l2Localization μ r hr * T)
    (R Q : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (hQ : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, (star T) f a = Q a (f a)) :
    ∀ᵐ a ∂μ, Q a = star (R a) := by
  apply ae_operator_eq_of_forall_vectors
  intro x
  have hpair (y : H) : ∀ᵐ a ∂μ, inner ℂ (Q a x) y = inner ℂ x (R a y) := by
    filter_upwards [diagonal_adjoint_columns μ T hT x y,
      pointwise_action_column μ T R hR y,
      pointwise_action_column μ (star T) Q hQ x] with a ha hr hq
    rw [hr, hq] at ha
    exact ha.symm
  have hall : ∀ᵐ a ∂μ, ∀ n : ℕ,
      inner ℂ (Q a x) (TopologicalSpace.denseSeq H n) =
        inner ℂ x (R a (TopologicalSpace.denseSeq H n)) :=
    eventually_countable_forall.mpr fun n => hpair (TopologicalSpace.denseSeq H n)
  filter_upwards [hall] with a ha
  apply ext_inner_right ℂ
  intro y
  have heq : (fun z => inner ℂ (Q a x) z) = (fun z => inner ℂ x (R a z)) :=
    (TopologicalSpace.denseRange_denseSeq H).equalizer
      (by fun_prop) (by fun_prop) (funext ha)
  rw [congrFun heq y]
  exact (ContinuousLinearMap.adjoint_inner_left (R a) y x).symm
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/AEStarRepresentation
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
variable {A : Type*} [CStarAlgebra A]
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type*) [∀ x, NormedAddCommGroup (K x)]
  [∀ x, InnerProductSpace ℂ (K x)] [∀ x, CompleteSpace (K x)]
theorem ae_exists_starRepresentation_of_countable_subring
    (S : Subring A) [Countable S] (hdense : Dense (S : Set A))
    (hstarS : ∀ a ∈ S, star a ∈ S) (hIS : algebraMap ℂ A Complex.I ∈ S)
    (f : ∀ _a : S, ∀ x, K x →L[ℂ] K x)
    (hzero : ∀ᵐ x ∂μ, f 0 x = 0)
    (hone : ∀ᵐ x ∂μ, f 1 x = 1)
    (hadd : ∀ a b : S, ∀ᵐ x ∂μ, f (a + b) x = f a x + f b x)
    (hmul : ∀ a b : S, ∀ᵐ x ∂μ, f (a * b) x = f a x * f b x)
    (hnorm : ∀ a : S, ∀ᵐ x ∂μ, ‖f a x‖ ≤ ‖a‖)
    (hstar : ∀ a : S, ∀ᵐ x ∂μ,
      f ⟨star a.val, hstarS a.val a.property⟩ x = star (f a x))
    (hI : ∀ᵐ x ∂μ, f ⟨algebraMap ℂ A Complex.I, hIS⟩ x =
      algebraMap ℂ (K x →L[ℂ] K x) Complex.I) :
    ∀ᵐ x ∂μ, ∃ σ : A →⋆ₐ[ℂ] (K x →L[ℂ] K x), ∀ a : S, σ a = f a x := by
  have hadd_all : ∀ᵐ x ∂μ, ∀ a b : S, f (a + b) x = f a x + f b x :=
    eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr (hadd a)
  have hmul_all : ∀ᵐ x ∂μ, ∀ a b : S, f (a * b) x = f a x * f b x :=
    eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr (hmul a)
  have hnorm_all : ∀ᵐ x ∂μ, ∀ a : S, ‖f a x‖ ≤ ‖a‖ :=
    eventually_countable_forall.mpr hnorm
  have hstar_all : ∀ᵐ x ∂μ, ∀ a : S,
      f ⟨star a.val, hstarS a.val a.property⟩ x = star (f a x) :=
    eventually_countable_forall.mpr hstar
  filter_upwards [hzero, hone, hadd_all, hmul_all, hnorm_all, hstar_all, hI]
    with x hz ho ha hm hn hs hi
  let F : S →+* (K x →L[ℂ] K x) := {
    toFun := fun a => f a x
    map_zero' := hz
    map_one' := ho
    map_add' := ha
    map_mul' := hm }
  exact exists_starRepresentation_of_dense_subring S hdense hstarS hIS F hn hs hi
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CountableDenseStarSubring
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology Pointwise
theorem countable_subringClosure {R : Type*} [Ring R] {s : Set R}
    (hs : s.Countable) : (Subring.closure s : Set R).Countable := by
  let : Countable s := hs.to_subtype
  let f : FreeRing s →+* R := FreeRing.lift (fun x : s => (x : R))
  have hle : Subring.closure s ≤ f.range := Subring.closure_le.mpr fun x hx => by
    exact ⟨FreeRing.of ⟨x, hx⟩, FreeRing.lift_of _ _⟩
  exact (Set.countable_range f).mono hle
theorem star_mem_subringClosure_union {R : Type*} [Ring R] [StarRing R]
    (s : Set R) {x : R} (hx : x ∈ Subring.closure (s ∪ star s)) :
    star x ∈ Subring.closure (s ∪ star s) := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
      apply Subring.subset_closure
      rcases hx with hx | hx
      · exact Or.inr (Set.star_mem_star.mpr hx)
      · exact Or.inl (Set.mem_star.mp hx)
  | zero => simpa only [star_zero] using (Subring.closure (s ∪ star s)).zero_mem
  | one => simpa only [star_one] using (Subring.closure (s ∪ star s)).one_mem
  | add x y _ _ hx hy => simpa only [star_add] using add_mem hx hy
  | neg x _ hx => simpa only [star_neg] using neg_mem hx
  | mul x y _ _ hx hy => simpa only [star_mul] using mul_mem hy hx
theorem exists_countable_dense_star_subring (A : Type*) [CStarAlgebra A]
    [TopologicalSpace.SeparableSpace A] :
    ∃ S : Subring A, (S : Set A).Countable ∧ Dense (S : Set A) ∧
      (∀ a ∈ S, star a ∈ S) ∧ algebraMap ℂ A Complex.I ∈ S := by
  let s : Set A := Set.range (TopologicalSpace.denseSeq A) ∪
    {algebraMap ℂ A Complex.I}
  let S := Subring.closure (s ∪ star s)
  have hs : s.Countable := (Set.countable_range _).union (Set.countable_singleton _)
  have hstar : (star s).Countable := by
    rw [← Set.image_star]
    exact hs.image star
  refine ⟨S, countable_subringClosure (hs.union hstar), ?_, ?_, ?_⟩
  · exact (TopologicalSpace.denseRange_denseSeq A).mono fun a ha =>
      Subring.subset_closure (Or.inl (Or.inl ha))
  · exact fun a ha => star_mem_subringClosure_union s ha
  · exact Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton _)))
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/AERepresentationAgreement
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology CStarAlgebra
variable {A : Type*} [CStarAlgebra A]
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type*) [∀ x, NormedAddCommGroup (K x)]
  [∀ x, InnerProductSpace ℂ (K x)] [∀ x, CompleteSpace (K x)]
theorem ae_starRepresentation_agrees_at
    (S : Subring A) (hdense : Dense (S : Set A))
    (f : ∀ _a : A, ∀ x, K x →L[ℂ] K x)
    (hsub : ∀ a b : A, ∀ᵐ x ∂μ, f (a - b) x = f a x - f b x)
    (hnorm : ∀ a : A, ∀ᵐ x ∂μ, ‖f a x‖ ≤ ‖a‖) (a : A) :
    ∀ᵐ x ∂μ, ∀ σ : A →⋆ₐ[ℂ] (K x →L[ℂ] K x),
      (∀ b : S, σ b = f b x) → σ a = f a x := by
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense a)
  have hsub_all : ∀ᵐ x ∂μ, ∀ n : ℕ, f (a - b n) x = f a x - f (b n) x :=
    eventually_countable_forall.mpr (fun n => hsub a (b n))
  have hnorm_all : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖f (a - b n) x‖ ≤ ‖a - b n‖ :=
    eventually_countable_forall.mpr (fun n => hnorm (a - b n))
  filter_upwards [hsub_all, hnorm_all] with x hsubx hnormx
  intro σ hσ
  have hbound (n : ℕ) : ‖σ a - f a x‖ ≤ ‖a - b n‖ + ‖a - b n‖ := by
    calc
      ‖σ a - f a x‖ ≤ ‖σ a - σ (b n)‖ + ‖σ (b n) - f a x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖a - b n‖ + ‖a - b n‖ := add_le_add
        (by rw [← map_sub]; exact NonUnitalStarAlgHom.norm_apply_le σ _)
        (by
          rw [hσ ⟨b n, hb n⟩, norm_sub_rev, ← hsubx n]
          exact hnormx n)
  have hzero : Tendsto (fun n => ‖a - b n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub hlim).norm
  have hle : ‖σ a - f a x‖ ≤ 0 := by
    simpa only [zero_add] using ge_of_tendsto' (hzero.add hzero) hbound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
theorem exists_dense_subring_ae_fiber_representations
    [TopologicalSpace.SeparableSpace A]
    (f : ∀ _a : A, ∀ x, K x →L[ℂ] K x)
    (hzero : ∀ᵐ x ∂μ, f 0 x = 0)
    (hone : ∀ᵐ x ∂μ, f 1 x = 1)
    (hadd : ∀ a b : A, ∀ᵐ x ∂μ, f (a + b) x = f a x + f b x)
    (hmul : ∀ a b : A, ∀ᵐ x ∂μ, f (a * b) x = f a x * f b x)
    (hnorm : ∀ a : A, ∀ᵐ x ∂μ, ‖f a x‖ ≤ ‖a‖)
    (hstar : ∀ a : A, ∀ᵐ x ∂μ, f (star a) x = star (f a x))
    (hI : ∀ᵐ x ∂μ, f (algebraMap ℂ A Complex.I) x =
      algebraMap ℂ (K x →L[ℂ] K x) Complex.I) :
    ∃ S : Subring A, Countable S ∧ Dense (S : Set A) ∧
      (∀ᵐ x ∂μ, ∃ σ : A →⋆ₐ[ℂ] (K x →L[ℂ] K x), ∀ b : S, σ b = f b x) ∧
      (∀ a : A, ∀ᵐ x ∂μ, ∀ σ : A →⋆ₐ[ℂ] (K x →L[ℂ] K x),
        (∀ b : S, σ b = f b x) → σ a = f a x) := by
  obtain ⟨S, hcount, hdense, hstarS, hIS⟩ := exists_countable_dense_star_subring A
  let : Countable S := hcount.to_subtype
  refine ⟨S, inferInstance, hdense, ?_, ?_⟩
  · exact ae_exists_starRepresentation_of_countable_subring μ K S hdense hstarS hIS
      (fun b x => f b x) hzero hone (fun a b => hadd a b) (fun a b => hmul a b)
      (fun a => hnorm a) (fun a => hstar a) hI
  · intro a
    apply ae_starRepresentation_agrees_at μ K S hdense f _ hnorm a
    intro b c
    filter_upwards [hadd (b - c) c] with x hx
    apply eq_sub_iff_add_eq.mpr
    simpa only [sub_add_cancel] using hx.symm
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ConullStarRepresentations
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
variable {A : Type*} [CStarAlgebra A]
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type*) [∀ x, NormedAddCommGroup (K x)]
  [∀ x, InnerProductSpace ℂ (K x)] [∀ x, CompleteSpace (K x)]
theorem exists_conull_starRepresentations
    (S : Subring A) (f : ∀ _a : A, ∀ x, K x →L[ℂ] K x)
    (hexists : ∀ᵐ x ∂μ, ∃ σ : A →⋆ₐ[ℂ] (K x →L[ℂ] K x),
      ∀ b : S, σ b = f b x)
    (hagrees : ∀ a : A, ∀ᵐ x ∂μ, ∀ σ : A →⋆ₐ[ℂ] (K x →L[ℂ] K x),
      (∀ b : S, σ b = f b x) → σ a = f a x) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ sᶜ = 0 ∧
      ∃ σ : ∀ x : s, A →⋆ₐ[ℂ] (K x →L[ℂ] K x),
        ∀ a : A, ∀ᵐ x ∂Measure.comap ((↑) : s → Ω) μ, σ x a = f a x := by
  classical
  obtain ⟨s, hs, hsm, hsexists⟩ := hexists.exists_measurable_mem
  choose σ hσ using fun x : s => hsexists x x.property
  refine ⟨s, hsm, ?_, σ, ?_⟩
  · exact (mem_ae_iff.mp hs)
  · intro a
    have h := (ae_restrict_iff_subtype hsm).mp (ae_restrict_of_ae (hagrees a))
    exact h.mono fun x hx => hx (σ x) (hσ x)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/DiagonalFiberRepresentations
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal CStarAlgebra
variable {A Ω H : Type*} [CStarAlgebra A] [TopologicalSpace.SeparableSpace A]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem exists_conull_diagonal_star_representations
    (σ : A →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (hσ : ∀ (b : A) (r : Set Ω) (hr : MeasurableSet r),
      σ b * l2Localization μ r hr = l2Localization μ r hr * σ b) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ sᶜ = 0 ∧
      ∃ ρ : ∀ _a : s, A →⋆ₐ[ℂ] (H →L[ℂ] H),
        (∀ (b : A) (f : Lp H 2 μ),
          ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ,
            σ b f a = ρ a b (f a)) ∧
        ∀ (b : A) (C : ℝ), 0 ≤ C →
          (‖σ b‖ ≤ C ↔ ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ, ‖ρ a b‖ ≤ C) := by
  let F : A → Ω → H →L[ℂ] H := fun b => diagonalField μ (σ b) (hσ b)
  have hact (b : A) (f : Lp H 2 μ) : ∀ᵐ a ∂μ, σ b f a = F b a (f a) :=
    diagonalField_action μ (σ b) (hσ b) f
  have hzero : ∀ᵐ a ∂μ, F 0 a = 0 :=
    pointwise_field_zero μ _ (by simpa only [map_zero] using hact 0)
  have hone : ∀ᵐ a ∂μ, F 1 a = 1 :=
    pointwise_field_one μ _ (by simpa only [map_one] using hact 1)
  have hadd (b c : A) : ∀ᵐ a ∂μ, F (b + c) a = F b a + F c a :=
    pointwise_field_add μ (σ b) (σ c) _ _ _ (hact b) (hact c)
      (by simpa only [map_add] using hact (b + c))
  have hmul (b c : A) : ∀ᵐ a ∂μ, F (b * c) a = F b a * F c a :=
    pointwise_field_mul μ (σ b) (σ c) _ _ _ (hact b) (hact c)
      (by simpa only [map_mul] using hact (b * c))
  have hnorm (b : A) : ∀ᵐ a ∂μ, ‖F b a‖ ≤ ‖b‖ :=
    .of_forall fun a => (diagonalField_norm μ (σ b) (hσ b) a).trans
      (NonUnitalStarAlgHom.norm_apply_le σ b)
  have hstar (b : A) : ∀ᵐ a ∂μ, F (star b) a = star (F b a) :=
    pointwise_field_star μ (σ b) (hσ b) _ _ (hact b)
      (by simpa only [map_star] using hact (star b))
  have hI : ∀ᵐ a ∂μ, F (algebraMap ℂ A Complex.I) a =
      algebraMap ℂ (H →L[ℂ] H) Complex.I := by
    have hσI : σ (algebraMap ℂ A Complex.I) = Complex.I • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have hi := pointwise_field_smul μ Complex.I 1 (F 1)
      (F (algebraMap ℂ A Complex.I))
      (by simpa only [map_one] using hact 1)
      (by simpa only [hσI] using
        hact (algebraMap ℂ A Complex.I))
    filter_upwards [hi, hone] with a ha ho
    simpa only [ho, Algebra.algebraMap_eq_smul_one] using ha
  obtain ⟨S, _, _, hexists, hagrees⟩ :=
    exists_dense_subring_ae_fiber_representations μ (fun _ => H)
      F hzero hone hadd hmul hnorm hstar hI
  obtain ⟨s, hsm, hsnull, ρ, hρ⟩ :=
    exists_conull_starRepresentations μ (fun _ => H) S F hexists hagrees
  have haction (b : A) (f : Lp H 2 μ) :
      ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ, σ b f a = ρ a b (f a) := by
    have h := (ae_restrict_iff_subtype hsm).mp (ae_restrict_of_ae (hact b f))
    filter_upwards [h, hρ b] with a ha hb
    rw [hb]
    exact ha
  refine ⟨s, hsm, hsnull, ρ, haction, ?_⟩
  intro b C hC
  constructor
  · intro hb
    have hn : ∀ᵐ (a : s) ∂Measure.comap ((↑) : s → Ω) μ, ‖F b a‖ ≤ ‖σ b‖ := by
      apply (ae_restrict_iff_subtype (μ := μ)
        (p := fun a : Ω => ‖F b a‖ ≤ ‖σ b‖) hsm).mp
      exact ae_restrict_of_ae (.of_forall (diagonalField_norm μ (σ b) (hσ b)))
    filter_upwards [hρ b, hn] with a ha hn
    rw [ha]
    exact hn.trans hb
  · exact norm_le_of_conull_pointwise_action μ (σ b) s hsm hsnull
      (fun a => ρ a b) (haction b) C hC
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/L2FiniteCopies
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def finiteCopyIsometry {n : ℕ} (i : Fin n) : H →ₗᵢ[ℂ] HilbertCopies H n where
  toLinearMap := ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin n => H) i)).toLinearMap
  norm_map' x := PiLp.norm_single 2 (fun _ : Fin n => H) i x
@[simp] theorem finiteCopyIsometry_apply {n : ℕ} (i : Fin n) (x : H) :
    finiteCopyIsometry (H := H) i x = PiLp.single 2 i x := rfl
def l2FiniteAssembly (n : ℕ) :
    HilbertCopies (Lp H 2 μ) n →L[ℂ] Lp (HilbertCopies H n) 2 μ :=
  sumColumns (fun i : Fin n => (l2MapIsometry μ (finiteCopyIsometry (H := H) i)).toContinuousLinearMap)
theorem l2FiniteAssembly_ae {n : ℕ} (f : HilbertCopies (Lp H 2 μ) n) :
    ∀ᵐ a ∂μ, ∀ i : Fin n, l2FiniteAssembly (H := H) μ n f a i = f i a := by
  have hparts : ∀ᵐ a ∂μ, ∀ i : Fin n,
      l2MapIsometry μ (finiteCopyIsometry (H := H) i) (f i) a = finiteCopyIsometry (H := H) i (f i a) :=
    eventually_countable_forall.mpr fun i => l2MapIsometry_ae μ (finiteCopyIsometry (H := H) i) (f i)
  have hsum := Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin n => l2MapIsometry μ (finiteCopyIsometry (H := H) i) (f i))
  filter_upwards [hparts, hsum] with a ha hs
  intro i
  rw [l2FiniteAssembly, sumColumns_apply]
  simp only [LinearIsometry.coe_toContinuousLinearMap]
  rw [hs]
  simp only [Finset.sum_apply, ha, finiteCopyIsometry_apply]
  simp
theorem l2FiniteAssembly_norm {n : ℕ} (f : HilbertCopies (Lp H 2 μ) n) :
    ‖l2FiniteAssembly (H := H) μ n f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2FiniteAssembly, sumColumns_apply,
    norm_sum_sq_of_pairwise_orthogonal, PiLp.norm_sq_eq_of_L2]
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℝ => t ^ 2) ((l2MapIsometry μ (finiteCopyIsometry (H := H) i)).norm_map (f i))
  · intro i j hij
    rw [L2.inner_def]
    calc
      (∫ a, inner ℂ (l2MapIsometry μ (finiteCopyIsometry (H := H) i) (f i) a)
          (l2MapIsometry μ (finiteCopyIsometry (H := H) j) (f j) a) ∂μ) = ∫ _a : Ω, (0 : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [l2MapIsometry_ae μ (finiteCopyIsometry (H := H) i) (f i),
          l2MapIsometry_ae μ (finiteCopyIsometry (H := H) j) (f j)] with a hi hj
        rw [hi, hj]
        simp only [finiteCopyIsometry_apply, PiLp.inner_apply, PiLp.single_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : k = i
        · subst k
          simp [hij]
        · simp [hki]
      _ = 0 := integral_zero _ _
def finiteCopyProjection {n : ℕ} (i : Fin n) : HilbertCopies H n →L[ℂ] H :=
  PiLp.proj 2 (fun _ : Fin n => H) i
def l2FiniteCoordinates (n : ℕ) :
    Lp (HilbertCopies H n) 2 μ →L[ℂ] HilbertCopies (Lp H 2 μ) n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => Lp H 2 μ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (finiteCopyProjection (H := H) i).compLpL 2 μ)
theorem l2FiniteCoordinates_ae {n : ℕ} (f : Lp (HilbertCopies H n) 2 μ) :
    ∀ᵐ a ∂μ, ∀ i : Fin n, l2FiniteCoordinates (H := H) μ n f i a = f a i :=
  eventually_countable_forall.mpr fun i =>
    (finiteCopyProjection (H := H) i).coeFn_compLpL (p := 2) (μ := μ) f
theorem l2FiniteAssembly_coordinates {n : ℕ} (f : Lp (HilbertCopies H n) 2 μ) :
    l2FiniteAssembly (H := H) μ n (l2FiniteCoordinates (H := H) μ n f) = f := by
  apply Lp.ext
  filter_upwards [l2FiniteAssembly_ae μ (l2FiniteCoordinates (H := H) μ n f),
    l2FiniteCoordinates_ae μ f] with a ha hb
  ext i
  exact (ha i).trans (hb i)
def l2FiniteCopiesEquiv (n : ℕ) :
    HilbertCopies (Lp H 2 μ) n ≃ₗᵢ[ℂ] Lp (HilbertCopies H n) 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (l2FiniteAssembly (H := H) μ n).toLinearMap
      norm_map' := l2FiniteAssembly_norm μ }
    (fun f => ⟨l2FiniteCoordinates (H := H) μ n f, l2FiniteAssembly_coordinates μ f⟩)
theorem l2FiniteCopiesEquiv_ae {n : ℕ} (f : HilbertCopies (Lp H 2 μ) n) :
    ∀ᵐ a ∂μ, ∀ i : Fin n, l2FiniteCopiesEquiv (H := H) μ n f a i = f i a :=
  l2FiniteAssembly_ae μ f
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Derivation/DiagonalMatrixNorm
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in theorem pointwise_action_commutes_localization
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (R : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (s : Set Ω) (hs : MeasurableSet s) :
    T * l2Localization μ s hs = l2Localization μ s hs * T := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [hR (l2Localization μ s hs f), hR f,
    l2Localization_ae μ s hs f, l2Localization_ae μ s hs (T f)] with a hl ht hf hout
  change T (l2Localization μ s hs f) a = l2Localization μ s hs (T f) a
  rw [hl, hout, hf]
  by_cases ha : a ∈ s
  · simpa only [Set.indicator_of_mem ha] using ht.symm
  · simp only [Set.indicator_of_notMem ha, map_zero]
variable [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
omit [CompleteSpace H] in theorem pointwise_field_norm_iff
    (T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (R : Ω → H →L[ℂ] H)
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (C : ℝ) (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ᵐ a ∂μ, ‖R a‖ ≤ C := by
  constructor
  · intro hTC
    have htest (x : H) : ∀ᵐ a ∂μ, ‖R a x‖ ≤ C * ‖x‖ := by
      have hb := diagonal_commutant_column_bound μ T
        (pointwise_action_commutes_localization μ T R hR) x
      filter_upwards [hb, pointwise_action_column μ T R hR x] with a ha he
      rw [he] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right hTC (norm_nonneg x))
    have hall : ∀ᵐ a ∂μ, ∀ n : ℕ,
        ‖R a (TopologicalSpace.denseSeq H n)‖ ≤ C * ‖TopologicalSpace.denseSeq H n‖ :=
      eventually_countable_forall.mpr fun n => htest (TopologicalSpace.denseSeq H n)
    filter_upwards [hall] with a ha
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro x
    exact (TopologicalSpace.denseRange_denseSeq H).induction_on x
      (isClosed_le (by fun_prop) (by fun_prop)) ha
  · intro hb
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro f
    have hglobal : ∀ᵐ a ∂μ, ‖T f a‖ ≤ C * ‖f a‖ := by
      filter_upwards [hR f, hb] with a ha hn
      rw [ha]
      exact ((R a).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    calc
      ‖T f‖ ≤ ‖(C : ℂ) • f‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hglobal, Lp.coeFn_smul (C : ℂ) f] with a ha he
        rw [he, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
        exact ha
      _ = C * ‖f‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
omit [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H] in theorem l2_matrix_action {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (R : Ω → Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hR : ∀ (i j : Fin n) (f : Lp H 2 μ),
      ∀ᵐ a ∂μ, X i j f a = R a i j (f a))
    (f : Lp (HilbertCopies H n) 2 μ) :
    ∀ᵐ a ∂μ, (l2FiniteCopiesEquiv (H := H) μ n).conjStarAlgEquiv (matrixOperator X) f a =
      matrixOperator (R a) (f a) := by
  let U := l2FiniteCopiesEquiv (H := H) μ n
  let x := U.symm f
  have hsums : ∀ᵐ a ∂μ, ∀ i : Fin n,
      (∑ j : Fin n, X i j (x j)) a = ∑ j : Fin n, X i j (x j) a :=
    eventually_countable_forall.mpr fun i =>
      (Lp.coeFn_finsetSum Finset.univ (fun j => X i j (x j))).mono fun a ha => by
        simpa only [Finset.sum_apply] using ha
  have hentries : ∀ᵐ a ∂μ, ∀ i j : Fin n, X i j (x j) a = R a i j (x j a) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j => hR i j (x j)
  filter_upwards [l2FiniteCopiesEquiv_ae μ (matrixOperator X x),
    l2FiniteCopiesEquiv_ae μ x, hsums, hentries] with a hout hx hsum he
  ext i
  change U (matrixOperator X x) a i = _
  rw [hout i, matrixOperator_apply, hsum i, matrixOperator_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [he i j]
  have hj : f a j = x j a := by simpa only [x, U, LinearIsometryEquiv.apply_symm_apply] using hx j
  rw [hj]
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1600000 in
theorem diagonal_matrix_norm_iff {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (Lp H 2 μ →L[ℂ] Lp H 2 μ))
    (R : Ω → Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hR : ∀ (i j : Fin n) (f : Lp H 2 μ),
      ∀ᵐ a ∂μ, X i j f a = R a i j (f a)) (C : ℝ) (hC : 0 ≤ C) :
    ‖matrixOperator X‖ ≤ C ↔ ∀ᵐ a ∂μ, ‖matrixOperator (R a)‖ ≤ C := by
  have hnorm : ‖(l2FiniteCopiesEquiv (H := H) μ n).conjStarAlgEquiv (matrixOperator X)‖ =
      ‖matrixOperator X‖ :=
    NonUnitalStarAlgHom.norm_map (l2FiniteCopiesEquiv (H := H) μ n).conjStarAlgEquiv
      (l2FiniteCopiesEquiv (H := H) μ n).conjStarAlgEquiv.injective _
  rw [← hnorm]
  exact pointwise_field_norm_iff μ _ _ (l2_matrix_action μ X R hR) C hC
variable {A : Type*} [CStarAlgebra A]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Tracial/IsometricMatrixExtension
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (J : H →ₗᵢ[ℂ] K)
theorem norm_matrix_isometricExtension {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    ‖matrixOperator (fun i j => isometricExtension J (X i j))‖ = ‖matrixOperator X‖ := by
  let L := mapCopies J.toContinuousLinearMap n
  let R := mapCopies J.toContinuousLinearMap.adjoint n
  have hL : ‖L‖ ≤ 1 := (norm_mapCopies_le _ _).trans J.norm_toContinuousLinearMap_le
  have hR : ‖R‖ ≤ 1 := (norm_mapCopies_le _ _).trans (by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using J.norm_toContinuousLinearMap_le)
  have hRL : R.comp L = ContinuousLinearMap.id ℂ (HilbertCopies H n) := by
    dsimp [R, L]
    rw [← mapCopies_comp_eq, J.adjoint_comp_self]
    exact mapCopies_id_eq n
  have hext : L.comp ((matrixOperator X).comp R) =
      matrixOperator (fun i j => isometricExtension J (X i j)) := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    change J (matrixOperator X (mapCopies J.toContinuousLinearMap.adjoint n x) i) = _
    rw [matrixOperator_apply (H := H) X
      (mapCopies J.toContinuousLinearMap.adjoint n x) i, map_sum]
    simpa only [isometricExtension, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, mapCopies_apply] using
      (matrixOperator_apply (H := K) (fun i j => isometricExtension J (X i j)) x i).symm
  rw [← hext]
  exact norm_split_extension L R hL hR hRL _
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ScalarHilbertSeparability
namespace OAI
noncomputable section
namespace KadisonSimilarity
open TopologicalSpace
instance scalarHilbertCoordinates_separable (ι : Type*) [Countable ι] :
    SeparableSpace (ScalarHilbertCoordinates ι) := by
  classical
  let s : Set (ScalarHilbertCoordinates ι) :=
    Set.range (fun i : ι => lp.single (E := fun _ : ι => ℂ) 2 i 1)
  have hs : IsSeparable (Submodule.span ℂ s : Set (ScalarHilbertCoordinates ι)) :=
    (Set.countable_range _).isSeparable.span
  have hd : closure (Submodule.span ℂ s : Set (ScalarHilbertCoordinates ι)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f)
    apply Filter.Eventually.of_forall
    intro t
    apply Submodule.sum_mem
    intro i _
    have hi : lp.single (E := fun _ : ι => ℂ) 2 i 1 ∈ Submodule.span ℂ s :=
      Submodule.subset_span ⟨i, rfl⟩
    simpa only [← lp.single_smul, smul_eq_mul, mul_one] using
      (Submodule.smul_mem (Submodule.span ℂ s) (f i) hi)
  exact isSeparable_univ_iff.mp (hd ▸ hs.closure)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonCommutantFields
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
variable {A H : Type*} [CommCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
omit [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace H] in theorem commutant_commutes_representation
    (T : (starSubalgebraCommutant π.range).toStarSubalgebra) (a : A) :
    (T : H →L[ℂ] H) * π a = π a * T := by
  have ht : (T : H →L[ℂ] H) ∈ starSubalgebraCommutant π.range := T.property
  rw [← SetLike.mem_coe, coe_starSubalgebraCommutant] at ht
  exact (ht (π a) ⟨a, rfl⟩).symm
def commonCommutantField
    (T : (starSubalgebraCommutant π.range).toStarSubalgebra) :
    WeakDual.characterSpace ℂ A → ScalarHilbertCoordinates D.generators →L[ℂ]
      ScalarHilbertCoordinates D.generators :=
  diagonalField (cyclicCommonBaseMeasure π D)
    (isometricExtension (cyclicCommonEmbedding π D) T)
    (commonExtension_commutes_localizations π D T (commutant_commutes_representation π T))
theorem commonCommutantField_action
    (T : (starSubalgebraCommutant π.range).toStarSubalgebra)
    (f : CommonCyclicHilbert π D) :
    ∀ᵐ x ∂cyclicCommonBaseMeasure π D,
      isometricExtension (cyclicCommonEmbedding π D) T f x = commonCommutantField π D T x (f x) :=
  diagonalField_action (cyclicCommonBaseMeasure π D) _ _ f
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CountableLpSubsequence
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [CompleteSpace H]
omit [CompleteSpace H] in theorem exists_countable_L2_ae_subsequence
    (f : ℕ → ℕ → Lp H 2 μ) (g : ℕ → Lp H 2 μ)
    (hf : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) :
    ∃ k : ℕ → ℕ, (∀ n, n ≤ k n) ∧
      ∀ᵐ a ∂μ, ∀ j, Tendsto (fun n => f (k n) j a) atTop (𝓝 (g j a)) := by
  have hex (n : ℕ) : ∃ k, n ≤ k ∧
      ∀ j ∈ Finset.range (n + 1), ‖f k j - g j‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hall : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (n + 1),
        ‖f k j - g j‖ < (1 / 2 : ℝ) ^ n := by
      apply (eventually_all_finset (Finset.range (n + 1))).mpr
      intro j _
      exact (tendsto_iff_norm_sub_tendsto_zero.mp (hf j)).eventually
        (gt_mem_nhds (by positivity))
    obtain ⟨k, hkn, hk⟩ := ((eventually_ge_atTop n).and hall).exists
    exact ⟨k, hkn, fun j hj => (hk j hj).le⟩
  choose k hk hfast using hex
  have hnorm (j : ℕ) : Summable (fun n => ‖f (k n) j - g j‖) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop j] with n hn
    simpa only [norm_norm] using hfast n j (Finset.mem_range.mpr (by omega))
  have hae (j : ℕ) : ∀ᵐ a ∂μ, Summable (fun n => ‖(f (k n) j - g j) a‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    · intro n; exact Lp.aestronglyMeasurable _
    simpa only [← Lp.enorm_def] using
      (tsum_enorm_ne_top_iff_summable_norm.mpr (hnorm j))
  refine ⟨k, hk, ?_⟩
  have heq : ∀ᵐ a ∂μ, ∀ j n,
      (f (k n) j - g j) a = f (k n) j a - g j a :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n =>
      Lp.coeFn_sub (f (k n) j) (g j)
  filter_upwards [eventually_countable_forall.mpr hae, heq] with a ha heq
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [heq] using (ha j).tendsto_atTop_zero
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/FieldWeakClosure
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [TopologicalSpace.SeparableSpace H]
theorem strong_tendsto_of_bounded_dense_columns
    (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H) (C : ℝ)
    (hbound : ∀ n, ‖T n‖ ≤ C)
    (hcol : ∀ j, Tendsto (fun n => T n (TopologicalSpace.denseSeq H j))
      atTop (𝓝 (S (TopologicalSpace.denseSeq H j)))) :
    ∀ x : H, Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
  have hequi : Equicontinuous (fun n x => T n x) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => C * r)
      (by simpa only [mul_zero] using (continuous_const_mul C).tendsto (0 : ℝ))
    intro x y n
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact ((T n).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
  intro x
  exact (TopologicalSpace.denseRange_denseSeq H).induction_on x
    (hequi.isClosed_setOfPred_tendsto S.continuous) hcol
variable [CompleteSpace H]
omit [TopologicalSpace.SeparableSpace H] in theorem vonNeumann_mem_of_strong_tendsto
    (P : VonNeumannAlgebra H) (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H)
    (hmem : ∀ n, T n ∈ P)
    (hlim : ∀ x : H, Tendsto (fun n => T n x) atTop (𝓝 (S x))) : S ∈ P := by
  rw [← P.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro A hA
  apply ContinuousLinearMap.ext
  intro x
  have hleft : Tendsto (fun n => A (T n x)) atTop (𝓝 (A (S x))) :=
    (A.continuous.tendsto (S x)).comp (hlim x)
  have heq : (fun n => A (T n x)) = (fun n => T n (A x)) := by
    funext n
    exact congrArg (fun R : H →L[ℂ] H => R x)
      (VonNeumannAlgebra.mem_commutant_iff.mp hA (T n) (hmem n)).symm
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft (hlim (A x))
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
theorem ae_field_mem_of_strong_approximation
    (P : Ω → VonNeumannAlgebra H)
    (T : ℕ → Lp H 2 μ →L[ℂ] Lp H 2 μ) (S : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (R : ℕ → Ω → H →L[ℂ] H) (Q : Ω → H →L[ℂ] H)
    (haction : ∀ n (f : Lp H 2 μ), ∀ᵐ a ∂μ, T n f a = R n a (f a))
    (hS : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, S f a = Q a (f a))
    (hstrong : ∀ f : Lp H 2 μ, Tendsto (fun n => T n f) atTop (𝓝 (S f)))
    (C : ℝ) (hbound : ∀ n, ∀ᵐ a ∂μ, ‖R n a‖ ≤ C)
    (hmem : ∀ n, ∀ᵐ a ∂μ, R n a ∈ P a) :
    ∀ᵐ a ∂μ, Q a ∈ P a := by
  let d := TopologicalSpace.denseSeq H
  obtain ⟨k, _, hlim⟩ := exists_countable_L2_ae_subsequence μ
    (fun n j => T n (Lp.const 2 μ (d j)))
    (fun j => S (Lp.const 2 μ (d j))) (fun j => hstrong _)
  have hsource : ∀ᵐ a ∂μ, ∀ j n,
      T (k n) (Lp.const 2 μ (d j)) a = R (k n) a (d j) :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n =>
      pointwise_action_column μ (T (k n)) (R (k n)) (haction (k n)) (d j)
  have htarget : ∀ᵐ a ∂μ, ∀ j,
      S (Lp.const 2 μ (d j)) a = Q a (d j) :=
    eventually_countable_forall.mpr fun j => pointwise_action_column μ S Q hS (d j)
  have hb : ∀ᵐ a ∂μ, ∀ n, ‖R n a‖ ≤ C :=
    eventually_countable_forall.mpr hbound
  have hm : ∀ᵐ a ∂μ, ∀ n, R n a ∈ P a :=
    eventually_countable_forall.mpr hmem
  filter_upwards [hlim, hsource, htarget, hb, hm] with a hlim hsource htarget hb hm
  have hcol : ∀ j, Tendsto (fun n => R (k n) a (TopologicalSpace.denseSeq H j))
      atTop (𝓝 (Q a (TopologicalSpace.denseSeq H j))) := by
    intro j
    have heq : (fun n => T (k n) (Lp.const 2 μ (d j)) a) =
        (fun n => R (k n) a (d j)) := funext (hsource j)
    have hj := hlim j
    rw [heq, htarget j] at hj
    exact hj
  exact vonNeumann_mem_of_strong_tendsto (P a) (fun n => R (k n) a) (Q a)
    (fun n => hm (k n))
    (strong_tendsto_of_bounded_dense_columns _ _ C (fun n => hb (k n)) hcol)
theorem ae_field_mem_of_norm_bounded_strong_approximation
    (P : Ω → VonNeumannAlgebra H)
    (T : ℕ → Lp H 2 μ →L[ℂ] Lp H 2 μ) (S : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (R : ℕ → Ω → H →L[ℂ] H) (Q : Ω → H →L[ℂ] H)
    (haction : ∀ n (f : Lp H 2 μ), ∀ᵐ a ∂μ, T n f a = R n a (f a))
    (hS : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, S f a = Q a (f a))
    (hstrong : ∀ f : Lp H 2 μ, Tendsto (fun n => T n f) atTop (𝓝 (S f)))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, ‖T n‖ ≤ C)
    (hmem : ∀ n, ∀ᵐ a ∂μ, R n a ∈ P a) :
    ∀ᵐ a ∂μ, Q a ∈ P a :=
  ae_field_mem_of_strong_approximation μ P T S R Q haction hS hstrong C
    (fun n => (pointwise_field_norm_iff μ (T n) (R n) (haction n) C hC).mp (hbound n)) hmem
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/KaplanskyStrongSequence
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter
open scoped Topology CStarAlgebra
variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem kaplansky_strong_sequence
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ) :
    ∃ a : ℕ → A, (∀ n, ‖a n‖ ≤ ‖T‖) ∧
      ∀ x : H, Tendsto (fun n => σ (a n) x) atTop (𝓝 (T x)) := by
  classical
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let d := TopologicalSpace.denseSeq H
  have hex (n : ℕ) : ∃ a : A, ‖a‖ ≤ ‖T‖ ∧
      ∀ x ∈ (Finset.range (n + 1)).image d, ‖σ a x - T x‖ < 1 / (n + 1 : ℝ) :=
    kaplansky_finite_approximation σ T hT _ _ (by positivity)
  choose a hnorm hclose using hex
  refine ⟨a, hnorm, ?_⟩
  apply strong_tendsto_of_bounded_dense_columns (fun n => σ (a n)) T ‖T‖
    (fun n => (NonUnitalStarAlgHom.norm_apply_le σ (a n)).trans (hnorm n))
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop j] with n hn
  apply (hclose n (d j) _).le
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
omit [TopologicalSpace.SeparableSpace H] in theorem isometricExtension_strong_tendsto
    (J : H →ₗᵢ[ℂ] K) (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H)
    (hstrong : ∀ x : H, Tendsto (fun n => T n x) atTop (𝓝 (S x))) :
    ∀ y : K, Tendsto (fun n => isometricExtension J (T n) y) atTop
      (𝓝 (isometricExtension J S y)) := by
  intro y
  change Tendsto (fun n => J (T n (J.toContinuousLinearMap.adjoint y))) atTop
    (𝓝 (J (S (J.toContinuousLinearMap.adjoint y))))
  exact (J.continuous.tendsto _).comp (hstrong _)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/IsometricFieldClosure
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A H F Ω : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
theorem ae_field_mem_of_isometric_representation_closure
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (P : Ω → VonNeumannAlgebra F) (R : A → Ω → F →L[ℂ] F)
    (hR : ∀ b (f : Lp F 2 μ), ∀ᵐ x ∂μ,
      isometricExtension J (σ b) f x = R b x (f x))
    (hmem : ∀ b, ∀ᵐ x ∂μ, R b x ∈ P x)
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ)
    (Q : Ω → F →L[ℂ] F)
    (hQ : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J T f x = Q x (f x)) :
    ∀ᵐ x ∂μ, Q x ∈ P x := by
  obtain ⟨b, hbound, hstrong⟩ := kaplansky_strong_sequence σ T hT
  apply ae_field_mem_of_norm_bounded_strong_approximation μ P
    (fun n => isometricExtension J (σ (b n))) (isometricExtension J T)
    (fun n => R (b n)) Q (fun n => hR (b n)) hQ
    (isometricExtension_strong_tendsto J (fun n => σ (b n)) T hstrong)
    ‖T‖ (norm_nonneg T) ?_ (fun n => hmem (b n))
  intro n
  rw [isometricExtension_norm]
  exact (NonUnitalStarAlgHom.norm_apply_le σ (b n)).trans (hbound n)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ConullFieldExtension
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {Ω F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (μ : Measure Ω) (s : Set Ω)
def zeroExtendOperatorField (Q : s → F →L[ℂ] F) (x : Ω) : F →L[ℂ] F := by
  classical
  exact if h : x ∈ s then Q ⟨x, h⟩ else 0
theorem zeroExtendOperatorField_action (hs : MeasurableSet s) (hnull : μ sᶜ = 0)
    (T : Lp F 2 μ →L[ℂ] Lp F 2 μ) (Q : s → F →L[ℂ] F)
    (hQ : ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ, T f x = Q x (f x)) :
    ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, T f x = zeroExtendOperatorField s Q x (f x) := by
  intro f
  have hmem : ∀ᵐ x ∂μ, x ∈ s := by
    rw [ae_iff]
    exact hnull
  have hr : ∀ᵐ x ∂μ.restrict s, T f x = zeroExtendOperatorField s Q x (f x) := by
    apply (ae_restrict_iff_subtype hs).mpr
    filter_upwards [hQ f] with x hx
    simpa only [zeroExtendOperatorField, dif_pos x.property] using hx
  filter_upwards [hmem, ae_imp_of_ae_restrict hr] with x hx hh
  exact hh hx
variable [CompleteSpace F]
omit [MeasurableSpace Ω] in theorem zeroExtendOperatorField_mem
    (P : Ω → VonNeumannAlgebra F) (Q : s → F →L[ℂ] F)
    (hQ : ∀ x : s, Q x ∈ P x) :
    ∀ x, zeroExtendOperatorField s Q x ∈ P x := by
  intro x
  by_cases hx : x ∈ s
  · simpa only [zeroExtendOperatorField, dif_pos hx] using hQ ⟨x, hx⟩
  · simp only [zeroExtendOperatorField, dif_neg hx]
    exact (P x).toStarSubalgebra.zero_mem
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/UnitalizedExtension
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (J : H →ₗᵢ[ℂ] K)
def isometricExtensionHom : (H →L[ℂ] H) →⋆ₙₐ[ℂ] (K →L[ℂ] K) where
  toFun := isometricExtension J
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    simp [isometricExtension]
  map_add' := isometricExtension_add J
  map_mul' := isometricExtension_mul J
  map_smul' := by
    intro c T
    apply ContinuousLinearMap.ext
    intro x
    simp [isometricExtension]
  map_star' := isometricExtension_star J
variable {B : Type*} [CStarAlgebra B] (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
theorem separable_unitization [TopologicalSpace.SeparableSpace B] :
    TopologicalSpace.SeparableSpace (Unitization ℂ B) :=
  (Unitization.uniformEquivProd.symm.surjective.denseRange).separableSpace
    Unitization.uniformEquivProd.symm.continuous
def unitalizedExtension : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  Unitization.starLift ((isometricExtensionHom J).comp σ.toNonUnitalStarAlgHom)
@[simp] theorem unitalizedExtension_inr (b : B) :
    unitalizedExtension J σ (Unitization.inr b) = isometricExtension J (σ b) := by
  change algebraMap ℂ (K →L[ℂ] K) 0 + isometricExtension J (σ b) = _
  simp
theorem unitalizedExtension_apply (b : Unitization ℂ B) :
    unitalizedExtension J σ b = b.fst • (1 : K →L[ℂ] K) +
      isometricExtension J (σ b.snd) := by
  change algebraMap ℂ (K →L[ℂ] K) b.fst + isometricExtension J (σ b.snd) = _
  rw [Algebra.algebraMap_eq_smul_one]
theorem unitalizedExtension_commutes (R : K →L[ℂ] K)
    (hR : ∀ b, isometricExtension J (σ b) * R = R * isometricExtension J (σ b))
    (b : Unitization ℂ B) :
    unitalizedExtension J σ b * R = R * unitalizedExtension J σ b := by
  rw [unitalizedExtension_apply, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, hR]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ProjectionFieldReduction
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
instance normedClosedSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : ClosedSubmodule ℂ E) : NormedAddCommGroup L :=
  inferInstanceAs (NormedAddCommGroup L.toSubmodule)
instance innerClosedSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : ClosedSubmodule ℂ E) : InnerProductSpace ℂ L :=
  inferInstanceAs (InnerProductSpace ℂ L.toSubmodule)
instance completeClosedSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : ClosedSubmodule ℂ E) : CompleteSpace L :=
  L.isClosed'.completeSpace_coe
def projectionFiber (p : H →L[ℂ] H) (hp : IsStarProjection p) : ClosedSubmodule ℂ H :=
  ⟨p.range, ContinuousLinearMap.IsIdempotentElem.isClosed_range hp.isIdempotentElem⟩
def projectionFiberInclusion (p : H →L[ℂ] H) (hp : IsStarProjection p) :
    projectionFiber p hp →ₗᵢ[ℂ] H := (projectionFiber p hp).toSubmodule.subtypeₗᵢ
def projectionFiberRetraction (p : H →L[ℂ] H) (hp : IsStarProjection p) :
    H →L[ℂ] projectionFiber p hp := p.codRestrict _ (fun x => ⟨x, rfl⟩)
theorem projectionFiber_fixed (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (x : projectionFiber p hp) : p (x : H) = x := by
  obtain ⟨y, hy⟩ := x.property
  change p.toLinearMap y = (x : H) at hy
  rw [← hy]
  exact congrArg (fun T : H →L[ℂ] H => T y) hp.isIdempotentElem.eq
@[simp] theorem projectionFiberRetraction_inclusion (p : H →L[ℂ] H) (hp : IsStarProjection p) :
    (projectionFiberRetraction p hp).comp (projectionFiberInclusion p hp).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (projectionFiber p hp) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact projectionFiber_fixed p hp x
theorem norm_projectionFiberRetraction_le (p : H →L[ℂ] H) (hp : IsStarProjection p) :
    ‖projectionFiberRetraction p hp‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖p x‖ ≤ 1 * ‖x‖
  exact (p.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (norm_projection_le_one p hp.isSelfAdjoint.star_eq hp.isIdempotentElem.eq) (norm_nonneg x))
def projectionFiberCompression (p : H →L[ℂ] H) (hp : IsStarProjection p) (T : H →L[ℂ] H) :
    projectionFiber p hp →L[ℂ] projectionFiber p hp :=
  (projectionFiberRetraction p hp).comp (T.comp (projectionFiberInclusion p hp).toContinuousLinearMap)
theorem projectionFiberCompression_extension
    (p : H →L[ℂ] H) (hp : IsStarProjection p) (T : H →L[ℂ] H)
    (hleft : p * T = T) (hright : T * p = T) :
    (projectionFiberInclusion p hp).toContinuousLinearMap.comp
      ((projectionFiberCompression p hp T).comp (projectionFiberRetraction p hp)) = T := by
  apply ContinuousLinearMap.ext
  intro x
  change p (T (p x)) = T x
  have hl := congrArg (fun A : H →L[ℂ] H => A (p x)) hleft
  have hr := congrArg (fun A : H →L[ℂ] H => A x) hright
  exact hl.trans hr
theorem norm_projectionFiberCompression
    (p : H →L[ℂ] H) (hp : IsStarProjection p) (T : H →L[ℂ] H)
    (hleft : p * T = T) (hright : T * p = T) :
    ‖projectionFiberCompression p hp T‖ = ‖T‖ := by
  have h := norm_split_extension (projectionFiberInclusion p hp).toContinuousLinearMap
    (projectionFiberRetraction p hp)
    (projectionFiberInclusion p hp).norm_toContinuousLinearMap_le
    (norm_projectionFiberRetraction_le p hp) (projectionFiberRetraction_inclusion p hp)
    (projectionFiberCompression p hp T)
  rw [projectionFiberCompression_extension p hp T hleft hright] at h
  exact h.symm
theorem norm_matrix_projectionFiberCompression
    (p : H →L[ℂ] H) (hp : IsStarProjection p) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hleft : ∀ i j, p * X i j = X i j) (hright : ∀ i j, X i j * p = X i j) :
    ‖matrixOperator (fun i j => projectionFiberCompression p hp (X i j))‖ =
      ‖matrixOperator X‖ := by
  let J := mapCopies (projectionFiberInclusion p hp).toContinuousLinearMap n
  let R := mapCopies (projectionFiberRetraction p hp) n
  have hJ : ‖J‖ ≤ 1 := (norm_mapCopies_le _ _).trans
    (projectionFiberInclusion p hp).norm_toContinuousLinearMap_le
  have hR : ‖R‖ ≤ 1 := (norm_mapCopies_le _ _).trans
    (norm_projectionFiberRetraction_le p hp)
  have hRJ : R.comp J = ContinuousLinearMap.id ℂ (HilbertCopies (projectionFiber p hp) n) := by
    dsimp [R, J]
    rw [← mapCopies_comp_eq, projectionFiberRetraction_inclusion, mapCopies_id_eq]
  have hext : J.comp
      ((matrixOperator (fun i j => projectionFiberCompression p hp (X i j))).comp R) =
        matrixOperator X := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    change ((projectionFiberInclusion p hp).toContinuousLinearMap
      ((matrixOperator (fun i j => projectionFiberCompression p hp (X i j)))
        (mapCopies (projectionFiberRetraction p hp) n x) i)) = _
    rw [matrixOperator_apply (H := projectionFiber p hp)
      (fun i j => projectionFiberCompression p hp (X i j))
      (mapCopies (projectionFiberRetraction p hp) n x) i, map_sum]
    rw [matrixOperator_apply (H := H) X x i]
    apply Finset.sum_congr rfl
    intro j _
    rw [mapCopies_apply]
    change p (X i j (p (x j))) = X i j (x j)
    have h := congrArg (fun T : H →L[ℂ] H => T (p (x j))) (hleft i j)
    have h' := congrArg (fun T : H →L[ℂ] H => T (x j)) (hright i j)
    exact h.trans h'
  have h := norm_split_extension J R hJ hR hRJ
    (matrixOperator (fun i j => projectionFiberCompression p hp (X i j)))
  rw [hext] at h
  exact h.symm
theorem projectionFiber_invariant (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (T : H →L[ℂ] H) (hcomm : Commute p T) :
    ∀ x ∈ projectionFiber p hp, T x ∈ projectionFiber p hp := by
  rintro x ⟨y, rfl⟩
  refine ⟨T y, ?_⟩
  exact congrArg (fun A : H →L[ℂ] H => A y) hcomm.eq
def projectionFiberAction (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (T : H →L[ℂ] H) (hcomm : Commute p T) :
    projectionFiber p hp →L[ℂ] projectionFiber p hp :=
  T.restrict (projectionFiber_invariant p hp T hcomm)
theorem projectionFiberAction_eq_compression (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (T : H →L[ℂ] H) (hcomm : Commute p T) :
    projectionFiberAction p hp T hcomm = projectionFiberCompression p hp T := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact (projectionFiber_fixed p hp (projectionFiberAction p hp T hcomm x)).symm
variable {A : Type*} [CStarAlgebra A]
section Fields
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [TopologicalSpace.SeparableSpace H]
omit [CompleteSpace H] in theorem ae_field_left_support
    (P T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (p R : Ω → H →L[ℂ] H)
    (hP : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, P f a = p a (f a))
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (hPT : P * T = T) : ∀ᵐ a ∂μ, p a * R a = R a := by
  have h := pointwise_field_mul μ P T p R R hP hR (by simpa only [hPT] using hR)
  exact h.mono fun _ ha => ha.symm
omit [CompleteSpace H] in theorem ae_field_right_support
    (P T : Lp H 2 μ →L[ℂ] Lp H 2 μ) (p R : Ω → H →L[ℂ] H)
    (hP : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, P f a = p a (f a))
    (hR : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, T f a = R a (f a))
    (hTP : T * P = T) : ∀ᵐ a ∂μ, R a * p a = R a := by
  have h := pointwise_field_mul μ T P R p R hR hP (by simpa only [hTP] using hR)
  exact h.mono fun _ ha => ha.symm
end Fields
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/UnitizationProjection
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {B K : Type*} [CStarAlgebra B]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem unitization_old_unit_commutes (b : Unitization ℂ B) :
    Commute (Unitization.inr (1 : B)) b := by
  apply Unitization.ext
  · simp
  · simp [add_comm]
def unitizationProjection (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) : K →L[ℂ] K :=
  ρ (Unitization.inr (1 : B))
theorem unitizationProjection_isStarProjection
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsStarProjection (unitizationProjection ρ) := by
  have h : IsStarProjection (Unitization.inr (1 : B) : Unitization ℂ B) := by
    rw [Unitization.isStarProjection_inr_iff]
    exact IsStarProjection.one B
  exact h.map ρ
theorem unitizationProjection_commutes
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : Unitization ℂ B) :
    Commute (unitizationProjection ρ) (ρ b) :=
  (unitization_old_unit_commutes b).map ρ
def unitizationRangeRepresentation (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    B →⋆ₐ[ℂ]
      (projectionFiber (unitizationProjection ρ) (unitizationProjection_isStarProjection ρ) →L[ℂ]
        projectionFiber (unitizationProjection ρ) (unitizationProjection_isStarProjection ρ)) where
  toFun b := projectionFiberAction (unitizationProjection ρ)
    (unitizationProjection_isStarProjection ρ) (ρ (Unitization.inr b))
    (unitizationProjection_commutes ρ _)
  map_zero' := by ext x; simp; rfl
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact projectionFiber_fixed _ _ x
  map_add' a b := by ext x; simp; rfl
  map_mul' a b := by
    ext x
    simp [Unitization.inr_mul, mul_apply_eq_comp]; rfl
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (Unitization.inr (algebraMap ℂ B c)) (x : K) = c • (x : K)
    have heq : (Unitization.inr (algebraMap ℂ B c) : Unitization ℂ B) =
        c • Unitization.inr (1 : B) := by
      rw [Algebra.algebraMap_eq_smul_one, Unitization.inr_smul]
    rw [heq, map_smul]
    change c • (unitizationProjection ρ (x : K)) = c • (x : K)
    rw [projectionFiber_fixed]
  map_star' a := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ (y : K) (ρ (Unitization.inr (star a)) (x : K)) =
      inner ℂ y ((projectionFiberAction _ _ (ρ (Unitization.inr a)) _).adjoint x)
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (y : K) (ρ (Unitization.inr (star a)) (x : K)) =
      inner ℂ (ρ (Unitization.inr a) (y : K)) (x : K)
    rw [Unitization.inr_star, map_star]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CompressedBicommutant
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H K A : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra A] (J : H →ₗᵢ[ℂ] K)
theorem adjoint_isometricExtension_apply (T : H →L[ℂ] H) (y : K) :
    J.toContinuousLinearMap.adjoint (isometricExtension J T y) =
      T (J.toContinuousLinearMap.adjoint y) := by
  have h (x : H) : J.toContinuousLinearMap.adjoint (J x) = x :=
    congrArg (fun U : H →L[ℂ] H => U x) J.adjoint_comp_self
  change J.toContinuousLinearMap.adjoint
    (J (T (J.toContinuousLinearMap.adjoint y))) = _
  exact h _
theorem compression_commutes_of_isometricExtension_commutes
    (T : H →L[ℂ] H) (Q : K →L[ℂ] K)
    (hcomm : isometricExtension J T * Q = Q * isometricExtension J T) :
    T * (J.toContinuousLinearMap.adjoint.comp (Q.comp J.toContinuousLinearMap)) =
      (J.toContinuousLinearMap.adjoint.comp (Q.comp J.toContinuousLinearMap)) * T := by
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg
    (fun U : K →L[ℂ] K => J.toContinuousLinearMap.adjoint (U (J x))) hcomm
  simpa only [mul_apply_eq_comp, adjoint_isometricExtension_apply,
    isometricExtension_on_range, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap] using h
theorem compression_mem_of_extended_commutant
    (P : VonNeumannAlgebra H) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hcomm : ∀ T : H →L[ℂ] H, T ∈ P.commutant →
      ∀ a : A, isometricExtension J T * σ a = σ a * isometricExtension J T)
    (Q : K →L[ℂ] K) (hQ : Q ∈ representationVonNeumannAlgebra σ) :
    J.toContinuousLinearMap.adjoint.comp (Q.comp J.toContinuousLinearMap) ∈ P := by
  rw [← P.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T hT
  have hET : isometricExtension J T ∈
      (representationVonNeumannAlgebra σ).commutant := by
    apply (mem_representation_commutant_iff σ _).mpr
    rintro _ ⟨a, rfl⟩
    exact (hcomm T hT a).symm
  apply compression_commutes_of_isometricExtension_commutes J T Q
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hET Q hQ).symm
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/UnitizationFiberClosure
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem projectionFiberRetraction_eq_adjoint (p : K →L[ℂ] K) (hp : IsStarProjection p) :
    projectionFiberRetraction p hp =
      (projectionFiberInclusion p hp).toContinuousLinearMap.adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change inner ℂ (p x) (y : K) = inner ℂ x (y : K)
  have hadjoint : p.adjoint = p := hp.isSelfAdjoint.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right p x (y : K), hadjoint,
    projectionFiber_fixed]
theorem isometricExtension_projectionFiberCompression
    (p : K →L[ℂ] K) (hp : IsStarProjection p) (T : K →L[ℂ] K)
    (hleft : p * T = T) (hright : T * p = T) :
    isometricExtension (projectionFiberInclusion p hp)
      (projectionFiberCompression p hp T) = T := by
  rw [isometricExtension, ← projectionFiberRetraction_eq_adjoint,
    ContinuousLinearMap.comp_assoc]
  exact projectionFiberCompression_extension p hp T hleft hright
variable {B : Type*} [CStarAlgebra B]
theorem unitization_inr_left_support
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : B) :
    unitizationProjection ρ * ρ (Unitization.inr b) = ρ (Unitization.inr b) := by
  change ρ (Unitization.inr (1 : B)) * ρ (Unitization.inr b) = _
  rw [← map_mul, ← Unitization.inr_mul, one_mul]
theorem unitization_inr_right_support
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : B) :
    ρ (Unitization.inr b) * unitizationProjection ρ = ρ (Unitization.inr b) := by
  change ρ (Unitization.inr b) * ρ (Unitization.inr (1 : B)) = _
  rw [← map_mul, ← Unitization.inr_mul, mul_one]
theorem unitizationRangeRepresentation_eq_compression
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : B) :
    unitizationRangeRepresentation ρ b =
      projectionFiberCompression (unitizationProjection ρ)
        (unitizationProjection_isStarProjection ρ) (ρ (Unitization.inr b)) :=
  projectionFiberAction_eq_compression _ _ _ (unitizationProjection_commutes ρ _)
theorem isometricExtension_unitizationRangeRepresentation
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : B) :
    isometricExtension (projectionFiberInclusion (unitizationProjection ρ)
      (unitizationProjection_isStarProjection ρ)) (unitizationRangeRepresentation ρ b) =
      ρ (Unitization.inr b) := by
  rw [unitizationRangeRepresentation_eq_compression]
  exact isometricExtension_projectionFiberCompression _ _ _
    (unitization_inr_left_support ρ b) (unitization_inr_right_support ρ b)
theorem unitization_representation_decomposition
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : Unitization ℂ B) :
    ρ a = a.fst • (1 : K →L[ℂ] K) + ρ (Unitization.inr a.snd) := by
  calc
    ρ a = ρ (Unitization.inl a.fst + Unitization.inr a.snd) :=
      congrArg ρ (Unitization.inl_fst_add_inr_snd_eq a).symm
    _ = _ := by
      rw [map_add, ← Unitization.algebraMap_eq_inl]
      exact congrArg (fun T : K →L[ℂ] K => T + ρ (Unitization.inr a.snd))
        ((ρ.commutes a.fst).trans (Algebra.algebraMap_eq_smul_one a.fst))
theorem unitizationRange_commutant_extension_commutes
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (T : projectionFiber (unitizationProjection ρ) (unitizationProjection_isStarProjection ρ)
      →L[ℂ] projectionFiber (unitizationProjection ρ) (unitizationProjection_isStarProjection ρ))
    (hT : T ∈ (representationVonNeumannAlgebra (unitizationRangeRepresentation ρ)).commutant)
    (a : Unitization ℂ B) :
    isometricExtension (projectionFiberInclusion (unitizationProjection ρ)
      (unitizationProjection_isStarProjection ρ)) T * ρ a =
      ρ a * isometricExtension (projectionFiberInclusion (unitizationProjection ρ)
        (unitizationProjection_isStarProjection ρ)) T := by
  have hinr (b : B) :
      isometricExtension (projectionFiberInclusion (unitizationProjection ρ)
        (unitizationProjection_isStarProjection ρ)) T * ρ (Unitization.inr b) =
      ρ (Unitization.inr b) * isometricExtension
        (projectionFiberInclusion (unitizationProjection ρ)
          (unitizationProjection_isStarProjection ρ)) T := by
    have h := congrArg (isometricExtension (projectionFiberInclusion
      (unitizationProjection ρ) (unitizationProjection_isStarProjection ρ)))
      (VonNeumannAlgebra.mem_commutant_iff.mp hT
        (unitizationRangeRepresentation ρ b)
        (mem_representationVonNeumannAlgebra (unitizationRangeRepresentation ρ) b)).symm
    simpa only [isometricExtension_mul,
      isometricExtension_unitizationRangeRepresentation] using h
  rw [unitization_representation_decomposition ρ a, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hinr]
theorem unitizationFiberCompression_mem
    (ρ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (Q : K →L[ℂ] K) (hQ : Q ∈ representationVonNeumannAlgebra ρ) :
    projectionFiberCompression (unitizationProjection ρ)
      (unitizationProjection_isStarProjection ρ) Q ∈
        representationVonNeumannAlgebra (unitizationRangeRepresentation ρ) := by
  rw [projectionFiberCompression, projectionFiberRetraction_eq_adjoint]
  exact compression_mem_of_extended_commutant
    (projectionFiberInclusion (unitizationProjection ρ) (unitizationProjection_isStarProjection ρ))
    (representationVonNeumannAlgebra (unitizationRangeRepresentation ρ)) ρ
    (unitizationRange_commutant_extension_commutes ρ) Q hQ
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ProjectionFieldClosure
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
variable {B H F Ω : Type*} [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
theorem ae_unitization_field_mem_of_isometric_closure
    (s : Set Ω) (hs : MeasurableSet s) (hnull : μ sᶜ = 0)
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F))
    (hρ : ∀ b : B, ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J (σ b) f x = ρ x (Unitization.inr b) (f x))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ)
    (Q : s → F →L[ℂ] F)
    (hQ : ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J T f x = Q x (f x)) :
    ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
      Q x ∈ representationVonNeumannAlgebra (ρ x) := by
  classical
  let P : Ω → VonNeumannAlgebra F := fun x =>
    if hx : x ∈ s then representationVonNeumannAlgebra (ρ ⟨x, hx⟩)
    else starSubalgebraCommutant (⊤ : StarSubalgebra ℂ (F →L[ℂ] F))
  let R : B → Ω → F →L[ℂ] F := fun b =>
    zeroExtendOperatorField s (fun x => ρ x (Unitization.inr b))
  have hR : ∀ b (f : Lp F 2 μ), ∀ᵐ x ∂μ,
      isometricExtension J (σ b) f x = R b x (f x) := fun b =>
    zeroExtendOperatorField_action μ s hs hnull _ _ (hρ b)
  have hmem : ∀ b, ∀ᵐ x ∂μ, R b x ∈ P x := by
    intro b
    apply Filter.Eventually.of_forall
    apply zeroExtendOperatorField_mem s P
    intro x
    simpa only [P, dif_pos x.property] using
      mem_representationVonNeumannAlgebra (ρ x) (Unitization.inr b)
  have hQ' : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
      isometricExtension J T f x = zeroExtendOperatorField s Q x (f x) :=
    zeroExtendOperatorField_action μ s hs hnull _ _ hQ
  have hm := ae_field_mem_of_isometric_representation_closure μ J σ P R hR hmem
    T hT (zeroExtendOperatorField s Q) hQ'
  have hmOn := (ae_restrict_iff_subtype hs).mp (ae_restrict_of_ae hm)
  filter_upwards [hmOn] with x hx
  simpa only [zeroExtendOperatorField, dif_pos x.property, P] using hx
theorem ae_projection_field_mem_of_isometric_closure
    (s : Set Ω) (hs : MeasurableSet s) (hnull : μ sᶜ = 0)
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F))
    (hρ : ∀ b : B, ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J (σ b) f x = ρ x (Unitization.inr b) (f x))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ)
    (Q : s → F →L[ℂ] F)
    (hQ : ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J T f x = Q x (f x)) :
    ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
      projectionFiberCompression (unitizationProjection (ρ x))
        (unitizationProjection_isStarProjection (ρ x)) (Q x) ∈
          representationVonNeumannAlgebra (unitizationRangeRepresentation (ρ x)) := by
  filter_upwards [ae_unitization_field_mem_of_isometric_closure
    μ s hs hnull J σ ρ hρ T hT Q hQ] with x hx
  exact unitizationFiberCompression_mem (ρ x) (Q x) hx
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/NonunitalRangeRepresentation
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {B K : Type*} [CStarAlgebra B]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def nonunitalUnitProjection (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) : K →L[ℂ] K := ρ 1
theorem nonunitalUnitProjection_isStarProjection (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    IsStarProjection (nonunitalUnitProjection ρ) :=
  (IsStarProjection.one B).map ρ
theorem nonunitalUnitProjection_commutes (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (b : B) :
    Commute (nonunitalUnitProjection ρ) (ρ b) := by
  change ρ 1 * ρ b = ρ b * ρ 1
  rw [← map_mul, ← map_mul, one_mul, mul_one]
def nonunitalRangeRepresentation (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    B →⋆ₐ[ℂ]
      (projectionFiber (nonunitalUnitProjection ρ) (nonunitalUnitProjection_isStarProjection ρ) →L[ℂ]
        projectionFiber (nonunitalUnitProjection ρ) (nonunitalUnitProjection_isStarProjection ρ)) where
  toFun b := projectionFiberAction (nonunitalUnitProjection ρ)
    (nonunitalUnitProjection_isStarProjection ρ) (ρ b) (nonunitalUnitProjection_commutes ρ b)
  map_zero' := by ext x; simp; rfl
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact projectionFiber_fixed _ _ x
  map_add' a b := by ext x; simp; rfl
  map_mul' a b := by ext x; simp [mul_apply_eq_comp]; rfl
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (algebraMap ℂ B c) (x : K) = c • (x : K)
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    change c • (nonunitalUnitProjection ρ (x : K)) = c • (x : K)
    rw [projectionFiber_fixed]
  map_star' a := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ (y : K) (ρ (star a) (x : K)) =
      inner ℂ y ((projectionFiberAction _ _ (ρ a) _).adjoint x)
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (y : K) (ρ (star a) (x : K)) = inner ℂ (ρ a (y : K)) (x : K)
    rw [map_star]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
@[simp] theorem nonunitalRangeRepresentation_coe
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (b : B)
    (x : projectionFiber (nonunitalUnitProjection ρ) (nonunitalUnitProjection_isStarProjection ρ)) :
    (nonunitalRangeRepresentation ρ b x : K) = ρ b (x : K) := rfl
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ConullRepresentationExtension
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {Ω B F : Type*} [CStarAlgebra B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (s : Set Ω)
def zeroExtendNonunitalRepresentation
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F))
    (x : Ω) : B →⋆ₙₐ[ℂ] (F →L[ℂ] F) := by
  classical
  exact if h : x ∈ s then
    (ρ ⟨x, h⟩).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ B)
  else 0
theorem zeroExtendNonunitalRepresentation_apply
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F)) (b : B) (x : Ω) :
    zeroExtendNonunitalRepresentation s ρ x b =
      zeroExtendOperatorField s (fun y => ρ y (Unitization.inr b)) x := by
  classical
  by_cases hx : x ∈ s
  · simp only [zeroExtendNonunitalRepresentation, zeroExtendOperatorField, dif_pos hx,
      NonUnitalStarAlgHom.comp_apply,
      Unitization.inrNonUnitalStarAlgHom_apply]
    rfl
  · simp only [zeroExtendNonunitalRepresentation, zeroExtendOperatorField, dif_neg hx,
      NonUnitalStarAlgHom.zero_apply]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CompressedFieldNorm
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {H F Ω : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (J : H →ₗᵢ[ℂ] Lp F 2 μ)
  (p : Ω → F →L[ℂ] F) (hp : ∀ x, IsStarProjection (p x))
  (hP : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J 1 f x = p x (f x))
include hP
theorem ae_isometric_field_left_support
    (T : H →L[ℂ] H) (R : Ω → F →L[ℂ] F)
    (hR : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J T f x = R x (f x)) :
    ∀ᵐ x ∂μ, p x * R x = R x := by
  apply ae_field_left_support μ _ _ p R hP hR
  rw [← isometricExtension_mul, one_mul]
theorem ae_isometric_field_right_support
    (T : H →L[ℂ] H) (R : Ω → F →L[ℂ] F)
    (hR : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J T f x = R x (f x)) :
    ∀ᵐ x ∂μ, R x * p x = R x := by
  apply ae_field_right_support μ _ _ p R hP hR
  rw [← isometricExtension_mul, mul_one]
theorem norm_le_iff_compressed_field
    (T : H →L[ℂ] H) (R : Ω → F →L[ℂ] F)
    (hR : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J T f x = R x (f x))
    (C : ℝ) (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ᵐ x ∂μ, ‖projectionFiberCompression (p x) (hp x) (R x)‖ ≤ C := by
  have hn := pointwise_field_norm_iff μ (isometricExtension J T) R hR C hC
  rw [isometricExtension_norm] at hn
  have hc : ∀ᵐ x ∂μ, ‖projectionFiberCompression (p x) (hp x) (R x)‖ = ‖R x‖ := by
    filter_upwards [ae_isometric_field_left_support μ J p hP T R hR,
      ae_isometric_field_right_support μ J p hP T R hR] with x hl hr
    exact norm_projectionFiberCompression (p x) (hp x) (R x) hl hr
  constructor
  · intro h
    filter_upwards [hn.mp h, hc] with x hx he
    exact he.le.trans hx
  · intro h
    apply hn.mpr
    filter_upwards [h, hc] with x hx he
    exact he.symm.le.trans hx
theorem matrix_norm_le_iff_compressed_field {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (R : Matrix (Fin n) (Fin n) (Ω → F →L[ℂ] F))
    (hR : ∀ i j (f : Lp F 2 μ), ∀ᵐ x ∂μ,
      isometricExtension J (T i j) f x = R i j x (f x))
    (C : ℝ) (hC : 0 ≤ C) :
    ‖matrixOperator T‖ ≤ C ↔ ∀ᵐ x ∂μ,
      ‖matrixOperator (fun i j => projectionFiberCompression (p x) (hp x) (R i j x))‖ ≤ C := by
  have hn := diagonal_matrix_norm_iff μ (fun i j => isometricExtension J (T i j))
    (fun x i j => R i j x) hR C hC
  rw [norm_matrix_isometricExtension] at hn
  have hl : ∀ᵐ x ∂μ, ∀ i j, p x * R i j x = R i j x :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j =>
      ae_isometric_field_left_support μ J p hP (T i j) (R i j) (hR i j)
  have hr : ∀ᵐ x ∂μ, ∀ i j, R i j x * p x = R i j x :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j =>
      ae_isometric_field_right_support μ J p hP (T i j) (R i j) (hR i j)
  have hc : ∀ᵐ x ∂μ,
      ‖matrixOperator (fun i j => projectionFiberCompression (p x) (hp x) (R i j x))‖ =
        ‖matrixOperator (fun i j => R i j x)‖ := by
    filter_upwards [hl, hr] with x hleft hright
    exact norm_matrix_projectionFiberCompression (p x) (hp x) (fun i j => R i j x) hleft hright
  constructor
  · intro h
    filter_upwards [hn.mp h, hc] with x hx he
    exact he.le.trans hx
  · intro h
    apply hn.mpr
    filter_upwards [h, hc] with x hx he
    exact he.symm.le.trans hx
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SupportedFiberAlgebra
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (p : H →L[ℂ] H) (hp : IsStarProjection p)
theorem projectionFiberCompression_sub (T U : H →L[ℂ] H) :
    projectionFiberCompression p hp (T - U) =
      projectionFiberCompression p hp T - projectionFiberCompression p hp U := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change p ((T - U) (x : H)) = p (T (x : H)) - p (U (x : H))
  simp only [sub_apply, map_sub]
theorem projectionFiberCompression_mul (T U : H →L[ℂ] H) (hU : p * U = U) :
    projectionFiberCompression p hp (T * U) =
      projectionFiberCompression p hp T * projectionFiberCompression p hp U := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change p (T (U (x : H))) = p (T (p (U (x : H))))
  have h := congrArg (fun R : H →L[ℂ] H => R (x : H)) hU
  change p (U (x : H)) = U (x : H) at h
  rw [h]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/FiniteSymmetrization
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology
open Filter ContinuousLinearMapWOT
variable {Γ V H : Type*} [Fintype Γ] [Nonempty Γ]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
def finiteMean (f : Γ → V) : V := (Fintype.card Γ : ℂ)⁻¹ • ∑ g, f g
@[simp] theorem finiteMean_const (v : V) : finiteMean (fun _ : Γ => v) = v := by
  simp only [finiteMean, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
omit [Nonempty Γ] in theorem finiteMean_sub (f g : Γ → V) :
    finiteMean (fun a => f a - g a) = finiteMean f - finiteMean g := by
  simp [finiteMean, Finset.sum_sub_distrib, smul_sub]
theorem norm_finiteMean_le (f : Γ → V) {c : ℝ} (hc : ∀ g, ‖f g‖ ≤ c) :
    ‖finiteMean f‖ ≤ c := by
  have hcard : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ‖finiteMean f‖ = (Fintype.card Γ : ℝ)⁻¹ * ‖∑ g, f g‖ := by
      simp [finiteMean, norm_smul]
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * ∑ g, ‖f g‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ * ((Fintype.card Γ : ℝ) * c) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset Γ)) => hc g)
    _ = c := by field_simp
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Group Γ]
def finiteTwirl (U : Γ →* (H →L[ℂ] H)) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  finiteMean (fun g => U g * T * U g⁻¹)
omit [Fintype Γ] [Nonempty Γ] in private theorem representation_mul_inv (U : Γ →* (H →L[ℂ] H)) (g : Γ) :
    U g * U g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
omit [Fintype Γ] [Nonempty Γ] in private theorem representation_inv_mul (U : Γ →* (H →L[ℂ] H)) (g : Γ) :
    U g⁻¹ * U g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem norm_finiteTwirl_le (U : Γ →* (H →L[ℂ] H))
    (hU : ∀ g, ‖U g‖ ≤ 1) (T : H →L[ℂ] H) : ‖finiteTwirl U T‖ ≤ ‖T‖ := by
  apply norm_finiteMean_le
  intro g
  calc
    ‖U g * T * U g⁻¹‖ ≤ ‖U g‖ * ‖T‖ * ‖U g⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := by gcongr; exact hU _; exact hU _
    _ = ‖T‖ := by ring
omit [Nonempty Γ] in theorem finiteTwirl_conjugate (U : Γ →* (H →L[ℂ] H)) (T : H →L[ℂ] H) (g : Γ) :
    U g * finiteTwirl U T * U g⁻¹ = finiteTwirl U T := by
  simp only [finiteTwirl, finiteMean, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  calc
    ∑ h, U g * (U h * T * U h⁻¹) * U g⁻¹ =
        ∑ h, U (g * h) * T * U (g * h)⁻¹ := by
      apply Finset.sum_congr rfl
      intro h _
      simp only [mul_inv_rev, map_mul]
      noncomm_ring
    _ = ∑ h, U h * T * U h⁻¹ :=
      Equiv.sum_comp (Equiv.mulLeft g) (fun h => U h * T * U h⁻¹)
omit [Nonempty Γ] in theorem finiteTwirl_commute (U : Γ →* (H →L[ℂ] H)) (T : H →L[ℂ] H) (g : Γ) :
    commutator (finiteTwirl U T) (U g) = 0 := by
  have h := congrArg (fun X : H →L[ℂ] H => X * U g) (finiteTwirl_conjugate U T g)
  simp only [mul_assoc, representation_inv_mul, mul_one] at h
  exact sub_eq_zero.mpr h.symm
theorem norm_sub_finiteTwirl_le (U : Γ →* (H →L[ℂ] H))
    (hU : ∀ g, ‖U g‖ ≤ 1) (T : H →L[ℂ] H) {ε : ℝ}
    (hcomm : ∀ g, ‖commutator T (U g)‖ ≤ ε) : ‖T - finiteTwirl U T‖ ≤ ε := by
  have he : T - finiteTwirl U T =
      finiteMean (fun g => (commutator T (U g)) * U g⁻¹) := by
    change T - finiteMean (fun g => U g * T * U g⁻¹) = _
    calc
      _ = finiteMean (fun _ : Γ => T) - finiteMean (fun g => U g * T * U g⁻¹) := by
        rw [finiteMean_const]
      _ = finiteMean (fun g => T - U g * T * U g⁻¹) := (finiteMean_sub _ _).symm
      _ = _ := ?_
    congr 1
    funext g
    simp only [commutator, sub_mul, mul_assoc, representation_mul_inv, mul_one]
  rw [he]
  apply norm_finiteMean_le
  intro g
  calc
    ‖commutator T (U g) * U g⁻¹‖ ≤ ‖commutator T (U g)‖ * ‖U g⁻¹‖ := norm_mul_le _ _
    _ ≤ ε * 1 := by
      apply mul_le_mul (hcomm g) (hU _) (norm_nonneg _) ?_
      exact (norm_nonneg _).trans (hcomm g)
    _ = ε := mul_one _
variable [CompleteSpace H]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CentralSymmetrization
namespace OAI
noncomputable section
namespace KadisonSimilarity
open Filter ContinuousLinearMapWOT
open scoped Topology Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
def vonNeumannCenter (P : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  toStarSubalgebra := P.toStarSubalgebra ⊓ P.commutant.toStarSubalgebra
  centralizer_centralizer' := by
    have he : (P : Set (H →L[ℂ] H)) ∩ (P.commutant : Set (H →L[ℂ] H)) =
        Set.centralizer ((P : Set (H →L[ℂ] H)) ∪ P.commutant) := by
      rw [Set.centralizer_union]
      rw [← VonNeumannAlgebra.coe_commutant, ← VonNeumannAlgebra.coe_commutant]
      simp only [VonNeumannAlgebra.commutant_commutant, Set.inter_comm]
    change Set.centralizer (Set.centralizer
      ((P : Set (H →L[ℂ] H)) ∩ P.commutant)) =
      ((P : Set (H →L[ℂ] H)) ∩ P.commutant)
    rw [he]
    exact Set.centralizer_centralizer_centralizer
      ((P : Set (H →L[ℂ] H)) ∪ P.commutant)
def CentralProjection (P : VonNeumannAlgebra H) :=
  {p : H →L[ℂ] H // p ∈ vonNeumannCenter P ∧ IsStarProjection p}
private def centralUnitarySubgroup (P : VonNeumannAlgebra H) :
    Subgroup (unitary (H →L[ℂ] H)) where
  carrier := {u | (u : H →L[ℂ] H) ∈ vonNeumannCenter P}
  one_mem' := (vonNeumannCenter P).one_mem
  mul_mem' := fun ha hb => (vonNeumannCenter P).mul_mem ha hb
  inv_mem' := fun hu => by
    change (star _ : H →L[ℂ] H) ∈ vonNeumannCenter P
    exact star_mem hu
private theorem centralUnitary_commute (P : VonNeumannAlgebra H)
    (u v : centralUnitarySubgroup P) : Commute u v := by
  change u * v = v * u
  apply Subtype.ext
  apply Subtype.ext
  exact ((VonNeumannAlgebra.mem_commutant_iff.mp v.property.2)
    (u.val : H →L[ℂ] H) u.property.1)
private def centralReflection {P : VonNeumannAlgebra H} (p : CentralProjection P) :
    centralUnitarySubgroup P :=
  ⟨⟨2 * p.val - 1, p.property.2.two_mul_sub_one_mem_unitary⟩, by
    change 2 * p.val - 1 ∈ vonNeumannCenter P
    rw [two_mul]
    exact (vonNeumannCenter P).sub_mem
      ((vonNeumannCenter P).add_mem p.property.1 p.property.1)
      (vonNeumannCenter P).one_mem⟩
private theorem centralReflection_square {P : VonNeumannAlgebra H}
    (p : CentralProjection P) : centralReflection p * centralReflection p = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change (2 * p.val - 1) * (2 * p.val - 1) = 1
  rw [two_mul]
  have hp := p.property.2.isIdempotentElem.eq
  simp only [mul_sub, sub_mul, mul_add, add_mul, hp, one_mul, mul_one]
  abel
private theorem intUnit_eq_one_or_neg_one (g : ℤˣ) : g = 1 ∨ g = -1 := by
  exact Int.units_eq_one_or g
private def centralSignHom {P : VonNeumannAlgebra H} (p : CentralProjection P) :
    ℤˣ →* centralUnitarySubgroup P where
  toFun g := if g = 1 then 1 else centralReflection p
  map_one' := by simp
  map_mul' g h := by
    rcases intUnit_eq_one_or_neg_one g with rfl | rfl <;>
      rcases intUnit_eq_one_or_neg_one h with rfl | rfl <;>
      simp [centralReflection_square]
private def centralSignRepresentation (P : VonNeumannAlgebra H)
    (s : Finset (CentralProjection P)) : (s → ℤˣ) →* (H →L[ℂ] H) :=
  (unitary (H →L[ℂ] H)).subtype.comp
    ((centralUnitarySubgroup P).subtype.comp
      (MonoidHom.noncommPiCoprod (fun p : s => centralSignHom p.val)
        (fun _ _ _ _ _ => centralUnitary_commute P _ _)))
private theorem centralSignRepresentation_mem (P : VonNeumannAlgebra H)
    (s : Finset (CentralProjection P)) (g : s → ℤˣ) :
    centralSignRepresentation P s g ∈ P := by
  exact (MonoidHom.noncommPiCoprod (fun p : s => centralSignHom p.val)
    (fun _ _ _ _ _ => centralUnitary_commute P _ _) g).property.1
private theorem norm_centralSignRepresentation_le (P : VonNeumannAlgebra H)
    (s : Finset (CentralProjection P)) (g : s → ℤˣ) :
    ‖centralSignRepresentation P s g‖ ≤ 1 := by
  let u : unitary (H →L[ℂ] H) :=
    (MonoidHom.noncommPiCoprod (fun p : s => centralSignHom p.val)
      (fun _ _ _ _ _ => centralUnitary_commute P _ _) g).val
  change ‖(u : H →L[ℂ] H)‖ ≤ 1
  have h := CStarRing.norm_coe_unitary_mul u (1 : H →L[ℂ] H)
  simpa only [mul_one] using h.le.trans (IsStarProjection.norm_le 1 (.one _))
private theorem centralSignRepresentation_single (P : VonNeumannAlgebra H)
    (s : Finset (CentralProjection P)) (p : s) :
    centralSignRepresentation P s (Pi.mulSingle p (-1)) = 2 * p.val.val - 1 := by
  classical
  simp only [centralSignRepresentation, MonoidHom.comp_apply]
  simp [centralSignHom, centralReflection]
def centralProjectionTwirl (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H)
    (s : Finset (CentralProjection P)) : H →L[ℂ] H :=
  finiteTwirl (centralSignRepresentation P s) Y
theorem centralProjectionTwirl_commute (P : VonNeumannAlgebra H) (Y : H →L[ℂ] H)
    (s : Finset (CentralProjection P)) (p : CentralProjection P) (hp : p ∈ s) :
    commutator (centralProjectionTwirl P Y s) p.val = 0 := by
  classical
  have h := finiteTwirl_commute (centralSignRepresentation P s) Y
    (Pi.mulSingle (⟨p, hp⟩ : s) (-1))
  rw [centralSignRepresentation_single] at h
  change commutator (centralProjectionTwirl P Y s) (2 * p.val - 1) = 0 at h
  have he : commutator (centralProjectionTwirl P Y s) (2 * p.val - 1) =
      (2 : ℂ) • commutator (centralProjectionTwirl P Y s) p.val := by
    simp only [two_mul, commutator, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul]
    module
  rw [he] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
theorem exists_weakOperator_net_cluster {J : Type*} (l : Filter J) [l.NeBot]
    (T : J → H →L[ℂ] H) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ j, ‖T j‖ ≤ R) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ R ∧ MapClusterPt (ofCLM S) l (fun j => ofCLM (T j)) := by
  have hev : ∀ᶠ j in l, ofCLM (T j) ∈
      {B : H →WOT[ℂ] H | ‖toCLM B‖ ≤ R} := Eventually.of_forall hbound
  obtain ⟨S, hS, hcluster⟩ :=
    (isCompact_weakOperator_ball (H := H) R hR).exists_mapClusterPt_of_frequently hev.frequently
  exact ⟨toCLM S, hS, hcluster⟩
theorem norm_sub_le_of_weakOperator_net_cluster {J : Type*} {l : Filter J}
    (T : J → H →L[ℂ] H) (S A : H →L[ℂ] H)
    (hcluster : MapClusterPt (ofCLM S) l (fun j => ofCLM (T j)))
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ᶠ j in l, ‖T j - A‖ ≤ c) : ‖S - A‖ ≤ c := by
  have hclosed : IsClosed {B : H →WOT[ℂ] H | ‖toCLM B - A‖ ≤ c} :=
    (isCompact_weakOperator_ball (H := H) c hc).isClosed.preimage
      (continuous_id.sub continuous_const)
  exact hclosed.mem_of_mapClusterPt hcluster hbound
theorem norm_commutator_le_of_weakOperator_net_cluster {J : Type*} {l : Filter J}
    (T : J → H →L[ℂ] H) (S A : H →L[ℂ] H)
    (hcluster : MapClusterPt (ofCLM S) l (fun j => ofCLM (T j)))
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ᶠ j in l, ‖commutator (T j) A‖ ≤ c) :
    ‖commutator S A‖ ≤ c := by
  have hclosed : IsClosed {B : H →WOT[ℂ] H | ‖commutator (toCLM B) A‖ ≤ c} :=
    (isCompact_weakOperator_ball (H := H) c hc).isClosed.preimage
      ((continuous_id.mul_const (ofCLM A)).sub (continuous_id.const_mul (ofCLM A)))
  exact hclosed.mem_of_mapClusterPt hcluster hbound
theorem exists_central_projection_symmetrization (P : VonNeumannAlgebra H)
    (Y : H →L[ℂ] H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hscalar : scalarCommutatorNorm P Y ≤ δ) :
    ∃ Y₁ : H →L[ℂ] H, ‖Y₁‖ ≤ ‖Y‖ ∧ ‖Y₁ - Y‖ ≤ δ ∧
      (∀ p : CentralProjection P, commutator Y₁ p.val = 0) := by
  let T := centralProjectionTwirl P Y
  have hnorm s : ‖T s‖ ≤ ‖Y‖ :=
    norm_finiteTwirl_le _ (norm_centralSignRepresentation_le P s) Y
  obtain ⟨Y₁, hY₁, hcluster⟩ := exists_weakOperator_net_cluster
    (atTop : Filter (Finset (CentralProjection P))) T (norm_nonneg Y) hnorm
  refine ⟨Y₁, hY₁, ?_, ?_⟩
  · apply norm_sub_le_of_weakOperator_net_cluster T Y₁ Y hcluster hδ
    apply Eventually.of_forall
    intro s
    rw [norm_sub_rev]
    apply norm_sub_finiteTwirl_le _ (norm_centralSignRepresentation_le P s)
    intro g
    calc
      ‖commutator Y (centralSignRepresentation P s g)‖ ≤
          scalarCommutatorNorm P Y * ‖centralSignRepresentation P s g‖ :=
        norm_commutator_le_scalarCommutatorNorm P Y _ (centralSignRepresentation_mem P s g)
      _ ≤ δ * 1 := mul_le_mul hscalar (norm_centralSignRepresentation_le P s g)
        (norm_nonneg _) hδ
      _ = δ := mul_one _
  · intro p
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply norm_commutator_le_of_weakOperator_net_cluster T Y₁ p.val hcluster le_rfl
    filter_upwards [eventually_ge_atTop ({p} : Finset (CentralProjection P))] with s hs
    have hp : p ∈ s := hs (Finset.mem_singleton_self p)
    simp only [T, centralProjectionTwirl_commute P Y s p hp, norm_zero, le_refl]
theorem commutator_zero_of_spectralSteps (C : VonNeumannAlgebra H)
    (approximation : SpectralStepApproximation C) (T : H →L[ℂ] H)
    (hprojection : ∀ p : H →L[ℂ] H, p ∈ C → IsStarProjection p → commutator T p = 0) :
    ∀ a : H →L[ℂ] H, a ∈ C → commutator T a = 0 := by
  have hself (a : H →L[ℂ] H) (ha : a ∈ C) (has : star a = a) :
      commutator T a = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let η := ε / (2 * ‖T‖ + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨n, r, c, e, he, _, herr⟩ := approximation a ha has η hη
    have hstep : commutator T (spectralStep r c e) = 0 := by
      rw [commutator_spectralStep]
      apply Finset.sum_eq_zero
      intro i _
      rw [hprojection (e i) (he i).1 ⟨(he i).2.2, (he i).2.1⟩, smul_zero]
    have heq : commutator T a = commutator T (a - spectralStep r c e) := by
      change innerDerivation T a = innerDerivation T (a - spectralStep r c e)
      rw [map_sub]
      change commutator T a = commutator T a - commutator T (spectralStep r c e)
      rw [hstep, sub_zero]
    have hηε : 2 * ‖T‖ * η ≤ ε := by
      have hden : 0 < 2 * ‖T‖ + 1 := by positivity
      dsimp [η]
      rw [← mul_div_assoc, div_le_iff₀ hden]
      nlinarith
    calc
      ‖commutator T a‖ = ‖commutator T (a - spectralStep r c e)‖ := congrArg norm heq
      _ ≤ 2 * ‖T‖ * ‖a - spectralStep r c e‖ := norm_commutator_le _ _
      _ ≤ 2 * ‖T‖ * η := mul_le_mul_of_nonneg_left herr (by positivity)
      _ ≤ 0 + ε := by simpa only [zero_add] using hηε
  intro a ha
  have hstar : star a ∈ C := star_mem ha
  let b : H →L[ℂ] H := realPart a
  let c : H →L[ℂ] H := imaginaryPart a
  have hb : b ∈ C := by
    dsimp [b]
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact C.toStarSubalgebra.smul_mem (C.add_mem ha hstar) _
  have hc : c ∈ C := by
    dsimp [c]
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact C.toStarSubalgebra.smul_mem
      (C.toStarSubalgebra.smul_mem (C.sub_mem ha hstar) _) _
  change innerDerivation T a = 0
  rw [← realPart_add_I_smul_imaginaryPart a, map_add, map_smul]
  change commutator T b + Complex.I • commutator T c = 0
  rw [hself b hb (realPart a).property, hself c hc (imaginaryPart a).property,
    smul_zero, add_zero]
theorem exists_central_symmetrization (P : VonNeumannAlgebra H)
    (approximation : SpectralStepApproximation (vonNeumannCenter P))
    (Y : H →L[ℂ] H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hscalar : scalarCommutatorNorm P Y ≤ δ) :
    ∃ Y₁ : H →L[ℂ] H, ‖Y₁‖ ≤ ‖Y‖ ∧ ‖Y₁ - Y‖ ≤ δ ∧
      scalarCommutatorNorm P Y₁ ≤ 3 * δ ∧
      ∀ a : H →L[ℂ] H, a ∈ vonNeumannCenter P → commutator Y₁ a = 0 := by
  obtain ⟨Y₁, hnorm, hclose, hprojection⟩ :=
    exists_central_projection_symmetrization P Y hδ hscalar
  refine ⟨Y₁, hnorm, hclose, ?_, ?_⟩
  · apply (scalarCommutatorNorm_le_iff P Y₁ (by positivity)).mpr
    intro a ha
    calc
      ‖commutator Y₁ a‖ ≤ scalarCommutatorNorm P Y * ‖a‖ + 2 * δ * ‖a‖ :=
        norm_commutator_le_of_approx Y₁ Y a
          (norm_commutator_le_scalarCommutatorNorm P Y a ha) hclose
      _ ≤ δ * ‖a‖ + 2 * δ * ‖a‖ := by gcongr
      _ = (3 * δ) * ‖a‖ := by ring
  · apply commutator_zero_of_spectralSteps (vonNeumannCenter P) approximation Y₁
    intro p hp hps
    exact hprojection ⟨p, hp, hps⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CentralDecomposition
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter ContinuousLinearMapWOT
open scoped Topology
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem le_center_commutant (P : VonNeumannAlgebra H) :
    P.toStarSubalgebra ≤ (vonNeumannCenter P).commutant.toStarSubalgebra := by
  intro x hx
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro z hz
  exact ((VonNeumannAlgebra.mem_commutant_iff.mp hz.2) x hx).symm
def centerCommutantInclusion (P : VonNeumannAlgebra H) :
    P.toStarSubalgebra →⋆ₐ[ℂ] (vonNeumannCenter P).commutant.toStarSubalgebra :=
  StarSubalgebra.inclusion (le_center_commutant P)
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type u) [∀ a, NormedAddCommGroup (K a)]
  [∀ a, InnerProductSpace ℂ (K a)] [∀ a, CompleteSpace (K a)]
structure CentralDecompositionData (P : VonNeumannAlgebra H) where
  algebra : ∀ a, VonNeumannAlgebra (K a)
  fiber : (vonNeumannCenter P).commutant.toStarSubalgebra → ∀ a, K a →L[ℂ] K a
  map_sub : ∀ x y, ∀ᵐ a ∂μ, fiber (x - y) a = fiber x a - fiber y a
  map_mul : ∀ x y, ∀ᵐ a ∂μ, fiber (x * y) a = fiber x a * fiber y a
  mem : ∀ x : P.toStarSubalgebra, ∀ᵐ a ∂μ,
    fiber (centerCommutantInclusion P x) a ∈ algebra a
  norm_le_iff : ∀ (x : (vonNeumannCenter P).commutant.toStarSubalgebra) (c : ℝ), 0 ≤ c →
    (‖(x : H →L[ℂ] H)‖ ≤ c ↔ ∀ᵐ a ∂μ, ‖fiber x a‖ ≤ c)
  matrix_norm_le_iff : ∀ (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (vonNeumannCenter P).commutant.toStarSubalgebra)
    (c : ℝ), 0 ≤ c →
    (‖matrixOperator (fun i j => (X i j : H →L[ℂ] H))‖ ≤ c ↔
      ∀ᵐ a ∂μ, ‖matrixOperator (fun i j => fiber (X i j) a)‖ ≤ c)
  test : ℕ → P.toStarSubalgebra
  test_norm : ∀ j, ‖(test j : H →L[ℂ] H)‖ ≤ 1
  test_dense : ∀ᵐ a ∂μ, ∀ T : K a →L[ℂ] K a,
    T ∈ algebra a → ‖T‖ ≤ 1 →
    ofCLM T ∈ closure (Set.range fun j =>
      ofCLM (fiber (centerCommutantInclusion P (test j)) a))
variable {μ K} {P : VonNeumannAlgebra H}
theorem CentralDecompositionData.map_commutator
    (D : CentralDecompositionData μ K P)
    (x y : (vonNeumannCenter P).commutant.toStarSubalgebra) :
    ∀ᵐ a ∂μ, D.fiber (commutator x y) a =
      commutator (D.fiber x a) (D.fiber y a) := by
  filter_upwards [D.map_sub (x * y) (y * x), D.map_mul x y, D.map_mul y x]
    with a hs hxy hyx
  simpa only [commutator, hxy, hyx] using hs
theorem CentralDecompositionData.scalar_bound
    (D : CentralDecompositionData μ K P)
    (Y : (vonNeumannCenter P).commutant.toStarSubalgebra)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : scalarCommutatorNorm P (Y : H →L[ℂ] H) ≤ c) :
    ∀ᵐ a ∂μ, scalarCommutatorNorm (D.algebra a) (D.fiber Y a) ≤ c := by
  apply ae_scalarCommutatorNorm_le_of_countable_tests μ K D.algebra (D.fiber Y)
    (fun a j => D.fiber (centerCommutantInclusion P (D.test j)) a) D.test_dense hc
  intro j
  have hb : ‖commutator (Y : H →L[ℂ] H) (D.test j : H →L[ℂ] H)‖ ≤ c := by
    calc
      _ ≤ scalarCommutatorNorm P (Y : H →L[ℂ] H) *
          ‖(D.test j : H →L[ℂ] H)‖ :=
        norm_commutator_le_scalarCommutatorNorm P Y (D.test j) (D.test j).property
      _ ≤ c * 1 := mul_le_mul hbound (D.test_norm j) (norm_nonneg _) hc
      _ = c := mul_one _
  have hf := (D.norm_le_iff (commutator Y (centerCommutantInclusion P (D.test j))) c hc).mp hb
  filter_upwards [hf, D.map_commutator Y (centerCommutantInclusion P (D.test j))]
    with a ha he
  simpa only [he] using ha
variable [∀ a, TopologicalSpace.SeparableSpace (K a)]
theorem CentralDecompositionData.matrix_bound
    (D : CentralDecompositionData μ K P)
    {C : ℝ} (hC : 0 ≤ C) (cases : ∀ᵐ a ∂μ, CommutatorEstimate (D.algebra a) C)

    (Y : (vonNeumannCenter P).commutant.toStarSubalgebra)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : scalarCommutatorNorm P (Y : H →L[ℂ] H) ≤ c)
    (n : ℕ) (X : Matrix (Fin n) (Fin n) P.toStarSubalgebra) :
    ‖commutator (amplify (Y : H →L[ℂ] H) n)
      (matrixOperator (fun i j => (X i j : H →L[ℂ] H)))‖ ≤
      C * c * ‖matrixOperator (fun i j => (X i j : H →L[ℂ] H))‖ := by
  let Z := fun i j => centerCommutantInclusion P (X i j)
  let R := ‖matrixOperator (fun i j => (X i j : H →L[ℂ] H))‖
  have hR : 0 ≤ R := norm_nonneg _
  have hnorm : ∀ᵐ a ∂μ, ‖matrixOperator (fun i j => D.fiber (Z i j) a)‖ ≤ R :=
    (D.matrix_norm_le_iff n Z R hR).mp le_rfl
  have hmem : ∀ᵐ a ∂μ, ∀ i j, D.fiber (Z i j) a ∈ D.algebra a := by
    exact eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun j => D.mem (X i j)
  have hcomm : ∀ᵐ a ∂μ, ∀ i j,
      D.fiber (commutator Y (Z i j)) a =
        commutator (D.fiber Y a) (D.fiber (Z i j) a) := by
    exact eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun j => D.map_commutator Y (Z i j)
  rw [commutator_amplify_matrixOperator (Y : H →L[ℂ] H)
    (X := fun i j => (X i j : H →L[ℂ] H))]
  apply (D.matrix_norm_le_iff n (fun i j => commutator Y (Z i j))
    (C * c * R)
    (mul_nonneg (mul_nonneg hC hc) hR)).mpr
  filter_upwards [cases, D.scalar_bound Y hc hbound, hnorm, hmem, hcomm]
    with a hcase hs hn hm he
  have h := hcase
    (D.fiber Y a) n (fun i j => D.fiber (Z i j) a) hm
  have heq : (fun i j => D.fiber (commutator Y (Z i j)) a) =
      (fun i j => commutator (D.fiber Y a) (D.fiber (Z i j) a)) := by
    funext i j
    exact he i j
  rw [heq, ← commutator_amplify_matrixOperator (D.fiber Y a)
    (X := fun i j => D.fiber (Z i j) a)]
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hs hC) hn (norm_nonneg _)
    (mul_nonneg hC hc))
theorem commutatorEstimate_of_centralDecomposition
    (D : CentralDecompositionData μ K P)
    (approximation : SpectralStepApproximation (vonNeumannCenter P))
    {C : ℝ} (hC : 0 ≤ C) (cases : ∀ᵐ a ∂μ, CommutatorEstimate (D.algebra a) C)
 :
    CommutatorEstimate P (3 * C + 2) := by
  intro Y n X hX
  let δ := scalarCommutatorNorm P Y
  have hδ : 0 ≤ δ := scalarCommutatorNorm_nonneg P Y
  obtain ⟨Y₁, _, hclose, hscalar, hcenter⟩ :=
    exists_central_symmetrization P approximation Y hδ le_rfl
  have hY₁ : Y₁ ∈ (vonNeumannCenter P).commutant := by
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro a ha
    exact (sub_eq_zero.mp (hcenter a ha)).symm
  have hbound := D.matrix_bound hC cases ⟨Y₁, hY₁⟩
    (show 0 ≤ 3 * δ by positivity) hscalar n (fun i j => ⟨X i j, hX i j⟩)
  have hperturb : ‖amplify Y n - amplify Y₁ n‖ ≤ δ := by
    have he : amplify Y n - amplify Y₁ n = amplify (Y - Y₁) n := by
      ext ξ i
      simp [amplify_apply, _root_.sub_apply]
    rw [he]
    exact (norm_amplify_le _ _).trans (by simpa only [norm_sub_rev] using hclose)
  calc
    _ ≤ C * (3 * δ) * ‖matrixOperator X‖ +
        2 * δ * ‖matrixOperator X‖ :=
      norm_commutator_le_of_approx (amplify Y n) (amplify Y₁ n)
        (matrixOperator X) hbound hperturb
    _ = (3 * C + 2) * scalarCommutatorNorm P Y * ‖matrixOperator X‖ := by
      dsimp only [δ]
      ring
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CountablyGeneratedCStarAlgebra
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMapWOT
open scoped Topology Pointwise
variable {A : Type*} [CStarAlgebra A]
theorem isSeparable_starAlgebra_adjoin {s : Set A} (hs : s.Countable) :
    TopologicalSpace.IsSeparable (StarAlgebra.adjoin ℂ s : Set A) := by
  have hstar : (star s).Countable := by
    rw [← Set.image_star]
    exact hs.image star
  have hunion := hs.union hstar
  let : Countable {x : A // x ∈ s ∪ star s} := hunion.to_subtype
  have hwords : (Submonoid.closure (s ∪ star s) : Set A).Countable := by
    rw [Submonoid.closure_eq_mrange, MonoidHom.coe_mrange]
    exact Set.countable_range _
  change TopologicalSpace.IsSeparable
    ((StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule : Set A)
  rw [StarAlgebra.adjoin_eq_span]
  exact hwords.isSeparable.span
abbrev sequenceGeneratedCStarAlgebra (g : ℕ → A) : StarSubalgebra ℂ A :=
  (StarAlgebra.adjoin ℂ (Set.range g)).topologicalClosure
instance sequenceGeneratedCStarAlgebra_isClosed (g : ℕ → A) :
    IsClosed (sequenceGeneratedCStarAlgebra g : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _
instance sequenceGeneratedCStarAlgebra_separable (g : ℕ → A) :
    TopologicalSpace.SeparableSpace (sequenceGeneratedCStarAlgebra g) := by
  apply TopologicalSpace.IsSeparable.separableSpace
  exact (isSeparable_starAlgebra_adjoin (Set.countable_range g)).closure
theorem mem_sequenceGeneratedCStarAlgebra (g : ℕ → A) (n : ℕ) :
    g n ∈ sequenceGeneratedCStarAlgebra g :=
  (StarSubalgebra.le_topologicalClosure _)
    (StarAlgebra.subset_adjoin ℂ (Set.range g) (Set.mem_range_self n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem mem_vonNeumannAlgebra_of_mem_weakClosure
    (P : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) (hS : S ⊆ P)
    (T : H →L[ℂ] H) (hT : ofCLM T ∈ closure (ofCLM '' S)) : T ∈ P := by
  rw [← P.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro R hR
  have hc : IsClosed {X : H →WOT[ℂ] H | ofCLM R * X = X * ofCLM R} :=
    isClosed_eq (continuous_const_mul _) (continuous_mul_const _)
  have hs : ofCLM '' S ⊆ {X : H →WOT[ℂ] H | ofCLM R * X = X * ofCLM R} := by
    rintro _ ⟨X, hX, rfl⟩
    exact congrArg ofCLM ((VonNeumannAlgebra.mem_commutant_iff.mp hR) X (hS hX)).symm
  exact congrArg toCLM (closure_minimal hs hc hT)
theorem representationVonNeumannAlgebra_subtype_eq_of_dense_tests
    (P : VonNeumannAlgebra H) (B : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (B : Set (H →L[ℂ] H))]
    (hB : B ≤ P.toStarSubalgebra) (g : ℕ → H →L[ℂ] H) (hg : ∀ n, g n ∈ B)
    (hdense : ∀ T : H →L[ℂ] H, T ∈ P → ‖T‖ ≤ 1 →
      ofCLM T ∈ closure (Set.range fun n => ofCLM (g n))) :
    representationVonNeumannAlgebra B.subtype = P := by
  let Q := representationVonNeumannAlgebra B.subtype
  apply VonNeumannAlgebra.ext
  intro T
  constructor
  · intro hT
    rw [← P.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro R hR
    have hT' : T ∈ Set.centralizer (Set.centralizer
        (B.subtype.range : Set (H →L[ℂ] H))) := by
      simpa only [← SetLike.mem_coe, coe_representationVonNeumannAlgebra] using hT
    apply hT' R
    rintro _ ⟨b, rfl⟩
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hR) b (hB b.property)
  · intro hT
    by_cases hz : T = 0
    · rw [hz, ← SetLike.mem_coe, coe_representationVonNeumannAlgebra]
      intro R _
      simp
    let c : ℂ := (‖T‖ : ℂ)⁻¹
    have hnorm : ‖c • T‖ ≤ 1 := by
      simp only [c, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg T), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), le_refl]
    have hC : c • T ∈ Q := by
      apply mem_vonNeumannAlgebra_of_mem_weakClosure Q (Set.range g)
      · rintro _ ⟨n, rfl⟩
        exact mem_representationVonNeumannAlgebra B.subtype ⟨g n, hg n⟩
      · simpa only [Set.range_comp'] using
          hdense (c • T) (P.toStarSubalgebra.smul_mem hT c) hnorm
    have hback : (‖T‖ : ℂ) • (c • T) = T := by
      rw [smul_smul]
      simp only [c, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
        one_smul]
    rw [← hback]
    exact Q.toStarSubalgebra.smul_mem hC _
theorem exists_separable_generating_cstar_subalgebra
    [TopologicalSpace.SeparableSpace H] (P : VonNeumannAlgebra H) :
    ∃ B : StarSubalgebra ℂ (H →L[ℂ] H),
      IsClosed (B : Set (H →L[ℂ] H)) ∧ TopologicalSpace.SeparableSpace B ∧
      B ≤ P.toStarSubalgebra ∧ (starSubalgebraCommutant B).commutant = P := by
  obtain ⟨test, _, hdense⟩ := exists_separable_contraction_tests P
  let g : ℕ → H →L[ℂ] H := fun n => test n
  let B := sequenceGeneratedCStarAlgebra g
  have hPclosed : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    change IsClosed (P : Set (H →L[ℂ] H))
    rw [← P.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  have hB : B ≤ P.toStarSubalgebra := by
    apply StarSubalgebra.topologicalClosure_minimal _ hPclosed
    apply StarAlgebra.adjoin_le
    rintro _ ⟨n, rfl⟩
    exact (test n).property
  refine ⟨B, inferInstance, inferInstance, hB, ?_⟩
  have hmain := representationVonNeumannAlgebra_subtype_eq_of_dense_tests P B hB g
    (mem_sequenceGeneratedCStarAlgebra g) hdense
  have hrange : B.subtype.range = B := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  simpa only [representationVonNeumannAlgebra, hrange] using hmain
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CentralDecompositionTests
namespace OAI
noncomputable section
namespace KadisonSimilarity
open ContinuousLinearMapWOT MeasureTheory Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (K : Ω → Type*) [∀ a, NormedAddCommGroup (K a)]
  [∀ a, InnerProductSpace ℂ (K a)] [∀ a, CompleteSpace (K a)]
theorem exists_central_decomposition_tests
    (P : VonNeumannAlgebra H)
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (B : Set (H →L[ℂ] H))]
    [TopologicalSpace.SeparableSpace B] (hB : B ≤ P.toStarSubalgebra)
    (algebra : ∀ a, VonNeumannAlgebra (K a))
    (fiber : (vonNeumannCenter P).commutant.toStarSubalgebra → ∀ a, K a →L[ℂ] K a)
    (σ : ∀ a, B →⋆ₐ[ℂ] (K a →L[ℂ] K a))
    (hagrees : ∀ b : B, ∀ᵐ a ∂μ,
      fiber (centerCommutantInclusion P ⟨b.val, hB b.property⟩) a = σ a b)
    (hgenerates : ∀ᵐ a ∂μ, algebra a = representationVonNeumannAlgebra (σ a)) :
    ∃ test : ℕ → P.toStarSubalgebra,
      (∀ n, ‖(test n : H →L[ℂ] H)‖ ≤ 1) ∧
      ∀ᵐ a ∂μ, ∀ T : K a →L[ℂ] K a, T ∈ algebra a → ‖T‖ ≤ 1 →
        ofCLM T ∈ closure (Set.range fun n =>
          ofCLM (fiber (centerCommutantInclusion P (test n)) a)) := by
  obtain ⟨sourceTest, hnorm, hdense⟩ := exists_common_fiber_contraction_tests K σ
  let test : ℕ → P.toStarSubalgebra :=
    fun n => ⟨(sourceTest n).val, hB (sourceTest n).property⟩
  refine ⟨test, hnorm, ?_⟩
  have hagrees_all : ∀ᵐ a ∂μ, ∀ n,
      fiber (centerCommutantInclusion P (test n)) a = σ a (sourceTest n) :=
    eventually_countable_forall.mpr (fun n => hagrees (sourceTest n))
  filter_upwards [hgenerates, hagrees_all] with a hgen ha
  intro T hT hn
  have heq : (fun n => ofCLM (fiber (centerCommutantInclusion P (test n)) a)) =
      (fun n => ofCLM (σ a (sourceTest n))) := by
    funext n
    rw [ha n]
  rw [heq]
  rw [hgen] at hT
  exact hdense a T hT hn
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ProjectionCentralData
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
universe u
variable {Ω F H : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev conullProjectionFiber {A : Type u} [CStarAlgebra A]
    (s : Set Ω) (ρ : ∀ _x : s, Unitization ℂ A →⋆ₐ[ℂ] (F →L[ℂ] F)) (x : Ω) : Type u :=
  projectionFiber (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
    (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x))
omit [MeasurableSpace Ω] in private theorem conull_projection_membership {A : Type u} [CStarAlgebra A]
    (s : Set Ω) (ρ : ∀ _x : s, Unitization ℂ A →⋆ₐ[ℂ] (F →L[ℂ] F))
    (x : s) (Q : F →L[ℂ] F)
    (hQ : projectionFiberCompression (unitizationProjection (ρ x))
      (unitizationProjection_isStarProjection (ρ x)) Q ∈
        representationVonNeumannAlgebra (unitizationRangeRepresentation (ρ x))) :
    projectionFiberCompression
      (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
      (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x))
      Q ∈ representationVonNeumannAlgebra
        (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x)) := by
  classical
  have hmap : zeroExtendNonunitalRepresentation s ρ x =
      (ρ x).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A) := by
    unfold zeroExtendNonunitalRepresentation
    exact dif_pos x.property
  let membership : (A →⋆ₙₐ[ℂ] (F →L[ℂ] F)) → Prop := fun τ =>
    projectionFiberCompression (nonunitalUnitProjection τ)
      (nonunitalUnitProjection_isStarProjection τ) Q ∈
        representationVonNeumannAlgebra (nonunitalRangeRepresentation τ)
  change membership (zeroExtendNonunitalRepresentation s ρ x)
  rw [hmap]
  exact hQ
variable (μ : Measure Ω) [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace F]
omit [CompleteSpace F] in private theorem fields_eq_of_same_action
    (T : Lp F 2 μ →L[ℂ] Lp F 2 μ) (R Q : Ω → F →L[ℂ] F)
    (hR : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, T f x = R x (f x))
    (hQ : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, T f x = Q x (f x)) :
    ∀ᵐ x ∂μ, R x = Q x := by
  apply ae_operator_eq_of_forall_vectors
  intro v
  filter_upwards [pointwise_action_column μ T R hR v,
    pointwise_action_column μ T Q hQ v] with x hr hq
  exact hr.symm.trans hq
private theorem isometric_raw_field_sub
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (R : M → Ω → F →L[ℂ] F)
    (hR : ∀ T : M, ∀ f : Lp F 2 μ,
      ∀ᵐ x ∂μ, isometricExtension J (T : H →L[ℂ] H) f x = R T x (f x))
    (T U : M) : ∀ᵐ x ∂μ, R (T - U) x = R T x - R U x := by
  apply ae_operator_eq_of_forall_vectors
  intro v
  have ht := pointwise_action_column μ _ _ (hR T) v
  have hu := pointwise_action_column μ _ _ (hR U) v
  have htu := pointwise_action_column μ _ _ (hR (T - U)) v
  change ∀ᵐ x ∂μ, isometricExtension J
    ((T : H →L[ℂ] H) - (U : H →L[ℂ] H)) (Lp.const 2 μ v) x = R (T - U) x v at htu
  rw [isometricExtension_sub] at htu
  filter_upwards [ht, hu, htu,
    Lp.coeFn_sub (isometricExtension J T (Lp.const 2 μ v))
      (isometricExtension J U (Lp.const 2 μ v))] with x ht hu htu hs
  simpa only [sub_apply, hs, Pi.sub_apply, ht, hu] using htu.symm
private theorem isometric_raw_field_mul
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (R : M → Ω → F →L[ℂ] F)
    (hR : ∀ T : M, ∀ f : Lp F 2 μ,
      ∀ᵐ x ∂μ, isometricExtension J (T : H →L[ℂ] H) f x = R T x (f x))
    (T U : M) : ∀ᵐ x ∂μ, R (T * U) x = R T x * R U x := by
  apply pointwise_field_mul μ _ _ _ _ _ (hR T) (hR U)
  have h := hR (T * U)
  change ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
    isometricExtension J ((T : H →L[ℂ] H) * (U : H →L[ℂ] H)) f x = R (T * U) x (f x) at h
  simpa only [isometricExtension_mul] using h
variable [TopologicalSpace.SeparableSpace H]
theorem ae_global_projection_mem_of_isometric_closure
    {A : Type u} [CStarAlgebra A]
    (s : Set Ω) (hs : MeasurableSet s) (hnull : μ sᶜ = 0)
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : ∀ _x : s, Unitization ℂ A →⋆ₐ[ℂ] (F →L[ℂ] F))
    (hρ : ∀ a : A, ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J (σ a) f x = ρ x (Unitization.inr a) (f x))
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ)
    (R : Ω → F →L[ℂ] F)
    (hR : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J T f x = R x (f x)) :
    ∀ᵐ x ∂μ, projectionFiberCompression
      (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
      (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x))
      (R x) ∈ representationVonNeumannAlgebra
        (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x)) := by
  have hR' : ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J T f x = R x (f x) :=
    fun f => (ae_restrict_iff_subtype hs).mp (ae_restrict_of_ae (hR f))
  have hm := ae_projection_field_mem_of_isometric_closure μ s hs hnull J σ ρ hρ T hT
    (fun x => R x) hR'
  have hm' := hm.mono fun x hx => conull_projection_membership s ρ x (R x) hx
  have hr := (ae_restrict_iff_subtype (μ := μ)
    (p := fun x => projectionFiberCompression
      (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
      (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x))
      (R x) ∈ representationVonNeumannAlgebra
        (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x))) hs).mpr hm'
  have hs' : ∀ᵐ x ∂μ, x ∈ s := mem_ae_iff.mpr hnull
  filter_upwards [hs', ae_imp_of_ae_restrict hr] with x hx h
  exact h hx
def projectionCentralData
    (P : VonNeumannAlgebra H)
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (B : Set (H →L[ℂ] H))]
    [TopologicalSpace.SeparableSpace B]
    (hB : B ≤ P.toStarSubalgebra)
    (hgen : representationVonNeumannAlgebra B.subtype = P)
    (s : Set Ω) (hs : MeasurableSet s) (hnull : μ sᶜ = 0)
    (J : H →ₗᵢ[ℂ] Lp F 2 μ)
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F))
    (hρ : ∀ b : B, ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J (b : H →L[ℂ] H) f x = ρ x (Unitization.inr b) (f x))
    (R : (vonNeumannCenter P).commutant.toStarSubalgebra → Ω → F →L[ℂ] F)
    (hR : ∀ T : (vonNeumannCenter P).commutant.toStarSubalgebra,
      ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
        isometricExtension J (T : H →L[ℂ] H) f x = R T x (f x)) :
    CentralDecompositionData μ (conullProjectionFiber s ρ) P := by
  classical
  let τ := zeroExtendNonunitalRepresentation s ρ
  let p : Ω → F →L[ℂ] F := fun x => nonunitalUnitProjection (τ x)
  let hp : ∀ x, IsStarProjection (p x) := fun x => nonunitalUnitProjection_isStarProjection (τ x)
  let σf : ∀ x, B →⋆ₐ[ℂ] (conullProjectionFiber s ρ x →L[ℂ] conullProjectionFiber s ρ x) :=
    fun x => nonunitalRangeRepresentation (τ x)
  let algebra : ∀ x, VonNeumannAlgebra (conullProjectionFiber s ρ x) :=
    fun x => representationVonNeumannAlgebra (σf x)
  let fiber : (vonNeumannCenter P).commutant.toStarSubalgebra →
      ∀ x, conullProjectionFiber s ρ x →L[ℂ] conullProjectionFiber s ρ x :=
    fun T x => projectionFiberCompression (p x) (hp x) (R T x)
  have hτ (b : B) : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
      isometricExtension J (b : H →L[ℂ] H) f x = τ x b (f x) := by
    intro f
    simpa only [τ, zeroExtendNonunitalRepresentation_apply] using
      zeroExtendOperatorField_action μ s hs hnull _ _ (hρ b) f
  have hP : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
      isometricExtension J 1 f x = p x (f x) := by
    simpa only [OneMemClass.coe_one, p, nonunitalUnitProjection] using hτ (1 : B)
  have hsub : ∀ T U, ∀ᵐ x ∂μ, fiber (T - U) x = fiber T x - fiber U x := by
    intro T U
    filter_upwards [isometric_raw_field_sub μ J _ R hR T U] with x hx
    dsimp only [fiber]
    rw [hx, projectionFiberCompression_sub]
  have hmul : ∀ T U, ∀ᵐ x ∂μ, fiber (T * U) x = fiber T x * fiber U x := by
    intro T U
    filter_upwards [isometric_raw_field_mul μ J _ R hR T U,
      ae_isometric_field_left_support μ J p hP U (R U) (hR U)] with x hx hu
    dsimp only [fiber]
    rw [hx, projectionFiberCompression_mul (p x) (hp x) (R T x) (R U x) hu]
  have hmem : ∀ T : P.toStarSubalgebra, ∀ᵐ x ∂μ,
      fiber (centerCommutantInclusion P T) x ∈ algebra x := by
    intro T
    have hTin : (T : H →L[ℂ] H) ∈ representationVonNeumannAlgebra B.subtype := by
      rw [hgen]
      exact T.property
    exact ae_global_projection_mem_of_isometric_closure μ s hs hnull J B.subtype ρ hρ
      T hTin (R (centerCommutantInclusion P T)) (hR (centerCommutantInclusion P T))
  have hnorm : ∀ (T : (vonNeumannCenter P).commutant.toStarSubalgebra) c, 0 ≤ c →
      (‖(T : H →L[ℂ] H)‖ ≤ c ↔ ∀ᵐ x ∂μ, ‖fiber T x‖ ≤ c) := by
    intro T c hc
    exact norm_le_iff_compressed_field μ J p hp hP T (R T) (hR T) c hc
  have hmatrix : ∀ n (X : Matrix (Fin n) (Fin n)
      (vonNeumannCenter P).commutant.toStarSubalgebra) c, 0 ≤ c →
      (‖matrixOperator (fun i j => (X i j : H →L[ℂ] H))‖ ≤ c ↔
        ∀ᵐ x ∂μ, ‖matrixOperator (fun i j => fiber (X i j) x)‖ ≤ c) := by
    intro n X c hc
    exact matrix_norm_le_iff_compressed_field μ J p hp hP
      (fun i j => (X i j : H →L[ℂ] H)) (fun i j => R (X i j))
      (fun i j => hR (X i j)) c hc
  have hagrees : ∀ b : B, ∀ᵐ x ∂μ,
      fiber (centerCommutantInclusion P ⟨b.val, hB b.property⟩) x = σf x b := by
    intro b
    have heq := fields_eq_of_same_action μ (isometricExtension J (b : H →L[ℂ] H))
      (R (centerCommutantInclusion P ⟨b.val, hB b.property⟩)) (fun x => τ x b)
      (hR (centerCommutantInclusion P ⟨b.val, hB b.property⟩)) (hτ b)
    filter_upwards [heq] with x hx
    dsimp only [fiber, σf]
    rw [hx]
    exact (projectionFiberAction_eq_compression _ _ _
      (nonunitalUnitProjection_commutes (τ x) b)).symm
  have htests := exists_central_decomposition_tests μ
    (conullProjectionFiber s ρ) P B hB algebra fiber σf hagrees
    (Filter.Eventually.of_forall fun _ => rfl)
  let test := Classical.choose htests
  have htest := (Classical.choose_spec htests).1
  have hdense := (Classical.choose_spec htests).2
  exact {
    algebra := algebra
    fiber := fiber
    map_sub := hsub
    map_mul := hmul
    mem := hmem
    norm_le_iff := hnorm
    matrix_norm_le_iff := hmatrix
    test := test
    test_norm := htest
    test_dense := hdense }
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonCentralData
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
universe u
variable {A H : Type u} [CommCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
def commonCentralField (P : VonNeumannAlgebra H)
    (hcentral : starSubalgebraCommutant π.range = (vonNeumannCenter P).commutant)
    (T : (vonNeumannCenter P).commutant.toStarSubalgebra) :
    WeakDual.characterSpace ℂ A → ScalarHilbertCoordinates D.generators →L[ℂ]
      ScalarHilbertCoordinates D.generators :=
  commonCommutantField π D ⟨T.val, by rw [hcentral]; exact T.property⟩
theorem commonCentralField_action (P : VonNeumannAlgebra H)
    (hcentral : starSubalgebraCommutant π.range = (vonNeumannCenter P).commutant)
    (T : (vonNeumannCenter P).commutant.toStarSubalgebra) (f : CommonCyclicHilbert π D) :
    ∀ᵐ x ∂cyclicCommonBaseMeasure π D,
      isometricExtension (cyclicCommonEmbedding π D) T f x =
        commonCentralField π D P hcentral T x (f x) :=
  commonCommutantField_action π D
    ⟨T.val, by rw [hcentral]; exact T.property⟩ f
def commonProjectionCentralData (P : VonNeumannAlgebra H)
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (B : Set (H →L[ℂ] H))]
    [TopologicalSpace.SeparableSpace B]
    (hB : B ≤ P.toStarSubalgebra)
    (hBgen : representationVonNeumannAlgebra B.subtype = P)
    (hcentral : starSubalgebraCommutant π.range = (vonNeumannCenter P).commutant)
    (s : Set (WeakDual.characterSpace ℂ A)) (hs : MeasurableSet s)
    (hnull : (cyclicCommonBaseMeasure π D) sᶜ = 0)
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ]
      (ScalarHilbertCoordinates D.generators →L[ℂ] ScalarHilbertCoordinates D.generators))
    (hρ : ∀ b : B, ∀ f : CommonCyclicHilbert π D,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → WeakDual.characterSpace ℂ A)
        (cyclicCommonBaseMeasure π D),
        isometricExtension (cyclicCommonEmbedding π D) (b : H →L[ℂ] H) f x =
          ρ x (Unitization.inr b) (f x)) :
    CentralDecompositionData (cyclicCommonBaseMeasure π D) (conullProjectionFiber s ρ) P :=
  projectionCentralData (cyclicCommonBaseMeasure π D) P B hB hBgen s hs hnull
    (cyclicCommonEmbedding π D) ρ hρ (commonCentralField π D P hcentral)
    (commonCentralField_action π D P hcentral)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonFiberRepresentations
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A B H : Type*} [CommCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
  [CStarAlgebra B] [TopologicalSpace.SeparableSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
theorem exists_conull_common_representations
    (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : ∀ b a, σ b * π a = π a * σ b) :
    ∃ s : Set (WeakDual.characterSpace ℂ A), MeasurableSet s ∧
      (cyclicCommonBaseMeasure π D) sᶜ = 0 ∧
      ∃ ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ]
          (ScalarHilbertCoordinates D.generators →L[ℂ] ScalarHilbertCoordinates D.generators),
        ∀ (b : B) (f : CommonCyclicHilbert π D),
          ∀ᵐ (x : s) ∂Measure.comap ((↑) : s → WeakDual.characterSpace ℂ A)
              (cyclicCommonBaseMeasure π D),
            isometricExtension (cyclicCommonEmbedding π D) (σ b) f x =
              ρ x (Unitization.inr b) (f x) := by
  let : TopologicalSpace.SeparableSpace (Unitization ℂ B) := separable_unitization
  obtain ⟨s, hsm, hsnull, ρ, haction, _⟩ :=
    exists_conull_diagonal_star_representations (cyclicCommonBaseMeasure π D)
      (unitalizedExtension (cyclicCommonEmbedding π D) σ) (by
        intro b r hr
        apply unitalizedExtension_commutes
        intro c
        exact commonExtension_commutes_localizations π D (σ c) (hσ c) r hr)
  refine ⟨s, hsm, hsnull, ρ, ?_⟩
  intro b f
  simpa only [unitalizedExtension_inr] using haction (Unitization.inr b) f
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/BoundedMeasurableField
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem aestronglyMeasurable_field_simple
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (f : SimpleFunc Ω H) : AEStronglyMeasurable (fun a => R a (f a)) μ := by
  classical
  induction f using SimpleFunc.induction' with
  | const x => simpa only [SimpleFunc.const_apply] using hR x
  | @pcw f g s hs hf hg =>
    have heq : (fun a => R a (f.piecewise s hs g a)) =
        s.piecewise (fun a => R a (f a)) (fun a => R a (g a)) := by
      funext a
      by_cases ha : a ∈ s <;> simp [SimpleFunc.piecewise_apply, ha]
    rw [heq]
    exact hf.restrict.piecewise hs hg.restrict
theorem aestronglyMeasurable_field_apply
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    {f : Ω → H} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a => R a (f a)) μ := by
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hlim : AEStronglyMeasurable (fun a => R a (g a)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => aestronglyMeasurable_field_simple μ R hR (hg.approx n))
    exact Eventually.of_forall fun a =>
      ((R a).continuous.tendsto (g a)).comp (hg.tendsto_approx a)
  apply hlim.congr
  filter_upwards [hf.ae_eq_mk] with a ha
  exact congrArg (R a) ha.symm
theorem boundedField_memLp
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) (f : Lp H 2 μ) :
    MemLp (fun a => R a (f a)) 2 μ := by
  apply (Lp.memLp f).of_le_mul (c := C)
    (aestronglyMeasurable_field_apply μ R hR (Lp.aestronglyMeasurable f))
  filter_upwards [hbound] with a ha
  exact ((R a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
def boundedFieldVector
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) (f : Lp H 2 μ) : Lp H 2 μ :=
  (boundedField_memLp μ R hR C hbound f).toLp (fun a => R a (f a))
theorem boundedFieldVector_ae
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) (f : Lp H 2 μ) :
    boundedFieldVector μ R hR C hbound f =ᵐ[μ] fun a => R a (f a) :=
  MemLp.coeFn_toLp _
def boundedFieldLinear
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ where
  toFun := boundedFieldVector μ R hR C hbound
  map_add' f g := by
    apply Lp.ext
    filter_upwards [boundedFieldVector_ae μ R hR C hbound (f + g),
      boundedFieldVector_ae μ R hR C hbound f, boundedFieldVector_ae μ R hR C hbound g,
      Lp.coeFn_add f g, Lp.coeFn_add (boundedFieldVector μ R hR C hbound f)
        (boundedFieldVector μ R hR C hbound g)] with a hfg hf hg hin hout
    rw [hfg, hout, hin]
    simp only [Pi.add_apply, map_add, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [boundedFieldVector_ae μ R hR C hbound (c • f),
      boundedFieldVector_ae μ R hR C hbound f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (boundedFieldVector μ R hR C hbound f)] with a hcf hf hin hout
    change boundedFieldVector μ R hR C hbound (c • f) a =
      (c • boundedFieldVector μ R hR C hbound f) a
    rw [hcf, hout, hin]
    simp only [Pi.smul_apply, map_smul, hf]
theorem boundedFieldVector_norm_le
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) (f : Lp H 2 μ) :
    ‖boundedFieldVector μ R hR C hbound f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedFieldVector_ae μ R hR C hbound f, hbound] with a ha hb
  rw [ha]
  exact ((R a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
def boundedFieldOperator
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (boundedFieldLinear μ R hR C hbound).mkContinuous C
    (boundedFieldVector_norm_le μ R hR C hbound)
theorem boundedFieldOperator_action
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) (f : Lp H 2 μ) :
    ∀ᵐ a ∂μ, boundedFieldOperator μ R hR C hbound f a = R a (f a) :=
  boundedFieldVector_ae μ R hR C hbound f
theorem boundedFieldOperator_left_support
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C)
    (P : Lp H 2 μ →L[ℂ] Lp H 2 μ) (p : Ω → H →L[ℂ] H)
    (hP : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, P f a = p a (f a))
    (hsupport : ∀ᵐ a ∂μ, p a * R a = R a) :
    P * boundedFieldOperator μ R hR C hbound = boundedFieldOperator μ R hR C hbound := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [hP (boundedFieldOperator μ R hR C hbound f),
    boundedFieldOperator_action μ R hR C hbound f, hsupport] with a hpf hrf ha
  change P (boundedFieldOperator μ R hR C hbound f) a =
    boundedFieldOperator μ R hR C hbound f a
  rw [hpf, hrf]
  exact congrArg (fun X : H →L[ℂ] H => X (f a)) ha
theorem boundedFieldOperator_right_support
    (R : Ω → H →L[ℂ] H)
    (hR : ∀ x : H, AEStronglyMeasurable (fun a => R a x) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C)
    (P : Lp H 2 μ →L[ℂ] Lp H 2 μ) (p : Ω → H →L[ℂ] H)
    (hP : ∀ f : Lp H 2 μ, ∀ᵐ a ∂μ, P f a = p a (f a))
    (hsupport : ∀ᵐ a ∂μ, R a * p a = R a) :
    boundedFieldOperator μ R hR C hbound * P = boundedFieldOperator μ R hR C hbound := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [hP f, boundedFieldOperator_action μ R hR C hbound (P f),
    boundedFieldOperator_action μ R hR C hbound f, hsupport] with a hpf hrpf hrf ha
  change boundedFieldOperator μ R hR C hbound (P f) a =
    boundedFieldOperator μ R hR C hbound f a
  rw [hrpf, hpf, hrf]
  exact congrArg (fun X : H →L[ℂ] H => X (f a)) ha
variable [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace H]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ContinuousFieldCommutation
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in theorem boundedFieldOperator_commutes_continuous
    (R : Ω → H →L[ℂ] H)
    (hmeas : ∀ v : H, AEStronglyMeasurable (fun a => R a v) μ)
    (C : ℝ) (hbound : ∀ᵐ a ∂μ, ‖R a‖ ≤ C) (f : C(Ω, ℂ)) :
    boundedFieldOperator μ R hmeas C hbound * VectorL2.continuousL2Mul μ f =
      VectorL2.continuousL2Mul μ f * boundedFieldOperator μ R hmeas C hbound := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [boundedFieldOperator_action μ R hmeas C hbound
      (VectorL2.continuousL2Mul μ f ξ),
    boundedFieldOperator_action μ R hmeas C hbound ξ,
    VectorL2.continuousL2Mul_ae μ f ξ,
    VectorL2.continuousL2Mul_ae μ f (boundedFieldOperator μ R hmeas C hbound ξ)]
    with a hRm hR hm hmr
  change boundedFieldOperator μ R hmeas C hbound (VectorL2.continuousL2Mul μ f ξ) a =
    VectorL2.continuousL2Mul μ f (boundedFieldOperator μ R hmeas C hbound ξ) a
  rw [hRm, hmr, hm, hR, map_smul]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/RankOneFactorCriterion
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in theorem scalar_of_commutes_rankOne (T : H →L[ℂ] H)
    (hT : ∀ v w : H, T * InnerProductSpace.rankOne ℂ v w =
      InnerProductSpace.rankOne ℂ v w * T) :
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  rcases subsingleton_or_nontrivial H with hs | hn
  · let := hs
    exact ⟨0, Subsingleton.elim _ _⟩
  · let := hn
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hvv : inner ℂ v v ≠ 0 := (inner_self_ne_zero (𝕜 := ℂ)).2 hv
    have h (x : H) : inner ℂ v v • T x = inner ℂ v (T v) • x := by
      have hx := congrArg (fun S : H →L[ℂ] H => S v) (hT x v)
      simpa only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul] using hx
    refine ⟨(inner ℂ v v)⁻¹ * inner ℂ v (T v), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change T x = ((inner ℂ v v)⁻¹ * inner ℂ v (T v)) • x
    calc
      T x = (inner ℂ v v)⁻¹ • (inner ℂ v v • T x) := by
        rw [smul_smul, inv_mul_cancel₀ hvv, one_smul]
      _ = (inner ℂ v v)⁻¹ • (inner ℂ v (T v) • x) := congrArg (fun z : H => (inner ℂ v v)⁻¹ • z) (h x)
      _ = _ := by rw [smul_smul]
theorem scalar_of_commutes_dense_rankOne {ι : Type*} (d : ι → H)
    (hd : DenseRange d) (T : H →L[ℂ] H)
    (hT : ∀ i j, T * InnerProductSpace.rankOne ℂ (d i) (d j) =
      InnerProductSpace.rankOne ℂ (d i) (d j) * T) :
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  apply scalar_of_commutes_rankOne T
  have hr : Continuous (fun q : H × H => InnerProductSpace.rankOne ℂ q.1 q.2) := by
    change Continuous (fun q : H × H =>
      (ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ q.2)) q.1)
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp continuous_snd)).clm_apply continuous_fst
  have hc : IsClosed {q : H × H |
      T * InnerProductSpace.rankOne ℂ q.1 q.2 =
        InnerProductSpace.rankOne ℂ q.1 q.2 * T} := by
    exact isClosed_eq (continuous_const.mul hr) (hr.mul continuous_const)
  exact hd.induction_on₂ hc hT
theorem projectionFiber_denseRange {ι : Type*} (d : ι → H) (hd : DenseRange d)
    (p : H →L[ℂ] H) (hp : IsStarProjection p) :
    DenseRange (fun i => projectionFiberRetraction p hp (d i)) := by
  have hr : Function.Surjective (projectionFiberRetraction p hp) := by
    intro x
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact projectionFiber_fixed p hp x
  exact hr.denseRange.comp hd (projectionFiberRetraction p hp).continuous
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ProjectionRankOne
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem projection_rankOne_support (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (v w : H) :
    p * InnerProductSpace.rankOne ℂ (p v) (p w) =
        InnerProductSpace.rankOne ℂ (p v) (p w) ∧
      InnerProductSpace.rankOne ℂ (p v) (p w) * p =
        InnerProductSpace.rankOne ℂ (p v) (p w) := by
  have hpp (x : H) : p (p x) = p x :=
    congrArg (fun L : H →L[ℂ] H => L x) hp.isIdempotentElem.eq
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change p (inner ℂ (p w) x • p v) = inner ℂ (p w) x • p v
    rw [map_smul, hpp]
  · apply ContinuousLinearMap.ext
    intro x
    change inner ℂ (p w) (p x) • p v = inner ℂ (p w) x • p v
    have ha : p.adjoint (p w) = p w := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq, hpp]
    rw [← ContinuousLinearMap.adjoint_inner_left, ha]
theorem projectionFiberCompression_rankOne (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (v w : H) :
    projectionFiberCompression p hp (InnerProductSpace.rankOne ℂ (p v) (p w)) =
      InnerProductSpace.rankOne ℂ (projectionFiberRetraction p hp v)
        (projectionFiberRetraction p hp w) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change p (inner ℂ (p w) (x : H) • p v) = inner ℂ (p w) (x : H) • p v
  rw [map_smul]
  exact congrArg (_ • ·) (congrArg (fun L : H →L[ℂ] H => L v) hp.isIdempotentElem.eq)
theorem norm_projection_apply_le (p : H →L[ℂ] H) (hp : IsStarProjection p) (v : H) :
    ‖p v‖ ≤ ‖v‖ := by
  calc
    ‖p v‖ ≤ ‖p‖ * ‖v‖ := p.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
      (norm_projection_le_one p hp.isSelfAdjoint.star_eq hp.isIdempotentElem.eq) (norm_nonneg v)
    _ = ‖v‖ := one_mul _
theorem norm_projection_rankOne_le (p : H →L[ℂ] H) (hp : IsStarProjection p)
    (v w : H) : ‖InnerProductSpace.rankOne ℂ (p v) (p w)‖ ≤ ‖v‖ * ‖w‖ := by
  rw [InnerProductSpace.norm_rankOne]
  exact mul_le_mul (norm_projection_apply_le p hp v) (norm_projection_apply_le p hp w)
    (norm_nonneg _) (norm_nonneg _)
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
omit [CompleteSpace H] in theorem aestronglyMeasurable_projection_rankOne
    (p : Ω → H →L[ℂ] H)
    (hmeas : ∀ v : H, AEStronglyMeasurable (fun a => p a v) μ) (v w x : H) :
    AEStronglyMeasurable
      (fun a => InnerProductSpace.rankOne ℂ (p a v) (p a w) x) μ := by
  exact ((hmeas w).inner aestronglyMeasurable_const).smul (hmeas v)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SupportedFieldRecovery
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {Ω H F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (μ : Measure Ω) (J : H →ₗᵢ[ℂ] Lp F 2 μ)
theorem isometricExtension_boundedField_compression
    (p R : Ω → F →L[ℂ] F)
    (hP : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J 1 f x = p x (f x))
    (hmeas : ∀ v : F, AEStronglyMeasurable (fun x => R x v) μ)
    (C : ℝ) (hbound : ∀ᵐ x ∂μ, ‖R x‖ ≤ C)
    (hleft : ∀ᵐ x ∂μ, p x * R x = R x)
    (hright : ∀ᵐ x ∂μ, R x * p x = R x) :
    isometricExtension J
      ((J.toContinuousLinearMap.adjoint.comp (boundedFieldOperator μ R hmeas C hbound)).comp
        J.toContinuousLinearMap) = boundedFieldOperator μ R hmeas C hbound :=
  isometricExtension_compression J _
    (boundedFieldOperator_left_support μ R hmeas C hbound _ p hP hleft)
    (boundedFieldOperator_right_support μ R hmeas C hbound _ p hP hright)
variable [IsFiniteMeasure μ]
theorem aestronglyMeasurable_isometric_projection_column
    (p : Ω → F →L[ℂ] F)
    (hP : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ, isometricExtension J 1 f x = p x (f x))
    (v : F) : AEStronglyMeasurable (fun x => p x v) μ :=
  (Lp.aestronglyMeasurable (isometricExtension J 1 (Lp.const 2 μ v))).congr
    (pointwise_action_column μ _ p hP v)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/FreeProduct/CommonFieldCompression
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
variable {A H : Type*} [CommCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
def commonFieldCompression
    (R : WeakDual.characterSpace ℂ A → ScalarHilbertCoordinates D.generators →L[ℂ]
      ScalarHilbertCoordinates D.generators)
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => R x v) (cyclicCommonBaseMeasure π D))
    (C : ℝ) (hbound : ∀ᵐ x ∂cyclicCommonBaseMeasure π D, ‖R x‖ ≤ C) : H →L[ℂ] H :=
  ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint.comp
    (boundedFieldOperator (cyclicCommonBaseMeasure π D) R hmeas C hbound)).comp
      (cyclicCommonEmbedding π D).toContinuousLinearMap
theorem commonFieldCompression_eq
    (R : WeakDual.characterSpace ℂ A → ScalarHilbertCoordinates D.generators →L[ℂ]
      ScalarHilbertCoordinates D.generators)
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => R x v) (cyclicCommonBaseMeasure π D))
    (C : ℝ) (hbound : ∀ᵐ x ∂cyclicCommonBaseMeasure π D, ‖R x‖ ≤ C) :
    commonFieldCompression π D R hmeas C hbound =
      ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint.comp
        (boundedFieldOperator (cyclicCommonBaseMeasure π D) R hmeas C hbound)).comp
          (cyclicCommonEmbedding π D).toContinuousLinearMap := rfl
theorem commonFieldCompression_mem
    (R : WeakDual.characterSpace ℂ A → ScalarHilbertCoordinates D.generators →L[ℂ]
      ScalarHilbertCoordinates D.generators)
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => R x v) (cyclicCommonBaseMeasure π D))
    (C : ℝ) (hbound : ∀ᵐ x ∂cyclicCommonBaseMeasure π D, ‖R x‖ ≤ C) :
    commonFieldCompression π D R hmeas C hbound ∈ starSubalgebraCommutant π.range := by
  rw [← SetLike.mem_coe, coe_starSubalgebraCommutant]
  rintro _ ⟨a, rfl⟩
  apply Eq.symm
  apply commonCompression_commutes_representation π D
  intro b
  rw [commonScalarRepresentation_apply]
  exact boundedFieldOperator_commutes_continuous (cyclicCommonBaseMeasure π D)
    R hmeas C hbound (gelfandStarTransform A b)
theorem commonFieldCompression_mem_of_range_eq {B : Type*} [CStarAlgebra B]
    (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hgen : representationVonNeumannAlgebra σ = starSubalgebraCommutant π.range)
    (R : WeakDual.characterSpace ℂ A → ScalarHilbertCoordinates D.generators →L[ℂ]
      ScalarHilbertCoordinates D.generators)
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => R x v) (cyclicCommonBaseMeasure π D))
    (C : ℝ) (hbound : ∀ᵐ x ∂cyclicCommonBaseMeasure π D, ‖R x‖ ≤ C) :
    ((cyclicCommonEmbedding π D).toContinuousLinearMap.adjoint.comp
      (boundedFieldOperator (cyclicCommonBaseMeasure π D) R hmeas C hbound)).comp
        (cyclicCommonEmbedding π D).toContinuousLinearMap ∈
      representationVonNeumannAlgebra σ := by
  have h := hgen.ge (commonFieldCompression_mem π D R hmeas C hbound)
  rw [commonFieldCompression_eq] at h
  exact h
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SupportedRankOneMembership
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
universe u
variable {Ω F H B : Type u} [MeasurableSpace Ω] [CStarAlgebra B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
theorem ae_supported_projection_rankOne_mem (μ : Measure Ω) [IsFiniteMeasure μ]
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (s : Set Ω) (hs : MeasurableSet s) (hnull : μ sᶜ = 0)
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F))
    (hρ : ∀ b : B, ∀ f : Lp F 2 μ,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → Ω) μ,
        isometricExtension J (σ b) f x = ρ x (Unitization.inr b) (f x))
    (hcompression : ∀ (R : Ω → F →L[ℂ] F)
      (hm : ∀ z, AEStronglyMeasurable (fun x => R x z) μ)
      (C : ℝ) (hb : ∀ᵐ x ∂μ, ‖R x‖ ≤ C),
      ((J.toContinuousLinearMap.adjoint.comp (boundedFieldOperator μ R hm C hb)).comp
        J.toContinuousLinearMap) ∈ representationVonNeumannAlgebra σ)
    (v w : F) :
    ∀ᵐ x ∂μ, InnerProductSpace.rankOne ℂ
      (projectionFiberRetraction
        (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
        (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) v)
      (projectionFiberRetraction
        (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
        (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) w) ∈
      representationVonNeumannAlgebra
        (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x)) := by
  let p := fun x => nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x)
  have hp (x) : IsStarProjection (p x) :=
    nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)
  have hP : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
      isometricExtension J 1 f x = p x (f x) := by
    intro f
    have h := zeroExtendOperatorField_action μ s hs hnull
      (isometricExtension J (σ 1)) (fun x => ρ x (Unitization.inr 1)) (hρ 1) f
    simpa only [map_one, zeroExtendNonunitalRepresentation_apply, nonunitalUnitProjection,
      p] using h
  let R := fun x => InnerProductSpace.rankOne ℂ (p x v) (p x w)
  have hm : ∀ z, AEStronglyMeasurable (fun x => R x z) μ :=
    aestronglyMeasurable_projection_rankOne μ p
      (aestronglyMeasurable_isometric_projection_column μ J p hP) v w
  have hb : ∀ᵐ x ∂μ, ‖R x‖ ≤ ‖v‖ * ‖w‖ :=
    Eventually.of_forall fun x => norm_projection_rankOne_le (p x) (hp x) v w
  let Q := boundedFieldOperator μ R hm (‖v‖ * ‖w‖) hb
  let T := (J.toContinuousLinearMap.adjoint.comp Q).comp J.toContinuousLinearMap
  have hT : T ∈ representationVonNeumannAlgebra σ := hcompression R hm _ hb
  have he : isometricExtension J T = Q :=
    isometricExtension_boundedField_compression μ J p R hP hm _ hb
      (Eventually.of_forall fun x => (projection_rankOne_support (p x) (hp x) v w).1)
      (Eventually.of_forall fun x => (projection_rankOne_support (p x) (hp x) v w).2)
  have haction : ∀ f : Lp F 2 μ, ∀ᵐ x ∂μ,
      isometricExtension J T f x = R x (f x) := by
    intro f
    rw [he]
    exact boundedFieldOperator_action μ R hm _ hb f
  have hmem := ae_global_projection_mem_of_isometric_closure μ s hs hnull J σ ρ hρ
    T hT R haction
  filter_upwards [hmem] with x hx
  change projectionFiberCompression (p x) (hp x)
    (InnerProductSpace.rankOne ℂ (p x v) (p x w)) ∈ _ at hx
  rw [projectionFiberCompression_rankOne] at hx
  exact hx
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonRankOneClosure
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
universe u
variable {A B H : Type u} [CommCStarAlgebra A] [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
set_option maxHeartbeats 550000 in
theorem ae_common_projection_rankOne_mem
    (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hgen : representationVonNeumannAlgebra σ = starSubalgebraCommutant π.range)
    (s : Set (WeakDual.characterSpace ℂ A)) (hs : MeasurableSet s)
    (hnull : (cyclicCommonBaseMeasure π D) sᶜ = 0)
    (ρ : ∀ _x : s, Unitization ℂ B →⋆ₐ[ℂ]
      (ScalarHilbertCoordinates D.generators →L[ℂ] ScalarHilbertCoordinates D.generators))
    (hρ : ∀ b : B, ∀ f : CommonCyclicHilbert π D,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → WeakDual.characterSpace ℂ A)
        (cyclicCommonBaseMeasure π D),
        isometricExtension (cyclicCommonEmbedding π D) (σ b) f x =
          ρ x (Unitization.inr b) (f x))
    (v w : ScalarHilbertCoordinates D.generators) :
    ∀ᵐ x ∂cyclicCommonBaseMeasure π D,
      InnerProductSpace.rankOne ℂ
        (projectionFiberRetraction
          (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
          (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) v)
        (projectionFiberRetraction
          (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
          (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) w) ∈
        representationVonNeumannAlgebra
          (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x)) := by
  exact ae_supported_projection_rankOne_mem (cyclicCommonBaseMeasure π D)
    (cyclicCommonEmbedding π D) σ s hs hnull ρ hρ
    (commonFieldCompression_mem_of_range_eq π D σ hgen) v w
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Tracial/JointCStarSource
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped Topology
variable {A : Type*} [CStarAlgebra A]
abbrev jointCStarSource (B C : StarSubalgebra ℂ A) : StarSubalgebra ℂ A :=
  (B ⊔ C).topologicalClosure
instance jointCStarSource_isClosed (B C : StarSubalgebra ℂ A) :
    IsClosed (jointCStarSource B C : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _
theorem le_jointCStarSource_left (B C : StarSubalgebra ℂ A) :
    B ≤ jointCStarSource B C :=
  le_sup_left.trans (StarSubalgebra.le_topologicalClosure _)
theorem le_jointCStarSource_right (B C : StarSubalgebra ℂ A) :
    C ≤ jointCStarSource B C :=
  le_sup_right.trans (StarSubalgebra.le_topologicalClosure _)
theorem jointCStarSource_minimal (B C S : StarSubalgebra ℂ A)
    (hB : B ≤ S) (hC : C ≤ S) (hS : IsClosed (S : Set A)) :
    jointCStarSource B C ≤ S :=
  StarSubalgebra.topologicalClosure_minimal (sup_le hB hC) hS
theorem jointCStarSource_eq_dense_generators
    (B C : StarSubalgebra ℂ A)
    (b : ℕ → B) (hb : DenseRange b) (c : ℕ → C) (hc : DenseRange c) :
    jointCStarSource B C =
      (StarAlgebra.adjoin ℂ
        (Set.range (fun n => (b n : A)) ∪ Set.range (fun n => (c n : A)))).topologicalClosure := by
  let S := (StarAlgebra.adjoin ℂ
    (Set.range (fun n => (b n : A)) ∪ Set.range (fun n => (c n : A)))).topologicalClosure
  have hS : IsClosed (S : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  have hbS : B ≤ S := by
    intro x hx
    exact hb.induction_on (p := fun y : B => (y : A) ∈ S)
      (⟨x, hx⟩ : B) (hS.preimage continuous_subtype_val) (fun n =>
      StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ _ (Or.inl (Set.mem_range_self n))))
  have hcS : C ≤ S := by
    intro x hx
    exact hc.induction_on (p := fun y : C => (y : A) ∈ S)
      (⟨x, hx⟩ : C) (hS.preimage continuous_subtype_val) (fun n =>
      StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ _ (Or.inr (Set.mem_range_self n))))
  apply le_antisymm (jointCStarSource_minimal B C S hbS hcS hS)
  apply StarSubalgebra.topologicalClosure_minimal _
    (StarSubalgebra.isClosed_topologicalClosure _)
  apply StarAlgebra.adjoin_le
  rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact le_jointCStarSource_left B C (b n).property
  · exact le_jointCStarSource_right B C (c n).property
instance jointCStarSource_separable (B C : StarSubalgebra ℂ A)
    [TopologicalSpace.SeparableSpace B] [TopologicalSpace.SeparableSpace C] :
    TopologicalSpace.SeparableSpace (jointCStarSource B C) := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq B
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq C
  rw [jointCStarSource_eq_dense_generators B C b hb c hc]
  apply TopologicalSpace.IsSeparable.separableSpace
  exact (isSeparable_starAlgebra_adjoin
    ((Set.countable_range _).union (Set.countable_range _))).closure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem source_commutant_eq
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) (P : VonNeumannAlgebra H)
    (hB : (starSubalgebraCommutant B).commutant = P) :
    starSubalgebraCommutant B = P.commutant := by
  have h := congrArg VonNeumannAlgebra.commutant hB
  simpa only [VonNeumannAlgebra.commutant_commutant] using h
theorem jointCStarSource_commutant
    (P : VonNeumannAlgebra H) (B C : StarSubalgebra ℂ (H →L[ℂ] H))
    (hB : B ≤ P.toStarSubalgebra) (hC : C ≤ P.commutant.toStarSubalgebra)
    (hBgen : (starSubalgebraCommutant B).commutant = P)
    (hCgen : (starSubalgebraCommutant C).commutant = P.commutant) :
    starSubalgebraCommutant (jointCStarSource B C) = vonNeumannCenter P := by
  have hB' := source_commutant_eq B P hBgen
  have hC' : starSubalgebraCommutant C = P := by
    simpa only [VonNeumannAlgebra.commutant_commutant] using
      source_commutant_eq C P.commutant hCgen
  have hclosed : IsClosed ((vonNeumannCenter P).commutant.toStarSubalgebra :
      Set (H →L[ℂ] H)) := by
    change IsClosed ((vonNeumannCenter P).commutant : Set (H →L[ℂ] H))
    rw [VonNeumannAlgebra.coe_commutant]
    exact Set.isClosed_centralizer _
  have hBcentral : B ≤ (vonNeumannCenter P).commutant.toStarSubalgebra :=
    hB.trans (le_center_commutant P)
  have hCcentral : C ≤ (vonNeumannCenter P).commutant.toStarSubalgebra := by
    intro x hx
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro z hz
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hC hx)) z hz.1
  have hS := jointCStarSource_minimal B C _ hBcentral hCcentral hclosed
  apply VonNeumannAlgebra.ext
  intro T
  constructor
  · intro hT
    have hcomm : ∀ x ∈ jointCStarSource B C, x * T = T * x := by
      simpa only [← SetLike.mem_coe, coe_starSubalgebraCommutant,
        Set.mem_centralizer_iff] using hT
    have hTB : T ∈ starSubalgebraCommutant B := by
      simpa only [← SetLike.mem_coe, coe_starSubalgebraCommutant,
        Set.mem_centralizer_iff] using
        (show ∀ x ∈ B, x * T = T * x from fun x hx =>
          hcomm x (le_jointCStarSource_left B C hx))
    have hTC : T ∈ starSubalgebraCommutant C := by
      simpa only [← SetLike.mem_coe, coe_starSubalgebraCommutant,
        Set.mem_centralizer_iff] using
        (show ∀ x ∈ C, x * T = T * x from fun x hx =>
          hcomm x (le_jointCStarSource_right B C hx))
    rw [hB'] at hTB
    rw [hC'] at hTC
    exact ⟨hTC, hTB⟩
  · intro hT
    rw [← SetLike.mem_coe, coe_starSubalgebraCommutant]
    intro x hx
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp (hS hx)) T hT).symm
theorem jointCStarSource_bicommutant
    (P : VonNeumannAlgebra H) (B C : StarSubalgebra ℂ (H →L[ℂ] H))
    (hB : B ≤ P.toStarSubalgebra) (hC : C ≤ P.commutant.toStarSubalgebra)
    (hBgen : (starSubalgebraCommutant B).commutant = P)
    (hCgen : (starSubalgebraCommutant C).commutant = P.commutant) :
    (starSubalgebraCommutant (jointCStarSource B C)).commutant =
      (vonNeumannCenter P).commutant :=
  congrArg VonNeumannAlgebra.commutant (jointCStarSource_commutant P B C hB hC hBgen hCgen)
theorem exists_separable_joint_cstar_source [TopologicalSpace.SeparableSpace H]
    (P : VonNeumannAlgebra H) :
    ∃ B C : StarSubalgebra ℂ (H →L[ℂ] H),
      IsClosed (B : Set (H →L[ℂ] H)) ∧ IsClosed (C : Set (H →L[ℂ] H)) ∧
      TopologicalSpace.SeparableSpace B ∧ TopologicalSpace.SeparableSpace C ∧
      B ≤ P.toStarSubalgebra ∧ C ≤ P.commutant.toStarSubalgebra ∧
      (starSubalgebraCommutant B).commutant = P ∧
      (starSubalgebraCommutant C).commutant = P.commutant ∧
      (starSubalgebraCommutant (jointCStarSource B C)).commutant =
        (vonNeumannCenter P).commutant := by
  obtain ⟨B, hBclosed, hBsep, hB, hBgen⟩ := exists_separable_generating_cstar_subalgebra P
  obtain ⟨C, hCclosed, hCsep, hC, hCgen⟩ :=
    exists_separable_generating_cstar_subalgebra P.commutant
  exact ⟨B, C, hBclosed, hCclosed, hBsep, hCsep, hB, hC, hBgen, hCgen,
    jointCStarSource_bicommutant P B C hB hC hBgen hCgen⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/JointFiberCommutants
namespace OAI
noncomputable section
namespace KadisonSimilarity
open scoped CStarAlgebra
variable {A K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem joint_source_representation_mem
    (B C : StarSubalgebra ℂ A)
    (σ : jointCStarSource B C →⋆ₐ[ℂ] (K →L[ℂ] K))
    (N : StarSubalgebra ℂ (K →L[ℂ] K)) (hN : IsClosed (N : Set (K →L[ℂ] K)))
    (hB : ∀ b : B, σ (StarSubalgebra.inclusion (le_jointCStarSource_left B C) b) ∈ N)
    (hC : ∀ c : C, σ (StarSubalgebra.inclusion (le_jointCStarSource_right B C) c) ∈ N)
    (s : jointCStarSource B C) : σ s ∈ N := by
  let D := N.comap σ
  have hD : IsClosed (D : Set (jointCStarSource B C)) :=
    hN.preimage (map_continuous σ)
  have hImage : IsClosed ((D.map (jointCStarSource B C).subtype) : Set A) := by
    rw [StarSubalgebra.coe_map]
    exact (jointCStarSource_isClosed B C).isClosedMap_subtype_val _ hD
  have hb : B ≤ D.map (jointCStarSource B C).subtype := by
    intro b hb
    exact ⟨StarSubalgebra.inclusion (le_jointCStarSource_left B C) ⟨b, hb⟩,
      hB ⟨b, hb⟩, rfl⟩
  have hc : C ≤ D.map (jointCStarSource B C).subtype := by
    intro c hc
    exact ⟨StarSubalgebra.inclusion (le_jointCStarSource_right B C) ⟨c, hc⟩,
      hC ⟨c, hc⟩, rfl⟩
  obtain ⟨t, ht, hts⟩ := jointCStarSource_minimal B C _ hb hc hImage s.property
  have heq : t = s := Subtype.ext hts
  change σ t ∈ N at ht
  simpa only [heq] using ht
theorem joint_second_mem_first_commutant
    (B C : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    (hBC : ∀ b : B, ∀ c : C, (b : A) * (c : A) = (c : A) * (b : A))
    (σ : jointCStarSource B C →⋆ₐ[ℂ] (K →L[ℂ] K)) (c : C) :
    σ (StarSubalgebra.inclusion (le_jointCStarSource_right B C) c) ∈
      (representationVonNeumannAlgebra
        (σ.comp (StarSubalgebra.inclusion (le_jointCStarSource_left B C)))).commutant := by
  apply (mem_representation_commutant_iff _ _).mpr
  rintro _ ⟨b, rfl⟩
  change σ (StarSubalgebra.inclusion (le_jointCStarSource_left B C) b) *
      σ (StarSubalgebra.inclusion (le_jointCStarSource_right B C) c) =
    σ (StarSubalgebra.inclusion (le_jointCStarSource_right B C) c) *
      σ (StarSubalgebra.inclusion (le_jointCStarSource_left B C) b)
  rw [← map_mul, ← map_mul]
  apply congrArg σ
  apply Subtype.ext
  exact hBC b c
theorem joint_center_mem_joint_commutant
    (B C : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    (hBC : ∀ b : B, ∀ c : C, (b : A) * (c : A) = (c : A) * (b : A))
    (σ : jointCStarSource B C →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : K →L[ℂ] K)
    (hT : T ∈ vonNeumannCenter (representationVonNeumannAlgebra
      (σ.comp (StarSubalgebra.inclusion (le_jointCStarSource_left B C))))) :
    T ∈ (representationVonNeumannAlgebra σ).commutant := by
  let σB := σ.comp (StarSubalgebra.inclusion (le_jointCStarSource_left B C))
  let P := representationVonNeumannAlgebra σB
  have ht : T ∈ P := hT.1
  have htc : T ∈ P.commutant := hT.2
  have hst : star T ∈ P := star_mem ht
  have hstc : star T ∈ P.commutant := star_mem htc
  let N := StarSubalgebra.centralizer ℂ ({T} : Set (K →L[ℂ] K))
  have hN : IsClosed (N : Set (K →L[ℂ] K)) := by
    rw [StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  have hb : ∀ b : B, σ (StarSubalgebra.inclusion (le_jointCStarSource_left B C) b) ∈ N := by
    intro b
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro g hg
    have hg' : g = T := Set.mem_singleton_iff.mp hg
    subst g
    have hmem : σB b ∈ P := mem_representationVonNeumannAlgebra σB b
    exact ⟨((VonNeumannAlgebra.mem_commutant_iff.mp htc) _ hmem).symm,
      ((VonNeumannAlgebra.mem_commutant_iff.mp hstc) _ hmem).symm⟩
  have hc : ∀ c : C, σ (StarSubalgebra.inclusion (le_jointCStarSource_right B C) c) ∈ N := by
    intro c
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro g hg
    have hg' : g = T := Set.mem_singleton_iff.mp hg
    subst g
    have hmem := joint_second_mem_first_commutant B C hBC σ c
    exact ⟨(VonNeumannAlgebra.mem_commutant_iff.mp hmem) _ ht,
      (VonNeumannAlgebra.mem_commutant_iff.mp hmem) _ hst⟩
  apply (mem_representation_commutant_iff σ T).mpr
  rintro _ ⟨s, rfl⟩
  have hmem := joint_source_representation_mem B C σ N hN hb hc s
  exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hmem) T (Set.mem_singleton T)).1.symm
theorem joint_center_commutes_joint_bicommutant
    (B C : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    (hBC : ∀ b : B, ∀ c : C, (b : A) * (c : A) = (c : A) * (b : A))
    (σ : jointCStarSource B C →⋆ₐ[ℂ] (K →L[ℂ] K)) (T Q : K →L[ℂ] K)
    (hT : T ∈ vonNeumannCenter (representationVonNeumannAlgebra
      (σ.comp (StarSubalgebra.inclusion (le_jointCStarSource_left B C)))))
    (hQ : Q ∈ representationVonNeumannAlgebra σ) : T * Q = Q * T :=
  ((VonNeumannAlgebra.mem_commutant_iff.mp
    (joint_center_mem_joint_commutant B C hBC σ T hT)) Q hQ).symm
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/JointFiberRestriction
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {B S F : Type*} [CStarAlgebra B] [CStarAlgebra S]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
def unitizationRestrict (φ : B →⋆ₐ[ℂ] S)
    (ρ : Unitization ℂ S →⋆ₐ[ℂ] (F →L[ℂ] F)) :
    Unitization ℂ B →⋆ₐ[ℂ] (F →L[ℂ] F) :=
  ρ.comp (Unitization.starMap φ.toNonUnitalStarAlgHom)
@[simp] theorem unitizationRestrict_inr (φ : B →⋆ₐ[ℂ] S)
    (ρ : Unitization ℂ S →⋆ₐ[ℂ] (F →L[ℂ] F)) (b : B) :
    unitizationRestrict φ ρ (Unitization.inr b) = ρ (Unitization.inr (φ b)) := by
  change ρ (Unitization.starMap φ.toNonUnitalStarAlgHom (Unitization.inr b)) = _
  rw [Unitization.starMap_inr]
  rfl
def projectionFiberEquivOfEq (p q : F →L[ℂ] F)
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p = q) :
    projectionFiber p hp ≃ₗᵢ[ℂ] projectionFiber q hq :=
  LinearIsometryEquiv.ofEq (projectionFiber p hp).toSubmodule
    (projectionFiber q hq).toSubmodule (by subst q; rfl)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/GlobalFiberRestriction
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {B S F : Type*} [CStarAlgebra B] [CStarAlgebra S]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem nonunitalRestrict_projection (φ : B →⋆ₐ[ℂ] S)
    (τ : S →⋆ₙₐ[ℂ] (F →L[ℂ] F)) :
    nonunitalUnitProjection (τ.comp φ.toNonUnitalStarAlgHom) = nonunitalUnitProjection τ := by
  change τ (φ 1) = τ 1
  rw [map_one]
variable {Ω : Type*} (s : Set Ω)
    (φ : B →⋆ₐ[ℂ] S) (ρ : ∀ _x : s, Unitization ℂ S →⋆ₐ[ℂ] (F →L[ℂ] F))
theorem zeroExtend_unitizationRestrict (x : Ω) :
    zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x =
      (zeroExtendNonunitalRepresentation s ρ x).comp φ.toNonUnitalStarAlgHom := by
  classical
  ext b
  simp only [NonUnitalStarAlgHom.comp_apply, zeroExtendNonunitalRepresentation_apply]
  by_cases hx : x ∈ s
  · simp only [zeroExtendOperatorField, dif_pos hx, unitizationRestrict_inr,
      StarAlgHom.coe_toNonUnitalStarAlgHom]
  · simp only [zeroExtendOperatorField, dif_neg hx]
theorem globalRestriction_projection (x : Ω) :
    nonunitalUnitProjection
        (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x) =
      nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x) := by
  rw [zeroExtend_unitizationRestrict, nonunitalRestrict_projection]
def globalRestrictionFiberEquiv (x : Ω) :
    projectionFiber
        (nonunitalUnitProjection
          (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x))
        (nonunitalUnitProjection_isStarProjection
          (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x)) ≃ₗᵢ[ℂ]
      projectionFiber (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
        (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) :=
  projectionFiberEquivOfEq _ _ _ _ (globalRestriction_projection s φ ρ x)
@[simp] theorem globalRestrictionFiberEquiv_coe (x : Ω)
    (v : projectionFiber
      (nonunitalUnitProjection
        (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x))
      (nonunitalUnitProjection_isStarProjection
        (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x))) :
    (globalRestrictionFiberEquiv s φ ρ x v : F) = v := rfl
theorem globalRestrictionFiberEquiv_intertwines (x : Ω) (b : B)
    (v : projectionFiber
      (nonunitalUnitProjection
        (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x))
      (nonunitalUnitProjection_isStarProjection
        (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x))) :
    globalRestrictionFiberEquiv s φ ρ x
        (nonunitalRangeRepresentation
          (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x) b v) =
      nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x) (φ b)
        (globalRestrictionFiberEquiv s φ ρ x v) := by
  apply Subtype.ext
  simp only [globalRestrictionFiberEquiv_coe, nonunitalRangeRepresentation_coe]
  exact congrArg (fun τ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F) => τ b (v : F))
    (zeroExtend_unitizationRestrict s φ ρ x)
theorem globalRestriction_range_conjugacy (x : Ω) :
    (globalRestrictionFiberEquiv s φ ρ x).conjStarAlgEquiv.toStarAlgHom.comp
        (nonunitalRangeRepresentation
          (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x)) =
      (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x)).comp φ := by
  apply StarAlgHom.ext
  intro b
  apply ContinuousLinearMap.ext
  intro v
  change globalRestrictionFiberEquiv s φ ρ x
    (nonunitalRangeRepresentation
      (zeroExtendNonunitalRepresentation s (fun y => unitizationRestrict φ (ρ y)) x) b
      ((globalRestrictionFiberEquiv s φ ρ x).symm v)) =
    nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x) (φ b) v
  rw [globalRestrictionFiberEquiv_intertwines, LinearIsometryEquiv.apply_symm_apply]
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/RepresentationCenterTransport
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {A H K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem representation_bicommutant_map_mem
    (θ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hθ : ∀ a, θ (σ a) = ρ a)
    (T : H →L[ℂ] H) (hT : T ∈ representationVonNeumannAlgebra σ) :
    θ T ∈ representationVonNeumannAlgebra ρ := by
  rw [← SetLike.mem_coe, coe_representationVonNeumannAlgebra] at hT ⊢
  intro Q hQ
  have hpre : θ.symm Q ∈ Set.centralizer (σ.range : Set (H →L[ℂ] H)) := by
    rintro _ ⟨a, rfl⟩
    apply θ.injective
    change θ (σ a * θ.symm Q) = θ (θ.symm Q * σ a)
    simp only [map_mul]
    change θ (σ a) * θ (θ.symm Q) = θ (θ.symm Q) * θ (σ a)
    rw [θ.apply_symm_apply, hθ]
    exact hQ (ρ a) ⟨a, rfl⟩
  have h := congrArg θ (hT (θ.symm Q) hpre)
  simpa only [map_mul, θ.apply_symm_apply] using h
theorem representation_commutant_map_mem
    (θ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hθ : ∀ a, θ (σ a) = ρ a)
    (T : H →L[ℂ] H) (hT : T ∈ (representationVonNeumannAlgebra σ).commutant) :
    θ T ∈ (representationVonNeumannAlgebra ρ).commutant := by
  apply (mem_representation_commutant_iff ρ (θ T)).mpr
  have ht := (mem_representation_commutant_iff σ T).mp hT
  rintro _ ⟨a, rfl⟩
  change ρ a * θ T = θ T * ρ a
  simpa only [map_mul, hθ] using congrArg θ (ht (σ a) ⟨a, rfl⟩)
theorem representation_center_map_mem
    (θ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hθ : ∀ a, θ (σ a) = ρ a)
    (T : H →L[ℂ] H) (hT : T ∈ vonNeumannCenter (representationVonNeumannAlgebra σ)) :
    θ T ∈ vonNeumannCenter (representationVonNeumannAlgebra ρ) :=
  ⟨representation_bicommutant_map_mem θ σ ρ hθ T hT.1,
    representation_commutant_map_mem θ σ ρ hθ T hT.2⟩
theorem scalar_center_of_representation_equiv
    (θ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hθ : ∀ a, θ (σ a) = ρ a)
    (hρ : ∀ a : (representationVonNeumannAlgebra ρ).toStarSubalgebra,
      (∀ b, a * b = b * a) → ∃ c : ℂ, a = algebraMap ℂ _ c) :
    ∀ a : (representationVonNeumannAlgebra σ).toStarSubalgebra,
      (∀ b, a * b = b * a) → ∃ c : ℂ, a = algebraMap ℂ _ c := by
  intro a ha
  have haCenter : (a : H →L[ℂ] H) ∈
      vonNeumannCenter (representationVonNeumannAlgebra σ) := by
    refine ⟨a.property, VonNeumannAlgebra.mem_commutant_iff.mpr ?_⟩
    intro b hb
    exact (congrArg Subtype.val (ha ⟨b, hb⟩)).symm
  have hθCenter := representation_center_map_mem θ σ ρ hθ a haCenter
  let aρ : (representationVonNeumannAlgebra ρ).toStarSubalgebra := ⟨θ a, hθCenter.1⟩
  have hcomm : ∀ b, aρ * b = b * aρ := by
    intro b
    apply Subtype.ext
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hθCenter.2) b b.property).symm
  obtain ⟨c, hc⟩ := hρ aρ hcomm
  refine ⟨c, Subtype.ext ?_⟩
  apply θ.injective
  have hval := congrArg Subtype.val hc
  change θ (a : H →L[ℂ] H) = algebraMap ℂ (K →L[ℂ] K) c at hval
  change θ (a : H →L[ℂ] H) = θ (algebraMap ℂ (H →L[ℂ] H) c)
  simpa only [Algebra.algebraMap_eq_smul_one, map_smul, map_one] using hval
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/JointRankOneFactors
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {A K ι : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem joint_first_scalar_center_of_rankOne
    (B C : StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    (hBC : ∀ b : B, ∀ c : C, (b : A) * (c : A) = (c : A) * (b : A))
    (σ : jointCStarSource B C →⋆ₐ[ℂ] (K →L[ℂ] K))
    (d : ι → K) (hd : DenseRange d)
    (hRank : ∀ i j, InnerProductSpace.rankOne ℂ (d i) (d j) ∈
      representationVonNeumannAlgebra σ) :
    ∀ a : (representationVonNeumannAlgebra
      (σ.comp (StarSubalgebra.inclusion (le_jointCStarSource_left B C)))).toStarSubalgebra,
      (∀ b, a * b = b * a) → ∃ c : ℂ, a = algebraMap ℂ _ c := by
  intro a ha
  have hcenter : (a : K →L[ℂ] K) ∈ vonNeumannCenter (representationVonNeumannAlgebra
      (σ.comp (StarSubalgebra.inclusion (le_jointCStarSource_left B C)))) := by
    refine ⟨a.property, VonNeumannAlgebra.mem_commutant_iff.mpr ?_⟩
    intro b hb
    exact (congrArg Subtype.val (ha ⟨b, hb⟩)).symm
  obtain ⟨c, hc⟩ := scalar_of_commutes_dense_rankOne d hd (a : K →L[ℂ] K)
    (fun i j => joint_center_commutes_joint_bicommutant B C hBC σ a _ hcenter (hRank i j))
  refine ⟨c, Subtype.ext ?_⟩
  change (a : K →L[ℂ] K) = c • (1 : K →L[ℂ] K)
  exact hc
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/JointFiberFactorCriterion
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
variable {A F Ω : Type*} [CStarAlgebra A]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace Ω]
theorem ae_joint_fiber_scalar_center
    (B C : StarSubalgebra ℂ A) [IsClosed (B : Set A)] [IsClosed (C : Set A)]
    (hBC : ∀ b : B, ∀ c : C, (b : A) * (c : A) = (c : A) * (b : A))
    (μ : Measure Ω) (s : Set Ω)
    (ρ : ∀ _x : s, Unitization ℂ (jointCStarSource B C) →⋆ₐ[ℂ] (F →L[ℂ] F))
    (d : ℕ → F) (hd : DenseRange d)
    (hRank : ∀ i j : ℕ, ∀ᵐ x ∂μ,
      InnerProductSpace.rankOne ℂ
        (projectionFiberRetraction
          (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
          (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) (d i))
        (projectionFiberRetraction
          (nonunitalUnitProjection (zeroExtendNonunitalRepresentation s ρ x))
          (nonunitalUnitProjection_isStarProjection (zeroExtendNonunitalRepresentation s ρ x)) (d j)) ∈
        representationVonNeumannAlgebra
          (nonunitalRangeRepresentation (zeroExtendNonunitalRepresentation s ρ x))) :
    ∀ᵐ x ∂μ,
      ∀ a : (representationVonNeumannAlgebra (nonunitalRangeRepresentation
        (zeroExtendNonunitalRepresentation s
          (fun y => unitizationRestrict
            (StarSubalgebra.inclusion (le_jointCStarSource_left B C)) (ρ y)) x))).toStarSubalgebra,
        (∀ b, a * b = b * a) → ∃ c : ℂ, a = algebraMap ℂ _ c := by
  let φ := StarSubalgebra.inclusion (le_jointCStarSource_left B C)
  let τ := zeroExtendNonunitalRepresentation s ρ
  let p := fun x => nonunitalUnitProjection (τ x)
  let hp := fun x => nonunitalUnitProjection_isStarProjection (τ x)
  have hall := eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun j => hRank i j
  filter_upwards [hall] with x hx
  have hscalar := joint_first_scalar_center_of_rankOne B C hBC
    (nonunitalRangeRepresentation (τ x))
    (fun i => projectionFiberRetraction (p x) (hp x) (d i))
    (projectionFiber_denseRange d hd (p x) (hp x)) hx
  apply scalar_center_of_representation_equiv
    (globalRestrictionFiberEquiv s φ ρ x).conjStarAlgEquiv
    _ ((nonunitalRangeRepresentation (τ x)).comp φ) _ hscalar
  intro b
  exact congrArg (fun f => f b) (globalRestriction_range_conjugacy s φ ρ x)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/CommonFiberFactors
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory Filter
universe u
variable {A H : Type u} [CommCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : CyclicDecompositionData π.range)
set_option maxHeartbeats 550000 in
theorem ae_common_fiber_scalar_center
    (B C : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (B : Set (H →L[ℂ] H))] [IsClosed (C : Set (H →L[ℂ] H))]
    (hBC : ∀ b : B, ∀ c : C, (b : H →L[ℂ] H) * (c : H →L[ℂ] H) =
      (c : H →L[ℂ] H) * (b : H →L[ℂ] H))
    (hgen : representationVonNeumannAlgebra (jointCStarSource B C).subtype =
      starSubalgebraCommutant π.range)
    (s : Set (WeakDual.characterSpace ℂ A)) (hs : MeasurableSet s)
    (hnull : (cyclicCommonBaseMeasure π D) sᶜ = 0)
    (ρ : ∀ _x : s, Unitization ℂ (jointCStarSource B C) →⋆ₐ[ℂ]
      (ScalarHilbertCoordinates D.generators →L[ℂ] ScalarHilbertCoordinates D.generators))
    (hρ : ∀ b : jointCStarSource B C, ∀ f : CommonCyclicHilbert π D,
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → WeakDual.characterSpace ℂ A)
        (cyclicCommonBaseMeasure π D),
        isometricExtension (cyclicCommonEmbedding π D) (b : H →L[ℂ] H) f x =
          ρ x (Unitization.inr b) (f x)) :
    ∀ᵐ x ∂cyclicCommonBaseMeasure π D,
      ∀ a : (representationVonNeumannAlgebra (nonunitalRangeRepresentation
        (zeroExtendNonunitalRepresentation s
          (fun y => unitizationRestrict
            (StarSubalgebra.inclusion (le_jointCStarSource_left B C)) (ρ y)) x))).toStarSubalgebra,
        (∀ b, a * b = b * a) → ∃ c : ℂ, a = algebraMap ℂ _ c := by
  apply ae_joint_fiber_scalar_center B C hBC (cyclicCommonBaseMeasure π D) s ρ
    (TopologicalSpace.denseSeq (ScalarHilbertCoordinates D.generators))
    (TopologicalSpace.denseRange_denseSeq (ScalarHilbertCoordinates D.generators))
  intro i j
  exact ae_common_projection_rankOne_mem π D (jointCStarSource B C).subtype
    hgen s hs hnull ρ hρ _ _
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Tracial/CentralCStarSource
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem central_subalgebra_isMulCommutative (P : VonNeumannAlgebra H)
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (hA : A ≤ (vonNeumannCenter P).toStarSubalgebra) :
    IsMulCommutative A := by
  apply IsMulCommutative.of_setLike_mul_comm
  intro x hx y hy
  exact (VonNeumannAlgebra.mem_commutant_iff.mp (hA hy).2) x (hA hx).1
theorem subtype_star_range (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    A.subtype.range = A := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
theorem central_source_commutant (P : VonNeumannAlgebra H)
    (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hgen : (starSubalgebraCommutant A).commutant = vonNeumannCenter P) :
    starSubalgebraCommutant A = (vonNeumannCenter P).commutant := by
  have h := congrArg VonNeumannAlgebra.commutant hgen
  simpa only [VonNeumannAlgebra.commutant_commutant] using h
theorem exists_separable_central_source [TopologicalSpace.SeparableSpace H]
    (P : VonNeumannAlgebra H) :
    ∃ A : StarSubalgebra ℂ (H →L[ℂ] H),
      IsClosed (A : Set (H →L[ℂ] H)) ∧ TopologicalSpace.SeparableSpace A ∧
      IsMulCommutative A ∧ A ≤ (vonNeumannCenter P).toStarSubalgebra ∧
      starSubalgebraCommutant A = (vonNeumannCenter P).commutant := by
  obtain ⟨A, hclosed, hsep, hA, hgen⟩ :=
    exists_separable_generating_cstar_subalgebra (vonNeumannCenter P)
  exact ⟨A, hclosed, hsep, central_subalgebra_isMulCommutative P A hA, hA,
    central_source_commutant P A hgen⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SeparableModelConstruction
namespace OAI
noncomputable section
namespace KadisonSimilarity
open MeasureTheory
open scoped IsMulCommutative
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
set_option maxHeartbeats 550000 in
private theorem auxSep (P : VonNeumannAlgebra H) {C₀ : ℝ} (h₀ : 0 ≤ C₀)
    (hub : ∀ (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
        [TopologicalSpace.SeparableSpace L] (B : VonNeumannAlgebra L),
        (∀ x : B.toStarSubalgebra, (∀ y, x * y = y * x) →
          ∃ z : ℂ, x = algebraMap ℂ B.toStarSubalgebra z) → CommutatorEstimate B C₀)
    {A : Type u} [CommCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcentral' : starSubalgebraCommutant π.range = (vonNeumannCenter P).commutant) :
    CommutatorEstimate P (3 * C₀ + 2) := by
  let D := cyclicDecompositionData π.range
  let := D.generators_countable
  obtain ⟨B, C, hBclosed, hCclosed, hBsep, hCsep, hB, hC, hBgen, _hCgen, hSgen⟩ :=
    exists_separable_joint_cstar_source P
  let : IsClosed (B : Set (H →L[ℂ] H)) := hBclosed
  let : IsClosed (C : Set (H →L[ℂ] H)) := hCclosed
  let : TopologicalSpace.SeparableSpace B := hBsep
  let : TopologicalSpace.SeparableSpace C := hCsep
  have hSgen' : representationVonNeumannAlgebra (jointCStarSource B C).subtype =
      starSubalgebraCommutant π.range := by
    rw [representationVonNeumannAlgebra, subtype_star_range, hSgen, hcentral']
  have hcomm (b : jointCStarSource B C) (a : A) :
      (b : H →L[ℂ] H) * π a = π a * b := by
    have hb : (b : H →L[ℂ] H) ∈ starSubalgebraCommutant π.range := by
      rw [← hSgen']
      exact mem_representationVonNeumannAlgebra (jointCStarSource B C).subtype b
    exact commutant_commutes_representation π ⟨b.val, hb⟩ a
  obtain ⟨s, hs, hnull, ρ, hρ⟩ := exists_conull_common_representations π D
    (jointCStarSource B C).subtype hcomm
  let φ := StarSubalgebra.inclusion (le_jointCStarSource_left B C)
  let ρB := fun x => unitizationRestrict φ (ρ x)
  have hρB (b : B) (f : CommonCyclicHilbert π D) :
      ∀ᵐ x : s ∂Measure.comap ((↑) : s → WeakDual.characterSpace ℂ A)
        (cyclicCommonBaseMeasure π D),
        isometricExtension (cyclicCommonEmbedding π D) (b : H →L[ℂ] H) f x =
          ρB x (Unitization.inr b) (f x) := by
    have h := hρ (φ b) f
    change ∀ᵐ x : s ∂Measure.comap ((↑) : s → WeakDual.characterSpace ℂ A)
      (cyclicCommonBaseMeasure π D),
      isometricExtension (cyclicCommonEmbedding π D) (b : H →L[ℂ] H) f x =
        ρ x (Unitization.inr (φ b)) (f x) at h
    simpa only [ρB, unitizationRestrict_inr] using h
  have hBgen' : representationVonNeumannAlgebra B.subtype = P := by
    rw [representationVonNeumannAlgebra, subtype_star_range]
    exact hBgen
  let DC := commonProjectionCentralData π D P B hB hBgen' hcentral' s hs hnull ρB hρB
  have hBC (b : B) (c : C) :
      (b : H →L[ℂ] H) * (c : H →L[ℂ] H) =
        (c : H →L[ℂ] H) * (b : H →L[ℂ] H) :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (hC c.property)) b (hB b.property)
  have hfactor := ae_common_fiber_scalar_center π D B C hBC hSgen' s hs hnull ρ hρ
  apply commutatorEstimate_of_centralDecomposition DC
    (spectralStepApproximation (vonNeumannCenter P)) h₀
  exact hfactor.mono fun x hx => hub _ _ hx
set_option maxHeartbeats 550000 in
theorem estimateSeparable (P : VonNeumannAlgebra H) {C₀ : ℝ} (h₀ : 0 ≤ C₀)
    (hub : ∀ (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
        [TopologicalSpace.SeparableSpace L] (B : VonNeumannAlgebra L),
        (∀ x : B.toStarSubalgebra, (∀ y, x * y = y * x) →
          ∃ z : ℂ, x = algebraMap ℂ B.toStarSubalgebra z) → CommutatorEstimate B C₀) :
    CommutatorEstimate P (3 * C₀ + 2) := by
  obtain ⟨A, hAclosed, hAsep, hAcomm, _hA, hcentral⟩ := exists_separable_central_source P
  let : IsClosed (A : Set (H →L[ℂ] H)) := hAclosed
  let : TopologicalSpace.SeparableSpace A := hAsep
  let : IsMulCommutative A := hAcomm
  let : CommCStarAlgebra A := { mul_comm := fun _ _ => mul_comm _ _ }
  apply auxSep P h₀ hub (A := ↥A) A.subtype
  simpa only [subtype_star_range] using hcentral
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/SeparableReducingTest
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {m r : ℕ}
private def testLetter (T : Fin m → H →L[ℂ] H) (a : Fin m × Bool) : H →L[ℂ] H :=
  if a.2 then (T a.1).adjoint else T a.1
private def testWord (T : Fin m → H →L[ℂ] H) : List (Fin m × Bool) → H →L[ℂ] H
  | [] => 1
  | a :: w => testLetter T a * testWord T w
private def testOrbit (T : Fin m → H →L[ℂ] H) (ξ : Fin r → H) : Set H :=
  Set.range (fun p : List (Fin m × Bool) × Fin r => testWord T p.1 (ξ p.2))
def separableReducingTestSpace (T : Fin m → H →L[ℂ] H) (ξ : Fin r → H) :
    ClosedSubmodule ℂ H :=
  (Submodule.span ℂ (testOrbit T ξ)).closure
instance separableReducingTestSpace_separable
    (T : Fin m → H →L[ℂ] H) (ξ : Fin r → H) :
    TopologicalSpace.SeparableSpace (separableReducingTestSpace T ξ) := by
  have hcount : (testOrbit T ξ).Countable := Set.countable_range _
  apply TopologicalSpace.IsSeparable.separableSpace
  change TopologicalSpace.IsSeparable
    (closure (Submodule.span ℂ (testOrbit T ξ) : Set H))
  exact (hcount.isSeparable.span (R := ℂ)).closure
theorem mem_separableReducingTestSpace (T : Fin m → H →L[ℂ] H)
    (ξ : Fin r → H) (i : Fin r) : ξ i ∈ separableReducingTestSpace T ξ := by
  apply (Submodule.span ℂ (testOrbit T ξ)).le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨([], i), rfl⟩
private theorem testLetter_invariant (T : Fin m → H →L[ℂ] H)
    (ξ : Fin r → H) (a : Fin m × Bool) (x : H)
    (hx : x ∈ separableReducingTestSpace T ξ) :
    testLetter T a x ∈ separableReducingTestSpace T ξ := by
  have hspan : Submodule.span ℂ (testOrbit T ξ) ≤
      (Submodule.span ℂ (testOrbit T ξ)).comap (testLetter T a).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨⟨w, i⟩, rfl⟩
    apply Submodule.subset_span
    exact ⟨(a :: w, i), rfl⟩
  have hmap : Set.MapsTo (testLetter T a)
      (Submodule.span ℂ (testOrbit T ξ) : Set H)
      (Submodule.span ℂ (testOrbit T ξ) : Set H) := fun _ hy => hspan hy
  exact hmap.closure (testLetter T a).continuous hx
theorem separableReducingTestSpace_invariant (T : Fin m → H →L[ℂ] H)
    (ξ : Fin r → H) (i : Fin m) (x : H)
    (hx : x ∈ separableReducingTestSpace T ξ) :
    T i x ∈ separableReducingTestSpace T ξ :=
  testLetter_invariant T ξ (i, false) x hx
theorem separableReducingTestSpace_adjoint_invariant (T : Fin m → H →L[ℂ] H)
    (ξ : Fin r → H) (i : Fin m) (x : H)
    (hx : x ∈ separableReducingTestSpace T ξ) :
    (T i).adjoint x ∈ separableReducingTestSpace T ξ :=
  testLetter_invariant T ξ (i, true) x hx
theorem separableReducingTestSpace_projection_commutes
    (T : Fin m → H →L[ℂ] H) (ξ : Fin r → H) (i : Fin m) :
    Commute (separableReducingTestSpace T ξ).toSubmodule.starProjection (T i) := by
  let M := separableReducingTestSpace T ξ
  change M.toSubmodule.starProjection * T i = T i * M.toSubmodule.starProjection
  ext x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact separableReducingTestSpace_invariant T ξ i _
      (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    simp only [mul_apply_eq_comp]
    have hzero : inner ℂ (T i (x - M.toSubmodule.starProjection x)) w = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact M.toSubmodule.starProjection_inner_eq_zero x _
        (separableReducingTestSpace_adjoint_invariant T ξ i w hw)
    simpa only [map_sub, ContinuousLinearMap.coe_coe] using hzero
theorem exists_separable_reducing_test_space
    (T : Fin m → H →L[ℂ] H) (ξ : Fin r → H) :
    ∃ M : ClosedSubmodule ℂ H, TopologicalSpace.SeparableSpace M ∧
      (∀ i, ξ i ∈ M) ∧
      (∀ i x, x ∈ M → T i x ∈ M) ∧
      (∀ i x, x ∈ M → (T i).adjoint x ∈ M) ∧
      (∀ i, Commute M.toSubmodule.starProjection (T i)) :=
  ⟨separableReducingTestSpace T ξ, inferInstance,
    mem_separableReducingTestSpace T ξ,
    separableReducingTestSpace_invariant T ξ,
    separableReducingTestSpace_adjoint_invariant T ξ,
    separableReducingTestSpace_projection_commutes T ξ⟩
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/ReducingRepresentationTransfer
namespace OAI
noncomputable section
namespace KadisonSimilarity
variable {A H K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
  (I : H →ₗᵢ[ℂ] K)
  (hI : ∀ a, I.toContinuousLinearMap.comp (σ a) =
    (ρ a).comp I.toContinuousLinearMap)
variable [PartialOrder A] [StarOrderedRing A]
theorem norm_representedMatrix_of_injective
    (hσ : Function.Injective σ) (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A) :
    ‖representedMatrix σ X‖ = ‖X‖ := by
  apply NonUnitalStarAlgHom.norm_map (representedMatrixHom σ n) _ X
  intro S T h
  have hentry : (CStarMatrix.ofMatrix.symm S).map σ =
      (CStarMatrix.ofMatrix.symm T).map σ :=
    operatorMatrixRepresentation_injective n h
  apply CStarMatrix.ofMatrix.symm.injective
  ext i j
  exact hσ (congrFun (congrFun hentry i) j)
end KadisonSimilarity
end
end OAI
-- KadisonSimilarity/Representation/NonseparableReduction
namespace OAI
noncomputable section
universe u
namespace KadisonSimilarity
open scoped ComplexOrder
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def finiteMatrixTestAlgebra {n : ℕ} (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range (fun ij : Fin n × Fin n => X ij.1 ij.2))).topologicalClosure
instance finiteMatrixTestAlgebra_closed {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    IsClosed (finiteMatrixTestAlgebra X : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _
theorem matrix_entry_mem_test_algebra {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) (i j : Fin n) :
    X i j ∈ finiteMatrixTestAlgebra X :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨(i, j), rfl⟩)
theorem finiteMatrixTestAlgebra_le {n : ℕ}
    (P : VonNeumannAlgebra H) (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hX : ∀ i j, X i j ∈ P) : finiteMatrixTestAlgebra X ≤ P.toStarSubalgebra := by
  apply StarSubalgebra.topologicalClosure_minimal
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hX i j
  · change IsClosed P.carrier
    rw [← P.centralizer_centralizer']
    exact Set.isClosed_centralizer _
theorem finiteMatrixTestAlgebra_invariant {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) (M : ClosedSubmodule ℂ H)
    (hX : ∀ i j, Commute M.toSubmodule.starProjection (X i j)) :
    ∀ a : finiteMatrixTestAlgebra X, ∀ x : H, x ∈ M → (a : H →L[ℂ] H) x ∈ M := by
  let q := M.toSubmodule.starProjection
  have hqstar : star q = q := isSelfAdjoint_starProjection M.toSubmodule
  have hle : finiteMatrixTestAlgebra X ≤ StarSubalgebra.centralizer ℂ {q} := by
    apply StarSubalgebra.topologicalClosure_minimal
    · apply StarAlgebra.adjoin_le
      rintro _ ⟨⟨i, j⟩, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      intro g hg
      obtain rfl := Set.mem_singleton_iff.mp hg
      exact ⟨(hX i j).eq, by simpa only [hqstar] using (hX i j).eq⟩
    · exact Set.isClosed_centralizer _
  intro a x hx
  have hcomm : q * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * q :=
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hle a.property) q (Set.mem_singleton q)).1
  apply Submodule.starProjection_eq_self_iff.mp
  have h := congrArg (fun T : H →L[ℂ] H => T x) hcomm
  change q ((a : H →L[ℂ] H) x) = _
  have hfix : q x = x := Submodule.starProjection_eq_self_iff.mpr hx
  simpa only [mul_apply_eq_comp, hfix] using h
def invariantStarRepresentation (B : StarSubalgebra ℂ (H →L[ℂ] H))
    (M : ClosedSubmodule ℂ H)
    (hM : ∀ a : B, ∀ x : H, x ∈ M → (a : H →L[ℂ] H) x ∈ M) :
    B →⋆ₐ[ℂ] (M →L[ℂ] M) where
  toFun a := (a : H →L[ℂ] H).restrict (hM a)
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' a b := by ext x; simp
  map_mul' a b := by ext x; simp [mul_apply_eq_comp]
  commutes' c := by ext x; simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    let : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ (y : H) ((star a : H →L[ℂ] H) (x : H)) =
      inner ℂ y (((a : H →L[ℂ] H).restrict (hM a)).adjoint x)
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
theorem exists_matrix_test_reducing_space {n : ℕ}
    (Y : H →L[ℂ] H) (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (ξ : HilbertCopies H n) :
    ∃ M : ClosedSubmodule ℂ H, TopologicalSpace.SeparableSpace M ∧
      (∀ i, ξ i ∈ M) ∧ (∀ x, x ∈ M → Y x ∈ M) ∧
      (∀ i j, Commute M.toSubmodule.starProjection (X i j)) := by
  let e := Fintype.equivFin (Option (Fin n × Fin n))
  let T : Fin (Fintype.card (Option (Fin n × Fin n))) → H →L[ℂ] H := fun k =>
    match e.symm k with
    | none => Y
    | some ij => X ij.1 ij.2
  obtain ⟨M, hsep, hξ, hinv, _, hcomm⟩ := exists_separable_reducing_test_space T (fun i => ξ i)
  refine ⟨M, hsep, hξ, ?_, ?_⟩
  · intro x hx
    simpa only [T, Equiv.symm_apply_apply] using hinv (e none) x hx
  · intro i j
    simpa only [T, Equiv.symm_apply_apply] using hcomm (e (some (i, j)))
def SeparableUniformCommutatorEstimate (C : ℝ) : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (P : VonNeumannAlgebra K), CommutatorEstimate P C
def SeparableTwoVectorKaplanskyInput : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (A : Type u) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)),
      TwoVectorKaplanskyInput σ (representationVonNeumannAlgebra σ)
omit [CompleteSpace H] in private theorem norm_mapCopies_subtype (M : ClosedSubmodule ℂ H) (n : ℕ)
    (ξ : HilbertCopies M n) :
    ‖mapCopies M.toSubmodule.subtypeL n ξ‖ = ‖ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl
omit [CompleteSpace H] in private theorem intertwines_commutator {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (I : K →L[ℂ] H) (Y₀ X₀ : K →L[ℂ] K) (Y X : H →L[ℂ] H)
    (hY : I.comp Y₀ = Y.comp I) (hX : I.comp X₀ = X.comp I) :
    I.comp (commutator Y₀ X₀) = (commutator Y X).comp I := by
  have hy z : I (Y₀ z) = Y (I z) := congrArg (fun T : K →L[ℂ] H => T z) hY
  have hx z : I (X₀ z) = X (I z) := congrArg (fun T : K →L[ℂ] H => T z) hX
  ext z
  change I (Y₀ (X₀ z) - X₀ (Y₀ z)) = Y (X (I z)) - X (Y (I z))
  rw [map_sub, hy, hx, hx, hy]
theorem uniformCommutatorEstimate_of_separable {C : ℝ} (hC : 0 ≤ C)
    (estimate : SeparableUniformCommutatorEstimate.{u} C)
    (kaplansky : SeparableTwoVectorKaplanskyInput.{u}) : UniformCommutatorEstimate.{u} C := by
  intro H _ _ _ P Y n X hX
  let δ := scalarCommutatorNorm P Y
  have hδ : 0 ≤ δ := scalarCommutatorNorm_nonneg P Y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ξ
  obtain ⟨M, hsep, hξ, hY, hXM⟩ := exists_matrix_test_reducing_space Y X ξ
  let : TopologicalSpace.SeparableSpace M := hsep
  let B := finiteMatrixTestAlgebra X
  letI : PartialOrder B := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
  have hB := finiteMatrixTestAlgebra_le P X hX
  have hM := finiteMatrixTestAlgebra_invariant X M hXM
  let σ := invariantStarRepresentation B M hM
  let Z : M →L[ℂ] M := Y.restrict hY
  let a : Fin n → Fin n → B := fun i j => ⟨X i j, matrix_entry_mem_test_algebra X i j⟩
  let X₀ : Matrix (Fin n) (Fin n) (M →L[ℂ] M) := fun i j => σ (a i j)
  have hZ (b : B) : ‖commutator Z (σ b)‖ ≤ δ * ‖b‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg b))
    intro x
    change ‖(commutator Y (b : H →L[ℂ] H)) (x : H)‖ ≤ _
    calc
      _ ≤ ‖commutator Y (b : H →L[ℂ] H)‖ * ‖x‖ :=
        (commutator Y (b : H →L[ℂ] H)).le_opNorm x
      _ ≤ (δ * ‖b‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (norm_commutator_le_scalarCommutatorNorm P Y b (hB b.property)) (norm_nonneg x)
  have hscalar : scalarCommutatorNorm (representationVonNeumannAlgebra σ) Z ≤ δ :=
    scalarKaplanskyClosure_of_twoVector σ (representationVonNeumannAlgebra σ)
      (kaplansky M B σ) Z δ hδ hZ
  have hsmall := estimate M (representationVonNeumannAlgebra σ) Z n X₀
    (fun i j => mem_representationVonNeumannAlgebra σ (a i j))
  have hmatrix : ‖matrixOperator X₀‖ ≤ ‖matrixOperator X‖ := by
    let A₀ : CStarMatrix (Fin n) (Fin n) B := CStarMatrix.ofMatrix a
    calc
      ‖matrixOperator X₀‖ = ‖representedMatrix σ A₀‖ := rfl
      _ ≤ ‖A₀‖ := NonUnitalStarAlgHom.norm_apply_le (representedMatrixHom σ n) A₀
      _ = ‖matrixOperator X‖ :=
        (norm_representedMatrix_of_injective B.subtype Subtype.val_injective n A₀).symm
  have hbound : ‖commutator (amplify Z n) (matrixOperator X₀)‖ ≤
      C * δ * ‖matrixOperator X‖ :=
    hsmall.trans (mul_le_mul (mul_le_mul_of_nonneg_left hscalar hC) hmatrix
      (norm_nonneg (matrixOperator X₀)) (mul_nonneg hC hδ))
  let I := mapCopies M.toSubmodule.subtypeL n
  let ξ₀ : HilbertCopies M n := WithLp.toLp 2 (fun i => ⟨ξ i, hξ i⟩)
  have hIξ : I ξ₀ = ξ := by ext i; rfl
  have hIY : I.comp (amplify Z n) = (amplify Y n).comp I := by ext x i; rfl
  have hIX : I.comp (matrixOperator X₀) = (matrixOperator X).comp I :=
    mapCopies_intertwines_matrix M.toSubmodule.subtypeL X₀ X (fun _ _ => rfl)
  have hIcomm := intertwines_commutator I (amplify Z n) (matrixOperator X₀)
    (amplify Y n) (matrixOperator X) hIY hIX
  have he : I (commutator (amplify Z n) (matrixOperator X₀) ξ₀) =
      commutator (amplify Y n) (matrixOperator X) ξ := by
    simpa only [ContinuousLinearMap.comp_apply, hIξ] using
      congrArg (fun T : HilbertCopies M n →L[ℂ] HilbertCopies H n => T ξ₀) hIcomm
  calc
    ‖commutator (amplify Y n) (matrixOperator X) ξ‖ =
        ‖commutator (amplify Z n) (matrixOperator X₀) ξ₀‖ := by
      rw [← he]
      exact norm_mapCopies_subtype M n _
    _ ≤ ‖commutator (amplify Z n) (matrixOperator X₀)‖ * ‖ξ₀‖ :=
      (commutator (amplify Z n) (matrixOperator X₀)).le_opNorm ξ₀
    _ ≤ (C * δ * ‖matrixOperator X‖) * ‖ξ‖ := by
      have hnorm : ‖ξ₀‖ = ‖ξ‖ := by
        rw [← norm_mapCopies_subtype M n ξ₀]
        exact congrArg norm hIξ
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right hbound (norm_nonneg ξ)
end KadisonSimilarity
end
end OAI

namespace OAI.KadisonSimilarity

private lemma scalar_eq_sup {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (P : VonNeumannAlgebra K) (T : K →L[ℂ] K) :
    scalarCommutatorNorm P T =
      sSup {r : ℝ | ∃ Y ∈ P, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  let s := {r : ℝ | ∃ Y ∈ P, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}
  have hY : ∀ r ∈ s, r ≤ scalarCommutatorNorm P T := by
    rintro _ ⟨Y, hY, hn, rfl⟩
    exact (norm_commutator_le_scalarCommutatorNorm P T Y hY).trans
      (mul_le_of_le_one_right (scalarCommutatorNorm_nonneg P T) hn)
  have hs : BddAbove s := ⟨_, hY⟩
  have h0 : 0 ≤ sSup s := by
    apply Real.sSup_nonneg
    rintro _ ⟨_, _, _, rfl⟩
    exact norm_nonneg _
  refine le_antisymm ((scalarCommutatorNorm_le_iff P T h0).mpr ?_)
    (Real.sSup_le hY (scalarCommutatorNorm_nonneg P T))
  intro Y hy
  by_cases hz : Y = 0
  · simp [commutator, hz]
  have hn := norm_pos_iff.mpr hz
  let c : ℂ := (‖Y‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖Y‖⁻¹ := by simp [c]
  have hb : ‖T * (c • Y) - (c • Y) * T‖ ≤ sSup s :=
    le_csSup hs ⟨c • Y, P.toStarSubalgebra.smul_mem hy _,
      by rw [norm_smul, hc, inv_mul_cancel₀ hn.ne'], rfl⟩
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, hc,
    inv_mul_le_iff₀ hn, mul_comm] at hb

end OAI.KadisonSimilarity

open OAI.KadisonSimilarity

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1.H1 := by
  rintro ⟨C, hC, hfac⟩
  have hc : 0 < 3 * C + 2 := by positivity
  have hsep : SeparableUniformCommutatorEstimate.{0} (3 * C + 2) := by
    intro K _ _ _ _ P
    apply estimateSeparable P hC.le
    intro L _ _ _ _ B hB Y n X hX
    have center : ∀ Z ∈ B, Z ∈ Set.centralizer (B : Set (L →L[ℂ] L)) →
        ∃ z : ℂ, Z = z • (1 : L →L[ℂ] L) := by
      intro Z hz ht
      obtain ⟨z, he⟩ := hB ⟨Z,hz⟩ (fun b => Subtype.ext (ht b b.property).symm)
      refine ⟨z, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one] at he
      exact congrArg Subtype.val he
    rw [scalar_eq_sup]
    exact hfac L B.toStarSubalgebra B.centralizer_centralizer' center Y n X
      (amplify Y n) (matrixOperator X) hX (amplify_apply Y n) (matrixOperator_apply X)
  have hall := uniformCommutatorEstimate_of_separable hc.le hsep
    (fun _ _ _ _ _ _ _ _ _ σ => twoVectorKaplanskyInput σ)
  refine ⟨_, hc, ?_⟩
  intro K _ _ _ B hB T n X D Q hX hD hQ
  let P : VonNeumannAlgebra K := ⟨B, hB⟩
  have h := hall K P T n X hX
  rw [scalar_eq_sup] at h
  have he : D = amplify T n := by ext w i; rw [hD, amplify_apply]
  have he' : Q = matrixOperator X := by ext w i; rw [hQ, matrixOperator_apply]
  rw [he, he']
  exact h
