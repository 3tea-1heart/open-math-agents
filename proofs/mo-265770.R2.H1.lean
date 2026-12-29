import OMAReductions.R_mo_265770_R2
import Mathlib

/-
Adapted for this reduction from the Lean formalization of
Bartholdi, Ionin, Kuzminskiy and Mikhailov, On the Whitehead asphericity conjecture.
https://github.com/madoka-wizard/whitehead-conjecture (0f0d9d3b44e71c25cb39fe931a04236a1318f486)
IdentitySystem and OAI/GroupTheory/Kervaire, including material from OpenAI Math
https://github.com/openai/math (0a7d702ba75db81ba09de7600adeefcd637588c1).
Apache License 2.0. Adapted module boundaries, API calls and proofs for Lean 4.33.1.
-/

-- OAI.GroupTheory.Kervaire.HaarCurrents
section
-- Local changes for Lean 4.34.0-rc2: use Mathlib as the sole import and
-- close every side condition of the derivative conversion below.


namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology

namespace KervaireHaarFlow

variable {S E : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [SecondCountableTopology S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure S} [IsFiniteMeasure μ]

omit [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [NormedSpace ℝ E] in
lemma hasCompactSupport_of_compact (f : S → E) : HasCompactSupport f :=
  (isClosed_closure : IsClosed (tsupport f)).isCompact

omit [SecondCountableTopology S] [NormedSpace ℝ E] in
lemma continuous_integrable {f : S → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (hasCompactSupport_of_compact f)

/-- Compactness supplies the domination needed for differentiation with respect to a real
parameter. This lemma only assumes actual joint continuity and actual pointwise derivatives. -/
lemma hasDerivAt_integral_compact {f df : ℝ → S → E}
    (hf : Continuous (Function.uncurry f)) (hd : Continuous (Function.uncurry df))
    (hfd : ∀ t x, HasDerivAt (fun u ↦ f u x) (df t x) t) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ x, f u x ∂μ) (∫ x, df t x ∂μ) t := by
  have htc : IsCompact (Icc (t-1) (t+1) ×ˢ (univ : Set S)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := (htc.image hd).isBounded.exists_norm_le
  have hmeas (u : ℝ) : AEStronglyMeasurable (f u) μ :=
    (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (df t) μ :=
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Icc (t-1) (t+1)) (bound := fun _ ↦ C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hmeas)
    (continuous_integrable (hf.comp (continuous_const.prodMk continuous_id))) hDmeas
    (Eventually.of_forall fun x u hu ↦ hC _ ⟨(u,x), ⟨hu, mem_univ _⟩, rfl⟩)
    (integrable_const C)
    (Eventually.of_forall fun x u _ ↦ hfd u x)).2

/-- The infinitesimal form of invariance under a measure-preserving flow. -/
lemma integral_deriv_eq_zero_of_invariant {f df : ℝ → S → E}
    (hf : Continuous (Function.uncurry f)) (hd : Continuous (Function.uncurry df))
    (hfd : ∀ t x, HasDerivAt (fun u ↦ f u x) (df t x) t)
    (hinv : ∀ t, (∫ x, f t x ∂μ) = ∫ x, f 0 x ∂μ) (t : ℝ) :
    (∫ x, df t x ∂μ) = 0 := by
  have hfun : (fun u ↦ ∫ x, f u x ∂μ) = fun _ : ℝ ↦ ∫ x, f 0 x ∂μ := funext hinv
  have h := hasDerivAt_integral_compact (μ := μ) hf hd hfd t
  rw [hfun] at h
  exact h.unique (hasDerivAt_const t _)

end KervaireHaarFlow

open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff

namespace KervaireClosedCurrent

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of simultaneous evaluation, including a varying multilinear map. -/
lemma contDiff_multilinear_eval {n : ℕ}
    {f : E → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F}
    {V : Fin n → E → E} (hf : ContDiff ℝ ∞ f) (hV : ∀ i, ContDiff ℝ ∞ (V i)) :
    ContDiff ℝ ∞ (fun x ↦ f x (V · x)) := by
  induction n with
  | zero =>
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F →L[ℝ] F :=
      { toFun := fun T ↦ T 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := by fun_prop }
    convert ev.contDiff.comp hf using 1
    funext x
    exact congrArg (f x) (Subsingleton.elim _ _)
  | succ n ih =>
    have hc : ContDiff ℝ ∞ (fun x ↦ (f x).curryLeft (V 0 x)) :=
      by
        let L : ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) ↦ E) F ≃L[ℝ]
            E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) F).toContinuousLinearEquiv
        exact (L.contDiff.comp hf).clm_apply (hV 0)
    convert ih hc (fun i ↦ hV i.succ) using 1
    funext x
    change f x (fun i ↦ V i x) = f x (Fin.cons (V 0 x) (fun i ↦ V i.succ x))
    congr 1
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Evaluation of a smooth form on smooth vector fields is smooth. -/
lemma contDiff_eval_fields {n : ℕ} {form : E → E [⋀^Fin n]→L[ℝ] F}
    {V : Fin n → E → E} (hf : ContDiff ℝ ∞ form) (hV : ∀ i, ContDiff ℝ ∞ (V i)) :
    ContDiff ℝ ∞ (fun x ↦ form x (V · x)) := by
  exact contDiff_multilinear_eval
    ((toContinuousMultilinearMapCLM ℝ : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F).contDiff.comp hf) hV

end KervaireClosedCurrent

namespace KervaireCurrentHomotopy
open KervaireClosedCurrent KervaireHaarFlow VectorField ContinuousAlternatingMap
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [SecondCountableTopology S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure S} [IsFiniteMeasure μ]

/-- A moving-frame homotopy formula for a closed current, proved from the actual exterior
 derivative identity and differentiation under a compact-parameter integral. -/
lemma integral_eval_constant {n : ℕ} {e : S → E} (he : Continuous e)
    {form : (ℝ × E) → (ℝ × E) [⋀^Fin (n+1)]→L[ℝ] ℝ}
    (hf : ContDiff ℝ ∞ form)
    {V : Fin (n+2) → (ℝ × E) → (ℝ × E)} (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hVzero : ∀ p, V 0 p = (1, 0))
    (hdiv : ∀ (t : ℝ) (i : Fin (n+2)), i ≠ 0 → ∀ (g : (ℝ × E) → ℝ),
      ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g (t,e x) (V i (t,e x)) ∂μ) = 0)
    (hbracket : ∀ (t : ℝ) (x : S) (i j : Fin (n+1)), i ≤ j →
      form (t,e x) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,e x))
        (j.removeNth (i.castSucc.removeNth (fun l ↦ V l (t,e x))))) = 0)
    (hclosed : ∀ (t : ℝ) (x : S),
      extDeriv form (t,e x) (fun l ↦ V l (t,e x)) = 0) (t₀ t₁ : ℝ) :
    (∫ x, form (t₀,e x) ((0 : Fin (n+2)).removeNth (fun l ↦ V l (t₀,e x))) ∂μ) =
    (∫ x, form (t₁,e x) ((0 : Fin (n+2)).removeNth (fun l ↦ V l (t₁,e x))) ∂μ) := by
  let g (i : Fin (n+2)) (p : ℝ × E) := form p (i.removeNth (V · p))
  have hg (i) : ContDiff ℝ ∞ (g i) := contDiff_eval_fields hf (fun _ ↦ hV _)
  let f (t : ℝ) (x : S) := g 0 (t,e x)
  let df (t : ℝ) (x : S) := fderiv ℝ (g 0) (t,e x) (1,0)
  have hc : Continuous (fun p : ℝ × S ↦ (p.1,e p.2)) :=
    continuous_fst.prodMk (he.comp continuous_snd)
  have hfc : Continuous (Function.uncurry f) := (hg 0).continuous.comp hc
  have hdc : Continuous (Function.uncurry df) :=
    ((hg 0).continuous_fderiv (by simp)).comp hc |>.clm_apply continuous_const
  have hfd (t : ℝ) (x : S) : HasDerivAt (fun u ↦ f u x) (df t x) t := by
    exact ((hg 0).differentiable (by simp) (t,e x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (e x)))
  have formula (t : ℝ) (x : S) :
      (∑ i : Fin (n+2), (-1 : ℝ)^i.val * fderiv ℝ (g i) (t,e x) (V i (t,e x))) = 0 := by
    have hb : (∑ i : Fin (n+1), ∑ j ≥ i, (-1 : ℤ)^(i+j : ℕ) •
        form (t,e x) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,e x))
          (j.removeNth (i.castSucc.removeNth (fun l ↦ V l (t,e x)))))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      rw [hbracket t x i j (Finset.mem_Ici.mp hj), smul_zero]
    have h := extDeriv_apply_vectorField (hf.differentiable (by simp) (t,e x))
      (fun i ↦ (hV i).differentiable (by simp) (t,e x))
    rw [hclosed t x, hb, sub_zero] at h
    simpa only [g, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_eq_mul] using h.symm
  have hdi (t : ℝ) : (∫ x, df t x ∂μ) = 0 := by
    have hint (i : Fin (n+2)) : Integrable
        (fun x ↦ (-1 : ℝ)^i.val * fderiv ℝ (g i) (t,e x) (V i (t,e x))) μ :=
      continuous_integrable (continuous_const.mul
        ((((hg i).continuous_fderiv (by simp)).comp (continuous_const.prodMk he)).clm_apply
          ((hV i).continuous.comp (continuous_const.prodMk he))))
    have hsum := congrArg (fun a : S → ℝ ↦ ∫ x, a x ∂μ) (funext (formula t))
    rw [integral_zero, integral_finsetSum _ (fun i _ ↦ hint i), Fin.sum_univ_succ] at hsum
    have hz (i : Fin (n+1)) : (∫ x, (-1 : ℝ)^i.succ.val *
         fderiv ℝ (g i.succ) (t,e x) (V i.succ (t,e x)) ∂μ) = 0 := by
      rw [integral_const_mul, hdiv t i.succ (Fin.succ_ne_zero _) _ (hg _), mul_zero]
    simpa only [Fin.val_zero, pow_zero, one_mul, hz, Finset.sum_const_zero,
      add_zero, hVzero, df] using hsum
  have hd (t : ℝ) : HasDerivAt (fun u ↦ ∫ x, f u x ∂μ) 0 t := by
    simpa only [hdi] using hasDerivAt_integral_compact (μ := μ) hfc hdc hfd t
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₀ t₁

end KervaireCurrentHomotopy

namespace KervaireHaarFlow

open NormedSpace
open scoped ContDiff

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  [StarRing B] [ContinuousStar B] [StarModule ℝ B]

local instance : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B

/-- The genuine exponential flow in the unitary group. -/
def expFlow (a : skewAdjoint.submodule ℝ B) (t : ℝ) : unitary B :=
  ⟨exp (t • (a : B)), exp_mem_unitary_of_mem_skewAdjoint (by
    change star (t • (a : B)) = -(t • (a : B))
    rw [star_smul, star_trivial, a.property, smul_neg])⟩

variable [CompactSpace (unitary B)] [SecondCountableTopology (unitary B)]
  [MeasurableSpace (unitary B)] [BorelSpace (unitary B)]
  {μ : Measure (unitary B)} [IsFiniteMeasure μ] [IsMulRightInvariant μ]

/-- Right-invariant vector fields on a compact unitary group have zero Haar divergence.
The derivative is the ambient Fréchet derivative. -/
lemma integral_unitary_fderiv_mul_eq_zero {g : B → ℝ} (hg : ContDiff ℝ ∞ g)
    (a : skewAdjoint.submodule ℝ B) :
    (∫ x : unitary B, fderiv ℝ g (x : B) ((x : B) * a) ∂μ) = 0 := by
  let h : ℝ → unitary B → B := fun t x ↦ (x : B) * exp (t • (a : B))
  have hh : Continuous (Function.uncurry h) := by
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((exp_continuous).comp (continuous_fst.smul continuous_const))
  have hf : Continuous (Function.uncurry fun t x ↦ g (h t x)) := hg.continuous.comp hh
  have hd : Continuous (Function.uncurry fun t x ↦ fderiv ℝ g (h t x) (h t x * a)) :=
    ((hg.continuous_fderiv (by simp)).comp hh).clm_apply (hh.mul continuous_const)
  have hfd (t : ℝ) (x : unitary B) : HasDerivAt (fun u ↦ g (h u x))
      (fderiv ℝ g (h t x) (h t x * a)) t := by
    have hh' : HasDerivAt (fun u => h u x) (h t x * a) t := by
      simpa only [h, mul_assoc] using
        (hasDerivAt_exp_smul_const (a : B) t).const_mul (x : B)
    exact (hg.differentiable (by simp) (h t x)).hasFDerivAt.comp_hasDerivAt t hh'
  have hinv (t : ℝ) : (∫ x, g (h t x) ∂μ) = ∫ x, g (h 0 x) ∂μ := by
    simpa [h, expFlow] using integral_mul_right_eq_self (μ := μ)
      (fun x : unitary B ↦ g (x : B)) (expFlow a t)
  simpa [h] using integral_deriv_eq_zero_of_invariant (μ := μ) hf hd hfd hinv 0

end KervaireHaarFlow

namespace KervaireUnitaryHaarCurrent
open MeasureTheory VectorField
open scoped ContDiff
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The autonomous lift of a right-translation field to the time cylinder. -/
def liftField (a : B) : (ℝ × B) →L[ℝ] (ℝ × B) :=
  (ContinuousLinearMap.inr ℝ ℝ B).comp
    (((ContinuousLinearMap.mul ℝ B).flip a).comp (ContinuousLinearMap.snd ℝ ℝ B))

@[simp] lemma liftField_apply (a : B) (p : ℝ × B) : liftField a p = (0,p.2*a) := rfl

lemma bracket_lift (a b : B) (p : ℝ × B) :
    lieBracket ℝ (liftField a) (liftField b) p = liftField (a*b-b*a) p := by
  simp only [lieBracket, ContinuousLinearMap.fderiv, liftField_apply, Prod.sub_def, sub_self]
  congr 1
  noncomm_ring

lemma bracket_time_lift (a : B) (p : ℝ × B) :
    lieBracket ℝ (fun _ : ℝ × B ↦ (1,0)) (liftField a) p = 0 := by
  simp [lieBracket]

lemma bracket_lift_time (a : B) (p : ℝ × B) :
    lieBracket ℝ (liftField a) (fun _ : ℝ × B ↦ (1,0)) p = 0 := by
  rw [lieBracket_swap, bracket_time_lift, neg_zero]

variable [CompleteSpace B] [StarRing B] [ContinuousStar B] [StarModule ℝ B]
  [CompactSpace (unitary B)] [SecondCountableTopology (unitary B)]
  [MeasurableSpace (unitary B)] [BorelSpace (unitary B)]
  {μ : Measure (unitary B)} [IsFiniteMeasure μ] [IsMulRightInvariant μ]

lemma integral_liftField_eq_zero (t : ℝ) {g : (ℝ × B) → ℝ} (hg : ContDiff ℝ ∞ g)
    (a : skewAdjoint.submodule ℝ B) :
    (∫ x : unitary B, fderiv ℝ g (t,(x : B)) (liftField (a : B) (t,(x : B))) ∂μ) = 0 := by
  let f : B → ℝ × B := fun x ↦ (t,x)
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
  have heq (x : B) :
      fderiv ℝ (g ∘ f) x (x*(a : B)) = fderiv ℝ g (t,x) (0,x*(a : B)) := by
    rw [fderiv_comp x (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
    have hdf : HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ B) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    rw [hdf.fderiv]
    rfl
  simpa only [liftField_apply, heq] using
    KervaireHaarFlow.integral_unitary_fderiv_mul_eq_zero (μ := μ) (hg.comp hf) a

end KervaireUnitaryHaarCurrent

namespace KervaireCompactUnitary
variable {B : Type*} [CStarAlgebra B] [FiniteDimensional ℂ B]

lemma isCompact_unitary : IsCompact (unitary B : Set B) := by
  apply (isCompact_closedBall (0 : B) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  nontriviality B
  exact (CStarRing.norm_of_mem_unitary hu).le

/-- The unitary group of a finite-dimensional complex C⋆-algebra is compact. -/
lemma compactSpace : CompactSpace (unitary B) :=
  isCompact_iff_compactSpace.mp isCompact_unitary

end KervaireCompactUnitary

end

end OAI
end

-- OAI.GroupTheory.Kervaire.CurrentPullback
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff

namespace KervaireCurrentPullback

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The finite-dimensional alternating-map subspace is split by a continuous linear map.
This lets ordinary multilinear calculus establish smooth pullback without a manifold API. -/
lemma contDiff_of_multilinear {n : ℕ} [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    {f : E → F [⋀^Fin n]→L[ℝ] H}
    (hf : ContDiff ℝ ∞ (fun x ↦ (f x).toContinuousMultilinearMap)) :
    ContDiff ℝ ∞ f := by
  let : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ F) H) :=
    FiniteDimensional.of_injective ((ContinuousMultilinearMap.toMultilinearMapLinear : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ F) H →ₗ[ℝ] _))
      ContinuousMultilinearMap.toMultilinearMap_injective
  let L : (F [⋀^Fin n]→L[ℝ] H) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ F) H := toContinuousMultilinearMapCLM ℝ
  obtain ⟨R, hR⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr toContinuousMultilinearMap_injective)
  let R' := R.toContinuousLinearMap
  convert R'.contDiff.comp hf using 1
  funext x
  exact (DFunLike.congr_fun hR (f x)).symm

/-- Smoothness of pullback as an operation on smooth forms and smooth differentials. -/
lemma contDiff_compLinear {n : ℕ} [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    {f : E → G [⋀^Fin n]→L[ℝ] H} {g : E → F →L[ℝ] G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ (f x).compContinuousLinearMap (g x)) := by
  apply contDiff_of_multilinear
  exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n ↦ F) (fun _ ↦ G) H).contDiff.comp (contDiff_pi.mpr fun _ ↦ hg)).clm_apply
      ((toContinuousMultilinearMapCLM ℝ : (G [⋀^Fin n]→L[ℝ] H) →L[ℝ] _).contDiff.comp hf)

lemma contDiff_pullback {n : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {f : E → F} {form : F → F [⋀^Fin n]→L[ℝ] H}
    (hf : ContDiff ℝ ∞ f) (hform : ContDiff ℝ ∞ form) :
    ContDiff ℝ ∞ (fun x ↦ (form (f x)).compContinuousLinearMap (fderiv ℝ f x)) :=
  contDiff_compLinear (hform.comp hf) (hf.fderiv_right (by simp))

/-- An alternating form vanishes on more vectors than the dimension of their common subspace. -/
lemma eval_eq_zero_of_subspace {n : ℕ} (L : Submodule ℝ F) [FiniteDimensional ℝ L]
    (hL : Module.finrank ℝ L < n) (form : F [⋀^Fin n]→L[ℝ] ℝ)
    (v : Fin n → F) (hv : ∀ i, v i ∈ L) : form v = 0 := by
  let w : Fin n → L := fun i ↦ ⟨v i, hv i⟩
  have hdep : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hh
    omega
  exact (form.toAlternatingMap.compLinearMap L.subtype).map_linearDependent w hdep

/-- Pullbacks are closed on frames whose images lie in a subspace of the target dimension. -/
lemma extDeriv_pullback_eval_eq_zero {n : ℕ} {f : E → F}
    {form : F → F [⋀^Fin n]→L[ℝ] ℝ} (hf : ContDiff ℝ ∞ f) (hform : ContDiff ℝ ∞ form)
    (x : E) (v : Fin (n+1) → E) (L : Submodule ℝ F) [FiniteDimensional ℝ L]
    (hL : Module.finrank ℝ L ≤ n) (hv : ∀ i, fderiv ℝ f x (v i) ∈ L) :
    extDeriv (fun x ↦ (form (f x)).compContinuousLinearMap (fderiv ℝ f x)) x v = 0 := by
  rw [extDeriv_pullback (hform.differentiable (by simp) _) hf.contDiffAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)]
  exact eval_eq_zero_of_subspace L (by omega) (extDeriv form (f x)) _ hv

end KervaireCurrentPullback

open MeasureTheory NormedSpace
open scoped ContDiff

namespace KervaireUnitaryTangent

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  [StarRing B] [ContinuousStar B] [StarModule ℝ B]

/-- The real tangent subspace at a unitary, represented in the ambient algebra. -/
def tangent (u : unitary B) : Submodule ℝ B :=
  (skewAdjoint.submodule ℝ B).map (LinearMap.mulLeft ℝ (u : B))

omit [ContinuousStar B] in
lemma mem_tangent (u : unitary B) (d : B)
    (hd : star (u : B) * d ∈ skewAdjoint.submodule ℝ B) : d ∈ tangent u := by
  refine ⟨star (u : B)*d,hd,?_⟩
  change (u : B)*(star (u : B)*d) = d
  rw [← mul_assoc, u.property.2, one_mul]

/-- Differentiating the actual unitary identity gives a tangent vector. -/
lemma hasDerivAt_mem_tangent {f : ℝ → B} {d : B} {t : ℝ}
    (hd : HasDerivAt f d t) (hf : ∀ s, f s ∈ unitary B) :
    d ∈ tangent ⟨f t, hf t⟩ := by
  apply mem_tangent
  have heq : (fun s ↦ star (f s) * f s) = fun _ : ℝ ↦ (1 : B) :=
    funext fun s ↦ (hf s).1
  have hprod := hd.star.mul hd
  change HasDerivAt (fun s ↦ star (f s) * f s) _ t at hprod
  rw [heq] at hprod
  have hz := hprod.unique (hasDerivAt_const t (1 : B))
  change star (star (f t)*d) = -(star (f t)*d)
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left hz

omit [ContinuousStar B] in
lemma finrank_tangent_le [FiniteDimensional ℝ B] (u : unitary B) :
    Module.finrank ℝ (tangent u) ≤ Module.finrank ℝ (skewAdjoint.submodule ℝ B) :=
  Submodule.finrank_map_le _ _

/-- A Fréchet differential is tangent along any genuine unitary curve. -/
lemma fderiv_mem_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → B} {x v : E} (hf : DifferentiableAt ℝ f x)
    (c : ℝ → E) (hc : c 0 = x) (hd : HasDerivAt c v 0)
    (hu : ∀ t, f (c t) ∈ unitary B) :
    fderiv ℝ f x v ∈ tangent ⟨f x, hc ▸ hu 0⟩ := by
  have hh := ((hc.symm ▸ hf.hasFDerivAt).comp_hasDerivAt 0 hd)
  simpa only [Function.comp_apply, hc] using hasDerivAt_mem_tangent hh hu

end KervaireUnitaryTangent

open Module Set ContinuousAlternatingMap
namespace KervaireAlternatingSpan
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma eval_cons_eq_zero {n : ℕ} (form : E [⋀^Fin (n+1)]→L[ℝ] F)
    (v : Fin n → E) (w : E) (hw : w ∈ Submodule.span ℝ (range v)) :
    form (Fin.cons w v) = 0 := by
  apply form.toAlternatingMap.map_linearDependent
  rw [linearIndependent_finCons]
  exact fun h ↦ h.2 hw

lemma basis_mem_span_except_two {J : Type*} [Fintype J] [DecidableEq J]
    (b : Basis J ℝ E) (w : E) (i j : J) (hi : b.repr w i = 0) (hj : b.repr w j = 0) :
    w ∈ Submodule.span ℝ (b '' {l | l ≠ i ∧ l ≠ j}) := by
  rw [← b.sum_repr w]
  apply Submodule.sum_mem
  intro l _
  by_cases hli : l = i
  · subst l
    simp [hi]
  by_cases hlj : l = j
  · subst l
    simp [hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,⟨hli,hlj⟩,rfl⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma removeNth_removeNth_range {n : ℕ} (v : Fin (n+2) → E)
    (i j : Fin (n+1)) (hij : i ≤ j) :
    v '' {l | l ≠ i.castSucc ∧ l ≠ j.succ} =
      range (j.removeNth (i.castSucc.removeNth v)) := by
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_range, Fin.removeNth_apply]
  constructor
  · rintro ⟨l, ⟨hli,hlj⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (Fin.exists_succAbove_eq_iff.mpr hli)
    have ha : a ≠ j := by
      intro h
      subst a
      apply hlj
      exact Fin.succAbove_of_le_castSucc _ _ hij
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr ha
    exact ⟨b,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨i.castSucc.succAbove (j.succAbove a), ⟨Fin.succAbove_ne _ _, ?_⟩,rfl⟩
    rw [← Fin.succAbove_of_le_castSucc i.castSucc j hij]
    exact fun h ↦ Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h)

lemma eval_bracket_eq_zero {n : ℕ} (form : E [⋀^Fin (n+1)]→L[ℝ] F)
    (v : Fin (n+2) → E) (c : Fin (n+2) → ℝ)
    (i j : Fin (n+1)) (hij : i ≤ j)
    (hi : c i.castSucc = 0) (hj : c j.succ = 0) :
    form (Fin.cons (∑ l, c l • v l) (j.removeNth (i.castSucc.removeNth v))) = 0 := by
  apply eval_cons_eq_zero
  rw [← removeNth_removeNth_range v i j hij]
  apply Submodule.sum_mem
  intro l _
  by_cases hli : l = i.castSucc
  · subst l
    simp [hi]
  by_cases hlj : l = j.succ
  · subst l
    simp [hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,⟨hli,hlj⟩,rfl⟩)

end KervaireAlternatingSpan

namespace KervaireHorizontalCurrent
open MeasureTheory ContinuousAlternatingMap VectorField
open KervaireUnitaryHaarCurrent KervaireUnitaryTangent KervaireCurrentPullback
open scoped ContDiff
variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
  [CompactSpace (unitary B)] [MeasurableSpace (unitary B)] [BorelSpace (unitary B)]
  {μ : Measure (unitary B)} [IsFiniteMeasure μ] [IsMulRightInvariant μ]

local instance : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] [CompactSpace (unitary B)]
  [MeasurableSpace (unitary B)] [BorelSpace (unitary B)] in
lemma time_tangent {f : (ℝ × B) → C} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ t (x : unitary B), f (t,(x : B)) ∈ unitary C)
    (t : ℝ) (x : unitary B) :
    fderiv ℝ f (t,(x : B)) (1,0) ∈ tangent ⟨f (t,(x : B)),hu t x⟩ := by
  apply fderiv_mem_tangent (hf.differentiable (by simp) _) (fun s ↦ (t+s,(x : B))) (by simp)
  · convert ((hasDerivAt_const 0 t).add (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 (x : B)) using 1 <;> first | rfl | simp
  · intro s
    exact hu (t+s) x

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] [CompactSpace (unitary B)]
  [MeasurableSpace (unitary B)] [BorelSpace (unitary B)] in
lemma horizontal_tangent {f : (ℝ × B) → C} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ t (x : unitary B), f (t,(x : B)) ∈ unitary C)
    (t : ℝ) (x : unitary B) (a : skewAdjoint.submodule ℝ B) :
    fderiv ℝ f (t,(x : B)) (0,(x : B)*(a : B)) ∈ tangent ⟨f (t,(x : B)),hu t x⟩ := by
  apply fderiv_mem_tangent (hf.differentiable (by simp) _)
    (fun s ↦ (t,(x : B)*NormedSpace.exp (s • (a : B)))) (by simp)
  · simpa using (hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_const (0 : ℝ) (x : B)).mul
      (hasDerivAt_exp_smul_const (a : B) (0 : ℝ)))
  · intro s
    exact hu t (x * KervaireHaarFlow.expFlow a s)

/-- Haar current homotopy invariance in a horizontal frame. The bracket condition is
an explicit infinitesimal condition (not a topological-degree assumption). -/
lemma integral_pullback_constant {n : ℕ} (a : Fin (n+1) → skewAdjoint.submodule ℝ B)
    {f : (ℝ × B) → C} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ t (x : unitary B), f (t,(x : B)) ∈ unitary C)
    (hdim : Module.finrank ℝ (skewAdjoint.submodule ℝ C) ≤ n+1)
    (hbr : ∀ t (x : unitary B) (i j : Fin (n+1)), i ≠ j →
      ∃ c : Fin (n+1) → ℝ, c i = 0 ∧ c j = 0 ∧
        fderiv ℝ f (t,(x : B)) (0,(x : B)*((a i : B)*(a j : B)-(a j : B)*(a i : B))) =
          ∑ l, c l • fderiv ℝ f (t,(x : B)) (0,(x : B)*(a l : B)))
    (form : C → C [⋀^Fin (n+1)]→L[ℝ] ℝ) (hform : ContDiff ℝ ∞ form) (t₀ t₁ : ℝ) :
    (∫ x : unitary B, form (f (t₀,(x : B)))
        (fun i ↦ fderiv ℝ f (t₀,(x : B)) (0,(x : B)*(a i : B))) ∂μ) =
    (∫ x : unitary B, form (f (t₁,(x : B)))
        (fun i ↦ fderiv ℝ f (t₁,(x : B)) (0,(x : B)*(a i : B))) ∂μ) := by
  let V : Fin (n+2) → (ℝ × B) → (ℝ × B) :=
    Fin.cons (fun _ ↦ (1,0)) (fun i ↦ liftField (a i : B))
  let pull : (ℝ × B) → (ℝ × B) [⋀^Fin (n+1)]→L[ℝ] ℝ :=
    fun p ↦ (form (f p)).compContinuousLinearMap (fderiv ℝ f p)
  have hV : ∀ i, ContDiff ℝ ∞ (V i) := by
    intro i
    refine Fin.cases contDiff_const (fun j ↦ ?_) i
    exact (liftField (a j : B)).contDiff
  have hzero : ∀ p, V 0 p = (1,0) := fun _ ↦ rfl
  have hdiv (t : ℝ) (i : Fin (n+2)) (hi : i ≠ 0) (g : (ℝ × B) → ℝ)
      (hg : ContDiff ℝ ∞ g) :
      (∫ x : unitary B, fderiv ℝ g (t,(x : B)) (V i (t,(x : B))) ∂μ) = 0 := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact integral_liftField_eq_zero t hg (a j)
  have hclosed (t : ℝ) (x : unitary B) :
      extDeriv pull (t,(x : B)) (fun l ↦ V l (t,(x : B))) = 0 := by
    apply extDeriv_pullback_eval_eq_zero hf hform _ _ (tangent ⟨_,hu t x⟩)
      ((finrank_tangent_le _).trans hdim)
    intro i
    refine Fin.cases (time_tangent hf hu t x) (fun j ↦ ?_) i
    exact horizontal_tangent hf hu t x (a j)
  have hbracket (t : ℝ) (x : unitary B) (i j : Fin (n+1)) (hij : i ≤ j) :
      pull (t,(x : B)) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,(x : B)))
        (j.removeNth (i.castSucc.removeNth (fun l ↦ V l (t,(x : B)))))) = 0 := by
    by_cases hi : i = 0
    · subst i
      apply (pull (t,(x : B))).map_coord_zero 0
      change lieBracket ℝ (fun _ : ℝ × B ↦ (1,0)) (liftField (a j : B)) (t,(x : B)) = 0
      exact bracket_time_lift _ _
    · obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hi
      have hkj : k.castSucc ≠ j := by
        intro heq
        have hh := Fin.le_iff_val_le_val.mp hij
        simp only [← heq, Fin.val_succ, Fin.val_castSucc] at hh
        omega
      obtain ⟨c,hci,hcj,hc⟩ := hbr t x k.castSucc j hkj
      let w : Fin (n+2) → C := fun l ↦ fderiv ℝ f (t,(x : B)) (V l (t,(x : B)))
      let c' : Fin (n+2) → ℝ := Fin.cons 0 c
      have hcoeff : fderiv ℝ f (t,(x : B))
          (lieBracket ℝ (V k.succ.castSucc) (V j.succ) (t,(x : B))) =
            ∑ l, c' l • w l := by
        rw [show V k.succ.castSucc = liftField (a k.castSucc : B) from rfl,
          show V j.succ = liftField (a j : B) from rfl, bracket_lift, liftField_apply, hc]
        simp only [c', Fin.sum_univ_succ, Fin.cons_zero, zero_smul, Fin.cons_succ, zero_add]
        rfl
      have hz := KervaireAlternatingSpan.eval_bracket_eq_zero (form (f (t,(x : B)))) w
        c' k.succ j hij (by exact hci) (by exact hcj)
      change (form (f (t,(x : B)))) _ = 0
      convert hz using 1
      congr 1
      funext l
      refine Fin.cases ?_ (fun l ↦ ?_) l
      · exact hcoeff
      · rfl
  have hh := KervaireCurrentHomotopy.integral_eval_constant (μ := μ)
    (e := fun x : unitary B ↦ (x : B)) continuous_subtype_val
    (hf := contDiff_pullback hf hform) hV hzero hdiv hbracket hclosed t₀ t₁
  exact hh

end KervaireHorizontalCurrent

end

end OAI
end

-- OAI.GroupTheory.Kervaire.IncidenceSpaces
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator

namespace KervaireIncidenceCurrent

section
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
abbrev Mat (I : Type*) := Matrix I I ℂ
abbrev Alg (K R : Type*) := Mat K × Mat (K ⊕ R) × Mat R
abbrev Horizontal (K R : Type*) [Fintype K] [Fintype R] :=
  skewAdjoint.submodule ℝ (Mat K) × skewAdjoint.submodule ℝ (Mat R) × Matrix R K ℂ

/-- Diagonal corner inclusions, as continuous real linear maps. -/
def in11 : Mat K →L[ℝ] Mat (K ⊕ R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ fromBlocks A 0 0 0
      map_add' := by intros; ext i j; cases i <;> cases j <;> simp [fromBlocks]
      map_smul' := by intros; ext i j; cases i <;> cases j <;> simp [fromBlocks] }
def in22 : Mat R →L[ℝ] Mat (K ⊕ R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ fromBlocks 0 0 0 B
      map_add' := by intros; ext i j; cases i <;> cases j <;> simp [fromBlocks]
      map_smul' := by intros; ext i j; cases i <;> cases j <;> simp [fromBlocks] }

def diag (A : Mat K) (B : Mat R) : Mat (K ⊕ R) := fromBlocks A 0 0 B

def off (Z : Matrix R K ℂ) : Mat (K ⊕ R) := fromBlocks 0 (-Zᴴ) Z 0

omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R] in
lemma off_skew (Z : Matrix R K ℂ) : star (off Z) = -off Z := by
  ext i j
  cases i <;> cases j <;> simp [off, Matrix.star_apply, Matrix.conjTranspose_apply]

lemma off_bracket (Z Y : Matrix R K ℂ) :
    off Z * off Y - off Y * off Z =
      diag (-Zᴴ*Y+Yᴴ*Z) (-Z*Yᴴ+Y*Zᴴ) := by
  simp only [off, diag, fromBlocks_multiply, mul_zero, zero_add, add_zero]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks, sub_eq_add_neg]

omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R] in
lemma diag_star (A : Mat K) (B : Mat R) : star (diag A B) = diag (star A) (star B) := by
  ext i j
  cases i <;> cases j <;> simp [diag, Matrix.star_apply]

omit [DecidableEq K] [DecidableEq R] in
lemma diag_mul (A C : Mat K) (B D : Mat R) : diag A B * diag C D = diag (A*C) (B*D) := by
  simp [diag, fromBlocks_multiply]

omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R] in
lemma diag_sub (A C : Mat K) (B D : Mat R) : diag A B - diag C D = diag (A-C) (B-D) := by
  ext i j
  cases i <;> cases j <;> simp [diag, fromBlocks]

/-- The incidence map is polynomial in the redundant compact-group coordinates. -/
def incidence (f : ℝ × Mat K → Mat (K ⊕ R)) (p : ℝ × Alg K R) : Mat (K ⊕ R) :=
  f (p.1,p.2.1) * p.2.2.1 * diag 1 (star p.2.2.2) * star p.2.2.1

omit [DecidableEq K] [DecidableEq R] in
lemma diag_eq_corner (A : Mat K) (B : Mat R) : diag A B = in11 A + in22 B := by
  ext i j
  cases i <;> cases j <;> simp [diag, in11, in22, fromBlocks]

end
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

omit [Fintype K] [Fintype R] in
lemma diag_one : diag (1 : Mat K) (1 : Mat R) = 1 :=
  Matrix.fromBlocks_one

lemma diag_unitary {A : Mat K} {B : Mat R} (hA : A ∈ unitary (Mat K))
    (hB : B ∈ unitary (Mat R)) : diag A B ∈ unitary (Mat (K ⊕ R)) := by
  rw [Unitary.mem_iff] at hA hB ⊢
  simp only [diag_star, diag_mul, hA.1, hA.2, hB.1, hB.2, diag_one, and_self]

lemma unitary_alg_parts (p : unitary (Alg K R)) :
    (p.val.1 ∈ unitary (Mat K)) ∧ (p.val.2.1 ∈ unitary (Mat (K ⊕ R))) ∧
      (p.val.2.2 ∈ unitary (Mat R)) := by
  have h := Unitary.mem_iff.mp p.property
  exact ⟨⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩,
    ⟨congrArg (Prod.fst ∘ Prod.snd) h.1, congrArg (Prod.fst ∘ Prod.snd) h.2⟩,
    ⟨congrArg (Prod.snd ∘ Prod.snd) h.1, congrArg (Prod.snd ∘ Prod.snd) h.2⟩⟩

lemma incidence_unitary {f : ℝ × Mat K → Mat (K ⊕ R)}
    (hf : ∀ t (X : unitary (Mat K)), f (t,(X : Mat K)) ∈ unitary (Mat (K ⊕ R)))
    (t : ℝ) (p : unitary (Alg K R)) : incidence f (t,(p : Alg K R)) ∈ unitary (Mat (K ⊕ R)) := by
  obtain ⟨hX,hQ,hT⟩ := unitary_alg_parts p
  exact (unitary _).mul_mem ((unitary _).mul_mem ((unitary _).mul_mem (hf t ⟨_,hX⟩) hQ)
    (diag_unitary ((unitary _).one_mem) (Unitary.star_mem hT))) (Unitary.star_mem hQ)

/-- A diagonal change of the frame is absorbed by a fiber-unitary direction. -/
lemma frame_diagonal_commutator (T : unitary (Mat R)) (U : Mat K) (V : Mat R) :
    diag U V * diag 1 (star (T : Mat R)) - diag 1 (star (T : Mat R)) * diag U V =
      in22 (V * star (T : Mat R) - star (T : Mat R) * V) := by
  rw [diag_mul, diag_mul, diag_sub]
  simp only [mul_one, one_mul, sub_self, diag, in22]
  rfl

def compensated (T : unitary (Mat R)) (V : skewAdjoint.submodule ℝ (Mat R)) :
    skewAdjoint.submodule ℝ (Mat R) :=
  ⟨star (T : Mat R) * V * T - V, by
    change star (star (T : Mat R) * (V : Mat R) * T - V) = -_
    rw [star_sub, star_mul, star_mul, star_star, V.property]
    noncomm_ring⟩

lemma compensated_star_mul (T : unitary (Mat R)) (V : skewAdjoint.submodule ℝ (Mat R)) :
    star ((T : Mat R) * (compensated T V : Mat R)) =
      (V : Mat R) * star (T : Mat R) - star (T : Mat R) * V := by
  change star ((T : Mat R) * (star (T : Mat R) * (V : Mat R) * T - V)) = _
  rw [mul_sub, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp T.property).2, one_mul,
    star_sub, star_mul, star_mul, V.property]
  noncomm_ring

end KervaireIncidenceCurrent

open scoped ComplexOrder
namespace KervaireSkewTrace
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The positive invariant trace pairing on skew-Hermitian matrices. -/
def pairing : LinearMap.BilinForm ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)) where
  toFun a :=
    { toFun := fun b ↦ -(Matrix.trace ((a : (Matrix I I ℂ)) * (b : (Matrix I I ℂ)))).re
      map_add' b c := by
        change -(trace ((a : (Matrix I I ℂ)) * ((b : (Matrix I I ℂ)) + (c : (Matrix I I ℂ))))).re =
          -(trace ((a : (Matrix I I ℂ))*(b : (Matrix I I ℂ)))).re + -(trace ((a : (Matrix I I ℂ))*(c : (Matrix I I ℂ)))).re
        rw [mul_add, trace_add, Complex.add_re]
        ring
      map_smul' := by intros; simp }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change -(trace (((a : (Matrix I I ℂ))+(b : (Matrix I I ℂ)))*(c : (Matrix I I ℂ)))).re =
      -(trace ((a : (Matrix I I ℂ))*(c : (Matrix I I ℂ)))).re + -(trace ((b : (Matrix I I ℂ))*(c : (Matrix I I ℂ)))).re
    rw [add_mul, trace_add, Complex.add_re]
    ring
  map_smul' r a := by ext c; simp

lemma pairing_apply (a b : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) : pairing a b = -(Matrix.trace ((a : (Matrix I I ℂ))*(b : (Matrix I I ℂ)))).re := rfl

lemma pairing_symm : LinearMap.IsSymm (pairing (I := I)) := by
  constructor
  intro a b
  simp only [pairing_apply, trace_mul_comm (a : (Matrix I I ℂ)) (b : (Matrix I I ℂ)), RingHom.id_apply]

lemma pairing_self (a : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) : pairing a a = (Matrix.trace ((a : (Matrix I I ℂ))ᴴ*(a : (Matrix I I ℂ)))).re := by
  have ha : (a : (Matrix I I ℂ))ᴴ = -(a : (Matrix I I ℂ)) := a.property
  simp [ha, pairing_apply]

lemma pairing_self_eq_zero_iff (a : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) : pairing a a = 0 ↔ a = 0 := by
  rw [pairing_self]
  have hp := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (a : (Matrix I I ℂ))).trace_nonneg
  constructor
  · intro h
    apply Subtype.ext
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    apply Complex.ext h
    exact hp.2.symm
  · rintro rfl
    simp

def bracket (a b : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) : (skewAdjoint.submodule ℝ (Matrix I I ℂ)) :=
  ⟨(a : (Matrix I I ℂ))*(b : (Matrix I I ℂ))-(b : (Matrix I I ℂ))*(a : (Matrix I I ℂ)), by
    change star ((a : (Matrix I I ℂ))*(b : (Matrix I I ℂ))-(b : (Matrix I I ℂ))*(a : (Matrix I I ℂ))) = -_
    rw [star_sub, star_mul, star_mul, a.property, b.property]
    simp only [neg_mul_neg]
    abel⟩

lemma bracket_pair_left (a b : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) : pairing (bracket a b) a = 0 := by
  change -(trace (((a : (Matrix I I ℂ))*(b : (Matrix I I ℂ))-(b : (Matrix I I ℂ))*(a : (Matrix I I ℂ)))*(a : (Matrix I I ℂ)))).re = 0
  rw [sub_mul, trace_sub, trace_mul_cycle (b : (Matrix I I ℂ)) (a : (Matrix I I ℂ)) (a : (Matrix I I ℂ))]
  simp

lemma bracket_pair_right (a b : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) : pairing (bracket a b) b = 0 := by
  change -(trace (((a : (Matrix I I ℂ))*(b : (Matrix I I ℂ))-(b : (Matrix I I ℂ))*(a : (Matrix I I ℂ)))*(b : (Matrix I I ℂ)))).re = 0
  rw [sub_mul, trace_sub, trace_mul_cycle (a : (Matrix I I ℂ)) (b : (Matrix I I ℂ)) (b : (Matrix I I ℂ))]
  simp

/-- Orthogonal bases exist without selecting an orientation or changing matrix norms. -/
lemma exists_orthogonal_basis : ∃ b : Basis (Fin (Module.finrank ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))) ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)),
    (pairing (I := I)).IsOrthoᵢ b :=
  LinearMap.BilinForm.exists_orthogonal_basis pairing_symm

lemma pairing_eq_repr_mul {J : Type*} [Fintype J] (b : Basis J ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))
    (hb : (pairing (I := I)).IsOrthoᵢ b) (a : (skewAdjoint.submodule ℝ (Matrix I I ℂ))) (i : J) :
    pairing a (b i) = b.repr a i * pairing (b i) (b i) := by
  classical
  conv_lhs => rw [← b.sum_repr a]
  simp only [LinearMap.map_sum₂, LinearMap.map_smul₂, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    rw [hb hji, mul_zero]
  · simp

lemma bracket_repr_left {J : Type*} [Fintype J] (b : Basis J ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))
    (hb : (pairing (I := I)).IsOrthoᵢ b) (i j : J) :
    b.repr (bracket (b i) (b j)) i = 0 := by
  have h := bracket_pair_left (b i) (b j)
  rw [pairing_eq_repr_mul b hb] at h
  exact (mul_eq_zero.mp h).resolve_right (fun hz ↦ b.ne_zero i ((pairing_self_eq_zero_iff _).mp hz))

lemma bracket_repr_right {J : Type*} [Fintype J] (b : Basis J ℝ (skewAdjoint.submodule ℝ (Matrix I I ℂ)))
    (hb : (pairing (I := I)).IsOrthoᵢ b) (i j : J) :
    b.repr (bracket (b i) (b j)) j = 0 := by
  have h := bracket_pair_right (b i) (b j)
  rw [pairing_eq_repr_mul b hb] at h
  exact (mul_eq_zero.mp h).resolve_right (fun hz ↦ b.ne_zero j ((pairing_self_eq_zero_iff _).mp hz))

end KervaireSkewTrace
namespace KervaireIncidenceCurrent
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

/-- The redundant compact group has a canonically chosen horizontal frame. -/
def direction : Horizontal K R →ₗ[ℝ] skewAdjoint.submodule ℝ (Alg K R) where
  toFun h := ⟨((h.1 : Mat K),off h.2.2,(h.2.1 : Mat R)), by
    change (star (h.1 : Mat K),star (off h.2.2),star (h.2.1 : Mat R)) = -_
    rw [h.1.property, h.2.1.property, off_skew]
    rfl⟩
  map_add' h g := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change off (h.2.2+g.2.2) = off h.2.2+off g.2.2
    simp only [off, conjTranspose_add, neg_add_rev, fromBlocks_add]
    congr 1 <;> first | simp only [zero_add] | exact add_comm _ _
  map_smul' c h := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i j
    cases i <;> cases j <;> simp [off, fromBlocks, conjTranspose_smul]

/-- Lower block of the bracket of two off-diagonal skew matrices. -/
def rectBracket (Z Y : Matrix R K ℂ) : skewAdjoint.submodule ℝ (Mat R) :=
  ⟨-Z*Yᴴ+Y*Zᴴ, by
    change (-Z*Yᴴ+Y*Zᴴ)ᴴ = -(-Z*Yᴴ+Y*Zᴴ)
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_neg,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
    abel⟩

omit [Fintype R] [DecidableEq K] [DecidableEq R] in
@[simp] lemma rectBracket_zero_left (Y : Matrix R K ℂ) : rectBracket 0 Y = 0 := by
  apply Subtype.ext
  simp [rectBracket]
omit [Fintype R] [DecidableEq K] [DecidableEq R] in
@[simp] lemma rectBracket_zero_right (Z : Matrix R K ℂ) : rectBracket Z 0 = 0 := by
  apply Subtype.ext
  simp [rectBracket]
@[simp] lemma compensated_zero (T : unitary (Mat R)) : compensated T 0 = 0 := by
  apply Subtype.ext
  simp [compensated]
@[simp] lemma skewBracket_zero_left (b : skewAdjoint.submodule ℝ (Mat K)) :
    KervaireSkewTrace.bracket 0 b = 0 := by
  apply Subtype.ext
  simp [KervaireSkewTrace.bracket]
@[simp] lemma skewBracket_zero_right (a : skewAdjoint.submodule ℝ (Mat K)) :
    KervaireSkewTrace.bracket a 0 = 0 := by
  apply Subtype.ext
  simp [KervaireSkewTrace.bracket]

/-- The defect of horizontal integrability is vertical and is absorbed by T. -/
def effectiveBracket (T : unitary (Mat R)) (h g : Horizontal K R) : Horizontal K R :=
  (KervaireSkewTrace.bracket h.1 g.1,
   KervaireSkewTrace.bracket h.2.1 g.2.1 + compensated T (rectBracket h.2.2 g.2.2),0)

variable {IK IR IZ : Type*} [Fintype IK] [Fintype IR] [Fintype IZ]
  (bK : Basis IK ℝ (skewAdjoint.submodule ℝ (Mat K)))
  (bR : Basis IR ℝ (skewAdjoint.submodule ℝ (Mat R)))
  (bZ : Basis IZ ℝ (Matrix R K ℂ))

def horizontalBasis : Basis (IK ⊕ IR ⊕ IZ) ℝ (Horizontal K R) := bK.prod (bR.prod bZ)

omit [Fintype IZ] in
lemma effectiveBracket_repr_left (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    (T : unitary (Mat R)) (i j : IK ⊕ IR ⊕ IZ) :
    (horizontalBasis bK bR bZ).repr
      (effectiveBracket T (horizontalBasis bK bR bZ i) (horizontalBasis bK bR bZ j)) i = 0 := by
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [horizontalBasis, Basis.prod_apply, effectiveBracket,
      KervaireSkewTrace.bracket_repr_left bK hbK, KervaireSkewTrace.bracket_repr_left bR hbR]

omit [Fintype IZ] in
lemma effectiveBracket_repr_right (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    (T : unitary (Mat R)) (i j : IK ⊕ IR ⊕ IZ) :
    (horizontalBasis bK bR bZ).repr
      (effectiveBracket T (horizontalBasis bK bR bZ i) (horizontalBasis bK bR bZ j)) j = 0 := by
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [horizontalBasis, Basis.prod_apply, effectiveBracket,
      KervaireSkewTrace.bracket_repr_right bK hbK, KervaireSkewTrace.bracket_repr_right bR hbR]

end KervaireIncidenceCurrent

end

end OAI
end

-- OAI.GroupTheory.Kervaire.IncidenceTangent
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder

namespace KervaireIncidenceCurrent

section
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
lemma contDiff_incidence {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (incidence f) := by
  unfold incidence
  simp only [diag_eq_corner]
  have hX : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ f (p.1,p.2.1)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hQ : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ p.2.2.1) := by fun_prop
  have hT : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ p.2.2.2) := by fun_prop
  have hTs : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ star p.2.2.2) := (starL ℝ).contDiff.comp hT
  have hQs : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ star p.2.2.1) := (starL ℝ).contDiff.comp hQ
  have hS : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ in11 (K := K) (R := R) 1 + in22 (K := K) (R := R) (star p.2.2.2)) :=
    contDiff_const.add ((in22 (K := K) (R := R)).contDiff.comp hTs)
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ f (p.1,p.2.1) * p.2.2.1) := hX.mul hQ
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × Alg K R ↦ f (p.1,p.2.1) * p.2.2.1 * (in11 (K := K) (R := R) 1 + in22 (K := K) (R := R) (star p.2.2.2))) := h1.mul hS
  exact h2.mul hQs

/-- Its actual ambient Fréchet differential. -/
lemma fderiv_incidence {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f)
    (p v : ℝ × Alg K R) :
    fderiv ℝ (incidence f) p v =
      fderiv ℝ f (p.1,p.2.1) (v.1,v.2.1) * p.2.2.1 * diag 1 (star p.2.2.2) * star p.2.2.1 +
      f (p.1,p.2.1) * v.2.2.1 * diag 1 (star p.2.2.2) * star p.2.2.1 +
      f (p.1,p.2.1) * p.2.2.1 * in22 (star v.2.2.2) * star p.2.2.1 +
      f (p.1,p.2.1) * p.2.2.1 * diag 1 (star p.2.2.2) * star v.2.2.1 := by
  let cX : (ℝ × Alg K R) →L[ℝ] (ℝ × Mat K) :=
    (ContinuousLinearMap.fst ℝ ℝ (Alg K R)).prod
      ((ContinuousLinearMap.fst ℝ (Mat K) (Mat (K ⊕ R) × Mat R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Alg K R)))
  let cQ : (ℝ × Alg K R) →L[ℝ] Mat (K ⊕ R) :=
    (ContinuousLinearMap.fst ℝ (Mat (K ⊕ R)) (Mat R)).comp
      ((ContinuousLinearMap.snd ℝ (Mat K) (Mat (K ⊕ R) × Mat R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Alg K R)))
  let cT : (ℝ × Alg K R) →L[ℝ] Mat R :=
    (ContinuousLinearMap.snd ℝ (Mat (K ⊕ R)) (Mat R)).comp
      ((ContinuousLinearMap.snd ℝ (Mat K) (Mat (K ⊕ R) × Mat R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Alg K R)))
  have hX := (hf.differentiable (by simp) (cX p)).hasFDerivAt.comp p (cX.hasFDerivAt)
  have hS := (hasFDerivAt_const (𝕜 := ℝ) (in11 (K := K) (R := R) 1) p).add
    ((in22 (K := K) (R := R)).hasFDerivAt.comp p ((starL ℝ).hasFDerivAt.comp p cT.hasFDerivAt))
  have h1 : HasFDerivAt (fun z ↦ f (cX z) * cQ z) _ p := hX.mul' cQ.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ f (cX z) * cQ z * (in11 (K := K) (R := R) 1 + in22 (star (cT z)))) _ p := h1.mul' hS
  have hd : HasFDerivAt (fun z ↦ f (cX z) * cQ z * (in11 (K := K) (R := R) 1 + in22 (star (cT z))) * star (cQ z)) _ p :=
    h2.mul' ((starL ℝ).hasFDerivAt.comp p cQ.hasFDerivAt)
  have heq : (fun x ↦ (f (cX x) * cQ x) * (in11 (K := K) (R := R) 1 + in22 (star (cT x))) * star (cQ x)) =
      incidence f := by
    funext x
    simp only [incidence, diag_eq_corner]
    rfl
  rw [heq] at hd
  rw [hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    zero_add, ← diag_eq_corner, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_eq_mul, Function.comp_apply]
  change f (p.1,p.2.1) * p.2.2.1 * diag 1 (star p.2.2.2) * star v.2.2.1 +
    (f (p.1,p.2.1) * p.2.2.1 * in22 (star v.2.2.2) +
      (f (p.1,p.2.1) * v.2.2.1 + fderiv ℝ f (p.1,p.2.1) (v.1,v.2.1) * p.2.2.1) *
        diag 1 (star p.2.2.2)) * star p.2.2.1 = _
  noncomm_ring

def horizontalInput (p : Alg K R) : Horizontal K R →ₗ[ℝ] (ℝ × Alg K R) where
  toFun h := (0,p*(direction h : Alg K R))
  map_add' h g := by
    change (0,p*(direction (h+g) : Alg K R)) = _
    rw [map_add]
    change ((0 : ℝ),p*((direction h : Alg K R)+(direction g : Alg K R))) =
      (0,p*(direction h : Alg K R))+(0,p*(direction g : Alg K R))
    rw [mul_add]
    exact Prod.ext (zero_add 0).symm rfl
  map_smul' c h := by
    change (0,p*(direction (c • h) : Alg K R)) = _
    rw [map_smul]
    change ((0 : ℝ),p*(c • (direction h : Alg K R))) = c • (0,p*(direction h : Alg K R))
    rw [mul_smul_comm]
    simp only [Prod.smul_mk,smul_zero]

def horizontalDifferential (f : ℝ × Mat K → Mat (K ⊕ R)) (t : ℝ) (p : Alg K R) :
    Horizontal K R →ₗ[ℝ] Mat (K ⊕ R) :=
  (fderiv ℝ (incidence f) (t,p)).toLinearMap.comp (horizontalInput p)

/-- Diagonal frame directions and compensated fiber directions have identical images. -/
lemma fderiv_frame_diagonal {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (X : Mat K) (Q : Mat (K ⊕ R)) (T : unitary (Mat R))
    (U : skewAdjoint.submodule ℝ (Mat K)) (V : skewAdjoint.submodule ℝ (Mat R)) :
    fderiv ℝ (incidence f) (t,X,Q,(T : Mat R)) (0,0,Q*diag U V,0) =
    fderiv ℝ (incidence f) (t,X,Q,(T : Mat R)) (0,0,0,(T : Mat R)*compensated T V) := by
  have hU : star (U : Mat K) = -(U : Mat K) := U.property
  have hV : star (V : Mat R) = -(V : Mat R) := V.property
  rw [fderiv_incidence hf, fderiv_incidence hf]
  simp only [show ((0 : ℝ),(0 : Mat K)) = 0 from rfl, _root_.map_zero, zero_mul,
    mul_zero, star_zero, zero_add, add_zero]
  rw [compensated_star_mul, star_mul, diag_star, hU, hV]
  have h := frame_diagonal_commutator T (U : Mat K) (V : Mat R)
  have hn : diag (-(U : Mat K)) (-(V : Mat R)) = -diag U V := by
    ext i j
    cases i <;> cases j <;> simp [diag, fromBlocks]
  rw [hn]
  rw [← h]
  noncomm_ring

lemma direction_bracket (h g : Horizontal K R) :
    ((direction h : Alg K R)*(direction g : Alg K R)-
      (direction g : Alg K R)*(direction h : Alg K R)) =
    (direction (KervaireSkewTrace.bracket h.1 g.1,
      KervaireSkewTrace.bracket h.2.1 g.2.1,0) : Alg K R) +
    (0,diag (rectBracket h.2.2ᴴ g.2.2ᴴ : Mat K) (rectBracket h.2.2 g.2.2 : Mat R),0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [direction, KervaireSkewTrace.bracket]
  · change off h.2.2 * off g.2.2-off g.2.2*off h.2.2 = _
    rw [off_bracket]
    simp [direction, off, rectBracket]
  · simp [direction, KervaireSkewTrace.bracket]

/-- The differential of a bracket is in the span of horizontal directions,
with the explicitly computed coefficients. -/
lemma fderiv_direction_bracket {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (p : unitary (Alg K R)) (h g : Horizontal K R) :
    fderiv ℝ (incidence f) (t,(p : Alg K R))
      (0,(p : Alg K R)*((direction h : Alg K R)*(direction g : Alg K R)-
        (direction g : Alg K R)*(direction h : Alg K R))) =
    fderiv ℝ (incidence f) (t,(p : Alg K R))
      (0,(p : Alg K R)*(direction (effectiveBracket ⟨p.val.2.2,(unitary_alg_parts p).2.2⟩ h g) : Alg K R)) := by
  let T : unitary (Mat R) := ⟨p.val.2.2,(unitary_alg_parts p).2.2⟩
  let b : Horizontal K R := (KervaireSkewTrace.bracket h.1 g.1,
    KervaireSkewTrace.bracket h.2.1 g.2.1,0)
  let c : Horizontal K R := (0,compensated T (rectBracket h.2.2 g.2.2),0)
  have he : effectiveBracket T h g = b+c := by simp [effectiveBracket,b,c]
  have hb : ((0 : ℝ),(p : Alg K R)*((direction h : Alg K R)*(direction g : Alg K R)-
        (direction g : Alg K R)*(direction h : Alg K R))) =
      (0,(p : Alg K R)*(direction b : Alg K R))+
      (0,0,p.val.2.1*diag (rectBracket h.2.2ᴴ g.2.2ᴴ : Mat K) (rectBracket h.2.2 g.2.2 : Mat R),0) := by
    rw [direction_bracket, mul_add]
    simp only [Prod.mul_def, mul_zero, Prod.add_def, add_zero]
    rfl
  rw [hb,map_add, fderiv_frame_diagonal hf t p.val.1 p.val.2.1 T
    (rectBracket h.2.2ᴴ g.2.2ᴴ) (rectBracket h.2.2 g.2.2)]
  have hc : ((0 : ℝ),0,0,p.val.2.2*(compensated T (rectBracket h.2.2 g.2.2) : Mat R)) =
      (0,(p : Alg K R)*(direction c : Alg K R)) := by
    simp [c,direction,off,Prod.mul_def]
  change _ = fderiv ℝ (incidence f) (t,(p : Alg K R))
    (0,(p : Alg K R)*(direction (effectiveBracket T h g) : Alg K R))
  rw [hc]
  change horizontalDifferential f t p b + horizontalDifferential f t p c =
    horizontalDifferential f t p (effectiveBracket T h g)
  rw [he,map_add]

end
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  {IK IR IZ : Type*} [Fintype IK] [Fintype IR] [Fintype IZ]
  (bK : Basis IK ℝ (skewAdjoint.submodule ℝ (Mat K)))
  (bR : Basis IR ℝ (skewAdjoint.submodule ℝ (Mat R)))
  (bZ : Basis IZ ℝ (Matrix R K ℂ))

omit [Fintype IZ] in
lemma basis_bracket_condition {n : ℕ} (e : (IK ⊕ IR ⊕ IZ) ≃ Fin (n+1))
    (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (p : unitary (Alg K R)) (i j : Fin (n+1)) :
    let b := (horizontalBasis bK bR bZ).reindex e
    ∃ c : Fin (n+1) → ℝ, c i = 0 ∧ c j = 0 ∧
      fderiv ℝ (incidence f) (t,(p : Alg K R))
        (0,(p : Alg K R)*((direction (b i) : Alg K R)*(direction (b j) : Alg K R)-
          (direction (b j) : Alg K R)*(direction (b i) : Alg K R))) =
        ∑ l, c l • fderiv ℝ (incidence f) (t,(p : Alg K R))
          (0,(p : Alg K R)*(direction (b l) : Alg K R)) := by
  intro b
  let T : unitary (Mat R) := ⟨p.val.2.2,(unitary_alg_parts p).2.2⟩
  let v := effectiveBracket T (b i) (b j)
  refine ⟨fun l ↦ b.repr v l,?_,?_,?_⟩
  · simpa only [b,v,Basis.repr_reindex_apply,Basis.reindex_apply] using
      effectiveBracket_repr_left bK bR bZ hbK hbR T (e.symm i) (e.symm j)
  · simpa only [b,v,Basis.repr_reindex_apply,Basis.reindex_apply] using
      effectiveBracket_repr_right bK bR bZ hbK hbR T (e.symm i) (e.symm j)
  · rw [fderiv_direction_bracket hf]
    change horizontalDifferential f t p v = ∑ l, b.repr v l • horizontalDifferential f t p (b l)
    simpa only [_root_.map_sum,_root_.map_smul] using
      congrArg (horizontalDifferential f t p) (b.sum_repr v).symm

end KervaireIncidenceCurrent

namespace KervaireFixedSpace
open Matrix
variable {K R : Type*}
abbrev Skew (K : Type*) := skewAdjoint (Matrix K K ℂ)

/-- Entrywise skew-Hermitian symmetry. -/
theorem skew_entry (T : Skew K) (i j : K) : star (T.val j i) = -T.val i j := by
  exact congrFun (congrFun T.property i) j

/-- The first diagonal block of a skew-Hermitian matrix. -/
def skewBlock11 (T : Skew (K ⊕ R)) : Skew K :=
  ⟨T.val.toBlocks₁₁, by
    ext i j
    exact skew_entry T (Sum.inl i) (Sum.inl j)⟩

/-- The second diagonal block of a skew-Hermitian matrix. -/
def skewBlock22 (T : Skew (K ⊕ R)) : Skew R :=
  ⟨T.val.toBlocks₂₂, by
    ext i j
    exact skew_entry T (Sum.inr i) (Sum.inr j)⟩

/-- The block formula for the incidence derivative. -/
def derivativeMatrix (ε : ℝ) (A : Skew K) (B : Skew R) (Z : Matrix R K ℂ) :
    Matrix (K ⊕ R) (K ⊕ R) ℂ :=
  fromBlocks (ε • A.val) ((2 : ℝ) • Zᴴ) ((-2 : ℝ) • Z) (-B.val)

theorem derivativeMatrix_skew (ε : ℝ) (A : Skew K) (B : Skew R) (Z : Matrix R K ℂ) :
    derivativeMatrix ε A B Z ∈ skewAdjoint (Matrix (K ⊕ R) (K ⊕ R) ℂ) := by
  change star (derivativeMatrix ε A B Z) = -derivativeMatrix ε A B Z
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [derivativeMatrix, Matrix.star_apply, Matrix.fromBlocks, skew_entry]
  · simp [derivativeMatrix, Matrix.star_apply, Matrix.fromBlocks]
  · simp [derivativeMatrix, Matrix.star_apply, Matrix.fromBlocks]
  · simp [derivativeMatrix, Matrix.star_apply, Matrix.fromBlocks, skew_entry]

def degreeDerivative (ε : ℝ) : (Skew K × Skew R × Matrix R K ℂ) →ₗ[ℝ] Skew (K ⊕ R) where
  toFun v := ⟨derivativeMatrix ε v.1 v.2.1 v.2.2,
    derivativeMatrix_skew ε v.1 v.2.1 v.2.2⟩
  map_add' v w := by
    apply Subtype.ext
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [derivativeMatrix, Matrix.fromBlocks, smul_add]; abel
  map_smul' c v := by
    apply Subtype.ext
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [derivativeMatrix, Matrix.fromBlocks, smul_comm ε c, smul_comm (2 : ℝ) c,
        smul_comm (-2 : ℝ) c]

/-- Explicit inverse coordinates of the differential; no finite-dimensional
or genericity assumption is needed for this algebraic step. -/
def inverseDerivative (ε : ℝ) (T : Skew (K ⊕ R)) : Skew K × Skew R × Matrix R K ℂ :=
  (ε⁻¹ • skewBlock11 T, -skewBlock22 T, (-((2 : ℝ)⁻¹)) • T.val.toBlocks₂₁)

theorem degreeDerivative_inverse (ε : ℝ) (hε : ε ≠ 0) (T : Skew (K ⊕ R)) :
    degreeDerivative ε (inverseDerivative ε T) = T := by
  apply Subtype.ext
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [degreeDerivative, inverseDerivative, derivativeMatrix, skewBlock11,
      Matrix.fromBlocks, Matrix.toBlocks₁₁, smul_smul, hε]
  · simp [degreeDerivative, inverseDerivative, derivativeMatrix, Matrix.fromBlocks,
      Matrix.toBlocks₂₁, smul_smul, skew_entry]
  · simp [degreeDerivative, inverseDerivative, derivativeMatrix, Matrix.fromBlocks,
      Matrix.toBlocks₂₁, smul_smul]
  · simp [degreeDerivative, inverseDerivative, derivativeMatrix, skewBlock22,
      Matrix.fromBlocks, Matrix.toBlocks₂₂]

theorem inverse_degreeDerivative (ε : ℝ) (hε : ε ≠ 0) (v : Skew K × Skew R × Matrix R K ℂ) :
    inverseDerivative ε (degreeDerivative ε v) = v := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    simp [inverseDerivative, degreeDerivative, derivativeMatrix, skewBlock11,
      Matrix.toBlocks₁₁, Matrix.fromBlocks, hε]
  · apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp [inverseDerivative, degreeDerivative, derivativeMatrix, skewBlock22,
        Matrix.toBlocks₂₂, Matrix.fromBlocks]
    · ext i j
      simp [inverseDerivative, degreeDerivative, derivativeMatrix, Matrix.toBlocks₂₁,
        Matrix.fromBlocks]

/-- The differential at the regular fiber is a real-linear isomorphism. -/
def degreeDerivativeEquiv (ε : ℝ) (hε : ε ≠ 0) :
    (Skew K × Skew R × Matrix R K ℂ) ≃ₗ[ℝ] Skew (K ⊕ R) :=
  { degreeDerivative ε with
    invFun := inverseDerivative ε
    left_inv := inverse_degreeDerivative ε hε
    right_inv := degreeDerivative_inverse ε hε }

end KervaireFixedSpace
namespace KervaireIncidenceCurrent
open MeasureTheory
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  {IK IR IZ : Type*} [Fintype IK] [Fintype IR] [Fintype IZ]
  (bK : Basis IK ℝ (skewAdjoint.submodule ℝ (Mat K)))
  (bR : Basis IR ℝ (skewAdjoint.submodule ℝ (Mat R)))
  (bZ : Basis IZ ℝ (Matrix R K ℂ))
  [MeasurableSpace (unitary (Alg K R))] [BorelSpace (unitary (Alg K R))]
  {μ : Measure (unitary (Alg K R))} [IsFiniteMeasure μ] [IsMulRightInvariant μ]

omit [Fintype IZ] in
lemma incidence_integral_constant {n : ℕ} (e : (IK ⊕ IR ⊕ IZ) ≃ Fin (n+1))
    (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ t (X : unitary (Mat K)), f (t,(X : Mat K)) ∈ unitary (Mat (K ⊕ R)))
    (form : Mat (K ⊕ R) → Mat (K ⊕ R) [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (hform : ContDiff ℝ ∞ form) (t₀ t₁ : ℝ) :
    let b := (horizontalBasis bK bR bZ).reindex e
    (∫ p : unitary (Alg K R), form (incidence f (t₀,(p : Alg K R)))
      (fun i ↦ fderiv ℝ (incidence f) (t₀,(p : Alg K R))
        (0,(p : Alg K R)*(direction (b i) : Alg K R))) ∂μ) =
    (∫ p : unitary (Alg K R), form (incidence f (t₁,(p : Alg K R)))
      (fun i ↦ fderiv ℝ (incidence f) (t₁,(p : Alg K R))
        (0,(p : Alg K R)*(direction (b i) : Alg K R))) ∂μ) := by
  intro b
  let : CompactSpace (unitary (Alg K R)) := KervaireCompactUnitary.compactSpace
  apply KervaireHorizontalCurrent.integral_pullback_constant (fun i ↦ direction (b i))
    (contDiff_incidence hf) (incidence_unitary hu) _ _ form hform t₀ t₁
  · let L : Horizontal K R ≃ₗ[ℝ] skewAdjoint.submodule ℝ (Mat (K ⊕ R)) :=
      KervaireFixedSpace.degreeDerivativeEquiv (K := K) (R := R) 1 one_ne_zero
    let c : Basis (Fin (n+1)) ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))) := b.map L
    have h : Module.finrank ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))) = n+1 := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis c
    exact h.le
  · intro t p i j _
    exact basis_bracket_condition bK bR bZ e hbK hbR hf t p i j

end KervaireIncidenceCurrent

end

end OAI
end

-- OAI.GroupTheory.Kervaire.UnitaryHomotopy
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff

namespace KervaireUnitaryHomotopy
variable (B C : Type*) [CStarAlgebra B] [CStarAlgebra C]

/-- A smooth ambient representative of a smooth unitary-valued map. -/
structure UMap where
  toFun : B → C
  smooth : ContDiff ℝ ∞ toFun
  unitary : ∀ x : unitary B, toFun (x : B) ∈ unitary C

instance : CoeFun (UMap B C) (fun _ ↦ B → C) := ⟨UMap.toFun⟩

variable {B C}

/-- Elementary smooth homotopy; equalities only concern the unitary domain. -/
def Elementary (F G : UMap B C) : Prop :=
  ∃ H : ℝ × B → C, ContDiff ℝ ∞ H ∧
    (∀ t (x : unitary B), H (t,(x : B)) ∈ unitary C) ∧
    (∀ x : unitary B, H (0,(x : B)) = F x) ∧
    (∀ x : unitary B, H (1,(x : B)) = G x)

/-- Finite chains suffice, so no smooth concatenation theorem is assumed. -/
def Homotopic (F G : UMap B C) : Prop := Relation.EqvGen Elementary F G

lemma homotopic_of_elementary {F G : UMap B C} (h : Elementary F G) : Homotopic F G :=
  Relation.EqvGen.rel _ _ h

lemma homotopic_refl (F : UMap B C) : Homotopic F F := Relation.EqvGen.refl _
lemma homotopic_symm {F G : UMap B C} (h : Homotopic F G) : Homotopic G F :=
  Relation.EqvGen.symm _ _ h
lemma homotopic_trans {F G H : UMap B C} (h : Homotopic F G) (h' : Homotopic G H) :
    Homotopic F H := Relation.EqvGen.trans _ _ _ h h'

section Differential
variable {E D : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  [StarRing E] [ContinuousStar E] [StarModule ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
local instance : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E

/-- Horizontal derivatives depend only on the restriction to the unitary group.
This is essential: homotopies cancel X X* only on that group, not on all matrices. -/
lemma fderiv_horizontal_congr {f g : ℝ × E → D}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t s : ℝ)
    (heq : ∀ x : unitary E, f (t,(x : E)) = g (s,(x : E)))
    (x : unitary E) (a : skewAdjoint.submodule ℝ E) :
    fderiv ℝ f (t,(x : E)) (0,(x : E)*(a : E)) =
      fderiv ℝ g (s,(x : E)) (0,(x : E)*(a : E)) := by
  let c : ℝ → E := fun r ↦ (x : E)*NormedSpace.exp (r • (a : E))
  have hc0 : c 0 = (x : E) := by simp [c]
  have hcd : HasDerivAt c ((x : E)*(a : E)) 0 := by
    have he : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (a : E))) (a : E) 0 := by
      simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
        hasDerivAt_exp_smul_const (a : E) (0 : ℝ)
    exact he.const_mul (x : E)
  have hcu (r : ℝ) : c r ∈ unitary E := by
    apply (unitary E).mul_mem x.property
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change star (r • (a : E)) = -(r • (a : E))
    rw [star_smul,star_trivial,a.property,smul_neg]
  have hd₀ := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) t).prodMk hcd))
  have hd₁ := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) s).prodMk hcd))
  have he : (fun r ↦ f (t,c r)) = fun r ↦ g (s,c r) := funext fun r ↦ heq ⟨c r,hcu r⟩
  change HasDerivAt (fun r ↦ f (t,c r)) _ 0 at hd₀
  change HasDerivAt (fun r ↦ g (s,c r)) _ 0 at hd₁
  rw [he] at hd₀
  simpa only [hc0] using hd₀.unique hd₁

end Differential

lemma invariant_of_elementary {D : Type*} (I : UMap B C → D)
    (hI : ∀ F G, Elementary F G → I F = I G)
    {F G : UMap B C} (h : Homotopic F G) : I F = I G := by
  induction h with
  | rel F G h => exact hI F G h
  | refl F => rfl
  | symm F G _ ih => exact ih.symm
  | trans F G H _ _ ih ih' => exact ih.trans ih'

end KervaireUnitaryHomotopy

namespace KervaireIncidenceCurrent

section
open MeasureTheory KervaireUnitaryHomotopy
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  {IK IR IZ : Type*} [Fintype IK] [Fintype IR] [Fintype IZ]
  (bK : Basis IK ℝ (skewAdjoint.submodule ℝ (Mat K)))
  (bR : Basis IR ℝ (skewAdjoint.submodule ℝ (Mat R)))
  (bZ : Basis IZ ℝ (Matrix R K ℂ))
  [MeasurableSpace (unitary (Alg K R))] [BorelSpace (unitary (Alg K R))]
  {μ : Measure (unitary (Alg K R))} [IsFiniteMeasure μ] [IsMulRightInvariant μ]

omit [MeasurableSpace (unitary (Alg K R))] [BorelSpace (unitary (Alg K R))] in
lemma incidence_restrict_congr {f g : ℝ × Mat K → Mat (K ⊕ R)} (t s : ℝ)
    (h : ∀ X : unitary (Mat K), f (t,(X : Mat K)) = g (s,(X : Mat K)))
    (p : unitary (Alg K R)) : incidence f (t,(p : Alg K R)) = incidence g (s,(p : Alg K R)) := by
  unfold incidence
  rw [h ⟨p.val.1,(unitary_alg_parts p).1⟩]

omit [Fintype IK] [Fintype IR] [Fintype IZ] [IsFiniteMeasure μ] [IsMulRightInvariant μ]
  [BorelSpace (unitary (Alg K R))] in
lemma incidence_endpoint_integral {n : ℕ} (b : Fin n → Horizontal K R)
    {f g : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t s : ℝ) (heq : ∀ X : unitary (Mat K), f (t,(X : Mat K)) = g (s,(X : Mat K)))
    (form : Mat (K ⊕ R) → Mat (K ⊕ R) [⋀^Fin n]→L[ℝ] ℝ) :
    (∫ p : unitary (Alg K R), form (incidence f (t,(p : Alg K R)))
      (fun i ↦ fderiv ℝ (incidence f) (t,(p : Alg K R))
        (0,(p : Alg K R)*(direction (b i) : Alg K R))) ∂μ) =
    (∫ p : unitary (Alg K R), form (incidence g (s,(p : Alg K R)))
      (fun i ↦ fderiv ℝ (incidence g) (s,(p : Alg K R))
        (0,(p : Alg K R)*(direction (b i) : Alg K R))) ∂μ) := by
  apply integral_congr_ae
  filter_upwards with p
  rw [incidence_restrict_congr t s heq p]
  congr 1
  funext i
  exact fderiv_horizontal_congr (contDiff_incidence hf) (contDiff_incidence hg) t s
    (incidence_restrict_congr t s heq) p (direction (b i))

/-- An ambient representative independent of the time coordinate. -/
def timeless (F : UMap (Mat K) (Mat (K ⊕ R))) : ℝ × Mat K → Mat (K ⊕ R) :=
  fun p ↦ F p.2

omit [MeasurableSpace (unitary (Alg K R))] [BorelSpace (unitary (Alg K R))] in
lemma contDiff_timeless (F : UMap (Mat K) (Mat (K ⊕ R))) : ContDiff ℝ ∞ (timeless F) :=
  F.smooth.comp contDiff_snd

/-- The compact horizontal current evaluated on a smooth unitary map. -/
def current {n : ℕ} (b : Fin n → Horizontal K R)
    (form : Mat (K ⊕ R) → Mat (K ⊕ R) [⋀^Fin n]→L[ℝ] ℝ)
    (F : UMap (Mat K) (Mat (K ⊕ R))) : ℝ :=
  ∫ p : unitary (Alg K R), form (incidence (timeless F) (0,(p : Alg K R)))
    (fun i ↦ fderiv ℝ (incidence (timeless F)) (0,(p : Alg K R))
      (0,(p : Alg K R)*(direction (b i) : Alg K R))) ∂μ

omit [Fintype IZ] in
lemma current_eq_of_elementary {n : ℕ} (e : (IK ⊕ IR ⊕ IZ) ≃ Fin (n+1))
    (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    (form : Mat (K ⊕ R) → Mat (K ⊕ R) [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (hform : ContDiff ℝ ∞ form) (F G : UMap (Mat K) (Mat (K ⊕ R)))
    (h : Elementary F G) :
    current (μ := μ) ((horizontalBasis bK bR bZ).reindex e) form F =
      current (μ := μ) ((horizontalBasis bK bR bZ).reindex e) form G := by
  obtain ⟨H,hH,hU,h0,h1⟩ := h
  unfold current
  rw [← incidence_endpoint_integral (μ := μ) _ hH (contDiff_timeless F) 0 0 h0 form,
    ← incidence_endpoint_integral (μ := μ) _ hH (contDiff_timeless G) 1 0 h1 form]
  exact incidence_integral_constant (μ := μ) bK bR bZ e hbK hbR hH hU form hform 0 1

omit [Fintype IZ] in
lemma current_eq_of_homotopic {n : ℕ} (e : (IK ⊕ IR ⊕ IZ) ≃ Fin (n+1))
    (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    (form : Mat (K ⊕ R) → Mat (K ⊕ R) [⋀^Fin (n+1)]→L[ℝ] ℝ)
    (hform : ContDiff ℝ ∞ form) {F G : UMap (Mat K) (Mat (K ⊕ R))}
    (h : Homotopic F G) :
    current (μ := μ) ((horizontalBasis bK bR bZ).reindex e) form F =
      current (μ := μ) ((horizontalBasis bK bR bZ).reindex e) form G :=
  invariant_of_elementary (current (μ := μ) ((horizontalBasis bK bR bZ).reindex e) form)
    (current_eq_of_elementary bK bR bZ e hbK hbR form hform) h

end

variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

def model : ℝ × Mat K → Mat (K ⊕ R) := fun p ↦ diag p.2 (-1)

lemma contDiff_model : ContDiff ℝ ∞ (model (K := K) (R := R)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × Mat K ↦ diag p.2 (-1))
  simp only [diag_eq_corner]
  exact ((in11 (K := K) (R := R)).contDiff.comp contDiff_snd).add contDiff_const

lemma fderiv_model (p v : ℝ × Mat K) :
    fderiv ℝ (model (K := K) (R := R)) p v = in11 v.2 := by
  have hd := (((in11 (K := K) (R := R)).hasFDerivAt).comp p
    hasFDerivAt_snd).add (hasFDerivAt_const (in22 (K := K) (R := R) (-1)) p)
  have he : (fun x : ℝ × Mat K ↦ in11 (K := K) (R := R) x.2 + in22 (-1)) = model := by
    funext x
    exact (diag_eq_corner _ _).symm
  change HasFDerivAt (fun x : ℝ × Mat K ↦ in11 (K := K) (R := R) x.2 + in22 (-1)) _ p at hd
  rw [he] at hd
  rw [hd.fderiv]
  simp

/-- Conjugation is a real linear automorphism of the skew-Hermitian space. -/
def skewConj (U : unitary (Mat K)) :
    skewAdjoint.submodule ℝ (Mat K) ≃ₗ[ℝ] skewAdjoint.submodule ℝ (Mat K) where
  toFun A := ⟨star (U : Mat K)*(A : Mat K)*U, by
    change star (star (U : Mat K)*(A : Mat K)*U) = -_
    rw [star_mul,star_mul,star_star,A.property]
    simp [mul_assoc]⟩
  invFun A := ⟨(U : Mat K)*(A : Mat K)*star (U : Mat K), by
    change star ((U : Mat K)*(A : Mat K)*star (U : Mat K)) = -_
    rw [star_mul,star_mul,star_star,A.property]
    simp [mul_assoc]⟩
  left_inv A := by
    apply Subtype.ext
    change (U : Mat K)*(star (U : Mat K)*(A : Mat K)*U)*star (U : Mat K) = A
    simp only [mul_assoc, U.property.2, mul_one]
    rw [← mul_assoc,U.property.2,one_mul]
  right_inv A := by
    apply Subtype.ext
    change star (U : Mat K)*((U : Mat K)*(A : Mat K)*star (U : Mat K))*U = A
    simp only [mul_assoc,U.property.1,mul_one]
    rw [← mul_assoc,U.property.1,one_mul]
  map_add' A B := by apply Subtype.ext; simp [mul_add,add_mul]
  map_smul' c A := by apply Subtype.ext; simp

def gaugeFrame (U : unitary (Mat K)) (V : unitary (Mat R)) : unitary (Mat (K ⊕ R)) :=
  ⟨diag (U : Mat K) (V : Mat R),diag_unitary U.property V.property⟩

def gaugePoint (U : unitary (Mat K)) (V : unitary (Mat R)) : unitary (Alg K R) :=
  ⟨(1,(gaugeFrame U V : Mat (K ⊕ R)),-1), by
    constructor <;> apply Prod.ext
    · simp
    · exact Prod.ext (gaugeFrame U V).property.1 (by simp)
    · simp
    · exact Prod.ext (gaugeFrame U V).property.2 (by simp)⟩

lemma model_incidence_gauge (t : ℝ) (U : unitary (Mat K)) (V : unitary (Mat R)) :
    incidence model (t,(gaugePoint U V : Alg K R)) = 1 := by
  change diag 1 (-1) * diag (U : Mat K) (V : Mat R) * diag 1 (star (-1 : Mat R)) *
    star (diag (U : Mat K) (V : Mat R)) = 1
  simp only [diag_star,diag_mul,star_neg,star_one,one_mul,neg_mul,mul_one,mul_neg,neg_neg,
    U.property.2,V.property.2,diag_one]

def modelHorizontalEquiv (U : unitary (Mat K)) (V : unitary (Mat R)) :
    Horizontal K R ≃ₗ[ℝ] skewAdjoint.submodule ℝ (Mat (K ⊕ R)) :=
  ((skewConj U).prodCongr (LinearEquiv.refl ℝ _)) |>.trans
    ((KervaireFixedSpace.degreeDerivativeEquiv (K := K) (R := R) 1 one_ne_zero).trans
      (skewConj (star (gaugeFrame U V))))

lemma fderiv_model_gauge (t : ℝ) (U : unitary (Mat K)) (V : unitary (Mat R))
    (h : Horizontal K R) :
    fderiv ℝ (incidence model) (t,(gaugePoint U V : Alg K R))
      (0,(gaugePoint U V : Alg K R)*(direction h : Alg K R)) =
      (modelHorizontalEquiv U V h : Mat (K ⊕ R)) := by
  rw [fderiv_incidence contDiff_model, fderiv_model]
  change in11 (1*(h.1 : Mat K)) * diag (U : Mat K) (V : Mat R) * diag 1 (star (-1 : Mat R)) *
    star (diag (U : Mat K) (V : Mat R)) +
    diag 1 (-1) * (diag (U : Mat K) (V : Mat R)*off h.2.2) * diag 1 (star (-1 : Mat R)) *
    star (diag (U : Mat K) (V : Mat R)) +
    diag 1 (-1) * diag (U : Mat K) (V : Mat R) * in22 (star ((-1 : Mat R)*(h.2.1 : Mat R))) *
    star (diag (U : Mat K) (V : Mat R)) +
    diag 1 (-1) * diag (U : Mat K) (V : Mat R) * diag 1 (star (-1 : Mat R)) *
    star (diag (U : Mat K) (V : Mat R)*off h.2.2) = _
  have hb : star (h.2.1 : Mat R) = -(h.2.1 : Mat R) := h.2.1.property
  simp only [star_mul,star_neg,star_one,diag_star,off_skew,one_mul,neg_one_mul,hb,neg_neg]
  change _ = star (star (diag (U : Mat K) (V : Mat R))) *
    KervaireFixedSpace.derivativeMatrix 1 (skewConj U h.1) h.2.1 h.2.2 *
      star (diag (U : Mat K) (V : Mat R))
  rw [star_star,diag_star]
  have hi11 (A : Mat K) : in11 (R := R) A = fromBlocks A 0 0 0 := rfl
  have hi22 (B : Mat R) : in22 (K := K) B = fromBlocks 0 0 0 B := rfl
  simp only [hi11,hi22,diag,off,KervaireFixedSpace.derivativeMatrix,one_smul,
    skewConj,fromBlocks_multiply,fromBlocks_neg,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul,Matrix.mul_one]
  have hu : (U : Mat K)*(star (U : Mat K)*(h.1 : Mat K)) = h.1 := by
    rw [← mul_assoc,U.property.2,one_mul]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks,Matrix.mul_assoc,U.property.2,hu,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,two_smul]

end KervaireIncidenceCurrent

end

end OAI
end

-- OAI.GroupTheory.Kervaire.IncidenceDegree
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff

namespace KervaireIncidenceCurrent
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

/-- The ambient projection onto the skew-Hermitian tangent at the identity. -/
def skewPart {I : Type*} [Fintype I] [DecidableEq I] :
    Mat I →ₗ[ℝ] skewAdjoint.submodule ℝ (Mat I) where
  toFun A := ⟨(1/2 : ℝ) • (A-star A), by
    change star ((1/2 : ℝ) • (A-star A)) = -((1/2 : ℝ) • (A-star A))
    simp only [star_smul,star_sub,star_star,star_trivial]
    rw [← neg_sub A (star A),smul_neg]⟩
  map_add' A B := by
    apply Subtype.ext
    change (1/2 : ℝ) • ((A+B)-star (A+B)) =
      (1/2 : ℝ) • (A-star A)+(1/2 : ℝ) • (B-star B)
    rw [star_add]
    module
  map_smul' c A := by
    apply Subtype.ext
    change (1/2 : ℝ) • (c • A-star (c • A)) = c • ((1/2 : ℝ) • (A-star A))
    simp only [star_smul,star_trivial]
    module

@[simp] lemma skewPart_coe {I : Type*} [Fintype I] [DecidableEq I]
    (A : skewAdjoint.submodule ℝ (Mat I)) : skewPart (A : Mat I) = A := by
  apply Subtype.ext
  change (1/2 : ℝ) • ((A : Mat I)-star (A : Mat I)) = A
  rw [A.property]
  module

/-- A constant ambient form restricting to the determinant volume on the unitary tangent. -/
def tangentVolume {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : Basis J ℝ (skewAdjoint.submodule ℝ (Mat I))) : Mat I [⋀^J]→L[ℝ] ℝ where
  toAlternatingMap := b.det.compLinearMap skewPart
  cont := by
    change Continuous (fun v : J → Mat I ↦ b.det (fun j ↦ skewPart (v j)))
    simp only [Basis.det_apply]
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun v : J → Mat I ↦ (b.coord i) (skewPart (v j)))
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (skewPart.continuous_of_finiteDimensional.comp (continuous_apply j))

lemma tangentVolume_equiv_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    (b : Basis J ℝ (Horizontal K R))
    (c : Basis J ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))))
    (L : Horizontal K R ≃ₗ[ℝ] skewAdjoint.submodule ℝ (Mat (K ⊕ R))) :
    tangentVolume c (fun j ↦ (L (b j) : Mat (K ⊕ R))) ≠ 0 := by
  change c.det (fun j ↦ skewPart (L (b j) : Mat (K ⊕ R))) ≠ 0
  simp only [skewPart_coe]
  exact (c.isUnit_det (b.map L)).ne_zero

lemma model_jacobian_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    (b : Basis J ℝ (Horizontal K R))
    (c : Basis J ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))))
    (t : ℝ) (U : unitary (Mat K)) (V : unitary (Mat R)) :
    tangentVolume c (fun j ↦ fderiv ℝ (incidence model) (t,(gaugePoint U V : Alg K R))
      (0,(gaugePoint U V : Alg K R)*(direction (b j) : Alg K R))) ≠ 0 := by
  simp only [fderiv_model_gauge]
  exact tangentVolume_equiv_ne_zero b c (modelHorizontalEquiv U V)

/-- The only incidence fiber over the identity is the connected gauge orbit. -/
lemma model_fiber_blocks (X A : Mat K) (B : Matrix K R ℂ) (C : Matrix R K ℂ)
    (D T : Mat R) (hQ : fromBlocks A B C D ∈ unitary (Mat (K ⊕ R)))
    (heq : diag X (-1) * fromBlocks A B C D = fromBlocks A B C D * diag 1 T) :
    X = 1 ∧ B = 0 ∧ C = 0 ∧ T = -1 ∧ A ∈ unitary (Mat K) ∧ D ∈ unitary (Mat R) := by
  have hh : X*A = A ∧ X*B = B*T ∧ -C = C ∧ -D = D*T := by
    simpa [diag, fromBlocks_multiply] using heq
  have hC : C = 0 := by
    ext i j
    have hc := congrFun (congrFun hh.2.2.1 i) j
    change -C i j = C i j at hc
    change C i j = 0
    linear_combination -(1/2 : ℂ) * hc
  subst C
  have hu := Unitary.mem_iff.mp hQ
  have hu₁ : star A*A = 1 ∧ star A*B = 0 ∧ Bᴴ*A = 0 ∧ Bᴴ*B+star D*D = 1 := by
    simpa only [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← fromBlocks_one, fromBlocks_inj] using hu.1
  have hA' : A*star A = 1 := mul_eq_one_comm.mp hu₁.1
  have hB : B = 0 := by
    have h := congrArg (fun B : Matrix K R ℂ ↦ A * B) hu₁.2.1
    simpa only [← Matrix.mul_assoc, hA', Matrix.one_mul, Matrix.mul_zero] using h
  subst B
  have hD : star D*D = 1 := by simpa using hu₁.2.2.2
  have hT : T = -1 := by
    have h := congrArg (star D * ·) hh.2.2.2
    simpa only [mul_neg, ← Matrix.mul_assoc, hD, one_mul] using h.symm
  have hX : X = 1 := by
    have h := congrArg (· * star A) hh.1
    simpa only [Matrix.mul_assoc, hA', mul_one] using h
  exact ⟨hX,rfl,rfl,hT,⟨hu₁.1,hA'⟩,⟨hD,mul_eq_one_comm.mp hD⟩⟩

lemma model_fiber_iff (X : Mat K) (Q : unitary (Mat (K ⊕ R))) (T : unitary (Mat R)) :
    diag X (-1) * (Q : Mat (K ⊕ R)) = (Q : Mat (K ⊕ R)) * diag 1 (T : Mat R) ↔
      X = 1 ∧ (T : Mat R) = -1 ∧ ∃ (U : unitary (Mat K)) (V : unitary (Mat R)),
        (Q : Mat (K ⊕ R)) = diag (U : Mat K) (V : Mat R) := by
  constructor
  · intro h
    have hQ := Q.property
    rw [← fromBlocks_toBlocks (Q : Mat (K ⊕ R))] at h hQ
    obtain ⟨hX,hB,hC,hT,hA,hD⟩ := model_fiber_blocks _ _ _ _ _ _ hQ h
    refine ⟨hX,hT,⟨_,hA⟩,⟨_,hD⟩,?_⟩
    change (Q : Mat (K ⊕ R)) = diag (Q : Mat (K ⊕ R)).toBlocks₁₁ (Q : Mat (K ⊕ R)).toBlocks₂₂
    calc
      _ = fromBlocks (Q : Mat (K ⊕ R)).toBlocks₁₁ (Q : Mat (K ⊕ R)).toBlocks₁₂
          (Q : Mat (K ⊕ R)).toBlocks₂₁ (Q : Mat (K ⊕ R)).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
      _ = _ := by rw [hB,hC]; rfl
  · rintro ⟨rfl,hT,U,V,hQ⟩
    rw [hQ,hT,diag_mul,diag_mul]
    simp

end KervaireIncidenceCurrent

open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator

namespace KervaireUnitaryExponential
variable {A : Type*} [CStarAlgebra A]
local instance : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A

/-- A finite-spectrum unitary has a skew logarithm, including the cut point -1. -/
lemma exists_skew_log (u : unitary A) (hfin : (spectrum ℂ (u : A)).Finite) :
    ∃ a : A, star a = -a ∧ exp a = (u : A) := by
  let f : ℂ → ℂ := fun z ↦ (z.arg : ℂ) * I
  have hf : ContinuousOn f (spectrum ℂ (u : A)) := hfin.continuousOn f
  have hnorm : IsStarNormal (u : A) := inferInstance
  refine ⟨cfc f (u : A), ?_, ?_⟩
  · rw [← cfc_star, ← cfc_neg]
    apply cfc_congr
    intro z _
    simp [f, mul_neg]
  · rw [← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp' Complex.exp f (u : A)
      Complex.continuous_exp.continuousOn hf hnorm]
    conv_rhs => rw [← cfc_id' ℂ (u : A)]
    apply cfc_congr
    intro z hz
    have hn := spectrum.norm_eq_one_of_unitary u.property hz
    simpa only [f, hn, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

/-- A smooth ambient path from the identity to any finite-spectrum unitary. -/
lemma exists_smooth_path (u : unitary A) (hfin : (spectrum ℂ (u : A)).Finite) :
    ∃ p : ℝ → A, ContDiff ℝ ∞ p ∧ p 0 = 1 ∧ p 1 = (u : A) ∧
      ∀ t, p t ∈ unitary A := by
  obtain ⟨a, ha, hua⟩ := exists_skew_log u hfin
  let p : ℝ → A := fun t ↦ exp (t • a)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact (show AnalyticOnNhd ℝ (exp : A → A) Set.univ from
      fun x _ ↦ exp_analytic x).contDiff.comp (contDiff_id.smul contDiff_const)
  · simp [p]
  · simpa [p] using hua
  · intro t
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (t • a) = -(t • a)
    simp [ha]

lemma matrix_exists_smooth_path {I : Type*} [Fintype I] [DecidableEq I]
    (u : unitary (Matrix I I ℂ)) :
    ∃ p : ℝ → Matrix I I ℂ, ContDiff ℝ ∞ p ∧ p 0 = 1 ∧ p 1 = (u : Matrix I I ℂ) ∧
      ∀ t, p t ∈ unitary (Matrix I I ℂ) :=
  exists_smooth_path u (Matrix.finite_spectrum _)

end KervaireUnitaryExponential

namespace KervaireIncidenceCurrent
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  {J : Type*} [Fintype J] [DecidableEq J]

def jacobian (b : Basis J ℝ (Horizontal K R))
    (c : Basis J ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))))
    (f : ℝ × Mat K → Mat (K ⊕ R)) (t : ℝ) (p : Alg K R) : ℝ :=
  tangentVolume c (fun j ↦ fderiv ℝ (incidence f) (t,p) (0,p*(direction (b j) : Alg K R)))

lemma continuous_jacobian (b : Basis J ℝ (Horizontal K R))
    (c : Basis J ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))))
    {f : ℝ × Mat K → Mat (K ⊕ R)} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    Continuous (jacobian b c f t) := by
  apply (tangentVolume c).toContinuousMultilinearMap.cont.comp
  apply continuous_pi
  intro j
  exact (((contDiff_incidence hf).continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply
      (continuous_const.prodMk (continuous_id.mul continuous_const))

lemma model_fiber_gauge (t : ℝ) (p : unitary (Alg K R))
    (hp : incidence model (t,(p : Alg K R)) = 1) :
    ∃ (U : unitary (Mat K)) (V : unitary (Mat R)), p = gaugePoint U V := by
  let Q : unitary (Mat (K ⊕ R)) := ⟨p.val.2.1,(unitary_alg_parts p).2.1⟩
  let T : unitary (Mat R) := ⟨p.val.2.2,(unitary_alg_parts p).2.2⟩
  have hQ (D : Mat (K ⊕ R)) : star (Q : Mat (K ⊕ R))*((Q : Mat (K ⊕ R))*D) = D := by
    rw [← mul_assoc,Q.property.1,one_mul]
  have hdiag : diag (1 : Mat K) (star (T : Mat R))*diag 1 (T : Mat R) = 1 := by
    rw [diag_mul,one_mul,T.property.1,diag_one]
  have heq : diag p.val.1 (-1)*(Q : Mat (K ⊕ R)) = (Q : Mat (K ⊕ R))*diag 1 (T : Mat R) := by
    have hh := congrArg (fun M : Mat (K ⊕ R) ↦ M*(Q : Mat (K ⊕ R))*diag 1 (T : Mat R)) hp
    change diag p.val.1 (-1)*(Q : Mat (K ⊕ R))*diag 1 (star (T : Mat R))*star (Q : Mat (K ⊕ R)) *
      (Q : Mat (K ⊕ R))*diag 1 (T : Mat R) = _ at hh
    simpa only [mul_assoc,hQ,hdiag,mul_one,one_mul] using hh
  obtain ⟨hX,hT,U,V,hUV⟩ := (model_fiber_iff p.val.1 Q T).mp heq
  refine ⟨U,V,Subtype.ext ?_⟩
  exact Prod.ext hX (Prod.ext hUV hT)

/-- The determinant volume is normalized by the base point's horizontal frame. -/
def modelVolumeBasis (b : Basis J ℝ (Horizontal K R)) :
    Basis J ℝ (skewAdjoint.submodule ℝ (Mat (K ⊕ R))) :=
  b.map (modelHorizontalEquiv 1 1)

lemma model_jacobian_base (b : Basis J ℝ (Horizontal K R)) (t : ℝ) :
    jacobian b (modelVolumeBasis b) model t (gaugePoint (1 : unitary (Mat K)) (1 : unitary (Mat R)) : Alg K R) = 1 := by
  unfold jacobian
  simp only [fderiv_model_gauge]
  change (modelVolumeBasis b).det
    (fun j ↦ skewPart (modelHorizontalEquiv 1 1 (b j) : Mat (K ⊕ R))) = 1
  simp only [skewPart_coe]
  exact (modelVolumeBasis b).det_self

lemma model_jacobian_pos_gauge (b : Basis J ℝ (Horizontal K R)) (t : ℝ)
    (U : unitary (Mat K)) (V : unitary (Mat R)) :
    0 < jacobian b (modelVolumeBasis b) model t (gaugePoint U V : Alg K R) := by
  obtain ⟨u,hu,hu0,hu1,huU⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path U
  obtain ⟨v,hv,hv0,hv1,hvU⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path V
  let p : ℝ → Alg K R := fun s ↦ (1,diag (u s) (v s),-1)
  let j : ℝ → ℝ := fun s ↦ jacobian b (modelVolumeBasis b) model t (p s)
  have hp : Continuous p := by
    apply continuous_const.prodMk
    apply Continuous.prodMk _ continuous_const
    simp only [diag_eq_corner]
    exact ((in11 (K := K) (R := R)).continuous.comp hu.continuous).add
      ((in22 (K := K) (R := R)).continuous.comp hv.continuous)
  have hj : Continuous j := (continuous_jacobian b (modelVolumeBasis b) contDiff_model t).comp hp
  have hj0 : j 0 = 1 := by
    change jacobian b (modelVolumeBasis b) model t (1,diag (u 0) (v 0),-1) = 1
    rw [hu0,hv0]
    exact model_jacobian_base b t
  have hj1 : j 1 = jacobian b (modelVolumeBasis b) model t (gaugePoint U V : Alg K R) := by
    change jacobian _ _ _ _ (1,diag (u 1) (v 1),-1) = _
    rw [hu1,hv1]
    rfl
  have hne (s : ℝ) : j s ≠ 0 :=
    model_jacobian_ne_zero b (modelVolumeBasis b) t ⟨u s,huU s⟩ ⟨v s,hvU s⟩
  by_contra hn
  have hn' : j 1 ≤ 0 := by rw [hj1]; exact le_of_not_gt hn
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 from zero_le_one)
    hj.continuousOn (show (0 : ℝ) ∈ Set.Icc (j 1) (j 0) from ⟨hn',by rw [hj0]; norm_num⟩)
  exact hne s hs

lemma model_jacobian_pos_fiber (b : Basis J ℝ (Horizontal K R)) (t : ℝ)
    (p : unitary (Alg K R)) (hp : incidence model (t,(p : Alg K R)) = 1) :
    0 < jacobian b (modelVolumeBasis b) model t (p : Alg K R) := by
  obtain ⟨U,V,rfl⟩ := model_fiber_gauge t p hp
  exact model_jacobian_pos_gauge b t U V

end KervaireIncidenceCurrent

end

end OAI
end

-- OAI.GroupTheory.Kervaire.CurrentExistence
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace KervaireCurrentExistence

variable {S E : Type*} [TopologicalSpace S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {μ : Measure S} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The nonzero local degree forces a target point into the other endpoint's image.
All localization is justified by compactness, smooth bumps and positivity of Haar measure. -/
lemma mem_range_of_integral_invariant {f₀ f₁ : S → E} {j₀ j₁ : S → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hj₀ : Continuous j₀)
    (y : E) (hex : ∃ x, f₀ x = y) (hpos : ∀ x, f₀ x = y → 0 < j₀ x)
    (hinv : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ (f₀ x) * j₀ x ∂μ) = ∫ x, φ (f₁ x) * j₁ x ∂μ) :
    y ∈ Set.range f₁ := by
  by_contra hmiss
  let K : Set E := f₀ '' {x | j₀ x ≤ 0} ∪ Set.range f₁
  have hK : IsCompact K := by
    apply IsCompact.union
    · exact (isClosed_le hj₀ continuous_const).isCompact.image hf₀
    · exact isCompact_range hf₁
  have hyK : y ∉ K := by
    rintro (⟨x, hx, hxy⟩ | hy)
    · exact (not_le_of_gt (hpos x hxy)) hx
    · exact hmiss hy
  obtain ⟨φ, hφs, hφcomp, hφ, hφrange, hφy⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hK.isClosed.isOpen_compl.mem_nhds hyK)
  have hφzero (z : E) (hz : z ∈ K) : φ z = 0 := by
    by_contra hn
    exact hφs (subset_closure hn) hz
  have hnonneg (x : S) : 0 ≤ φ (f₀ x) * j₀ x := by
    by_cases hx : j₀ x ≤ 0
    · rw [hφzero _ (Or.inl ⟨x,hx,rfl⟩), zero_mul]
    · exact mul_nonneg (hφrange (mem_range_self _) |>.1) (le_of_not_ge hx)
  obtain ⟨x₀, hx₀⟩ := hex
  have hnonzero : φ (f₀ x₀) * j₀ x₀ ≠ 0 := by
    rw [hx₀, hφy, one_mul]
    exact (hpos x₀ hx₀).ne'
  have hgt : 0 < ∫ x, φ (f₀ x) * j₀ x ∂μ :=
    ((hφ.continuous.comp hf₀).mul hj₀).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hnonneg hnonzero
  have hz : (∫ x, φ (f₁ x) * j₁ x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change φ (f₁ x) * j₁ x = 0
      rw [hφzero _ (Or.inr (mem_range_self x)), zero_mul]
  rw [hinv φ hφ hφcomp, hz] at hgt
  exact lt_irrefl _ hgt

end KervaireCurrentExistence

namespace KervaireIncidenceCurrent
open MeasureTheory KervaireUnitaryHomotopy
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

def modelMap : UMap (Mat K) (Mat (K ⊕ R)) where
  toFun X := diag X (-1)
  smooth := by
    simp only [diag_eq_corner]
    exact (in11 (K := K) (R := R)).contDiff.add contDiff_const
  unitary X := diag_unitary X.property (by constructor <;> simp)

lemma exists_incidence_of_homotopic_basis
    {IK IR IZ : Type*} [Fintype IK] [Fintype IR] [Fintype IZ]
    (bK : Basis IK ℝ (skewAdjoint.submodule ℝ (Mat K)))
    (bR : Basis IR ℝ (skewAdjoint.submodule ℝ (Mat R)))
    (bZ : Basis IZ ℝ (Matrix R K ℂ))
    {n : ℕ} (e : (IK ⊕ IR ⊕ IZ) ≃ Fin (n+1))
    (hbK : (KervaireSkewTrace.pairing (I := K)).IsOrthoᵢ bK)
    (hbR : (KervaireSkewTrace.pairing (I := R)).IsOrthoᵢ bR)
    (F : UMap (Mat K) (Mat (K ⊕ R))) (hF : Homotopic modelMap F) :
    ∃ p : unitary (Alg K R), incidence (timeless F) (0,(p : Alg K R)) = 1 := by
  classical
  let : CompactSpace (unitary (Alg K R)) := KervaireCompactUnitary.compactSpace
  let : MeasurableSpace (unitary (Alg K R)) := borel _
  let : BorelSpace (unitary (Alg K R)) := ⟨rfl⟩
  let μ : Measure (unitary (Alg K R)) := (Measure.haar (G := unitary (Alg K R))).inv
  let b := (horizontalBasis bK bR bZ).reindex e
  let c := modelVolumeBasis b
  have hn := KervaireCurrentExistence.mem_range_of_integral_invariant (μ := μ)
    (f₀ := fun p : unitary (Alg K R) ↦ incidence model (0,(p : Alg K R)))
    (f₁ := fun p : unitary (Alg K R) ↦ incidence (timeless F) (0,(p : Alg K R)))
    (j₀ := fun p : unitary (Alg K R) ↦ jacobian b c model 0 (p : Alg K R))
    (j₁ := fun p : unitary (Alg K R) ↦ jacobian b c (timeless F) 0 (p : Alg K R))
    ((contDiff_incidence contDiff_model).continuous.comp (continuous_const.prodMk continuous_subtype_val))
    ((contDiff_incidence (contDiff_timeless F)).continuous.comp (continuous_const.prodMk continuous_subtype_val))
    ((continuous_jacobian b c contDiff_model 0).comp continuous_subtype_val)
    1 ⟨gaugePoint 1 1,model_incidence_gauge 0 1 1⟩
    (model_jacobian_pos_fiber b 0) ?_
  · exact hn
  · intro φ hφ _
    have hi := current_eq_of_homotopic (μ := μ) bK bR bZ e hbK hbR
      (fun y ↦ φ y • tangentVolume c) (hφ.smul contDiff_const) hF
    have hm : timeless (modelMap (K := K) (R := R)) = (model : ℝ × Mat K → Mat (K ⊕ R)) := rfl
    simpa only [current,ContinuousAlternatingMap.smul_apply,smul_eq_mul,hm,jacobian,b] using hi

lemma skew_finrank_pos [Nonempty K] :
    0 < Module.finrank ℝ (skewAdjoint.submodule ℝ (Mat K)) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  let a : skewAdjoint.submodule ℝ (Mat K) := ⟨Complex.I • (1 : Mat K),by
    change star (Complex.I • (1 : Mat K)) = -(Complex.I • (1 : Mat K))
    simp⟩
  refine ⟨a,?_⟩
  intro h
  have hz := congrArg (fun a : skewAdjoint.submodule ℝ (Mat K) ↦ (a : Mat K)) h
  have hi := congrFun (congrFun hz (Classical.arbitrary K)) (Classical.arbitrary K)
  simp [a] at hi

lemma exists_incidence_of_homotopic [Nonempty K]
    (F : UMap (Mat K) (Mat (K ⊕ R))) (hF : Homotopic modelMap F) :
    ∃ p : unitary (Alg K R), incidence (timeless F) (0,(p : Alg K R)) = 1 := by
  classical
  obtain ⟨bK,hbK⟩ := KervaireSkewTrace.exists_orthogonal_basis (I := K)
  obtain ⟨bR,hbR⟩ := KervaireSkewTrace.exists_orthogonal_basis (I := R)
  let bZ := Module.finBasis ℝ (Matrix R K ℂ)
  let J := Fin (Module.finrank ℝ (skewAdjoint.submodule ℝ (Mat K))) ⊕
    Fin (Module.finrank ℝ (skewAdjoint.submodule ℝ (Mat R))) ⊕ Fin (Module.finrank ℝ (Matrix R K ℂ))
  have hc : 0 < Fintype.card J := by
    simpa only [J,Fintype.card_sum,Fintype.card_fin] using
      lt_of_lt_of_le (skew_finrank_pos (K := K)) (Nat.le_add_right _ _)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e : J ≃ Fin (n+1) := (Fintype.equivFin J).trans (finCongr hn)
  exact exists_incidence_of_homotopic_basis bK bR bZ e hbK hbR F hF

end KervaireIncidenceCurrent

end

end OAI
end

-- OAI.GroupTheory.Kervaire.SignedIncidence
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace KervaireIncidenceCurrent

section
open KervaireUnitaryHomotopy
variable {K L : Type*} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

lemma contDiff_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat K} {g : E → Mat L} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ diag (f x) (g x)) := by
  simp only [diag_eq_corner]
  exact ((in11 (K := K) (R := L)).contDiff.comp hf).add
    ((in22 (K := K) (R := L)).contDiff.comp hg)

def swapBlocks : unitary (Mat (L ⊕ L)) :=
  ⟨Matrix.fromBlocks 0 1 1 0,by
    constructor <;>
      simp [star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one]⟩

lemma pair_cancel (Y : unitary (Mat L)) :
    diag (Y : Mat L) 1 * (swapBlocks (L := L) : Mat (L ⊕ L)) * diag 1 (star (Y : Mat L)) *
      star (swapBlocks (L := L) : Mat (L ⊕ L)) = 1 := by
  have hY : (Y : Mat L) * (Y : Mat L).conjTranspose = 1 := Y.property.2
  simp [swapBlocks,diag,star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one,hY]

def pairedMap (Y : UMap (Mat K) (Mat L)) : UMap (Mat K) (Mat (K ⊕ (L ⊕ L))) where
  toFun X := diag X (diag (Y X) (star (Y X)))
  smooth := contDiff_diag contDiff_id (contDiff_diag Y.smooth ((starL ℝ).contDiff.comp Y.smooth))
  unitary X := diag_unitary X.property (diag_unitary (Y.unitary X) (by
    simpa only [Unitary.star_mem_iff] using Y.unitary X))

def coreMap : UMap (Mat K) (Mat (K ⊕ (L ⊕ L))) where
  toFun X := diag X 1
  smooth := contDiff_diag contDiff_id contDiff_const
  unitary X := diag_unitary X.property (by simp)

lemma paired_elementary_core (Y : UMap (Mat K) (Mat L)) :
    Elementary (pairedMap Y) (coreMap (K := K) (L := L)) := by
  obtain ⟨p,hp,hp0,hp1,hpu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path
    (swapBlocks (L := L))
  refine ⟨fun q ↦ diag q.2 (diag (Y q.2) 1 * p q.1 * diag 1 (star (Y q.2)) * star (p q.1)),?_,?_,?_,?_⟩
  · exact contDiff_diag contDiff_snd (((contDiff_diag (Y.smooth.comp contDiff_snd) contDiff_const).mul
      (hp.comp contDiff_fst) |>.mul (contDiff_diag contDiff_const ((starL ℝ).contDiff.comp (Y.smooth.comp contDiff_snd)))).mul
      ((starL ℝ).contDiff.comp (hp.comp contDiff_fst)))
  · intro t X
    apply diag_unitary X.property
    apply (unitary _).mul_mem
    · apply (unitary _).mul_mem
      · exact (unitary _).mul_mem (diag_unitary (Y.unitary X) (by simp)) (hpu t)
      · exact diag_unitary (by simp) (by simpa only [Unitary.star_mem_iff] using Y.unitary X)
    · simpa only [Unitary.star_mem_iff] using hpu t
  · intro X
    simp only [hp0,mul_one,star_one,diag_mul,mul_one,one_mul]
    rfl
  · intro X
    dsimp only
    rw [hp1,pair_cancel ⟨Y X,Y.unitary X⟩]
    rfl

lemma core_elementary_model :
    Elementary (coreMap (K := K) (L := L)) (modelMap (K := K) (R := L ⊕ L)) := by
  obtain ⟨p,hp,hp0,hp1,hpu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path
    (-1 : unitary (Mat (L ⊕ L)))
  refine ⟨fun q ↦ diag q.2 (p q.1),contDiff_diag contDiff_snd (hp.comp contDiff_fst),?_,?_,?_⟩
  · intro t X
    exact diag_unitary X.property (hpu t)
  · intro X
    dsimp only
    rw [hp0]
    rfl
  · intro X
    dsimp only
    rw [hp1]
    rfl

def rightMulMap {I : Type*} [Fintype I] [DecidableEq I]
    (F : UMap (Mat K) (Mat I)) (P : unitary (Mat I)) : UMap (Mat K) (Mat I) where
  toFun X := F X * P
  smooth := F.smooth.mul contDiff_const
  unitary X := (unitary _).mul_mem (F.unitary X) P.property

lemma elementary_rightMul {I : Type*} [Fintype I] [DecidableEq I]
    (F : UMap (Mat K) (Mat I)) (P : unitary (Mat I)) : Elementary F (rightMulMap F P) := by
  obtain ⟨p,hp,hp0,hp1,hpu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path P
  refine ⟨fun q ↦ F q.2 * p q.1,(F.smooth.comp contDiff_snd).mul (hp.comp contDiff_fst),?_,?_,?_⟩
  · intro t X
    exact (unitary _).mul_mem (F.unitary X) (hpu t)
  · intro X
    simp [hp0]
  · intro X
    dsimp only
    rw [hp1]
    rfl

lemma model_homotopic_paired_mul (Y : UMap (Mat K) (Mat L))
    (P : unitary (Mat (K ⊕ (L ⊕ L)))) :
    Homotopic (modelMap (K := K) (R := L ⊕ L)) (rightMulMap (pairedMap Y) P) :=
  homotopic_trans (homotopic_symm (homotopic_of_elementary core_elementary_model))
    (homotopic_trans (homotopic_symm (homotopic_of_elementary (paired_elementary_core Y)))
      (homotopic_of_elementary (elementary_rightMul (pairedMap Y) P)))

end

section
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

def includeFirst : (K → ℂ) →ₗ[ℂ] ((K ⊕ R) → ℂ) where
  toFun v := Sum.elim v (fun _ ↦ 0)
  map_add' v w := by ext i; cases i <;> simp
  map_smul' c v := by ext i; cases i <;> simp

omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R] in
lemma includeFirst_injective : Function.Injective (includeFirst (K := K) (R := R)) := by
  intro v w h
  exact funext fun k ↦ congrFun h (Sum.inl k)

omit [DecidableEq R] in
lemma diag_mulVec_includeFirst (T : Mat R) (v : K → ℂ) :
    diag 1 T *ᵥ includeFirst v = includeFirst (R := R) v := by
  simp only [diag,includeFirst,LinearMap.coe_mk,AddHom.coe_mk,Matrix.fromBlocks_mulVec,
    Function.comp_def,Matrix.one_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
  congr 1
  exact Matrix.mulVec_zero _

lemma rank_of_incidence {f : ℝ × Mat K → Mat (K ⊕ R)} (t : ℝ)
    (p : unitary (Alg K R)) (hp : incidence f (t,(p : Alg K R)) = 1) :
    Fintype.card K ≤ Module.finrank ℂ
      (LinearMap.ker ((f (t,p.val.1)).mulVecLin - LinearMap.id)) := by
  let Q : unitary (Mat (K ⊕ R)) := ⟨p.val.2.1,(unitary_alg_parts p).2.1⟩
  let T : unitary (Mat R) := ⟨p.val.2.2,(unitary_alg_parts p).2.2⟩
  have hQ (D : Mat (K ⊕ R)) : star (Q : Mat (K ⊕ R))*((Q : Mat (K ⊕ R))*D) = D := by
    rw [← mul_assoc,Q.property.1,one_mul]
  have hdiag : diag (1 : Mat K) (star (T : Mat R))*diag 1 (T : Mat R) = 1 := by
    rw [diag_mul,one_mul,T.property.1,diag_one]
  have heq : f (t,p.val.1)*(Q : Mat (K ⊕ R)) = (Q : Mat (K ⊕ R))*diag 1 (T : Mat R) := by
    have hh := congrArg (fun M : Mat (K ⊕ R) ↦ M*(Q : Mat (K ⊕ R))*diag 1 (T : Mat R)) hp
    change f (t,p.val.1)*(Q : Mat (K ⊕ R))*diag 1 (star (T : Mat R))*star (Q : Mat (K ⊕ R)) *
      (Q : Mat (K ⊕ R))*diag 1 (T : Mat R) = _ at hh
    simpa only [mul_assoc,hQ,hdiag,mul_one,one_mul] using hh
  have hiQ : Function.Injective (Q.val.mulVecLin) := by
    intro v w h
    have hh := congrArg (fun v ↦ star Q.val *ᵥ v) h
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Q.property.1,Matrix.one_mulVec] using hh
  let L : (K → ℂ) →ₗ[ℂ] LinearMap.ker ((f (t,p.val.1)).mulVecLin - LinearMap.id) :=
    LinearMap.codRestrict _ (Q.val.mulVecLin.comp includeFirst) (by
      intro v
      change f (t,p.val.1) *ᵥ (Q.val *ᵥ includeFirst v) - Q.val *ᵥ includeFirst v = 0
      rw [Matrix.mulVec_mulVec,heq,← Matrix.mulVec_mulVec,diag_mulVec_includeFirst,sub_self])
  have hL : Function.Injective L := by
    intro v w h
    apply includeFirst_injective (R := R)
    apply hiQ
    exact congrArg Subtype.val h
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one] using LinearMap.finrank_le_finrank_of_injective hL

end

open KervaireUnitaryHomotopy
variable {K L : Type*} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
lemma exists_paired_fixed [Nonempty K] (Y : UMap (Mat K) (Mat L))
    (P : unitary (Mat (K ⊕ (L ⊕ L)))) :
    ∃ X : unitary (Mat K), Fintype.card K ≤ Module.finrank ℂ
      (LinearMap.ker ((((pairedMap Y) X * P)).mulVecLin - LinearMap.id)) := by
  obtain ⟨p,hp⟩ := exists_incidence_of_homotopic (rightMulMap (pairedMap Y) P)
    (model_homotopic_paired_mul Y P)
  refine ⟨⟨p.val.1,(unitary_alg_parts p).1⟩,?_⟩
  exact rank_of_incidence (f := timeless (rightMulMap (pairedMap Y) P)) 0 p hp
end KervaireIncidenceCurrent

namespace KervaireSignPairing

section
open Matrix
variable {I K : Type*} [Fintype I]

abbrev positive (s : I → ℤ) := {i // s i = 1}
abbrev negative (s : I → ℤ) := {i // s i ≠ 1}

lemma sign_count (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∑ i, s i = 1) : Fintype.card (positive s) = Fintype.card (negative s) + 1 := by
  classical
  have hp : (∑ i : positive s, s i) = (Fintype.card (positive s) : ℤ) := by
    simp only [show (fun i : positive s ↦ s i) = fun _ ↦ (1 : ℤ) from
      funext (fun i ↦ i.property),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hn : (∑ i : negative s, s i) = -(Fintype.card (negative s) : ℤ) := by
    simp only [show (fun i : negative s ↦ s i) = fun _ ↦ (-1 : ℤ) from
      funext (fun i ↦ (hs i).resolve_left i.property),Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_neg,mul_one]
  have hc := Fintype.sum_subtype_add_sum_subtype (fun i ↦ s i = 1) s
  rw [hp,hn,h] at hc
  omega

noncomputable def positiveEquiv (s : I → ℤ)
    (hc : Fintype.card (positive s) = Fintype.card (negative s) + 1) :
    Unit ⊕ negative s ≃ positive s := Fintype.equivOfCardEq (by
  simpa only [Fintype.card_sum,Fintype.card_unit] using (Nat.add_comm _ _).trans hc.symm)

noncomputable def signsEquiv (s : I → ℤ)
    (hc : Fintype.card (positive s) = Fintype.card (negative s) + 1) :
    (Unit ⊕ negative s) ⊕ negative s ≃ I :=
  (Equiv.sumCongr (positiveEquiv s hc) (Equiv.refl _)).trans (Equiv.sumCompl (fun i ↦ s i = 1))

lemma signsEquiv_pos (s : I → ℤ) (hc) (j : Unit ⊕ negative s) :
    s (signsEquiv s hc (.inl j)) = 1 := by
  change s ((positiveEquiv s hc) j) = 1
  exact ((positiveEquiv s hc) j).property
lemma signsEquiv_neg (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hc) (j : negative s) : s (signsEquiv s hc (.inr j)) = -1 := by
  exact (hs j).resolve_left j.property

noncomputable def coordinates (s : I → ℤ)
    (hc : Fintype.card (positive s) = Fintype.card (negative s) + 1) :
    K ⊕ ((K × negative s) ⊕ (K × negative s)) ≃ K × I :=
  (Equiv.sumAssoc K (K × negative s) (K × negative s)).symm.trans
    ((Equiv.sumCongr ((Equiv.sumCongr (Equiv.prodUnique K Unit).symm (Equiv.refl _)).trans
      (Equiv.prodSumDistrib K Unit (negative s)).symm) (Equiv.refl _)).trans
        ((Equiv.prodSumDistrib K (Unit ⊕ negative s) (negative s)).symm.trans
          (Equiv.prodCongr (Equiv.refl K) (signsEquiv s hc))))

end

open Matrix KervaireIncidenceCurrent KervaireUnitaryHomotopy
open scoped Matrix.Norms.L2Operator
variable {I K D : Type*} [Fintype I] [Fintype K] [Fintype D]
  [DecidableEq I] [DecidableEq K] [DecidableEq D]

def repeatMatrix (X : Mat K) : Mat (K × D) := blockDiagonal (fun _ ↦ X)

def repeatMap : UMap (Mat K) (Mat (K × D)) where
  toFun := repeatMatrix
  smooth := by
    let L : Mat K →ₗ[ℝ] Mat (K × D) :=
      { toFun := repeatMatrix
        map_add' := by intro X Y; exact blockDiagonal_add _ _
        map_smul' := by intro c X; exact blockDiagonal_smul c _ }
    exact L.toContinuousLinearMap.contDiff
  unitary X := by
    have h1 : (X : Mat K).conjTranspose * X = 1 := X.property.1
    have h2 : (X : Mat K) * (X : Mat K).conjTranspose = 1 := X.property.2
    constructor <;>
      simp only [repeatMatrix,star_eq_conjTranspose,blockDiagonal_conjTranspose,
        ← blockDiagonal_mul,h1,h2]
    all_goals exact blockDiagonal_one

def signedMatrix (s : I → ℤ) (X : Mat K) : Mat (K × I) :=
  blockDiagonal (fun i ↦ if s i = 1 then X else star X)

omit [Fintype K] [Fintype D] [DecidableEq I] [DecidableEq K] [DecidableEq D] in
lemma coordinates_inl (s : I → ℤ) (hc) (k : K) :
    coordinates s hc (.inl k) = (k,signsEquiv s hc (.inl (.inl ()))) := rfl
omit [Fintype K] [Fintype D] [DecidableEq I] [DecidableEq K] [DecidableEq D] in
lemma coordinates_middle (s : I → ℤ) (hc) (k : K) (j : negative s) :
    coordinates s hc (.inr (.inl (k,j))) = (k,signsEquiv s hc (.inl (.inr j))) := rfl
omit [Fintype K] [Fintype D] [DecidableEq I] [DecidableEq K] [DecidableEq D] in
lemma coordinates_last (s : I → ℤ) (hc) (k : K) (j : negative s) :
    coordinates s hc (.inr (.inr (k,j))) = (k,signsEquiv s hc (.inr j)) := rfl

omit [Fintype K] [DecidableEq K] in
lemma signedMatrix_coordinates (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hc : Fintype.card (positive s) = Fintype.card (negative s) + 1) (X : Mat K) :
    (signedMatrix s X).submatrix (coordinates s hc) (coordinates s hc) =
      diag X (diag (repeatMatrix (D := negative s) X) (star (repeatMatrix (D := negative s) X))) := by
  classical
  ext i j
  rcases i with i | ⟨i,i'⟩ | ⟨i,i'⟩ <;> rcases j with j | ⟨j,j'⟩ | ⟨j,j'⟩ <;>
    simp [Matrix.submatrix_apply,signedMatrix,coordinates_inl,coordinates_middle,coordinates_last,
      signsEquiv_pos,signsEquiv_neg s hs,KervaireIncidenceCurrent.diag,Matrix.fromBlocks,repeatMatrix,
      blockDiagonal_apply,star_eq_conjTranspose]

end KervaireSignPairing

end

end OAI
end

-- IdentitySystem.Basic
section
/-! Common definitions for a family of coupled incidence maps. -/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]

abbrev Inputs (K : ι → Type) := ∀ i, Mat (K i)
abbrev Target (K R : ι → Type) := ∀ i, Mat (K i ⊕ R i)
abbrev Frames (K R : ι → Type) := ∀ i, Alg (K i) (R i)
abbrev Tangents (K R : ι → Type) [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] :=
  ∀ i, Horizontal (K i) (R i)

def xs (p : Frames K R) : Inputs K := fun i => (p i).1

def inc (F : ℝ × Inputs K → Target K R) (q : ℝ × Frames K R) : Target K R :=
  fun i => F (q.1, xs q.2) i * (q.2 i).2.1 *
    diag 1 (star (q.2 i).2.2) * star (q.2 i).2.1

def modelF (q : ℝ × Inputs K) : Target K R := fun i => diag (q.2 i) (-1)

def dirs (h : Tangents K R) : skewAdjoint.submodule ℝ (Frames K R) :=
  ⟨fun i => (direction (h i)).val, funext fun i => (direction (h i)).property⟩

def frameAt (p : unitary (Frames K R)) (i : ι) : unitary (Alg (K i) (R i)) :=
  ⟨p.val i, congrFun p.property.1 i, congrFun p.property.2 i⟩

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Path
section
/-!
For a coupled family of smooth unitary-valued maps, construct a single homotopy
from the product model to the required block maps, all with the same input X.
-/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


def familyX (p : unitary (Frames K R)) : unitary (Inputs K) :=
  ⟨xs p.val, funext (fun i => (unitary_alg_parts (frameAt p i)).1.1),
    funext (fun i => (unitary_alg_parts (frameAt p i)).1.2)⟩

omit [Fintype ι] in
lemma eval_unitary (X : unitary (Inputs K)) (i : ι) : X.val i ∈ unitary (Mat (K i)) :=
  ⟨congrFun X.property.1 i, congrFun X.property.2 i⟩

omit [Fintype ι] in
lemma inc_unitary {F : ℝ × Inputs K → Target K R}
    (hu : ∀ t (X : unitary (Inputs K)), F (t,X.val) ∈ unitary (Target K R))
    (t : ℝ) (p : unitary (Frames K R)) : inc F (t,p.val) ∈ unitary (Target K R) := by
  have hh (i : ι) : inc F (t,p.val) i ∈ unitary (Mat (K i ⊕ R i)) := by
    have h := hu t (familyX p)
    exact incidence_unitary (f := fun _ => F (t, xs p.val) i)
      (fun _ _ => ⟨congrFun h.1 i, congrFun h.2 i⟩) t (frameAt p i)
  exact ⟨funext (fun i => (hh i).1), funext (fun i => (hh i).2)⟩

/-- Only this local lemma needs to know the actual shape of the paired blocks.
The argument of U is the full tuple, even though we are proving one row. -/
lemma row_path (j : ι) {D : Type} [Fintype D] [DecidableEq D]
    (U : UMap (Inputs K) (Mat D)) (Y : unitary (Mat (K j ⊕ (D ⊕ D)))) :
    ∃ H : ℝ × Inputs K → Mat (K j ⊕ (D ⊕ D)), ContDiff ℝ ∞ H ∧
      (∀ t (X : unitary (Inputs K)), H (t,X.val) ∈ unitary _) ∧
      (∀ X : unitary (Inputs K), H (0,X.val) = diag (X.val j) (-1)) ∧
      (∀ X : unitary (Inputs K), H (1,X.val) =
        diag (X.val j) (diag (U X.val) (star (U X.val))) * Y.val) := by
  obtain ⟨a,ha,ha0,ha1,hau⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path
    (swapBlocks (L := D))
  obtain ⟨b,hb,hb0,hb1,hbu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path
    (-1 : unitary (Mat (D ⊕ D)))
  obtain ⟨c,hc,hc0,hc1,hcu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path Y
  refine ⟨fun q => diag (q.2 j)
    (diag (U q.2) 1 * a (1-q.1) * diag 1 (star (U q.2)) * star (a (1-q.1)) *
      b (1-q.1)) * c q.1, ?_, ?_, ?_, ?_⟩
  · have hx : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => q.2 j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Mat (K i)) j).contDiff.comp contDiff_snd
    have ht : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => 1 - q.1) :=
      contDiff_const.sub contDiff_fst
    have hU : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => U q.2) := U.smooth.comp contDiff_snd
    refine (contDiff_diag hx ?_).mul (hc.comp contDiff_fst)
    exact ((((contDiff_diag hU contDiff_const).mul (ha.comp ht)).mul
      (contDiff_diag contDiff_const ((starL ℝ).contDiff.comp hU))).mul
        ((starL ℝ).contDiff.comp (ha.comp ht))).mul (hb.comp ht)
  · intro t X
    refine (unitary _).mul_mem (diag_unitary (eval_unitary X j) ?_) (hcu t)
    refine (unitary _).mul_mem ?_ (hbu _)
    refine (unitary _).mul_mem ?_ (Unitary.star_mem_iff.mpr (hau _))
    exact (unitary _).mul_mem
      ((unitary _).mul_mem (diag_unitary (U.unitary X) (by simp)) (hau _))
      (diag_unitary (by simp) (Unitary.star_mem_iff.mpr (U.unitary X)))
  · intro X
    dsimp only
    rw [sub_zero, ha1, pair_cancel ⟨U X.val,U.unitary X⟩, hb1, hc0, one_mul, mul_one]
    rfl
  · intro X
    dsimp only
    rw [sub_self, ha0, hb0, hc1, star_one, mul_one, mul_one, mul_one,
      diag_mul, mul_one, one_mul]

abbrev PairSize (L : ι → Type) (i : ι) := L i ⊕ L i

/-- A single time parameter and a common input for all rows. -/
theorem coupled_path (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (K i ⊕ PairSize L i))) :
    ∃ F : ℝ × Inputs K → Target K (PairSize L), ContDiff ℝ ∞ F ∧
      (∀ t (X : unitary (Inputs K)), F (t,X.val) ∈ unitary _) ∧
      (∀ X : unitary (Inputs K), F (0,X.val) = modelF (0,X.val)) ∧
      (∀ (X : unitary (Inputs K)) (j : ι), F (1,X.val) j =
        diag (X.val j) (diag (U j X.val) (star (U j X.val))) * (Y j).val) := by
  choose H hs hu h0 h1 using (fun j => row_path j (U j) (Y j))
  refine ⟨fun q i => H i q, contDiff_pi.mpr hs, ?_, ?_, ?_⟩
  · intro t X
    exact ⟨funext (fun i => (hu i t X).1), funext (fun i => (hu i t X).2)⟩
  · intro X
    exact funext (fun i => h0 i X)
  · intro X j
    exact h1 j X

/-- The incidence principle needed for the fixed-space problem.
It makes no independence assumption on the components of F. -/
def HitsIdentity (K R : ι → Type)
    [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] : Prop :=
  ∀ F : ℝ × Inputs K → Target K R, ContDiff ℝ ∞ F →
    (∀ t (X : unitary (Inputs K)), F (t,X.val) ∈ unitary _) →
    (∀ X : unitary (Inputs K), F (0,X.val) = modelF (0,X.val)) →
    ∃ p : unitary (Frames K R), inc F (1,p.val) = 1

/-- Recover all row bounds from the *same* preimage of the product identity. -/
theorem fixed_of_incidence (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (K i ⊕ PairSize L i))) (hhit : HitsIdentity K (PairSize L)) :
    ∃ X : unitary (Inputs K), ∀ j, Fintype.card (K j) ≤ Module.finrank ℂ
      (LinearMap.ker ((diag (X.val j) (diag (U j X.val) (star (U j X.val))) *
        (Y j).val).mulVecLin - LinearMap.id)) := by
  obtain ⟨F,hs,hu,h0,h1⟩ := coupled_path U Y
  obtain ⟨p,hp⟩ := hhit F hs hu h0
  refine ⟨familyX p, ?_⟩
  intro j
  rw [← h1 (familyX p) j]
  exact rank_of_incidence (f := fun _ => F (1,xs p.val) j) 1 (frameAt p j) (congrFun hp j)

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Blocks
section
/-! Block sums with repetitions and empty index types, allowing genuine coupling. -/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open Matrix

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Every occurrence selects a row, with multiplicity allowed. -/
def blocksLinear (K : ι → Type) (row : A → ι) :
    Inputs K →ₗ[ℝ] Mat (Σ a, K (row a)) where
  toFun X := blockDiagonal' (fun a => X (row a))
  map_add' X Z := blockDiagonal'_add (fun a => X (row a)) (fun a => Z (row a))
  map_smul' c X := blockDiagonal'_smul c (fun a => X (row a))

def repeatBlocks (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (row : A → ι) : UMap (Inputs K) (Mat (Σ a, K (row a))) where
  toFun := blocksLinear K row
  smooth := (blocksLinear K row).toContinuousLinearMap.contDiff
  unitary X := by
    have h₁ : (fun a => star (X.val (row a)) * X.val (row a)) =
        (1 : ∀ a, Mat (K (row a))) := funext (fun a => (eval_unitary X (row a)).1)
    have h₂ : (fun a => X.val (row a) * star (X.val (row a))) =
        (1 : ∀ a, Mat (K (row a))) := funext (fun a => (eval_unitary X (row a)).2)
    change blockDiagonal' (fun a => X.val (row a)) ∈ unitary _
    constructor
    · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      exact (congrArg blockDiagonal' h₁).trans blockDiagonal'_one
    · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      exact (congrArg blockDiagonal' h₂).trans blockDiagonal'_one

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Bracket
section
/-! Brackets for a product incidence map with shared input variables.

The coupled factor sees only the input projection. The frame factor is
coordinatewise, so its derivative can be computed by the one-block lemma.
-/


noncomputable section

open OAI OAI.KervaireIncidenceCurrent
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]

private def inputProj : (ℝ × Frames K R) →L[ℝ] (ℝ × Inputs K) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.fst ℝ (Mat (K i)) (Mat (K i ⊕ R i) × Mat (R i))).comp
        (ContinuousLinearMap.proj (φ := fun j => Alg (K j) (R j)) i))

private def frameProj (i : ι) :
    (ℝ × Frames K R) →L[ℝ] (ℝ × Alg (K i) (R i)) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.proj (φ := fun j => Alg (K j) (R j)) i)

private def frameFactor (q : ℝ × Frames K R) : Target K R :=
  fun i => incidence (fun _ => 1) (q.1, q.2 i)

omit [Fintype ι] in
private lemma inc_factorization (F : ℝ × Inputs K → Target K R) :
    inc F = (F ∘ inputProj) * frameFactor := by
  funext q i
  change _ = F (q.1, xs q.2) i * incidence (fun _ => 1) (q.1, q.2 i)
  simp only [inc, incidence, one_mul, mul_assoc]

private lemma contDiff_frameFactor :
    ContDiff ℝ ∞ (frameFactor (K := K) (R := R)) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_incidence (K := K i) (R := R i) (f := fun _ => 1) contDiff_const).comp
    (frameProj (K := K) (R := R) i).contDiff

theorem contDiff_inc {F : ℝ × Inputs K → Target K R} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (inc F) := by
  rw [inc_factorization]
  have hi := hF.comp (inputProj (K := K) (R := R)).contDiff
  have hg := contDiff_frameFactor (K := K) (R := R)
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_pi.mp hi i).mul (contDiff_pi.mp hg i)

/-- The pointwise effective bracket accounts for the diagonal part of the frame
commutator, including when every output depends on every input. -/
def bracketAt (p : unitary (Frames K R)) (h g : Tangents K R) : Tangents K R :=
  fun i => effectiveBracket
    ⟨(frameAt p i).val.2.2, (unitary_alg_parts (frameAt p i)).2.2⟩ (h i) (g i)

private lemma fderiv_product_eq {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing S] [NormedAlgebra ℝ S] {f g : E → S} {x v w : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h₁ : fderiv ℝ f x v = fderiv ℝ f x w) (h₂ : fderiv ℝ g x v = fderiv ℝ g x w) :
    fderiv ℝ (f * g) x v = fderiv ℝ (f * g) x w := by
  rw [fderiv_mul' hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, h₁, h₂]

theorem fderiv_dirs_bracket {F : ℝ × Inputs K → Target K R} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (p : unitary (Frames K R)) (h g : Tangents K R) :
    fderiv ℝ (inc F) (t, p.val)
      (0, p.val * ((dirs h).val * (dirs g).val - (dirs g).val * (dirs h).val)) =
    fderiv ℝ (inc F) (t, p.val) (0, p.val * (dirs (bracketAt p h g)).val) := by
  let x := (t, p.val)
  let v : ℝ × Frames K R :=
    (0, p.val * ((dirs h).val * (dirs g).val - (dirs g).val * (dirs h).val))
  let w : ℝ × Frames K R := (0, p.val * (dirs (bracketAt p h g)).val)
  have hx : inputProj v = inputProj w := by
    refine Prod.ext rfl (funext fun i => ?_)
    rfl
  have hFrame : DifferentiableAt ℝ frameFactor x :=
    contDiff_frameFactor.differentiable (by simp) x
  have hF' := hF.differentiable (by simp) (inputProj x)
  rw [inc_factorization]
  apply fderiv_product_eq (hF'.comp x inputProj.differentiableAt) hFrame
  · rw [fderiv_comp x hF' inputProj.differentiableAt, inputProj.fderiv]
    exact congrArg (fderiv ℝ F (inputProj x)) hx
  · funext i
    have h₁ := contDiff_incidence (K := K i) (R := R i) (f := fun _ => 1) contDiff_const
    let L := frameProj (K := K) (R := R) i
    have h₂ := (h₁.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    have e := (hasFDerivAt_pi'.mp hFrame.hasFDerivAt i).unique h₂
    change (ContinuousLinearMap.proj i |>.comp (fderiv ℝ frameFactor x)) v =
      (ContinuousLinearMap.proj i |>.comp (fderiv ℝ frameFactor x)) w
    rw [e]
    exact fderiv_direction_bracket (f := fun _ => 1) contDiff_const t
      (frameAt p i) (h i) (g i)

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Basis
section
/-! A product frame adapted to the bracket in each incidence factor. -/


noncomputable section
open OAI OAI.KervaireIncidenceCurrent Module
open scoped Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] [Nonempty ι]
  (K R : ι → Type) [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, Nonempty (K i)]

/-- Frame vectors in distinct factors have zero bracket. In the same factor
the two structure coefficients vanish by orthogonality of the local basis. -/
theorem exists_frame_basis :
    ∃ (n : ℕ) (b : Basis (Fin (n+1)) ℝ (Tangents K R)),
      ∀ (T : ∀ i, unitary (Mat (R i))) (i j : Fin (n+1)),
        let v : Tangents K R := fun k => effectiveBracket (T k) (b i k) (b j k)
        b.repr v i = 0 ∧ b.repr v j = 0 := by
  classical
  let J := fun i =>
    Fin (finrank ℝ (skewAdjoint.submodule ℝ (Mat (K i)))) ⊕
    Fin (finrank ℝ (skewAdjoint.submodule ℝ (Mat (R i)))) ⊕
    Fin (finrank ℝ (Matrix (R i) (K i) ℂ))
  have local_frame (i : ι) :
      ∃ c : Basis (J i) ℝ (Horizontal (K i) (R i)),
        ∀ (T : unitary (Mat (R i))) (a b : J i),
          c.repr (effectiveBracket T (c a) (c b)) a = 0 ∧
          c.repr (effectiveBracket T (c a) (c b)) b = 0 := by
    obtain ⟨bK, hK⟩ := KervaireSkewTrace.exists_orthogonal_basis (I := K i)
    obtain ⟨bR, hR⟩ := KervaireSkewTrace.exists_orthogonal_basis (I := R i)
    let bZ := finBasis ℝ (Matrix (R i) (K i) ℂ)
    exact ⟨horizontalBasis bK bR bZ, fun T a b =>
      ⟨effectiveBracket_repr_left bK bR bZ hK hR T a b,
       effectiveBracket_repr_right bK bR bZ hK hR T a b⟩⟩
  choose c hc using local_frame
  have product_frame (T : ∀ i, unitary (Mat (R i))) (i j : Σ k, J k) :
      let v : Tangents K R := fun k => effectiveBracket (T k) (Pi.basis c i k) (Pi.basis c j k)
      (Pi.basis c).repr v i = 0 ∧ (Pi.basis c).repr v j = 0 := by
    rcases i with ⟨k, a⟩
    rcases j with ⟨l, b⟩
    by_cases h : k = l
    · subst l
      simpa only [Pi.basis_repr, Pi.basis_apply, Pi.single_eq_same] using hc k (T k) a b
    · have h₁ (x : Horizontal (K k) (R k)) : effectiveBracket (T k) x 0 = 0 := by
        simp [effectiveBracket]
      have h₂ (x : Horizontal (K l) (R l)) : effectiveBracket (T l) 0 x = 0 := by
        simp [effectiveBracket]
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), h₁, h₂]
  let k := Classical.arbitrary ι
  have hp : 0 < Fintype.card (Σ i, J i) :=
    Fintype.card_pos_iff.mpr ⟨⟨k, Sum.inl ⟨0, skew_finrank_pos (K := K k)⟩⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let e : (Σ i, J i) ≃ Fin (n+1) := (Fintype.equivFin _).trans (finCongr hn)
  refine ⟨n, (Pi.basis c).reindex e, ?_⟩
  intro T i j
  simpa only [Basis.repr_reindex_apply, Basis.reindex_apply] using
    product_frame T (e.symm i) (e.symm j)

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Endpoint
section
/-!
# Simultaneous fixed spaces: the initial endpoint

The horizontal Jacobian of the product model is strictly positive on the
fiber of the identity.  We choose the volume form by transporting one
arbitrary horizontal basis to the identity gauge.  No choice of coordinates
on a Grassmannian, and no ordering of the rows, is needed.
-/


noncomputable section
namespace IdentitySystem.Fixed
open OAI OAI.KervaireIncidenceCurrent
open Module Matrix ContinuousAlternatingMap

open scoped ContDiff Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

abbrev Sk (K R : ι → Type) [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] :=
  ∀ j, skewAdjoint.submodule ℝ (Mat (K j ⊕ R j))

def gauge (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    Frames K R := fun j ↦ (gaugePoint (U j) (V j)).val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [Fintype ι] in
lemma gauge_mem (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    gauge U V ∈ unitary (Frames K R) := by
  constructor
  · exact funext fun j ↦ (gaugePoint (U j) (V j)).property.1
  · exact funext fun j ↦ (gaugePoint (U j) (V j)).property.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma initial_smooth :
    ContDiff ℝ ∞ (inc (modelF (K := K) (R := R))) := by
  apply contDiff_inc
  apply contDiff_pi.mpr
  intro j
  have hj : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => q.2 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Mat (K i)) j).contDiff.comp contDiff_snd
  exact contDiff_diag (K := K j) (L := R j) hj contDiff_const

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [Fintype ι] in
lemma initial_gauge (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    inc modelF (0, gauge U V) = 1 :=
  funext fun j ↦ model_incidence_gauge 0 (U j) (V j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [Fintype ι] in
lemma initial_fiber (p : unitary (Frames K R)) (hp : inc modelF (0, p.val) = 1) :
    ∃ (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))),
      p.val = gauge U V := by
  choose U V h using fun j ↦ model_fiber_gauge 0 (frameAt p j) (congrFun hp j)
  exact ⟨U, V, funext fun j ↦ congrArg Subtype.val (h j)⟩

def modelEquiv (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    Tangents K R ≃ₗ[ℝ] Sk K R :=
  LinearEquiv.piCongrRight fun j ↦ modelHorizontalEquiv (U j) (V j)

def productSkewPart : Target K R →ₗ[ℝ] Sk K R :=
  LinearMap.piMap fun j ↦ skewPart (I := K j ⊕ R j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma initial_derivative (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j)))
    (h : Tangents K R) :
    productSkewPart (fderiv ℝ (inc modelF) (0,gauge U V) (0,gauge U V * (dirs h).val)) =
      modelEquiv U V h := by
  funext j
  let L : (ℝ × Frames K R) →L[ℝ] (ℝ × Alg (K j) (R j)) :=
    (ContinuousLinearMap.fst ℝ ℝ (Frames K R)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i ↦ Alg (K i) (R i)) j).comp
        (ContinuousLinearMap.snd ℝ ℝ (Frames K R)))
  let x := ((0 : ℝ),gauge U V)
  let v := ((0 : ℝ),gauge U V * (dirs h).val)
  have h₁ := fderiv_apply (initial_smooth.differentiable (by simp) x) j
  have h₂ := (((contDiff_incidence contDiff_model).differentiable (by simp)
    (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hd : (fderiv ℝ (inc modelF) x v) j =
      fderiv ℝ (incidence model) (L x) (L v) := by
    change ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i ↦ Mat (K i ⊕ R i)) j).comp (fderiv ℝ (inc modelF) x)) v = _
    rw [← h₁]
    change fderiv ℝ (incidence model ∘ L) x v = _
    rw [h₂]
    rfl
  change skewPart ((fderiv ℝ (inc modelF) x v) j) = modelHorizontalEquiv (U j) (V j) (h j)
  rw [hd]
  exact (congrArg (skewPart (I := K j ⊕ R j))
    (fderiv_model_gauge 0 (U j) (V j) (h j))).trans (skewPart_coe _)

variable {n : ℕ}

/-- The basis determines the orientation of the target at the identity. -/
def productVolume (b : Basis (Fin n) ℝ (Tangents K R)) :
    Target K R [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := (b.map (modelEquiv 1 1)).det.compLinearMap productSkewPart
  cont := by
    let c := b.map (modelEquiv 1 1)
    change Continuous (fun v : Fin n → Target K R ↦
      c.det (fun j ↦ productSkewPart (v j)))
    simp only [Basis.det_apply]
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun v : Fin n → Target K R ↦ (c.coord i) (productSkewPart (v j)))
    exact (c.coord i).continuous_of_finiteDimensional.comp
      (productSkewPart.continuous_of_finiteDimensional.comp (continuous_apply j))

def initialJacobian (b : Basis (Fin n) ℝ (Tangents K R)) (p : Frames K R) : ℝ :=
  productVolume b (fun i ↦ fderiv ℝ (inc modelF) (0,p) (0,p*(dirs (b i)).val))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma continuous_initialJacobian (b : Basis (Fin n) ℝ (Tangents K R)) :
    Continuous (initialJacobian b) := by
  apply (productVolume b).toContinuousMultilinearMap.cont.comp
  apply continuous_pi
  intro i
  exact ((initial_smooth.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply
      (continuous_const.prodMk (continuous_id.mul continuous_const))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma initialJacobian_gauge (b : Basis (Fin n) ℝ (Tangents K R))
    (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    initialJacobian b (gauge U V) =
      (b.map (modelEquiv 1 1)).det (fun i ↦ modelEquiv U V (b i)) := by
  change (b.map (modelEquiv 1 1)).det (fun i ↦ productSkewPart
    (fderiv ℝ (inc modelF) (0,gauge U V) (0,gauge U V * (dirs (b i)).val))) = _
  simp only [initial_derivative]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma initialJacobian_base (b : Basis (Fin n) ℝ (Tangents K R)) :
    initialJacobian b (gauge 1 1) = 1 := by
  rw [initialJacobian_gauge]
  exact (b.map (modelEquiv 1 1)).det_self

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma initialJacobian_ne_zero (b : Basis (Fin n) ℝ (Tangents K R))
    (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    initialJacobian b (gauge U V) ≠ 0 := by
  rw [initialJacobian_gauge]
  exact ((b.map (modelEquiv 1 1)).isUnit_det (b.map (modelEquiv U V))).ne_zero

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Continuation is only along the model fiber, whose gauges can be joined
by simultaneous paths of unitary matrices. -/
lemma initialJacobian_pos_gauge (b : Basis (Fin n) ℝ (Tangents K R))
    (U : ∀ j, unitary (Mat (K j))) (V : ∀ j, unitary (Mat (R j))) :
    0 < initialJacobian b (gauge U V) := by
  choose u hu using fun j ↦ KervaireUnitaryExponential.matrix_exists_smooth_path (U j)
  choose v hv using fun j ↦ KervaireUnitaryExponential.matrix_exists_smooth_path (V j)
  let A (t : ℝ) (j : ι) : unitary (Mat (K j)) := ⟨u j t, (hu j).2.2.2 t⟩
  let B (t : ℝ) (j : ι) : unitary (Mat (R j)) := ⟨v j t, (hv j).2.2.2 t⟩
  let p : ℝ → Frames K R := fun t ↦ gauge (A t) (B t)
  have hc : Continuous p := by
    apply continuous_pi
    intro j
    change Continuous (fun t ↦ ((1 : Mat (K j)),diag (u j t) (v j t),(-1 : Mat (R j))))
    apply continuous_const.prodMk
    apply Continuous.prodMk _ continuous_const
    simp only [diag_eq_corner]
    exact ((in11 (K := K j) (R := R j)).continuous.comp (hu j).1.continuous).add
      ((in22 (K := K j) (R := R j)).continuous.comp (hv j).1.continuous)
  have ha₀ : A 0 = 1 := funext fun j ↦ Subtype.ext (hu j).2.1
  have hb₀ : B 0 = 1 := funext fun j ↦ Subtype.ext (hv j).2.1
  have ha₁ : A 1 = U := funext fun j ↦ Subtype.ext (hu j).2.2.1
  have hb₁ : B 1 = V := funext fun j ↦ Subtype.ext (hv j).2.2.1
  let g (t : ℝ) := initialJacobian b (p t)
  have hg : Continuous g := (continuous_initialJacobian b).comp hc
  have hg₀ : g 0 = 1 := by
    change initialJacobian b (gauge (A 0) (B 0)) = 1
    rw [ha₀,hb₀,initialJacobian_base]
  have hg₁ : g 1 = initialJacobian b (gauge U V) := by
    change initialJacobian b (gauge (A 1) (B 1)) = _
    rw [ha₁,hb₁]
  by_contra hn
  have hle : g 1 ≤ 0 := by rw [hg₁]; exact le_of_not_gt hn
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 from zero_le_one)
    hg.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hle,by rw [hg₀]; norm_num⟩)
  exact initialJacobian_ne_zero b (A s) (B s) hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [Fintype ι] in
theorem product_model_point :
    ∃ p : unitary (Frames K R), inc modelF (0,p.val) = 1 :=
  ⟨⟨gauge 1 1, gauge_mem 1 1⟩,initial_gauge 1 1⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem product_model_positive (b : Basis (Fin n) ℝ (Tangents K R)) :
    ∃ form : Target K R [⋀^Fin n]→L[ℝ] ℝ, ∀ p : unitary (Frames K R),
      inc modelF (0,p.val) = 1 →
      0 < form (fun i ↦ fderiv ℝ (inc modelF) (0,p.val) (0,p.val * (dirs (b i)).val)) := by
  refine ⟨productVolume b, ?_⟩
  intro p hp
  obtain ⟨U,V,hp'⟩ := initial_fiber p hp
  change 0 < initialJacobian b p.val
  rw [hp']
  exact initialJacobian_pos_gauge b U V

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Product
section
/-!
Product incidence. The bracket condition and the orientation of the initial
fiber are independent ingredients of the same Haar integral argument.
-/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open MeasureTheory Module ContinuousAlternatingMap


/-- Assemble the tangent vectors without reindexing any of the matrix algebras. -/
def horizontal (p : Frames K R) : Tangents K R →ₗ[ℝ] (ℝ × Frames K R) where
  toFun h := (0, p * (dirs h).val)
  map_add' h g := by
    refine Prod.ext (zero_add 0).symm (funext fun j => ?_)
    exact congrArg Prod.snd ((horizontalInput (p j)).map_add (h j) (g j))
  map_smul' c h := by
    refine Prod.ext (show (0 : ℝ) = c • (0 : ℝ) from (smul_zero c).symm) (funext fun j => ?_)
    exact congrArg Prod.snd ((horizontalInput (p j)).map_smul c (h j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The target skew space embeds in the direct product of its skew spaces.
The model differential identifies the latter with the horizontal space. -/
lemma target_dimension {n : ℕ} (b : Basis (Fin n) ℝ (Tangents K R)) :
    Module.finrank ℝ (skewAdjoint.submodule ℝ (Target K R)) ≤ n := by
  let f : skewAdjoint.submodule ℝ (Target K R) →ₗ[ℝ] Sk K R :=
    { toFun := fun x j => ⟨x.val j, congrFun x.property j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  have hh := (modelEquiv (K := K) (R := R) 1 1).finrank_eq
  rw [← hh, finrank_eq_card_basis b, Fintype.card_fin] at hd
  exact hd

variable {n : ℕ}

def GoodFrame (b : Basis (Fin n) ℝ (Tangents K R)) : Prop :=
  ∀ (T : ∀ i, unitary (Mat (R i))) (i j : Fin n),
    let v : Tangents K R := fun k => effectiveBracket (T k) (b i k) (b j k)
    b.repr v i = 0 ∧ b.repr v j = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The coefficient of each of the two removed directions is zero. -/
lemma product_bracket (b : Basis (Fin n) ℝ (Tangents K R)) (hb : GoodFrame b)
    {F : ℝ × Inputs K → Target K R} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (p : unitary (Frames K R)) (i j : Fin n) :
    ∃ c : Fin n → ℝ, c i = 0 ∧ c j = 0 ∧
      fderiv ℝ (inc F) (t,p.val) (0,p.val *
        ((dirs (b i)).val * (dirs (b j)).val - (dirs (b j)).val * (dirs (b i)).val)) =
        ∑ l, c l • fderiv ℝ (inc F) (t,p.val) (0,p.val * (dirs (b l)).val) := by
  let v := bracketAt p (b i) (b j)
  have hc : b.repr v i = 0 ∧ b.repr v j = 0 :=
    hb (fun k => ⟨(frameAt p k).val.2.2,(unitary_alg_parts (frameAt p k)).2.2⟩) i j
  refine ⟨fun l => b.repr v l, hc.1, hc.2, ?_⟩
  rw [fderiv_dirs_bracket hF]
  let d := (fderiv ℝ (inc F) (t,p.val)).toLinearMap.comp (horizontal p.val)
  change d v = ∑ l, b.repr v l • d (b l)
  simpa only [_root_.map_sum, _root_.map_smul] using congrArg d (b.sum_repr v).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Transfer the model's orientation to an ambient representative which
only agrees with the model on the unitary locus. -/
theorem hits_of_basis (b : Basis (Fin (n+1)) ℝ (Tangents K R)) (hb : GoodFrame b) :
    HitsIdentity K R := by
  classical
  intro F hF hu h0
  have hI := contDiff_inc hF
  have he (p : unitary (Frames K R)) : inc F (0,p.val) = inc modelF (0,p.val) := by
    have hm : F (0,xs p.val) = modelF (0,xs p.val) := h0 (familyX p)
    funext j
    simp only [inc, hm]
  obtain ⟨p₀,hp₀⟩ := product_model_point (K := K) (R := R)
  obtain ⟨form,hpos⟩ := product_model_positive b
  let jac : ℝ → Frames K R → ℝ := fun t p =>
    form (fun i => fderiv ℝ (inc F) (t,p) (0,p * (dirs (b i)).val))
  have hpos' (p : unitary (Frames K R)) (hp : inc F (0,p.val) = 1) :
      0 < jac 0 p.val := by
    have hd := fderiv_horizontal_congr hI (initial_smooth (K := K) (R := R)) 0 0 he p
    dsimp only [jac]
    simp only [hd]
    exact hpos p ((he p).symm.trans hp)
  have hj : Continuous (jac 0) := by
    apply form.toContinuousMultilinearMap.cont.comp
    apply continuous_pi
    intro j
    exact ((hI.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_const.prodMk (continuous_id.mul continuous_const))
  let : CompactSpace (unitary (Frames K R)) := KervaireCompactUnitary.compactSpace
  let : MeasurableSpace (unitary (Frames K R)) := borel _
  let : BorelSpace (unitary (Frames K R)) := ⟨rfl⟩
  let μ : Measure (unitary (Frames K R)) := (Measure.haar (G := unitary (Frames K R))).inv
  refine KervaireCurrentExistence.mem_range_of_integral_invariant (μ := μ)
    (f₀ := fun p : unitary (Frames K R) => inc F (0,p.val))
    (f₁ := fun p : unitary (Frames K R) => inc F (1,p.val))
    (j₀ := fun p => jac 0 p.val) (j₁ := fun p => jac 1 p.val)
    (hI.continuous.comp (continuous_const.prodMk continuous_subtype_val))
    (hI.continuous.comp (continuous_const.prodMk continuous_subtype_val))
    (hj.comp continuous_subtype_val) 1 ⟨p₀,(he p₀).trans hp₀⟩ hpos' ?_
  intro φ hφ _
  have hi := KervaireHorizontalCurrent.integral_pullback_constant (μ := μ)
    (fun i => dirs (b i)) hI (inc_unitary hu) (target_dimension b)
    (fun t p i j _ => product_bracket b hb hF t p i j)
    (fun y => φ y • form) (hφ.smul contDiff_const) 0 1
  simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, jac] using hi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem hits_identity [Nonempty ι] [∀ i, Nonempty (K i)] : HitsIdentity K R := by
  obtain ⟨n,b,hb⟩ := exists_frame_basis (K := K) (R := R)
  exact hits_of_basis b hb

end IdentitySystem.Fixed
end
end

-- IdentitySystem.Simultaneous
section
/-!
# Simultaneous fixed spaces

Each auxiliary unitary may use every unknown matrix. In the block version
an occurrence type records repetitions, and may be empty. All the fixed-space
bounds use the same tuple of unitary matrices.
-/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]



set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Smooth unitary-valued auxiliary maps are allowed to depend on the whole
tuple, including their own row. -/
theorem simultaneous_fixed_smooth [∀ i, Nonempty (K i)]
    (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (K i ⊕ PairSize L i))) :
    ∃ X : unitary (Inputs K), ∀ j, Fintype.card (K j) ≤ Module.finrank ℂ
      (LinearMap.ker ((diag (X.val j) (diag (U j X.val) (star (U j X.val))) *
        (Y j).val).mulVecLin - LinearMap.id)) := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨1, fun j => isEmptyElim j⟩
  | inr hn => exact fixed_of_incidence U Y hits_identity

/-- The basis of the auxiliary block of row j is a disjoint union of
the coordinates of the matrices selected by that row. -/
abbrev Copies (K : ι → Type) {A : ι → Type} (row : ∀ j, A j → ι) (j : ι) :=
  Σ a : A j, K (row j a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Section 5. Each row selects any finite list of input blocks, including
repetitions. There exists one tuple X which works in all rows at once. -/
theorem simultaneous_fixed [∀ i, Nonempty (K i)]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (row : ∀ j, A j → ι)
    (Y : ∀ j, unitary (Mat (K j ⊕ PairSize (Copies K row) j))) :
    ∃ X : ∀ i, unitary (Mat (K i)), ∀ j,
      let U := Matrix.blockDiagonal' (fun a : A j => (X (row j a)).val)
      Fintype.card (K j) ≤ Module.finrank ℂ
        (LinearMap.ker ((diag (X j).val (diag U (star U)) *
          (Y j).val).mulVecLin - LinearMap.id)) := by
  obtain ⟨X,hX⟩ := simultaneous_fixed_smooth (K := K) (L := Copies K row)
    (fun j => repeatBlocks K (row j)) Y
  exact ⟨fun i => ⟨X.val i, eval_unitary X i⟩, hX⟩

end IdentitySystem.Fixed
end
end

noncomputable section
namespace OAI.KervaireFixed
def fixedDim {I : Type*} [Fintype I] (M : Matrix I I ℂ) :=
  Module.finrank ℂ (LinearMap.ker (M.mulVecLin - LinearMap.id))
end OAI.KervaireFixed
open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator
namespace IdentitySystem.Fixed
variable {ι : Type} [Fintype ι] {K L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (L i)]
def mixUnitary (X : unitary (Inputs K)) (U : ∀ i, UMap (Inputs K) (Mat (L i))) (j : ι) :
    unitary (Mat (K j ⊕ PairSize L j)) :=
  ⟨KervaireIncidenceCurrent.diag (X.val j) (KervaireIncidenceCurrent.diag (U j X.val) (star (U j X.val))),
   diag_unitary (eval_unitary X j) (diag_unitary ((U j).unitary X)
     (Unitary.star_mem_iff.mpr ((U j).unitary X)))⟩

end IdentitySystem.Fixed
end

-- IdentitySystem.AllRows
section
/-! No positivity hypothesis is needed in the diagram application.
An inactive generator may still occur in active rows. Keep its full output
block and omit only its incidence constraint. -/


noncomputable section
namespace IdentitySystem.Fixed
open OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy OAI.KervaireFixed
open scoped ContDiff Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {K L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (L i)]

abbrev Live (K : ι → Type) [∀ i, Fintype (K i)] :=
  {i : ι // 0 < Fintype.card (K i)}

abbrev LiveSize (K : ι → Type) [∀ i, Fintype (K i)] (i : Live K) := K i.val

def extend (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] :
    UMap (Inputs (LiveSize K)) (Inputs K) where
  toFun X i := if h : 0 < Fintype.card (K i) then X ⟨i,h⟩ else 1
  smooth := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : 0 < Fintype.card (K i)
    · simp only [dif_pos h]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Mat (LiveSize K i)) ⟨i,h⟩).contDiff
    · simp only [dif_neg h]
      exact contDiff_const
  unitary X := by
    have hu (i : ι) :
        (if h : 0 < Fintype.card (K i) then X.val ⟨i,h⟩ else 1) ∈ unitary (Mat (K i)) := by
      split
      · exact eval_unitary X _
      · exact one_mem _
    exact ⟨funext (fun i => (hu i).1), funext (fun i => (hu i).2)⟩

def onLive {D : Type} [Fintype D] [DecidableEq D] (U : UMap (Inputs K) (Mat D)) :
    UMap (Inputs (LiveSize K)) (Mat D) where
  toFun X := U (extend K X)
  smooth := U.smooth.comp (extend K).smooth
  unitary X := U.unitary ⟨_, (extend K).unitary X⟩

/-- Choose all return maps, including those on rows with zero copies. -/
theorem simultaneous_all (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ j, unitary (Mat (K j ⊕ PairSize L j))) :
    ∃ X : unitary (Inputs K), ∀ j, Fintype.card (K j) ≤
      fixedDim ((mixUnitary X U j).val * (Y j).val) := by
  let : ∀ i : Live K, Nonempty (LiveSize K i) := fun i => Fintype.card_pos_iff.mp i.property
  obtain ⟨X,hX⟩ := simultaneous_fixed_smooth (K := LiveSize K) (L := fun i => L i.val)
    (fun i => onLive (U i.val)) (fun i => Y i.val)
  refine ⟨⟨_, (extend K).unitary X⟩, fun j => ?_⟩
  by_cases h : 0 < Fintype.card (K j)
  · have hj : extend K X.val j = X.val ⟨j,h⟩ := dif_pos h
    simp only [mixUnitary, hj]
    exact hX ⟨j,h⟩
  · exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)

end IdentitySystem.Fixed
end
end

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : OMA.R_mo_265770_R2.H1 := by
  intro ι _ K L _ _ _ _ U hs hu Y
  exact IdentitySystem.Fixed.simultaneous_all (K := K) (L := L)
    (fun j => ⟨U j, hs j, hu j⟩) Y
