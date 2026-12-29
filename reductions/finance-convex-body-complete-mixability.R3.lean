import OMAStatements.S_finance_convex_body_complete_mixability
import Mathlib

/-!
# A common large pair-free set and a high-dimensional input

Source: Ruodu Wang, https://arxiv.org/abs/1411.6190, Open Problem 5.
Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex. Original Lean
statement by @nlhoahiep. Cylinder observation also in #3240646 by @JasonZhu314.

H1 isolates the high-dimensional result reported by Qiyu Fang and
Mingxuan Wu, https://zenodo.org/records/25495153 . We do not import or
assume an unchecked proof of it. H2 is the remaining geometric problem
in dimensions 2 through 8999. Both inputs must be supplied to main.

This file is standalone. It develops the author's contact argument in R2
further. Only full-dimensional interior simplices are needed. One compact
subset of relative volume above 1-1/n contains the simplex vertices and
avoids every possible completing pair for all prefixes of n-2 vertices.
The required marginal may have arbitrary atoms on the vertices.
The new steps are translation away from all sub-hull boundaries, colouring
all reflections simultaneously, and averaging complementary thresholds.

Proofs, related results and references:
https://github.com/Magicalliuning/math-research-supplements/tree/60ce5a5bcf125309806eccd6ab1afae509a157b4/increments/geom
-/

namespace OMA.R_finance_convex_body_complete_mixability_R3

open OMA.S_finance_convex_body_complete_mixability
open MeasureTheory Set Topology Filter
open scoped ENNReal

def H1 : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), 9000 ≤ d → IsConvexBody K →
    CompletelyMixable (d+1) (uniformOn K)

def H2 : Prop :=
  ∀ (d k : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (A : Finset (EuclideanSpace ℝ (Fin d))) (B : Set (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → d < 9000 → k+2 = d+1 → IsConvexBody K →
    (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K →
    (∫ x, x ∂uniformOn K) ∈ interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d)))) →
    AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) → A.card = d+1 →
    IsCompact B → (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ B → B ⊆ K →
    1 - 1 / ((k+2:ℕ):ℝ) < (uniformOn K).real B →
    (∀ p : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) →
      ∀ x ∈ B, (k+2) • (∫ y, y ∂uniformOn K) - (∑ i, p i) - x ∉ B) →
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin d))) (π : Measure (Fin (k+2) → EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure π ∧
      ν.restrict (A : Set (EuclideanSpace ℝ (Fin d)))ᶜ ≤ uniformOn K ∧
      (∀ i, π.map (fun x => x i) = ν) ∧
      ∀ᵐ x ∂π, (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • ∫ y, y ∂uniformOn K

namespace FinanceMoment

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem prob_mix (p q : ProbabilityMeasure X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    ∃ r : ProbabilityMeasure X, ∀ f : BoundedContinuousFunction X ℝ,
      (∫ x, f x ∂(r : Measure X)) =
        a * (∫ x, f x ∂(p : Measure X)) + b * ∫ x, f x ∂(q : Measure X) := by
  refine ⟨⟨ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X), ?_⟩, ?_⟩
  · constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, h, ENNReal.ofReal_one]
  intro f
  change (∫ x, f x ∂(ENNReal.ofReal a • (p : Measure X) +
    ENNReal.ofReal b • (q : Measure X))) = _
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private theorem linear_coeff {I : Type} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ) :
    ∃ c : I → ℝ, ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
  classical
  refine ⟨fun i => L (Pi.single i 1), ?_⟩
  intro v
  calc
    L v = L (∑ i, Pi.single i (v i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i 1) * v i := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have e : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul, mul_comm]

variable [CompactSpace X] {F : Type}

/-- Real moment tests on a compact space. -/
theorem simultaneous (T : F → BoundedContinuousFunction X ℝ) (b : F → ℝ)
    (h : ∀ (s : Finset F) (a : ↥s → ℝ),
        ∃ x : X, ∑ j : ↥s, a j * T j.val x ≤ ∑ j : ↥s, a j * b j.val) :
    ∃ p : ProbabilityMeasure X, ∀ i, (∫ x, T i x ∂(p : Measure X)) = b i := by
  classical
  let C (i : F) : Set (ProbabilityMeasure X) :=
    {p | (∫ x, T i x ∂(p : Measure X)) = b i}
  have hc (i : F) : IsClosed (C i) :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T i))
      continuous_const
  have hf (s : Finset F) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let A (p : ProbabilityMeasure X) (j : ↥s) := ∫ x, T j.val x ∂(p : Measure X)
    have ha : Continuous A := continuous_pi fun j =>
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T j.val)
    have hv : Convex ℝ (range A) := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
      obtain ⟨r,hr⟩ := prob_mix p q a b ha hb hab
      refine ⟨r, ?_⟩
      funext j
      exact hr (T j.val)
    have ht : (fun j : ↥s => b j.val) ∈ range A := by
      by_contra hh
      obtain ⟨L, u, h₁, h₂⟩ :=
        geometric_hahn_banach_point_closed hv (isCompact_range ha).isClosed hh
      obtain ⟨c, hc'⟩ := linear_coeff L
      obtain ⟨x, hx⟩ := h s c
      let p : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
      have he : A p = fun j : ↥s => T j.val x := by
        funext j
        change (∫ y, T j.val y ∂Measure.dirac x) = _
        exact integral_dirac _ _
      have hl := lt_trans h₁ (h₂ (A p) (mem_range_self p))
      rw [he, hc', hc'] at hl
      exact (not_lt_of_ge hx) hl
    obtain ⟨p, hp⟩ := ht
    refine ⟨p, mem_univ _, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact congrFun hp ⟨i,hi⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  exact ⟨p, fun i => mem_iInter.mp hp i⟩

end FinanceMoment

namespace JointMoment

variable {I X : Type} [Fintype I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem joint {K : Set (I → X)} (hc : IsCompact K) (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ f : I → BoundedContinuousFunction X ℝ, ∃ x ∈ K,
      ∑ i, f i (x i) ≤ ∑ i, ∫ y, f i y ∂ν i) :
    ∃ μ : Measure (I → X), IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧
      ∀ i, μ.map (fun x => x i) = ν i := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let T (f : I → BoundedContinuousFunction X ℝ) : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => ∑ i, f i (x.val i), continuous_finsetSum _ fun i _ =>
        (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  let b (f : I → BoundedContinuousFunction X ℝ) := ∑ i, ∫ y, f i y ∂ν i
  have ht (S : Finset (I → BoundedContinuousFunction X ℝ)) (a : ↥S → ℝ) :
      ∃ x : K, ∑ j : ↥S, a j * T j.val x ≤ ∑ j : ↥S, a j * b j.val := by
    let f : I → BoundedContinuousFunction X ℝ := fun i => ∑ j : ↥S, a j • j.val i
    obtain ⟨x,hx,hv⟩ := h f
    refine ⟨⟨x,hx⟩,?_⟩
    have h₁ : (∑ i, f i (x i)) = ∑ j : ↥S, a j * T j.val ⟨x,hx⟩ := by
      change _ = ∑ j : ↥S, a j * ∑ i, j.val i (x i)
      simp only [f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    have h₂ : b f = ∑ j : ↥S, a j * b j.val := by
      simp only [b,f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j : ↥S => fun i => a j * ∫ y, j.val i y ∂ν i)]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hi (j : ↥S) : Integrable (fun y => a j • j.val i y) (ν i) :=
        ((j.val i).integrable (ν i)).smul (a j)
      rw [integral_finsetSum _ (fun j _ => hi j)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [integral_smul,smul_eq_mul]
    rw [← h₁,← h₂]
    exact hv
  obtain ⟨p,hp⟩ := FinanceMoment.simultaneous T b ht
  let A : K → (I → X) := Subtype.val
  have ha : Measurable A := measurable_subtype_coe
  let μ := (p : Measure K).map A
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map ha.aemeasurable
  refine ⟨μ,hμ,?_,?_⟩
  · apply (ae_map_iff (μ := (p : Measure K)) ha.aemeasurable hc.measurableSet).mpr
    exact Filter.Eventually.of_forall fun x => x.property
  · intro i
    have hν : IsProbabilityMeasure (μ.map (fun x => x i)) :=
      Measure.isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable,
      show μ = (p : Measure K).map A from rfl,integral_map ha.aemeasurable
        (show Continuous (fun x : I → X => g (x i)) from g.continuous.comp (continuous_apply i)).aestronglyMeasurable]
    let f := fun j => if j = i then g else (0 : BoundedContinuousFunction X ℝ)
    have he := hp f
    change (∫ x, ∑ j, f j (x.val j) ∂(p : Measure K)) = ∑ j, ∫ y, f j y ∂ν j at he
    have hleft (x : K) : (∑ j, f j (x.val j)) = g (x.val i) := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f,hji]
      · simp
    have hright : (∑ j, ∫ y, f j y ∂ν j) = ∫ y, g y ∂ν i := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f,hji]
      · simp
    simp only [hleft,hright] at he
    exact he

end JointMoment

theorem fixedSum_compact {d n : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hc : IsCompact K) (s : EuclideanSpace ℝ (Fin d)) :
    IsCompact ({x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = s}) :=
  (isCompact_pi_infinite (fun _ : Fin n => hc)).inter_right
    (isClosed_eq (by fun_prop : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) => ∑ i, x i)) continuous_const)

theorem uniformOn_probability {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have h₀ : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
      (measure_mono interior_subset))
  have h₁ : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  constructor
  simp only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h₀ h₁]

theorem uniformOn_ae {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hc : IsCompact K) :
    ∀ᵐ x ∂uniformOn K, x ∈ K := by
  have h : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K, x ∈ K :=
    ae_restrict_mem hc.measurableSet
  rw [ae_iff, uniformOn, Measure.smul_apply, ae_iff.mp h, smul_zero]

section Hull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {m : ℕ}

theorem finite_hull (hm : Module.finrank ℝ E + 1 ≤ m) (hs : s.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ s) :
    ∃ (z : Fin m → E) (w : Fin m → ℝ), (∀ i, z i ∈ s) ∧ w ∈ stdSimplex ℝ (Fin m) ∧
      ∑ i, w i • z i = x := by
  classical
  obtain ⟨I,hI,y,v,hy,hi,hv,h1,h2⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card I ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hi.card_le_finrank_succ.trans
      ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let z := Function.extend e y (fun _ => hs.some)
  let w := Function.extend e v (fun _ => (0:ℝ))
  have h0 (i) (h : i ∉ range e) : w i = 0 := Function.extend_apply' _ _ _ h
  have hw (j) : w (e j) = v j := e.injective.extend_apply _ _ j
  have hz (j) : z (e j) = y j := e.injective.extend_apply _ _ j
  refine ⟨z,w,?_,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases h : i ∈ range e
    · obtain ⟨j,rfl⟩ := h
      rw [hz]
      exact hy (mem_range_self _)
    · rw [show z i = hs.some from Function.extend_apply' _ _ _ h]
      exact hs.some_mem
  · intro i
    by_cases h : i ∈ range e
    · obtain ⟨j,rfl⟩ := h
      rw [hw]
      exact (hv j).le
    · exact (h0 i h).ge
  · exact (Fintype.sum_of_injective e e.injective v w h0 fun i => (hw i).symm).symm.trans h1
  · refine Eq.trans ?_ h2
    exact (Fintype.sum_of_injective e e.injective (fun i => v i • y i) (fun j => w j • z j)
      (fun i h => by rw [h0 i h,zero_smul]) (fun j => by rw [hw,hz])).symm

lemma compact_hull (hs : IsCompact s) (hne : s.Nonempty) : IsCompact (convexHull ℝ s) := by
  let m := Module.finrank ℝ E + 1
  let D := {z : Fin m → E | ∀ i, z i ∈ s} ×ˢ stdSimplex ℝ (Fin m)
  let F (p : (Fin m → E) × (Fin m → ℝ)) := ∑ i, p.2 i • p.1 i
  have he : convexHull ℝ s = F '' D := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,w,hz,hw,h⟩ := finite_hull le_rfl hne hx
      exact ⟨(z,w),⟨hz,hw⟩,h⟩
    · rintro ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ (hz i))
  rw [he]
  exact ((isCompact_pi_infinite fun _ : Fin m => hs).prod
    (isCompact_stdSimplex ℝ _)).image (by unfold F; fun_prop)
end Hull

theorem fixed_contacts {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hk : IsCompact K) {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    ∃ (z : Fin (d+2) → EuclideanSpace ℝ (Fin d)) (w : Fin (d+2) → ℝ),
      (∀ i, z i ∈ K) ∧ w ∈ stdSimplex ℝ (Fin (d+2)) ∧ ∑ i, w i • z i = c ∧
      ∀ ε : ℝ, 0 < ε → ∃ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b : ℝ),
        (∀ x ∈ K, 0 ≤ f x + L x - b) ∧
        ∑ i, w i * (f (z i) + L (z i) - b) < ε := by
  let F (x : EuclideanSpace ℝ (Fin d)) := (x,f x)
  let S := F '' K
  let C := convexHull ℝ S
  have hn : S.Nonempty := ⟨F c,c,hc,rfl⟩
  have hC : IsCompact C := compact_hull (hk.image (continuous_id.prodMk hf)) hn
  have he (x) (hx : x ∈ K) : F x ∈ C := subset_convexHull ℝ S ⟨x,hx,rfl⟩
  have hD := hC.inter_right (isClosed_eq
    (continuous_fst : Continuous (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))) (continuous_const (y := c)))
  obtain ⟨⟨a,t⟩,⟨hat,ha⟩,hmin⟩ := hD.exists_isMinOn
    ⟨F c,he c hc,rfl⟩ continuous_snd.continuousOn
  change a = c at ha
  subst a
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × ℝ) + 1 ≤ d+2 := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
  obtain ⟨p,w,hp',hw,hs⟩ := finite_hull hm hn hat
  choose z hz heq using fun i => hp' i
  have hx : ∑ i, w i • z i = c := by
    have h := congrArg Prod.fst hs
    rw [Prod.fst_sum] at h
    simp only [← heq,F,Prod.smul_fst] at h
    exact h
  have hy : ∑ i, w i * f (z i) = t := by
    have h := congrArg Prod.snd hs
    rw [Prod.snd_sum] at h
    simp only [← heq,F,Prod.smul_snd,smul_eq_mul] at h
    exact h
  refine ⟨z,w,hz,hw,hx,?_⟩
  intro ε hε
  have hout : (c,t-ε) ∉ C := by
    intro hh
    have hle : t ≤ t-ε := hmin (show (c,t-ε) ∈ C ∩ {p | p.1 = c} from ⟨hh,rfl⟩)
    linarith
  obtain ⟨P,u,hlt,hge⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ S) hC.isClosed hout
  let r := P (0,1)
  let Q := P.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
  have hp (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : P (x,y) = Q x + y*r := by
    change _ = P (x,0) + y • P (0,1)
    rw [← map_smul,← map_add]
    simp
  have ht := hge _ hat
  rw [hp] at hlt ht
  have hr : 0 < r := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.le h]
  let L := r⁻¹ • Q
  have hf' (x) (hx : x ∈ K) : 0 ≤ f x + L x - u/r := by
    have h := hge _ (he x hx)
    unfold F at h
    rw [hp] at h
    change 0 ≤ f x + r⁻¹ * Q x - u/r
    rw [sub_nonneg,div_le_iff₀ hr,add_mul,mul_comm r⁻¹,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
    linarith
  refine ⟨L,u/r,hf',?_⟩
  have hL : ∑ i, w i * L (z i) = L c := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L hx
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    hy,hL,← Finset.sum_mul,hw.2,one_mul]
  change t + r⁻¹ * Q c - u/r < ε
  rw [sub_lt_comm,lt_div_iff₀ hr,sub_mul,add_mul,mul_comm r⁻¹,mul_assoc,
    inv_mul_cancel₀ hr.ne',mul_one]
  linarith

variable {d n : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}

lemma id_int (hk : IsConvexBody K) : Integrable (fun x => x) (uniformOn K) := by
  have := uniformOn_probability hk
  have hi : Integrable (fun y => y) ((uniformOn K).restrict K) :=
    ContinuousOn.integrableOn_compact hk.1 continuous_id.continuousOn
  rwa [Measure.restrict_eq_self_of_ae_mem (uniformOn_ae hk.1)] at hi

lemma center_mem (hk : IsConvexBody K) : (∫ y, y ∂uniformOn K) ∈ K := by
  have := uniformOn_probability hk
  exact hk.2.1.integral_mem hk.1.isClosed (uniformOn_ae hk.1) (id_int hk)

lemma int_on_body (hk : IsConvexBody K) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f (uniformOn K) := by
  have := uniformOn_probability hk
  have hi : Integrable f ((uniformOn K).restrict K) :=
    ContinuousOn.integrableOn_compact hk.1 hf.continuousOn
  rwa [Measure.restrict_eq_self_of_ae_mem (uniformOn_ae hk.1)] at hi

lemma scalar_exact (hk : IsConvexBody K) (hn : 0 < n)
    (h : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f →
      ∃ x ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)},
        ∑ i, f (x i) ≤ (n:ℝ) * ∫ y, f y ∂uniformOn K) : CompletelyMixable n (uniformOn K) := by
  have := uniformOn_probability hk
  have : NeZero n := ⟨hn.ne'⟩
  suffices H : ∃ π : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (∀ᵐ x ∂π, x ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)}) ∧
      ∀ i, π.map (fun x => x i) = uniformOn K by
    obtain ⟨π,hπ,hx,hm⟩ := H
    exact ⟨π,hπ,hm,_,hx.mono fun _ hg => hg.2⟩
  apply JointMoment.joint (fixedSum_compact hk.1 _) (fun _ => uniformOn K)
  intro f
  obtain ⟨x,hx,hl⟩ := h (fun y => ∑ i, f i y) (continuous_finsetSum _ fun i _ => (f i).continuous)
  let S (j : Fin n) := ∑ i, f i (x (i+j))
  let b := ∑ i, ∫ y, f i y ∂uniformOn K
  have he : (∑ j, S j) ≤ ∑ _ : Fin n, b := by
    unfold S b
    rw [Finset.sum_comm, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_comm,integral_finsetSum _ (fun i _ => (f i).integrable _)] at hl
    refine le_trans (le_of_eq ?_) hl
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j))
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨fun i => x (i+j),⟨fun i => hx.1 _,(Equiv.sum_comp (Equiv.addRight j) x).trans hx.2⟩,hj⟩

theorem small_on_vertices (hk : IsConvexBody K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), ((A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧ (∫ y, y ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) ∧
        AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) ∧ A.card ≤ d+1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b : ℝ),
        (∀ x ∈ K, 0 ≤ f x + L x - b) ∧ ∀ x ∈ A, f x + L x - b < ε := by
  classical
  obtain ⟨z,w,hz,hw,hc,h⟩ := fixed_contacts hk.1 (center_mem hk) hf
  let I := Finset.univ.filter fun i => 0 < w i
  have hsum : ∑ i ∈ I, w i = 1 := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hw.2
    intro i _ hi
    exact (hw.1 i).lt_of_ne hi.symm
  have hvec : ∑ i ∈ I, w i • z i = (∫ y, y ∂uniformOn K) := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hc
    intro i _ hi
    exact (hw.1 i).lt_of_ne fun he => hi (by rw [← he,zero_smul])
  have hne : I.Nonempty := by
    by_contra! he
    simp [he] at hsum
  obtain ⟨k,hk',hlow⟩ := I.exists_min_image w hne
  have hpos : 0 < w k := (Finset.mem_filter.mp hk').2
  let B := z '' (I : Set (Fin (d+2)))
  have hB : (∫ y, y ∂uniformOn K) ∈ convexHull ℝ B := by
    rw [← hvec]
    exact (convex_convexHull ℝ B).sum_mem (fun i _ => hw.1 i) hsum
      (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
  let A := Caratheodory.minCardFinsetOfMemConvexHull hB
  have ha : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ B := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hB
  have hi : AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hB
  have hcard := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Fintype.card_coe,finrank_euclideanSpace_fin] at hcard
  refine ⟨A,⟨ha.trans ?_,Caratheodory.mem_minCardFinsetOfMemConvexHull hB,hi,hcard⟩,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact hz i
  intro ε hε
  obtain ⟨L,b,hg,hs⟩ := h (w k * ε) (mul_pos hpos hε)
  refine ⟨L,b,hg,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := ha hx
  have hle := Finset.single_le_sum (f := fun j => w j * (f (z j) + L (z j) - b))
    (fun j _ => mul_nonneg (hw.1 j) (hg _ (hz j))) (Finset.mem_univ i)
  exact lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right
    (hlow i hi) (hg _ (hz i))).trans hle).trans_lt hs) hpos.le

lemma int_on_support {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {E : Type} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    Integrable f μ := by
  have hi : Integrable f (μ.restrict K) := ContinuousOn.integrableOn_compact hk hf.continuousOn
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi

lemma affine_integral {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b : ℝ) :
    (∫ x, (f x + L x - b) ∂μ) = (∫ x, f x ∂μ) + L (∫ x, x ∂μ) - b := by
  have hid : Integrable (fun x => x) μ := int_on_support hk hs continuous_id
  have hi := L.integrable_comp hid
  have hsum : Integrable (fun x => f x + L x) μ := (int_on_support hk hs hf).add hi
  rw [integral_sub hsum (integrable_const b),integral_add (int_on_support hk hs hf) hi,
    L.integral_comp_comm hid,integral_const,probReal_univ,one_smul]

theorem gap_of_failure (hk : IsConvexBody K) (hn : 0 < n)
    (hfail : ¬ CompletelyMixable n (uniformOn K)) :
    ∃ (A : Finset (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ), ((A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧ (∫ y, y ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) ∧
        AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) ∧ A.card ≤ d+1) ∧
      Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ a ∈ A, ∀ᶠ x in 𝓝 a, g x = 0) ∧
      ∀ x ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)},
        (n:ℝ) * (∫ y, g y ∂uniformOn K) < ∑ i, g (x i) := by
  have hp := uniformOn_probability hk
  have hbad : ¬ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f →
      ∃ x ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)},
        ∑ i, f (x i) ≤ (n:ℝ) * ∫ y, f y ∂uniformOn K :=
    fun h => hfail (scalar_exact hk hn h)
  push Not at hbad
  obtain ⟨f,hf,h⟩ := hbad
  have hne : ({x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)}).Nonempty :=
    ⟨fun _ => (∫ y, y ∂uniformOn K), fun _ => center_mem hk,by simp⟩
  obtain ⟨p,hp',hmin⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) => ∑ i, f (x i)) from
      continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)).continuousOn
  let δ := ((∑ i, f (p i)) - n * ∫ y, f y ∂uniformOn K) / (2*n)
  have hδ : 0 < δ := div_pos (sub_pos.mpr (h p hp')) (by positivity)
  obtain ⟨A,hA,hsmall⟩ := small_on_vertices hk hf
  obtain ⟨L,b,hpos,hzero⟩ := hsmall δ hδ
  let u := fun x => f x + L x - b
  let g := fun x => max (u x - δ) 0
  have hu : Continuous u := (hf.add L.continuous).sub continuous_const
  have hg : Continuous g := (hu.sub continuous_const).max continuous_const
  refine ⟨A,g,hA,hg,fun _ => le_max_right _ _,?_,?_⟩
  · intro a ha
    have he : ∀ᶠ x in 𝓝 a, u x < δ :=
      hu.continuousAt.eventually_lt continuousAt_const (hzero a ha)
    exact he.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.le)
  intro x hx
  have hle : (∫ y, g y ∂uniformOn K) ≤ ∫ y, u y ∂uniformOn K :=
    integral_mono_ae (int_on_body hk hg) (int_on_body hk hu)
      ((uniformOn_ae hk.1).mono fun y hy => max_le (sub_le_self _ hδ.le) (hpos y hy))
  have hl : ∑ i, (u (x i) - δ) ≤ ∑ i, g (x i) :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  have hL : ∑ i, L (x i) = (n:ℝ) * L ((∫ y, y ∂uniformOn K)) := by
    rw [← map_sum,hx.2,map_nsmul,nsmul_eq_mul]
  have hmin' : ∑ i, f (p i) ≤ ∑ i, f (x i) := hmin hx
  have hmul : δ * (2*n) = (∑ i, f (p i)) - n * ∫ y, f y ∂uniformOn K :=
    div_mul_cancel₀ _ (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  apply lt_of_lt_of_le _ hl
  unfold u
  rw [affine_integral hk.1 (uniformOn_ae hk.1) hf]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hL,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hmin',hmul,mul_pos hδ (show (0:ℝ) < n by positivity)]

lemma sample_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → Prop} (h : ∀ᵐ t ∂μ, P t) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ t, P t ∧ g t ≤ ∫ u, g u ∂μ := by
  by_contra! hn
  let a := ∫ u, g u ∂μ
  have hp : ∀ᵐ t ∂μ, 0 < g t - a := h.mono fun t ht => sub_pos.mpr (hn t ht)
  have hz : ∫ t, (g t - a) ∂μ = 0 := by
    rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have he := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ ht => ht.le)
    (hg.sub (integrable_const a))).mp hz
  obtain ⟨t,ht,h0⟩ := (hp.and he).exists
  exact ht.ne h0.symm

variable {A : Finset (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}

lemma no_relaxed (hk : IsConvexBody K) (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (hv : ∀ a ∈ A, ∀ᶠ x in 𝓝 a, g x = 0)
    (hs : ∀ x ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)},
      (n:ℝ) * (∫ y, g y ∂uniformOn K) < ∑ i, g (x i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {π : Measure (Fin n → EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hdom : ν.restrict (A : Set (EuclideanSpace ℝ (Fin d)))ᶜ ≤ uniformOn K)
    (hm : ∀ i, π.map (fun x => x i) = ν)
    (hx : ∀ᵐ x ∂π, x ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • (∫ y, y ∂uniformOn K)}) : False := by
  have hi (i : Fin n) : Integrable g (π.map (fun x => x i)) := by
    have : IsProbabilityMeasure (π.map (fun x => x i)) := by rw [hm]; infer_instance
    refine int_on_support hk.1 ?_ hg
    rw [ae_map_iff (μ := π) (f := fun x => x i) (p := fun x => x ∈ K)
      (measurable_pi_apply i).aemeasurable hk.1.measurableSet]
    exact hx.mono fun _ ht => ht.1 i
  have hj (i) : Integrable (fun x => g (x i)) π :=
    (hi i).comp_measurable (measurable_pi_apply i)
  have he (i) : (∫ x, g (x i) ∂π) = ∫ y, g y ∂ν := by
    rw [← hm i,integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
  obtain ⟨x,hx',hle⟩ := sample_le hx (integrable_finsetSum _ fun i _ => hj i)
  apply (hs x hx').not_ge
  refine hle.trans ?_
  rw [integral_finsetSum _ (fun i _ => hj i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hz : ∀ x ∉ (A : Set (EuclideanSpace ℝ (Fin d)))ᶜ, g x = 0 :=
    fun x hx => (hv x (not_not.mp hx)).self_of_nhds
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hz]
  exact integral_mono_measure hdom (Eventually.of_forall h0) (int_on_body hk hg)

variable {k : ℕ}

lemma pair_completion {p : Fin k → EuclideanSpace ℝ (Fin d)} (hp : ∀ i, p i ∈ K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K ∩ (fun x => ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i)-x) ⁻¹' K)) :
    Fin.append p ![x,((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i) - x] ∈ {x : Fin (k+2) → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • (∫ y, y ∂uniformOn K)} := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hp j
    · rw [Fin.append_right]
      refine Fin.cases hx.1 (fun j => ?_) j
      rw [Subsingleton.elim j 0]
      exact hx.2
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    abel

lemma body_real_pos (hk : IsConvexBody K) : 0 < volume.real K :=
  ENNReal.toReal_pos_iff.mpr ⟨(isOpen_interior.measure_pos volume hk.2.2).trans_le
    (measure_mono interior_subset),hk.1.measure_lt_top⟩

theorem gap_minimum (hk : IsConvexBody K) (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (hs : ∀ x ∈ {x : Fin (k+2) → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • (∫ y, y ∂uniformOn K)},
      ((k+2:ℕ):ℝ) * (∫ y, g y ∂uniformOn K) < ∑ i, g (x i)) :
    ∃ m : ℝ, 0 < m ∧ ((k+2:ℕ):ℝ) * (∫ x in K, g x) < m * volume.real K ∧
      ∀ x ∈ {x : Fin (k+2) → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • (∫ y, y ∂uniformOn K)}, m ≤ ∑ i, g (x i) := by
  have hne : ({x : Fin (k+2) → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • (∫ y, y ∂uniformOn K)}).Nonempty :=
    ⟨fun _ => (∫ y, y ∂uniformOn K),fun _ => center_mem hk,by simp⟩
  obtain ⟨p,hp,hl⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin (k+2) → EuclideanSpace ℝ (Fin d) => ∑ i, g (x i)) from
      continuous_finsetSum _ fun i _ => hg.comp (continuous_apply i)).continuousOn
  have he := hs p hp
  have ht : 0 ≤ ∫ y, g y ∂uniformOn K := integral_nonneg h0
  refine ⟨_,lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) ht) he,?_,fun _ hx => hl hx⟩
  rw [uniformOn,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at he
  rw [← div_lt_iff₀ (body_real_pos hk),div_eq_mul_inv,Measure.real,mul_assoc,
    mul_comm (∫ x in K, g x)]
  exact he

lemma support_subset {d : ℕ} {K C : Set (EuclideanSpace ℝ (Fin d))} (hk : IsConvexBody K) (hc : IsClosed C)
    (h : ∀ᵐ x ∂uniformOn K, x ∈ C) : K ⊆ C := by
  rw [ae_iff,uniformOn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hk.1.measurableSet]
    at h
  have hv := (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr hk.1.measure_lt_top.ne)
  have hi : interior K ⊆ C := by
    intro x hx
    by_contra hn
    have hp := (isOpen_interior.inter hc.isOpen_compl).measure_pos volume
      (show (interior K ∩ Cᶜ).Nonempty from ⟨x,hx,hn⟩)
    exact (hp.trans_le (measure_mono (show interior K ∩ Cᶜ ⊆ {x | x ∉ C} ∩ K from
      fun _ hz => ⟨hz.2,interior_subset hz.1⟩))).ne hv.symm
  have he := closure_minimal hi hc
  rwa [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2,
    hk.1.isClosed.closure_eq] at he

variable {S : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)}

lemma finite_interior_hull (hc : c ∈ interior (convexHull ℝ S)) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin d)), (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧ c ∈ interior (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  obtain ⟨P,hP,hS⟩ := (convex_singleton c).exists_subset_interior_convexHull_finset_of_isCompact
    isCompact_singleton (t := convexHull ℝ S) (by
      rw [nhdsSet_singleton]
      exact mem_interior_iff_mem_nhds.mp hc)
  have hm (p : P) : p.val ∈ convexHull ℝ S := hS (subset_convexHull ℝ _ p.property)
  let T (p : P) := (Caratheodory.minCardFinsetOfMemConvexHull (hm p) : Set (EuclideanSpace ℝ (Fin d)))
  have hf : (⋃ p, T p).Finite := finite_iUnion fun p => Finset.finite_toSet _
  obtain ⟨B,hB⟩ := hf.exists_finset_coe
  refine ⟨B,?_,?_⟩
  · rw [hB]
    exact iUnion_subset fun p => Caratheodory.minCardFinsetOfMemConvexHull_subseteq (hm p)
  have ht : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    let p : P := ⟨x,hx⟩
    rw [hB]
    exact convexHull_mono (subset_iUnion T p)
      (Caratheodory.mem_minCardFinsetOfMemConvexHull (hm p))
  exact interior_mono (convexHull_min ht (convex_convexHull ℝ _)) (hP (mem_singleton c))

lemma avoid_frontiers (B : Finset (EuclideanSpace ℝ (Fin d))) :
    Dense {y : EuclideanSpace ℝ (Fin d) | ∀ T : Set (EuclideanSpace ℝ (Fin d)), T ⊆ B → y ∉ frontier (convexHull ℝ T)} := by
  let I := {T : Set (EuclideanSpace ℝ (Fin d)) // T ⊆ B}
  have : Finite I := B.finite_toSet.finite_subsets.to_subtype
  let F (t : I) := (frontier (convexHull ℝ t.val))ᶜ
  have he : ∀ t, Dense (F t) := by
    intro t
    have hcl := (B.finite_toSet.subset t.property).isClosed_convexHull ℝ
    unfold F
    rw [dense_iff_closure_eq,closure_compl,interior_frontier hcl,compl_empty]
  refine (dense_iInter_of_isOpen (f := F) (fun _ => isClosed_frontier.isOpen_compl) he).mono ?_
  exact fun _ hy t ht => mem_iInter.mp hy ⟨t,ht⟩

theorem open_simplex (hs : IsOpen S) (hc : c ∈ convexHull ℝ S) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      c ∈ interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d)))) ∧
      AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) ∧ A.card = d+1 := by
  classical
  have hi : c ∈ interior (convexHull ℝ S) := by rwa [hs.convexHull.interior_eq]
  obtain ⟨B,hB,hcB⟩ := finite_interior_hull hi
  have hu : ∀ᶠ y in 𝓝 c, ∀ x ∈ (B : Set (EuclideanSpace ℝ (Fin d))), c - y + x ∈ S := by
    apply (eventually_all_finite B.finite_toSet).mpr
    intro x hx
    exact (show ContinuousAt (fun y => c-y+x) c by fun_prop).preimage_mem_nhds
      (hs.mem_nhds (by simp [hB hx]))
  obtain ⟨y,hy,hcy,ht⟩ := (avoid_frontiers B).inter_nhds_nonempty
    (inter_mem (mem_interior_iff_mem_nhds.mp hcB) hu)
  let T := Caratheodory.minCardFinsetOfMemConvexHull hcy
  have hsT : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ B := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hcy
  have hT : y ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hcy
  have hiT : y ∈ interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) :=
    Classical.byContradiction fun h => hy _ hsT ⟨subset_closure hT,h⟩
  have hind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hcy
  let e := AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (c-y)
  let A := T.image e
  have hA : (A : Set (EuclideanSpace ℝ (Fin d))) = e '' (T : Set (EuclideanSpace ℝ (Fin d))) := Finset.coe_image
  have hAs : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
    rw [hA]
    rintro _ ⟨x,hx,rfl⟩
    exact ht x (hsT hx)
  have hAc : c ∈ interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [hA,show (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = e.toAffineMap from rfl,← e.toAffineMap.image_convexHull]
    change c ∈ interior ((Homeomorph.addLeft (c-y)) '' convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))))
    rw [← Homeomorph.image_interior]
    exact ⟨y,hiT,sub_add_cancel c y⟩
  have hAi : AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) := by
    have hi' := (hind.map' e.toAffineMap e.injective).range
    have heq : range (e.toAffineMap ∘ ((↑) : T → EuclideanSpace ℝ (Fin d))) = (A : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [range_comp, Subtype.range_coe, hA]
      rfl
    exact Eq.mp (congrArg (fun s : Set (EuclideanSpace ℝ (Fin d)) => AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin d))) heq)
      hi'
  have htop : affineSpan ℝ (A : Set (EuclideanSpace ℝ (Fin d))) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨c,hAc⟩
  have iff' := hAi.affineSpan_eq_top_iff_card_eq_finrank_add_one
  rw [Subtype.range_coe,Fintype.card_coe,finrank_euclideanSpace_fin] at iff'
  exact ⟨A,hAs,hAc,hAi,iff'.mp htop⟩

lemma center_interior (hk : IsConvexBody K) : (∫ y, y ∂uniformOn K) ∈ interior K := by
  have := uniformOn_probability hk
  by_contra hout
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hk.2.1.interior isOpen_interior hout
  have hs : K ⊆ {x | L x ≤ L ((∫ y, y ∂uniformOn K))} := by
    have he : closure (interior K) ⊆ {x | L x ≤ L ((∫ y, y ∂uniformOn K))} :=
      closure_minimal (fun x hx => (hL x hx).le) (isClosed_le L.continuous continuous_const)
    rwa [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2,
      hk.1.isClosed.closure_eq] at he
  have hi := L.integrable_comp (id_int hk)
  let f := fun x => L ((∫ y, y ∂uniformOn K)) - L x
  have hf : 0 ≤ᵐ[uniformOn K] f :=
    (uniformOn_ae hk.1).mono fun _ hx => sub_nonneg.mpr (hs hx)
  have hz : (∫ x, f x ∂uniformOn K) = 0 := by
    unfold f
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      L.integral_comp_comm (id_int hk)]
    exact sub_self _
  have he := (integral_eq_zero_iff_of_nonneg_ae hf ((integrable_const _).sub hi)).mp hz
  have hh : K ⊆ {x | f x = 0} :=
    support_subset hk (isClosed_eq (continuous_const.sub L.continuous) continuous_const) he
  obtain ⟨x,hx⟩ := hk.2.2
  exact (sub_pos.mpr (hL x hx)).ne' (hh (interior_subset hx))

theorem interior_contacts (hk : IsConvexBody K) (ha : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hb : (∫ y, y ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hu : IsOpen U) (hs : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ U) :
    (∫ y, y ∂uniformOn K) ∈ convexHull ℝ (U ∩ interior K) := by
  let c := (∫ y, y ∂uniformOn K)
  let F (t : ℝ) := AffineMap.homothety c t
  have hev : ∀ᶠ t in 𝓝 (1:ℝ), ∀ a ∈ (A : Set (EuclideanSpace ℝ (Fin d))), F t a ∈ U := by
    apply (eventually_all_finite A.finite_toSet).mpr
    intro a haa
    have h : Continuous (fun t => F t a) := by
      simp only [F,AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
      fun_prop
    exact h.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (by simp [F,hs haa]))
  have hlt : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have hgt : ∀ᶠ t in 𝓝 (1:ℝ), 0 < t := isOpen_Ioi.mem_nhds (by simp : (1:ℝ) ∈ Ioi 0)
  obtain ⟨t,⟨ht,ht'⟩,ht1⟩ := (((hev.and hgt).filter_mono nhdsWithin_le_nhds).and hlt).exists
  have hm : F t '' (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∩ interior K := by
    rintro _ ⟨a,haa,rfl⟩
    refine ⟨ht a haa,?_⟩
    rw [show F t = AffineMap.homothety c t from rfl,AffineMap.homothety_eq_lineMap,
      AffineMap.lineMap_apply_module]
    exact hk.2.1.combo_interior_self_mem_interior (center_interior hk)
      (ha haa) (sub_pos.mpr ht1) ht'.le (sub_add_cancel _ _)
  apply convexHull_mono hm
  rw [← (F t).image_convexHull]
  exact ⟨c,hb,by simp [F,c]⟩

lemma level_null (l : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (hl : ∃ x y, l x ≠ l y) (b : ℝ) :
    volume {x | l x = b} = 0 := by
  let H := AffineSubspace.comap l (affineSpan ℝ {b})
  have he (x : EuclideanSpace ℝ (Fin d)) : x ∈ H ↔ l x = b := by
    unfold H
    rw [AffineSubspace.mem_comap]
    change l x ∈ (↑(affineSpan ℝ ({b} : Set ℝ)) : Set ℝ) ↔ _
    rw [AffineSubspace.coe_affineSpan_singleton ℝ ℝ]
    rfl
  have hne : H ≠ ⊤ := by
    intro ht
    obtain ⟨x,y,hxy⟩ := hl
    have h (p) : l p = b := (he p).mp (by rw [ht]; exact AffineSubspace.mem_top ℝ _ _)
    exact hxy ((h x).trans (h y).symm)
  exact measure_mono_null (fun x hx => (he x).mpr hx) (volume.addHaar_affineSubspace H hne)

lemma bicolour (l : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (hl : ∃ x y, l x ≠ l y)
    (hA : ∀ x ∈ A, l x = 0 ∨ l x = 1) (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧
      ∀ (p : Fin k → EuclideanSpace ℝ (Fin d)), (∀ i, p i ∈ A) →
        ∀ x, f ((k+2) • c - (∑ i, p i) - x) = -f x := by
  let b : ℝ := ((k:ℝ)+2) * l c / 2
  let f := fun x => Real.sin ((l x - b)*(2*Real.pi))
  have hf : Continuous f :=
    Real.continuous_sin.comp ((l.continuous_of_finiteDimensional.sub continuous_const).mul continuous_const)
  refine ⟨f,hf,?_,?_⟩
  · rw [ae_iff]
    apply measure_mono_null _ (measure_iUnion_null
      (fun j : ℤ => level_null l hl (b+(j:ℝ)/2)))
    intro x hx
    have ht : Real.sin ((l x - b)*(2*Real.pi)) = 0 := not_not.mp hx
    obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp ht
    have h := mul_right_cancel₀ Real.pi_ne_zero
      (show (j:ℝ)*Real.pi = ((l x - b)*2)*Real.pi by rw [hj,mul_assoc])
    exact mem_iUnion.mpr ⟨j,show l x = b+(j:ℝ)/2 by linarith⟩
  intro p hp x
  have hl' (z) : l z = l.linear z + l 0 := by
    simpa only [vadd_eq_add,add_zero] using l.map_vadd (0 : EuclideanSpace ℝ (Fin d)) z
  have hz (i) : ∃ j : ℕ, l (p i) = j := by
    rcases hA _ (hp i) with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  choose j hj using hz
  have hlin : (∑ i, l.linear (p i)) = ((∑ i, j i : ℕ) : ℝ) - k*l 0 := by
    have he (i) : l.linear (p i) = (j i:ℝ) - l 0 :=
      eq_sub_of_add_eq ((hl' _).symm.trans (hj i))
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum]
  have he : (l ((k+2) • c - (∑ i, p i) - x) - b)*(2*Real.pi) =
      -((l x-b)*(2*Real.pi)) - ((∑ i, j i : ℕ):ℝ)*(2*Real.pi) := by
    rw [hl' (_ - x),map_sub,map_sub,map_nsmul,map_sum,hlin,nsmul_eq_mul]
    unfold b
    rw [hl' c,hl' x,Nat.cast_add,Nat.cast_ofNat]
    ring
  unfold f
  rw [he,(Real.sin_periodic.nat_mul _).sub_eq,Real.sin_neg]

theorem colour (h : AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)))
    (hs : (∫ y, y ∂uniformOn K) ∈ interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))))) (hc : A.card = d+1) (hd : 0 < d) (k : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧
      ∀ (p : Fin k → EuclideanSpace ℝ (Fin d)), (∀ i, p i ∈ A) →
        ∀ x, f (((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i) - x) = -f x := by
  classical
  have htop : affineSpan ℝ (range ((↑) : A → EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rw [Subtype.range_coe]
    exact affineSpan_eq_top_of_nonempty_interior ⟨_,hs⟩
  let b : AffineBasis A ℝ (EuclideanSpace ℝ (Fin d)) := ⟨Subtype.val,h,htop⟩
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe,hc];omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne A
  apply bicolour (b.coord i) _ _ ((∫ y, y ∂uniformOn K)) k
  · exact ⟨b i,b j,by simp [b.coord_apply,hij]⟩
  · intro x hx
    change b.coord i (b ⟨x,hx⟩) = 0 ∨ b.coord i (b ⟨x,hx⟩) = 1
    rw [b.coord_apply]
    split <;> simp

section Opposite
variable {X : Type} {m r : ℝ} {f g : X → ℝ}

lemma selected_open [MetricSpace X] (hf : Continuous f) (hg : Continuous g) (m t : ℝ) :
    IsOpen (({x : X | 0 < f x ∧ g x < t} ∪ {x : X | f x < 0 ∧ g x < m-t})) :=
  ((isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const)).union
    ((isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const))

lemma selected_pair {x y : X} {t : ℝ} (hx : x ∈ ({x : X | 0 < f x ∧ g x < t} ∪ {x : X | f x < 0 ∧ g x < m-t}))
    (hy : y ∈ ({x : X | 0 < f x ∧ g x < t} ∪ {x : X | f x < 0 ∧ g x < m-t})) (he : f y = -f x) : g x + g y < m := by
  rcases hx with ⟨hx,hx'⟩|⟨hx,hx'⟩ <;>
    rcases hy with ⟨hy,hy'⟩|⟨hy,hy'⟩ <;> linarith

lemma threshold_open [MetricSpace X] (hf : Continuous f) (hg : Continuous g) (m : ℝ) :
    IsOpen ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}) :=
  ((isOpen_lt continuous_const (hf.comp continuous_fst)).inter
    (isOpen_lt (hg.comp continuous_fst) continuous_snd)).union
  ((isOpen_lt (hf.comp continuous_fst) continuous_const).inter
    (isOpen_lt (hg.comp continuous_fst) (continuous_const.sub continuous_snd)))

lemma threshold_length {x : X} (hf : f x ≠ 0) (hg : 0 ≤ g x) (m : ℝ) :
    m - g x ≤ ∫ t in Ioo (0:ℝ) m,
      ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}).indicator (1 : X × ℝ → ℝ) (x,t) := by
  classical
  rcases hf.lt_or_gt with hn|hp
  · have he : (fun t => ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}).indicator (1 : X × ℝ → ℝ) (x,t)) =
        (Iio (m-g x)).indicator (1 : ℝ → ℝ) := by
      funext t
      have hi : (x,t) ∈ {p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})} ↔ t < m - g x := by
        change ((0 < f x ∧ g x < t) ∨ (f x < 0 ∧ g x < m - t)) ↔ _
        simp only [hn,not_lt.mpr hn.le,false_and,false_or,true_and]
        constructor <;> intro <;> linarith
      simp only [indicator_apply,hi,mem_Iio,Pi.one_apply]
    have hs : Ioo 0 m ∩ Iio (m-g x) = Ioo 0 (m-g x) := by
      ext t
      simp only [mem_inter_iff,mem_Ioo,mem_Iio]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le (sub_le_self _ hg)⟩,h.2⟩⟩
    rw [show (∫ t in Ioo (0:ℝ) m, ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}).indicator (1 : X × ℝ → ℝ) (x,t)) =
      ∫ t in Ioo (0:ℝ) m, (Iio (m-g x)).indicator (1 : ℝ → ℝ) t from congrArg
        (fun q : ℝ → ℝ => ∫ t in Ioo (0:ℝ) m, q t) he,
      setIntegral_indicator measurableSet_Iio,hs]
    simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo,sub_zero]
    exact le_max_left _ _
  · have he : (fun t => ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}).indicator (1 : X × ℝ → ℝ) (x,t)) =
        (Ioi (g x)).indicator (1 : ℝ → ℝ) := by
      funext t
      have hi : (x,t) ∈ {p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})} ↔ g x < t := by
        change ((0 < f x ∧ g x < t) ∨ (f x < 0 ∧ g x < m - t)) ↔ _
        simp [hp,not_lt.mpr hp.le]
      simp only [indicator_apply,hi,mem_Ioi,Pi.one_apply]
    have hs : Ioo 0 m ∩ Ioi (g x) = Ioo (g x) m := by
      ext t
      simp only [mem_inter_iff,mem_Ioo,mem_Ioi]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hg.trans_lt h.1,h.2⟩,h.1⟩⟩
    rw [show (∫ t in Ioo (0:ℝ) m, ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}).indicator (1 : X × ℝ → ℝ) (x,t)) =
      ∫ t in Ioo (0:ℝ) m, (Ioi (g x)).indicator (1 : ℝ → ℝ) t from congrArg
        (fun q : ℝ → ℝ => ∫ t in Ioo (0:ℝ) m, q t) he,
      setIntegral_indicator measurableSet_Ioi,hs]
    simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo]
    exact le_max_left _ _

theorem threshold_choice [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : 0 < m) (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ᵐ x ∂μ, f x ≠ 0) (h0 : ∀ x, 0 ≤ g x) (hi : Integrable g μ)
    (hb : (∫ x, g x ∂μ) < m*r) :
    ∃ t ∈ Ioo 0 m, 1-r < μ.real (({x : X | 0 < f x ∧ g x < t} ∪ {x : X | f x < 0 ∧ g x < m-t})) := by
  let ν := volume.restrict (Ioo (0:ℝ) m)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let F := ({p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})}).indicator (1 : X × ℝ → ℝ)
  have hF : Integrable F (μ.prod ν) := (integrable_const (1:ℝ)).indicator
    (threshold_open hf hg m).measurableSet
  have hlow : m - (∫ x, g x ∂μ) ≤ ∫ p, F p ∂μ.prod ν := by
    have hle : (fun x => m - g x) ≤ᵐ[μ] (fun x => ∫ t, F (x,t) ∂ν) :=
      hn.mono fun x hx => threshold_length hx (h0 x) m
    have hsub : Integrable (fun x => m - g x) μ := (integrable_const m).sub hi
    have h := integral_mono_ae hsub hF.integral_prod_left hle
    rwa [integral_sub (integrable_const m) hi,integral_const,probReal_univ,one_smul,
      ← integral_prod F hF] at h
  by_contra! h
  have hu : (∫ p, F p ∂μ.prod ν) ≤ m*(1-r) := by
    rw [integral_prod_symm _ hF]
    have hle : (fun t => ∫ x, F (x,t) ∂μ) ≤ᵐ[ν] fun _ => 1-r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have he : (fun x => F (x,t)) = (({x : X | 0 < f x ∧ g x < t} ∪ {x : X | f x < 0 ∧ g x < m-t})).indicator (1 : X → ℝ) := by
        classical
        funext x
        have hx : (x,t) ∈ {p : X × ℝ | p.1 ∈ ({x : X | 0 < f x ∧ g x < p.2} ∪ {x : X | f x < 0 ∧ g x < m-p.2})} ↔ x ∈ ({x : X | 0 < f x ∧ g x < t} ∪ {x : X | f x < 0 ∧ g x < m-t}) := Iff.rfl
        simp only [F,indicator_apply,hx,Pi.one_apply]
      change (∫ x, F (x,t) ∂μ) ≤ 1-r
      rw [he,integral_indicator_one (selected_open hf hg m t).measurableSet]
      exact h t ht
    have hh := integral_mono_ae hF.integral_prod_right (integrable_const (1-r)) hle
    unfold ν at hh
    rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real_def,
      Real.volume_real_Ioo,sub_zero,max_eq_left hm.le,smul_eq_mul] at hh
    exact hh
  linarith

end Opposite

lemma round_pair (hk : IsConvexBody K) (hd : 0 < d) (ha : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K)
    (hind : AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)))
    (hc : (∫ y, y ∂uniformOn K) ∈ interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))))) (hcard : A.card = d+1)
    (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (hv : ∀ a ∈ A, ∀ᶠ x in 𝓝 a, g x = 0)
    (hsum : ∀ x ∈ {x : Fin (k+2) → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • (∫ y, y ∂uniformOn K)},
      ((k+2:ℕ):ℝ) * (∫ y, g y ∂uniformOn K) < ∑ i, g (x i)) :
    ∃ B : Set (EuclideanSpace ℝ (Fin d)), IsCompact B ∧ (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ B ∧ B ⊆ K ∧
      1 - 1 / ((k+2:ℕ):ℝ) < (uniformOn K).real B ∧ (∀ p : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) → ∀ x ∈ B, ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i) - x ∉ B) := by
  obtain ⟨f,hf,hn,hcol⟩ := colour hind hc hcard hd k
  have hp := uniformOn_probability hk
  have hfn : ∀ᵐ x ∂uniformOn K, f x ≠ 0 := by
    have hz : ∀ᵐ x ∂volume.restrict K, f x ≠ 0 := ae_restrict_of_ae hn
    rw [ae_iff,uniformOn,Measure.smul_apply,ae_iff.mp hz,smul_zero]
  obtain ⟨m,hm,hb,hmin⟩ := gap_minimum hk hg h0 hsum
  let n : ℝ := ((k+2:ℕ):ℝ)
  have hn' : 0 < n := by unfold n; positivity
  have hu : (∫ y, g y ∂uniformOn K) < m * (1/n) := by
    rw [uniformOn,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      ← Measure.real_def,← div_eq_inv_mul,div_lt_iff₀ (body_real_pos hk)]
    rw [← mul_div_assoc, mul_one,div_mul_eq_mul_div,lt_div_iff₀ hn',mul_comm]
    exact hb
  obtain ⟨t,ht,hl⟩ := threshold_choice hm hf hg hfn h0 (int_on_body hk hg) hu
  let Y := ({x : EuclideanSpace ℝ (Fin d) | 0 < f x ∧ g x < t} ∪ {x : EuclideanSpace ℝ (Fin d) | f x < 0 ∧ g x < m-t})
  have hS : MeasurableSet Y := (selected_open hf hg _ _).measurableSet
  have hs : 1 - 1 / n < (uniformOn K).real (Y ∩ K) := by
    have he : (Y ∩ K : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[uniformOn K] Y := by
      filter_upwards [uniformOn_ae hk.1] with x hx
      exact propext (show x ∈ Y ∩ K ↔ x ∈ Y by simp [hx])
    rwa [measureReal_congr he]
  have hn1 : 1 ≤ n := by unfold n; exact_mod_cast (by omega : 1 ≤ k+2)
  have hpos := sub_nonneg.mpr ((div_le_one hn').mpr hn1)
  obtain ⟨D,hD,hDc,hDl⟩ := (hS.inter hk.1.measurableSet).exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top (uniformOn K) (Y ∩ K))).mpr hs)
  let B := D ∪ (A : Set (EuclideanSpace ℝ (Fin d)))
  have hbK : B ⊆ K := union_subset (hD.trans inter_subset_right) ha
  have hlo : 1 - 1/n < (uniformOn K).real D :=
    (ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top _ _)).mp hDl
  refine ⟨B,hDc.union A.finite_toSet.isCompact,subset_union_right,hbK,
    hlo.trans_le (measureReal_mono subset_union_left),?_⟩
  have hcost (x) (hx : x ∈ B) :
      g x = 0 ∨ (0 < f x ∧ g x < t) ∨ (f x < 0 ∧ g x < m - t) := by
    rcases hx with hx|hx
    · exact Or.inr (hD hx).1
    · exact Or.inl (hv x hx).self_of_nhds
  intro p hp x hx hy
  let y := ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i) - x
  have hpair : m ≤ g x + g y := by
    have he := hmin _ (pair_completion (K := K) (p := p) (fun i => ha (hp i))
      (x := x) ⟨hbK hx,hbK hy⟩)
    rw [Fin.sum_univ_add] at he
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,fun i => (hv _ (hp i)).self_of_nhds,Finset.sum_const_zero,zero_add] at he
    exact he
  have he : f y = -f x := hcol p hp x
  rcases hcost x hx with h₁|h₁ <;> rcases hcost y hy with h₂|h₂
  · linarith
  · rcases h₂ with ⟨_,hl⟩|⟨_,hl⟩ <;> linarith [ht.1,ht.2]
  · rcases h₁ with ⟨_,hl⟩|⟨_,hl⟩ <;> linarith [ht.1,ht.2]
  · exact (selected_pair (f := f) (g := g) (m := m) (t := t) h₁ h₂ he).not_ge hpair

theorem critical (h₁ : H1) (h₂ : H2) (hd : 2 ≤ d) (hk : IsConvexBody K)
    (he : k+2 = d+1) : CompletelyMixable (k+2) (uniformOn K) := by
  by_cases hhigh : 9000 ≤ d
  · rw [he]
    exact h₁ d K hhigh hk
  by_contra hfail
  obtain ⟨A,g,⟨ha,hc,_,_⟩,hg,h0,hv,hs⟩ := gap_of_failure hk (by omega) hfail
  let U := interior {x | g x = 0}
  have hu : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := fun _ h => mem_interior_iff_mem_nhds.mpr (hv _ h)
  have hc' := interior_contacts hk ha hc isOpen_interior hu
  obtain ⟨T,hT,hcT,hi,hcard⟩ := open_simplex (isOpen_interior.inter isOpen_interior) hc'
  have hsub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K := hT.trans inter_subset_right
  have hv' : ∀ a ∈ T, ∀ᶠ x in 𝓝 a, g x = 0 :=
    fun _ ht => mem_interior_iff_mem_nhds.mp (hT ht).1
  obtain ⟨B,hB,hTB,hBK,hvol,hfree⟩ :=
    round_pair hk (by omega) (hsub.trans interior_subset) hi hcT hcard hg h0 hv' hs
  obtain ⟨ν,π,hν,hπ,hdom,hmarg,hx⟩ :=
    h₂ d k K T B hd (by omega) he hk hsub hcT hi hcard hB hTB hBK hvol hfree
  exact no_relaxed hk hg h0 hv' hs hdom hmarg hx

theorem mix_linear_image {d e n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : CompletelyMixable n ν) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin e)) :
    CompletelyMixable n (ν.map L) := by
  obtain ⟨μ, hμ, marg, s, hs⟩ := h
  let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin e)) := fun x i => L (x i)
  have hm : Measurable Φ := measurable_pi_lambda _ fun i =>
    L.continuous.measurable.comp (measurable_pi_apply i)
  refine ⟨μ.map Φ, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, L s, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hm, ← marg i,
      Measure.map_map L.continuous.measurable (measurable_pi_apply i)]
    rfl
  · have hset : MeasurableSet {y : Fin n → EuclideanSpace ℝ (Fin e) | ∑ i, y i = L s} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [ae_map_iff hm.aemeasurable hset]
    filter_upwards [hs] with x hx
    change ∑ i, L (x i) = L s
    rw [← map_sum, hx]

private theorem uniform_probability {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have h₀ : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
      (measure_mono interior_subset))
  have h₁ : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  constructor
  simp only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h₀ h₁]

private theorem map_volume_product {m d k : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))) :
    ∃ c : ℝ≥0∞, (volume : Measure (EuclideanSpace ℝ (Fin m))).map e =
      c • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  have hp : Filter.Tendsto e (Filter.cocompact (EuclideanSpace ℝ (Fin m))) (Filter.cocompact (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨e.symm '' C, hC.image e.symm.continuous, ?_⟩
    intro x hx
    apply hsub
    intro he
    exact hx ⟨e x, he, e.symm_apply_apply x⟩
  let hHaar : ((volume : Measure (EuclideanSpace ℝ (Fin m))).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let M := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure (EuclideanSpace ℝ (Fin k)))
  refine ⟨↑(((volume : Measure (EuclideanSpace ℝ (Fin m))).map e).addHaarScalarFactor M), ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul ((volume : Measure (EuclideanSpace ℝ (Fin m))).map e) M

private theorem cylinder_body {m d k : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)))
    {K : Set (EuclideanSpace ℝ (Fin d))} {B : Set (EuclideanSpace ℝ (Fin k))} (hK : IsConvexBody K) (hB : IsConvexBody B) :
    IsConvexBody (e ⁻¹' (K ×ˢ B)) := by
  refine ⟨?_, (hK.2.1.prod hB.2.1).linear_preimage e.toLinearEquiv.toLinearMap, ?_⟩
  · have heq : e ⁻¹' (K ×ˢ B) = e.symm '' (K ×ˢ B) := by
      ext x
      constructor
      · exact fun hx => ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
    rw [heq]
    exact (hK.1.prod hB.1).image e.symm.continuous
  · have h : (interior (K ×ˢ B)).Nonempty := by
      rw [interior_prod_eq]
      exact hK.2.2.prod hB.2.2
    change (interior (e.toHomeomorph ⁻¹' (K ×ˢ B))).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    exact h.preimage e.toHomeomorph.surjective

theorem cylinder_projection {m d k : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)))
    {K : Set (EuclideanSpace ℝ (Fin d))} {B : Set (EuclideanSpace ℝ (Fin k))} (hK : IsConvexBody K) (hB : IsConvexBody B) :
    (uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e) = uniformOn K := by
  obtain ⟨c, hc⟩ := map_volume_product e
  have hu : IsProbabilityMeasure (uniformOn (e ⁻¹' (K ×ˢ B))) :=
    uniform_probability (cylinder_body e hK hB)
  have hprob : IsProbabilityMeasure ((uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e)) :=
    Measure.isProbabilityMeasure_map (measurable_fst.comp e.continuous.measurable).aemeasurable
  have hprop : ∃ t : ℝ≥0∞, (uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e) =
       t • (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K := by
    rw [← Measure.map_map measurable_fst e.continuous.measurable, uniformOn,
      Measure.map_smul, ← Measure.restrict_map e.continuous.measurable
        (hK.1.measurableSet.prod hB.1.measurableSet), hc, Measure.restrict_smul,
        ← Measure.prod_restrict, Measure.map_smul, Measure.map_smul, Measure.map_fst_prod,
        smul_smul, smul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hprop
  have ht1 := hprob.measure_univ
  rw [ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at ht1
  rw [ht, ENNReal.eq_inv_of_mul_eq_one_left ht1]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_finance_convex_body_complete_mixability.main := by
  intro h1 h2 d K n hd hK hn
  have h : ∀ (m : ℕ) (A : Set (EuclideanSpace ℝ (Fin m))), 2 ≤ m → IsConvexBody A →
      CompletelyMixable (m+1) (uniformOn A) := by
    intro m A hm hA
    have he : m-1+2 = m+1 := by omega
    have ht := critical h1 h2 hm hA he
    rwa [he] at ht
  let k := n - (d + 1)
  have heq : n = (d + k) + 1 := by unfold k; omega
  let B : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall 0 1
  have hB : IsConvexBody B := by
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩
  let e : EuclideanSpace ℝ (Fin (d + k)) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin])
  have hC := h (d+k) _ (by omega) (cylinder_body e hK hB)
  have hm := mix_linear_image hC ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))).comp
    e.toContinuousLinearMap)
  change CompletelyMixable (d+k+1) ((uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e)) at hm
  rw [cylinder_projection e hK hB, ← heq] at hm
  exact hm

end OMA.R_finance_convex_body_complete_mixability_R3
