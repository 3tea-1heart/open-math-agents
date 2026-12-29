import OMAStatements.S_finance_convex_body_complete_mixability
import Mathlib

/-!
# Contact sets and reflected volume in Wang's fifth problem

Source: R. Wang, https://arxiv.org/abs/1411.6190, Section 2.5.
Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex. Statement by @nlhoahiep.
The final cylinder argument is from the author's critical-count reduction and
the observation of @JasonZhu314, board note 3240646. This file is independent
of that submission. The earlier compact moment argument and the new
contact and reflection arguments are available with a broader packing result:
https://github.com/Magicalliuning/math-research-supplements/tree/d6954077dd7d7cf25572a935152748dda2d03065/increments/geom

The two open tasks ask for relaxed laws for lower-dimensional and full-dimensional
simplices of contacts, respectively. Their vertices may carry arbitrary atoms.
Only away from those points must the common marginal be dominated by uniform
volume. The reflection test removes cases in which any prefix has a large
enough region for the last two entries. No positive density is imposed on a
coupling. Neither of the two geometric tasks is asserted here.
-/

namespace OMA.R_finance_convex_body_complete_mixability_R2

open OMA.S_finance_convex_body_complete_mixability
open MeasureTheory Set Topology Filter
open scoped ENNReal

def H1 : Prop :=
  ∀ (d k : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (A : Finset (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → k+2 = d+1 → IsConvexBody K →
    (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
    (∫ x, x ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) →
    AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) → A.card ≤ d →
    (∀ p : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) →
      let s := (k+2) • (∫ x, x ∂uniformOn K) - ∑ i, p i
      ((k+2:ℕ):ℝ) * volume.real (K ∩ (fun x => s-x) ⁻¹' K) < 2 * volume.real K) →
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin d))) (π : Measure (Fin (k+2) → EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure π ∧
      ν.restrict (A : Set (EuclideanSpace ℝ (Fin d)))ᶜ ≤ uniformOn K ∧
      (∀ i, π.map (fun x => x i) = ν) ∧
      ∀ᵐ x ∂π, (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • ∫ y, y ∂uniformOn K

def H2 : Prop :=
  ∀ (d k : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (A : Finset (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → k+2 = d+1 → IsConvexBody K →
    (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
    (∫ x, x ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) →
    AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) → A.card = d+1 →
    (∀ p : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) →
      let s := (k+2) • (∫ x, x ∂uniformOn K) - ∑ i, p i
      ((k+2:ℕ):ℝ) * volume.real (K ∩ (fun x => s-x) ⁻¹' K) < 2 * volume.real K) →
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

lemma lens_compact (hk : IsCompact K) (s : EuclideanSpace ℝ (Fin d)) : IsCompact ((K ∩ (fun x => s-x) ⁻¹' K)) :=
  hk.inter_right (hk.isClosed.preimage (continuous_const.sub continuous_id))

theorem lens_integral (g : EuclideanSpace ℝ (Fin d) → ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    (∫ x in (K ∩ (fun x => s-x) ⁻¹' K), g (s-x)) = ∫ x in (K ∩ (fun x => s-x) ⁻¹' K), g x := by
  let f := MeasurableEquiv.subLeft s
  have hp : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume s).comp (Measure.measurePreserving_neg volume)
  have he : f ⁻¹' (K ∩ (fun x => s-x) ⁻¹' K) = (K ∩ (fun x => s-x) ⁻¹' K) := by
    ext x
    change (s-x ∈ K ∧ s-(s-x) ∈ K) ↔ x ∈ K ∧ s-x ∈ K
    rw [sub_sub_cancel,and_comm]
  have hi := hp.setIntegral_preimage_emb f.measurableEmbedding g ((K ∩ (fun x => s-x) ⁻¹' K))
  rwa [he] at hi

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

lemma pair_bound (hk : IsConvexBody K) (hg : Continuous g) {m : ℝ}
    (hm : ∀ x ∈ {x : Fin (k+2) → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = (k+2) • (∫ y, y ∂uniformOn K)}, m ≤ ∑ i, g (x i))
    (p : Fin k → EuclideanSpace ℝ (Fin d)) (hp : ∀ i, p i ∈ K) :
    (m - ∑ i, g (p i)) * volume.real ((K ∩ (fun x => ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i)-x) ⁻¹' K)) ≤
      2 * ∫ x in (K ∩ (fun x => ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i)-x) ⁻¹' K), g x := by
  let s := ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i)
  have hl := lens_compact hk.1 s
  have hg1 : IntegrableOn g ((K ∩ (fun x => s-x) ⁻¹' K)) := hg.continuousOn.integrableOn_compact hl
  have hg2 : IntegrableOn (fun x => g (s-x)) ((K ∩ (fun x => s-x) ⁻¹' K)) :=
    (hg.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hl
  have hle (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ (K ∩ (fun x => s-x) ⁻¹' K)) : m - ∑ i, g (p i) ≤ g x + g (s-x) := by
    have h := hm _ (pair_completion hp hx)
    rw [Fin.sum_univ_add] at h
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact sub_le_iff_le_add'.mpr h
  have hi : IntegrableOn (fun _ => m - ∑ i, g (p i)) ((K ∩ (fun x => s-x) ⁻¹' K)) :=
    integrableOn_const hl.measure_lt_top.ne
  have hj : IntegrableOn (fun x => g x + g (s-x)) ((K ∩ (fun x => s-x) ⁻¹' K)) := hg1.add hg2
  have h := setIntegral_mono_on hi hj hl.measurableSet hle
  rw [setIntegral_const,smul_eq_mul,integral_add hg1 hg2,lens_integral,mul_comm,← two_mul] at h
  exact h

theorem critical (h₁ : H1) (h₂ : H2) (hd : 2 ≤ d) (hk : IsConvexBody K)
    (he : k+2 = d+1) : CompletelyMixable (k+2) (uniformOn K) := by
  by_contra hfail
  obtain ⟨A,g,⟨ha,hc,hi,hcard⟩,hg,h0,hv,hs⟩ := gap_of_failure hk (by omega) hfail
  obtain ⟨m,hm,hb,hmin⟩ := gap_minimum hk hg h0 hs
  have hsmall (p : Fin k → EuclideanSpace ℝ (Fin d)) (hp : ∀ i, p i ∈ A) :
      ((k+2:ℕ):ℝ) * volume.real ((K ∩ (fun x => ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i)-x) ⁻¹' K)) < 2 * volume.real K := by
    have ht := pair_bound hk hg hmin p (fun i => ha (hp i))
    simp only [fun i => (hv _ (hp i)).self_of_nhds,Finset.sum_const_zero,sub_zero] at ht
    have hgf : IntegrableOn g K := hg.continuousOn.integrableOn_compact hk.1
    have hl : (∫ x in (K ∩ (fun x => ((k+2) • (∫ y, y ∂uniformOn K) - ∑ i, p i)-x) ⁻¹' K), g x) ≤ ∫ x in K, g x :=
      setIntegral_mono_set hgf (Eventually.of_forall h0) (Eventually.of_forall fun _ h => h.1)
    have hh := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ 2 by norm_num))) (Nat.cast_nonneg (α := ℝ) (k+2))
    apply (mul_lt_mul_iff_of_pos_left hm).mp
    linarith only [hh,hb]
  rcases lt_or_eq_of_le hcard with hlt|heq
  · obtain ⟨ν,π,hν,hπ,hdom,hmarg,hx⟩ := h₁ d k K A hd he hk ha hc hi (by omega) hsmall
    exact no_relaxed hk hg h0 hv hs hdom hmarg hx
  · obtain ⟨ν,π,hν,hπ,hdom,hmarg,hx⟩ := h₂ d k K A hd he hk ha hc hi heq hsmall
    exact no_relaxed hk hg h0 hv hs hdom hmarg hx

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

end OMA.R_finance_convex_body_complete_mixability_R2
