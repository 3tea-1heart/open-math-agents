import OMAReductions.R_finance_convex_body_complete_mixability_R2
import Mathlib

/-!
# Finite choices of centres in a cylinder

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
Original statement by @nlhoahiep. This file takes the lower-dimensional
contact step of #399162 as its target. Both geometric inequalities remain
open.

For a fixed set of contacts A, first discharge the case where an entire
balanced tuple can be taken from A. Split the remaining task into contacts
of size at most two and contacts of size between three and d.
In both cases choose a word in a finite set of centres and top contacts.
There are no unknown probability measures in these two hypotheses.

The construction of the test cylinder and the one-point criterion appear at
https://github.com/Magicalliuning/math-research-supplements/blob/43d506f499310d21d7b2e2d436ecf1e7702a072a/increments/geom/Cylinder.md
The positive separation lemma also appears in the author's directional
test proof for the other branch. This file depends on the merged parent
only and includes the full argument needed here.
-/

namespace OMA.R_finance_convex_body_complete_mixability_R2_H1_R1

open OMA.S_finance_convex_body_complete_mixability
open OMA.R_finance_convex_body_complete_mixability_R2
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ (d k : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (A : Finset (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → k+2 = d+1 → IsConvexBody K →
    (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
    (∫ x, x ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) →
    AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) → A.card ≤ d → A.card ≤ 2 →
    (∀ p : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) →
      let s := (k+2) • (∫ x, x ∂uniformOn K) - ∑ i, p i
      ((k+2:ℕ):ℝ) * volume.real (K ∩ (fun x => s-x) ⁻¹' K) < 2 * volume.real K) →
    let n := k+2
    let c := ∫ x, x ∂uniformOn K
    (¬ ∃ p : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) ∧ ∑ i, p i = n • c) →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d) × ℝ)) (r : ℝ), 0 < r →
    let B := ⋃ z ∈ S, Metric.closedBall z r
    B ⊆ K ×ˢ Set.Icc (0:ℝ) 1 →
    ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B →
    ∃ w : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, w i ∈ S ∨ ((w i).1 ∈ A ∧ (w i).2 = 1)) ∧
      dist (∑ i, (w i).1) (n • c) ≤ (n:ℝ)*r ∧
      (n:ℝ)-1 ≤ (∑ i, (w i).2) + (n:ℝ)*r

def H2 : Prop :=
  ∀ (d k : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (A : Finset (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → k+2 = d+1 → IsConvexBody K →
    (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
    (∫ x, x ∂uniformOn K) ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) →
    AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) → A.card ≤ d → 3 ≤ A.card →
    (∀ p : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) →
      let s := (k+2) • (∫ x, x ∂uniformOn K) - ∑ i, p i
      ((k+2:ℕ):ℝ) * volume.real (K ∩ (fun x => s-x) ⁻¹' K) < 2 * volume.real K) →
    let n := k+2
    let c := ∫ x, x ∂uniformOn K
    (¬ ∃ p : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) ∧ ∑ i, p i = n • c) →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d) × ℝ)) (r : ℝ), 0 < r →
    let B := ⋃ z ∈ S, Metric.closedBall z r
    B ⊆ K ×ˢ Set.Icc (0:ℝ) 1 →
    ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B →
    ∃ w : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, w i ∈ S ∨ ((w i).1 ∈ A ∧ (w i).2 = 1)) ∧
      dist (∑ i, (w i).1) (n • c) ≤ (n:ℝ)*r ∧
      (n:ℝ)-1 ≤ (∑ i, (w i).2) + (n:ℝ)*r

namespace Positive
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma price {I : Type} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ)
    {u : ℝ} (hu : ∀ x ≤ (0 : I → ℝ), L x < u) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ x : I → ℝ, L x = ∑ i, a i * x i := by
  classical
  refine ⟨fun i => L (Pi.single i 1),?_,?_⟩
  · intro i
    by_contra! hn
    let t := u / L (Pi.single i 1)
    have hu0 := hu 0 le_rfl
    rw [map_zero] at hu0
    have ht : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu0.le hn.le
    have hle : t • (Pi.single i (1:ℝ) : I → ℝ) ≤ 0 := by
      intro j
      exact mul_nonpos_of_nonpos_of_nonneg ht ((show (0:I → ℝ) ≤ Pi.single i 1 from Pi.single_nonneg.mpr zero_le_one) j)
    have hlt := hu _ hle
    unfold t at hlt
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hlt
    exact hlt.false
  intro x
  calc
    L x = L (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i 1) * x i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul,smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]

variable [CompactSpace X] {I : Type}

theorem simultaneous (T : I → BoundedContinuousFunction X ℝ)
    (h : ∀ (s : Finset I) (a : ↥s → ℝ), (∀ i, 0 ≤ a i) →
      ∃ x : X, ∑ i : ↥s, a i * T i.val x ≤ 0) :
    ∃ p : ProbabilityMeasure X, ∀ i, (∫ x, T i x ∂(p : Measure X)) ≤ 0 := by
  classical
  let C (i : I) := {p : ProbabilityMeasure X | (∫ x, T i x ∂(p : Measure X)) ≤ 0}
  have hc (i : I) : IsClosed (C i) :=
    isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T i))
      continuous_const
  have hs (s : Finset I) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let A (p : ProbabilityMeasure X) (j : ↥s) := ∫ x, T j.val x ∂(p : Measure X)
    have ha : Continuous A := continuous_pi fun j =>
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
    have hv : Convex ℝ (range A) := by
      rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b h₁ h₂ he
      let r : ProbabilityMeasure X :=
        ⟨ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X), by
          constructor
          simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
            ← ENNReal.ofReal_add h₁ h₂,he,ENNReal.ofReal_one]⟩
      refine ⟨r,?_⟩
      funext i
      let f := T i.val
      change (∫ x, f x ∂(ENNReal.ofReal a • (p : Measure X) +
        ENNReal.ofReal b • (q : Measure X))) = a * (∫ x, f x ∂(p : Measure X)) +
          b * (∫ x, f x ∂(q : Measure X))
      rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
          ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
          integral_smul_measure,ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂]
      rfl
    by_cases hd : Disjoint (Iic (0 : ↥s → ℝ)) (range A)
    · obtain ⟨L,u,v,h₁,h₂,h₃⟩ := geometric_hahn_banach_closed_compact
        (convex_Iic _) isClosed_Iic hv (isCompact_range ha) hd
      obtain ⟨a,hn,he⟩ := price L h₁
      obtain ⟨x,hx⟩ := h s a hn
      let p : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
      have hA : A p = fun i => T i.val x := by
        funext i
        exact integral_dirac (T i.val) x
      have hl := (h₁ _ (show (0 : ↥s → ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)).trans
        (h₂.trans (h₃ _ (mem_range_self p)))
      rw [map_zero,hA,he] at hl
      exact (hl.not_ge hx).elim
    obtain ⟨y,hy,p,rfl⟩ := not_disjoint_iff.mp hd
    exact ⟨p,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hy ⟨i,hi⟩⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.inter_iInter_nonempty C hc hs
  exact ⟨p,fun i => mem_iInter.mp hp i⟩

end Positive

variable {d n : ℕ} {K A : Set (EuclideanSpace ℝ (Fin d))} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}

lemma off_closed (ha : IsClosed A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ x ∈ A, f x = 0) →
      (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ) :
    ν.restrict Aᶜ ≤ μ := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_apply hS]
  by_contra! hn
  obtain ⟨D,hd,hc,hlt⟩ := (hS.inter ha.measurableSet.compl).exists_lt_isCompact hn
  obtain ⟨U,hu,ho,hl⟩ := S.exists_isOpen_lt_of_lt (ν D) hlt
  have hh : Disjoint (A ∪ Uᶜ) D := by
    apply disjoint_left.mpr
    intro x hx hxd
    rcases hx with h|h
    · exact (hd hxd).2 h
    · exact h (hu (hd hxd).1)
  obtain ⟨f,h0,h1,hb⟩ := exists_continuous_zero_one_of_isClosed
    (ha.union ho.isClosed_compl) hc.isClosed hh
  have hi (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] : Integrable f ρ := by
    apply Integrable.of_bound f.continuous.aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2
  have hu' : (∫ x, f x ∂μ) ≤ μ.real U := by
    rw [← integral_indicator_one ho.measurableSet]
    apply integral_mono (hi μ) ((integrable_const _).indicator ho.measurableSet)
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hb x).2
    · rw [indicator_of_notMem hx]
      exact (h0 (Or.inr hx)).le
  have hd' : ν.real D ≤ ∫ x, f x ∂ν := by
    rw [← integral_indicator_one hc.measurableSet]
    apply integral_mono ((integrable_const _).indicator hc.measurableSet) (hi ν)
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact (h1 hx).symm.le
    · rw [indicator_of_notMem hx]
      exact (hb x).1
  have he := hs f f.continuous (fun x => (hb x).1) (fun _ hx => h0 (Or.inl hx))
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _) |>.mpr hl).not_ge
    (hd'.trans (he.trans hu'))

set_option maxHeartbeats 1600000 in
lemma recover (hk : IsConvexBody K) (ha : IsClosed A) (hn : 0 < n)
    (h : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ x, 0 ≤ g x) → (∀ x ∈ A, g x = 0) →
      ∃ p : Fin n → EuclideanSpace ℝ (Fin d), ((∀ i, p i ∈ K) ∧ ∑ i, p i = n • ∫ z, z ∂uniformOn K) ∧
        ∑ i, g (p i) ≤ (n:ℝ)*∫ z, g z ∂uniformOn K) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin d))) (π : Measure (Fin n → EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure π ∧
      ν.restrict Aᶜ ≤ uniformOn K ∧
      (∀ i, π.map (fun x => x i) = ν) ∧
      ∀ᵐ x ∂π, (∀ i, x i ∈ K) ∧ ∑ i, x i = n • ∫ y, y ∂uniformOn K := by
  classical
  have := uniformOn_probability hk
  have : NeZero n := ⟨hn.ne'⟩
  let C := {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • ∫ z, z ∂uniformOn K}
  have hc : IsCompact C := fixedSum_compact hk.1 _
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let R := {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ // (∀ i, Continuous (f i)) ∧
    (∀ z, 0 ≤ ∑ i, f i z) ∧ (∀ z ∈ A, ∑ i, f i z = 0)}
  let sumPrice (g : R) (z : EuclideanSpace ℝ (Fin d)) := ∑ i, g.val i z
  let excess (g : R) (x : Fin n → EuclideanSpace ℝ (Fin d)) :=
    (∑ i, g.val i (x i)) - ∫ z, sumPrice g z ∂uniformOn K
  have sum_cont (g : R) : Continuous (sumPrice g) :=
    continuous_finsetSum _ fun i _ => g.property.1 i
  have excess_cont (g : R) : Continuous (excess g) :=
    (continuous_finsetSum _ fun i _ => (g.property.1 i).comp (continuous_apply i)).sub continuous_const
  let T (g : R) : BoundedContinuousFunction C ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : C => excess g x.val,
      (excess_cont g).comp continuous_subtype_val⟩
  have hT (s : Finset R) (a : ↥s → ℝ) (ha' : ∀ j, 0 ≤ a j) :
      ∃ x : C, ∑ j : ↥s, a j * T j.val x ≤ 0 := by
    let f (z : EuclideanSpace ℝ (Fin d)) := ∑ j : ↥s, a j * sumPrice j.val z
    have hf : Continuous f := continuous_finsetSum _ fun j _ =>
      (continuous_const (y := a j)).mul (sum_cont j.val)
    have h0 (z) : 0 ≤ f z :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha' j) (j.val.property.2.1 z)
    have hh (z) (hz : z ∈ A) : f z = 0 :=
      Finset.sum_eq_zero fun j _ => by unfold sumPrice; rw [j.val.property.2.2 z hz,mul_zero]
    obtain ⟨x,hx,he⟩ := h f hf h0 hh
    let S (k : Fin n) := ∑ j : ↥s, a j * (∑ i, j.val.val i (x (i+k)))
    let b := ∫ z, f z ∂uniformOn K
    have hsum : ∑ k, S k ≤ ∑ _ : Fin n, b := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) he
      unfold S f sumPrice
      rw [Finset.sum_comm,Finset.sum_comm (f := fun i : Fin n =>
        fun j : ↥s => a j * (∑ l, j.val.val l (x i)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,
        Finset.sum_comm (f := fun k : Fin n => fun i => j.val.val i (x k))]
      exact congrArg (a j * ·) (Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp (Equiv.addLeft i) (fun l => j.val.val i (x l)))
    obtain ⟨k,_,hmin⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    refine ⟨⟨fun i => x (i+k),fun _ => hx.1 _,(Equiv.sum_comp (Equiv.addRight k) x).trans hx.2⟩,?_⟩
    change (∑ j : ↥s, a j * excess j.val (fun i => x (i+k))) ≤ 0
    have hb : b = ∑ j : ↥s, a j * ∫ z, sumPrice j.val z ∂uniformOn K := by
      unfold b f
      rw [integral_finsetSum _ (fun j _ => (int_on_body hk (sum_cont j.val)).const_mul (a j))]
      simp only [integral_const_mul]
    simp only [excess,mul_sub,Finset.sum_sub_distrib,← hb]
    exact sub_nonpos.mpr hmin

  obtain ⟨p,hp⟩ := Positive.simultaneous T hT
  let π := (p : Measure C).map (Subtype.val : C → Fin n → EuclideanSpace ℝ (Fin d))
  have hsub : Measurable (Subtype.val : C → Fin n → EuclideanSpace ℝ (Fin d)) := measurable_subtype_coe
  have hπ : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map hsub.aemeasurable
  have hx : ∀ᵐ x ∂π, x ∈ C :=
    (ae_map_iff hsub.aemeasurable hc.measurableSet).mpr (Eventually.of_forall fun x => x.property)
  have ht (g : R) : (∫ x, excess g x ∂π) ≤ 0 := by
    unfold π
    rw [integral_map hsub.aemeasurable (excess_cont g).aestronglyMeasurable]
    exact hp g
  let singlePrice (i : Fin n) (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin n) (z : EuclideanSpace ℝ (Fin d)) :=
    if j = i then f z else 0
  have sum_one (i : Fin n) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
      ∑ j, singlePrice i f j (x j) = f (x i) := by simp [singlePrice]

  have total_one (i : Fin n) (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
      ∑ j, singlePrice i f j z = f z := by simp [singlePrice]

  have single_cont (i : Fin n) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (j : Fin n) :
      Continuous (singlePrice i f j) := by
    by_cases h : j = i
    · rw [show singlePrice i f j = f from funext fun _ => if_pos h]
      exact hf
    rw [show singlePrice i f j = (fun _ => 0) from funext fun _ => if_neg h]
    exact continuous_const

  have compare_rows
      (i j : Fin n) (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
      (∫ x, f x ∂π.map (fun x => x i)) ≤ ∫ x, f x ∂π.map (fun x => x j) := by
    let g (l : Fin n) (z : EuclideanSpace ℝ (Fin d)) := singlePrice i f l z - singlePrice j f l z
    have hg (z) : ∑ l, g l z = 0 := by
      unfold g
      rw [Finset.sum_sub_distrib,total_one,total_one,sub_self]
    let r : R := ⟨g,fun l =>
      (single_cont i f.continuous l).sub (single_cont j f.continuous l),
      fun z => (hg z).ge,fun z _ => hg z⟩
    have he (x) : excess r x = f (x i) - f (x j) := by
      change (∑ l, g l (x l)) - (∫ z, ∑ l, g l z ∂uniformOn K) = _
      simp only [hg,integral_zero,sub_zero]
      unfold g
      rw [Finset.sum_sub_distrib,sum_one,sum_one]
    have hi (l : Fin n) : Integrable (fun x => f (x l)) π :=
      (f.integrable (π.map (fun x : Fin n → EuclideanSpace ℝ (Fin d) => x l))).comp_measurable (measurable_pi_apply l)
    have hl := ht r
    simp only [he] at hl
    rw [integral_sub (hi i) (hi j),sub_nonpos] at hl
    rw [integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (measurable_pi_apply j).aemeasurable f.continuous.aestronglyMeasurable]
    exact hl

  have hm (i : Fin n) : IsProbabilityMeasure (π.map (fun x => x i)) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  let j : Fin n := ⟨0,hn⟩
  let ν := π.map (fun x => x j)
  have : IsProbabilityMeasure ν := hm j
  have hs : ∀ᵐ y ∂ν, y ∈ K :=
    (ae_map_iff (μ := π) (f := fun x => x j) (p := fun y => y ∈ K)
      (measurable_pi_apply j).aemeasurable hk.1.measurableSet).mpr (hx.mono fun _ hh => hh.1 j)
  refine ⟨ν,π,inferInstance,hπ,?_,fun i => ?_,hx⟩
  · apply off_closed ha
    intro f hf hf0 hv
    let r : R := ⟨singlePrice j f,single_cont j hf,
      fun z => (total_one j f z).symm ▸ hf0 z,fun z hz => (total_one j f z).trans (hv z hz)⟩
    have he (x) : excess r x = f (x j) - ∫ z, f z ∂uniformOn K := by
      unfold excess
      rw [show sumPrice r = f from funext (total_one j f)]
      exact congrArg (· - ∫ z, f z ∂uniformOn K) (sum_one j f x)
    have hb := ht r
    simp only [he] at hb
    have hi : Integrable (fun x => f (x j)) π :=
      (int_on_support hk.1 hs hf).comp_measurable (measurable_pi_apply j)
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
      sub_nonpos] at hb
    unfold ν
    rw [integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]
    exact hb
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    exact fun f => (compare_rows i j f).antisymm (compare_rows j i f)

section Approximation
variable {B : Set (EuclideanSpace ℝ (Fin d) × ℝ)}

lemma lower_volume (hk : IsConvexBody K) (hn : 0 < n) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 < a)
    (hv : (n:ℝ) * (∫ x, g x ∂uniformOn K) < a) :
    let B := (K ×ˢ Icc (0:ℝ) 1) ∩ {p | g p.1 ≤ (1-p.2)*a}
    ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B := by
  let B := (K ×ˢ Icc (0:ℝ) 1) ∩ {p | g p.1 ≤ (1-p.2)*a}
  have hb : MeasurableSet B := (hk.1.measurableSet.prod measurableSet_Icc).inter
    (isClosed_le (hg.comp continuous_fst) (by fun_prop)).measurableSet
  let ρ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    rw [show ρ = volume.restrict (Icc (0:ℝ) 1) from rfl,Measure.restrict_apply_univ,
      Real.volume_Icc]
    simp
  have hsub : B ⊆ K ×ˢ Icc (0:ℝ) 1 := inter_subset_left
  let f (x : EuclideanSpace ℝ (Fin d)) := ρ.real (Prod.mk x ⁻¹' B)
  have hm : Measurable f := (measurable_measure_prodMk_left hb).ennreal_toReal
  have hu := uniformOn_probability hk
  have hi : Integrable f (uniformOn K) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f x from ENNReal.toReal_nonneg)]
      exact measureReal_le_one
  have hvol : (∫ x, f x ∂uniformOn K) = volume.real B / volume.real K := by
    have he : ((uniformOn K).prod ρ).real B = ∫ x, f x ∂uniformOn K := by
      rw [Measure.real,Measure.prod_apply hb]
      unfold f
      simp only [Measure.real]
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        (measurable_measure_prodMk_left hb).ennreal_toReal.aestronglyMeasurable]
      simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← he,uniformOn,show ρ = volume.restrict (Icc (0:ℝ) 1) from rfl,
      Measure.prod_smul_left,Measure.prod_restrict,measureReal_def,Measure.smul_apply,
      smul_eq_mul,← Measure.volume_eq_prod,
      Measure.restrict_apply hb,inter_eq_self_of_subset_left hsub,ENNReal.toReal_mul,
      ENNReal.toReal_inv,← measureReal_def,← measureReal_def,div_eq_inv_mul]
  have hf (x) (hx : x ∈ K) : 1-g x/a ≤ f x := by
    rcases le_or_gt (1-g x/a) 0 with h|h
    · exact h.trans ENNReal.toReal_nonneg
    have h₁ : Icc 0 (1-g x/a) ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc_right (sub_le_self _ (div_nonneg (hg0 x) ha.le))
    have h₂ : Icc 0 (1-g x/a) ⊆ Prod.mk x ⁻¹' B := by
      intro t ht
      refine ⟨⟨hx,h₁ ht⟩,?_⟩
      change g x ≤ (1-t)*a
      exact (div_le_iff₀ ha).mp (by linarith [ht.2])
    have h₃ := measureReal_mono (μ := ρ) h₂
    have h₄ : ρ.real (Icc 0 (1-g x/a)) = 1-g x/a := by
      unfold ρ
      rw [measureReal_def,Measure.restrict_apply measurableSet_Icc,
        inter_eq_self_of_subset_left h₁,← measureReal_def,Real.volume_real_Icc,
        sub_zero,max_eq_left h.le]
    rwa [h₄] at h₃
  have hh := integral_mono_ae ((integrable_const (1:ℝ)).sub ((int_on_body hk hg).div_const a))
    hi ((uniformOn_ae hk.1).mono hf)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const _) ((int_on_body hk hg).div_const _),
    integral_const,probReal_univ,one_smul,integral_div,hvol] at hh
  have hnp : 0 < (n:ℝ) := by positivity
  have hle : 1-1/(n:ℝ) < volume.real B / volume.real K := by
    apply lt_of_lt_of_le _ hh
    rw [sub_lt_sub_iff_left,div_lt_div_iff₀ ha hnp,one_mul,mul_comm]
    exact hv
  have hp := body_real_pos hk
  rw [lt_div_iff₀ hp,show (1-1/(n:ℝ))*volume.real K =
    ((n:ℝ)-1)*volume.real K/n by field_simp,div_lt_iff₀ hnp,mul_comm (volume.real B)] at hle
  exact hle

lemma inner_large (hk : IsConvexBody K) (hn : 0 < n) (hb : IsCompact B)
    (hs : B ⊆ K ×ˢ (Icc (0:ℝ) 1))
    (hl : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B) :
    ∃ D ⊆ B, IsCompact D ∧ D ⊆ interior (K ×ˢ (Icc (0:ℝ) 1)) ∧
      ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real D := by
  let C := K ×ˢ (Icc (0:ℝ) 1)
  have hC : Convex ℝ C := hk.2.1.prod (convex_Icc _ _)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hf : ∀ᵐ p ∂volume, p ∉ frontier C := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hC.addHaar_frontier volume
  have he : (B ∩ interior C : Set (EuclideanSpace ℝ (Fin d) × ℝ)) =ᵐ[volume] B := by
    filter_upwards [hf] with p hp
    exact propext ⟨fun h => h.1,fun h => ⟨h,by
      by_contra hh
      exact hp ⟨subset_closure (hs h),hh⟩⟩⟩
  have hpos : 0 < (n:ℝ) := by positivity
  have hnn : 0 ≤ ((n:ℝ)-1)*volume.real K / (n:ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) measureReal_nonneg) hpos.le
  have hm : ((n:ℝ)-1)*volume.real K / (n:ℝ) < volume.real (B ∩ interior C) := by
    rw [measureReal_congr he,div_lt_iff₀ hpos,mul_comm (volume.real B)]
    exact hl
  have ht : volume (B ∩ interior C) ≠ ⊤ := by
    rw [measure_congr he]; exact hb.measure_lt_top.ne
  obtain ⟨D,hD,hd,hbig⟩ := (hb.measurableSet.inter isOpen_interior.measurableSet
    ).exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal hnn ht).mpr hm)
  have hh := (ENNReal.ofReal_lt_iff_lt_toReal hnn hd.measure_lt_top.ne).mp hbig
  rw [div_lt_iff₀ hpos] at hh
  exact ⟨D,hD.trans inter_subset_left,hd,hD.trans inter_subset_right,
    by rw [mul_comm (n:ℝ) (volume.real D)]; exact hh⟩

lemma finite_cover (hk : IsConvexBody K) (hn : 0 < n) (hb : IsCompact B)
    (hs : B ⊆ K ×ˢ (Icc (0:ℝ) 1))
    (hl : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d) × ℝ)) (r : ℝ), 0 < r ∧ r ≤ ε ∧ (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) ⊆ B ∧
      (⋃ z ∈ S, closedBall z r) ⊆ K ×ˢ (Icc (0:ℝ) 1) ∧
      ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real ((⋃ z ∈ S, closedBall z r)) := by
  obtain ⟨D,hD,hd,hi,hbig⟩ := inner_large hk hn hb hs hl
  obtain ⟨δ,hδ,hu⟩ := hd.exists_thickening_subset_open isOpen_interior hi
  let r := min ε (δ/2)
  have hr : 0 < r := lt_min hε (by linarith)
  have hrs : r < δ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨S,hS,hf,hcov⟩ := hd.finite_cover_balls hr
  let T := hf.toFinset
  have he : (T : Set (EuclideanSpace ℝ (Fin d) × ℝ)) = S := hf.coe_toFinset
  have hsub : D ⊆ (⋃ z ∈ T, closedBall z r) := by
    intro x hx
    obtain ⟨p,hp,hh⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨p,hf.mem_toFinset.mpr hp,ball_subset_closedBall hh⟩
  have hfin : IsCompact (⋃ z ∈ T, closedBall z r) :=
    T.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  refine ⟨T,r,hr,min_le_left _ _,he.subset.trans (hS.trans hD),?_,
    hbig.trans_le (mul_le_mul_of_nonneg_left
      (measureReal_mono hsub hfin.measure_lt_top.ne) (Nat.cast_nonneg _))⟩
  intro x hx
  obtain ⟨p,hp,hh⟩ := mem_iUnion₂.mp hx
  exact interior_subset (hu (mem_thickening_iff.mpr
    ⟨p,hS (hf.mem_toFinset.mp hp),(mem_closedBall.mp hh).trans_lt hrs⟩))

lemma choose_word (hk : IsConvexBody K) (hn : 0 < n) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (h : ∀ (S : Finset (EuclideanSpace ℝ (Fin d) × ℝ)) (r : ℝ), 0 < r →
      let D := ⋃ z ∈ S, closedBall z r
      D ⊆ K ×ˢ Icc (0:ℝ) 1 →
      ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real D →
      ∃ w : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, w i ∈ S ∨ ((w i).1 ∈ A ∧ (w i).2 = 1)) ∧
        dist (∑ i, (w i).1) (n • ∫ z, z ∂uniformOn K) ≤ (n:ℝ)*r ∧
        (n:ℝ)-1 ≤ (∑ i, (w i).2) + (n:ℝ)*r)
    (hb : IsCompact B) (hs : B ⊆ K ×ˢ Icc (0:ℝ) 1) (hf : ∀ x ∈ A, (x,1) ∈ B)
    (hl : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, p i ∈ B) ∧
      (∑ i, (p i).1) = n • (∫ z, z ∂uniformOn K) ∧ (n:ℝ)-1 ≤ ∑ i, (p i).2 := by
  let eps (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have eps_pos (m) : 0 < eps m := by unfold eps; positivity
  have eps_zero : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c₀ := ∫ z, z ∂uniformOn K
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hwords (m : ℕ) : ∃ w : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, w i ∈ B) ∧
      dist (∑ i, (w i).1) (n • c₀) ≤ (n:ℝ)*eps m ∧
      (n:ℝ)-1 ≤ (∑ i, (w i).2) + n*eps m := by
    obtain ⟨S,r,hr,hr',hs,hs',hv⟩ := finite_cover hk hn hb hs hl (eps_pos m)
    obtain ⟨w,hw,hw₁,hw₂⟩ := h S r hr hs' hv
    have he := mul_le_mul_of_nonneg_left hr' hp.le
    refine ⟨w,fun i => ?_,hw₁.trans he,hw₂.trans (add_le_add le_rfl he)⟩
    rcases hw i with ha|ha
    · exact hs ha
    have hi := hf _ ha.1
    rw [← ha.2] at hi
    exact hi
  choose w hw h₁ h₂ using hwords
  obtain ⟨p,hp',φ,hφ,ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hb)).isSeqCompact
    (x := w) hw
  have hlim := (eps_zero.comp hφ.tendsto_atTop).const_mul (n:ℝ)
  rw [mul_zero] at hlim
  refine ⟨p,hp',?_,?_⟩
  · have hc : Continuous (fun q : Fin n → EuclideanSpace ℝ (Fin d) × ℝ =>
        dist (∑ i, (q i).1) (n • c₀)) := by fun_prop
    have he := le_of_tendsto_of_tendsto ((hc.tendsto p).comp ht) hlim
      (Eventually.of_forall fun m => h₁ (φ m))
    exact dist_eq_zero.mp (he.antisymm dist_nonneg)
  · have hc : Continuous (fun q : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => ∑ i, (q i).2) := by fun_prop
    have he := ((hc.tendsto p).comp ht).add hlim
    rw [add_zero] at he
    exact ge_of_tendsto he (Eventually.of_forall fun m => h₂ (φ m))

end Approximation

theorem main : H1 → H2 → OMA.R_finance_convex_body_complete_mixability_R2.H1 := by
  intro h₁ h₂ d k K A hd he hk hA hc hi ha hr
  let n := k+2
  let c := ∫ z, z ∂uniformOn K
  have hn : 0 < n := by unfold n; omega
  apply recover hk A.finite_toSet.isClosed hn
  intro g hg hg0 hzero
  by_cases ha' : ∃ p : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ A) ∧ ∑ i, p i = n • c
  · obtain ⟨p,hp,heq⟩ := ha'
    refine ⟨p,⟨fun i => hA (hp i),heq⟩,?_⟩
    rw [Finset.sum_eq_zero (fun i _ => hzero _ (hp i))]
    exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hg0)
  by_contra! hbad
  let C := {x : Fin n → EuclideanSpace ℝ (Fin d) | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • c}
  have ht : ∀ x ∈ C, (n:ℝ)*(∫ z, g z ∂uniformOn K) < ∑ i, g (x i) := by
    intro x hx
    exact hbad x hx
  have hne : C.Nonempty := ⟨fun _ => c,fun _ => center_mem hk,by simp⟩
  have hcc : IsCompact C := fixedSum_compact hk.1 _
  obtain ⟨x,hx,hmin⟩ := hcc.exists_isMinOn hne
    (show Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) => ∑ i, g (x i)) from
      continuous_finsetSum _ fun i _ => hg.comp (continuous_apply i)).continuousOn
  obtain ⟨a,hl,hu⟩ := exists_between (ht x hx)
  have hp : 0 < a := (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg hg0)).trans_lt hl
  let B := (K ×ˢ Icc (0:ℝ) 1) ∩ {p | g p.1 ≤ (1-p.2)*a}
  have hb : IsCompact B := (hk.1.prod isCompact_Icc).inter_right
    (isClosed_le (hg.comp continuous_fst) (by fun_prop))
  have hv : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B :=
    lower_volume hk hn hg hg0 hp hl
  have hf (z) (hz : z ∈ A) : (z,1) ∈ B :=
    ⟨⟨hA hz,zero_le_one,le_rfl⟩,show g z ≤ (1-1)*a by rw [hzero _ hz,sub_self,zero_mul]⟩
  have hh := choose_word hk hn A (by
    rcases le_or_gt A.card 2 with h|h
    · exact h₁ d k K A hd he hk hA hc hi ha h hr ha'
    · exact h₂ d k K A hd he hk hA hc hi ha h hr ha') hb inter_subset_left hf hv
  obtain ⟨p,hp',hs,ht'⟩ := hh
  have hq (i) : g (p i).1 ≤ (1-(p i).2)*a := (hp' i).2
  have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => hq i
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hle
  have hw : ∑ i, g (p i).1 ≤ a :=
    hle.trans (mul_le_of_le_one_left hp.le (by linarith only [ht']))
  have hpc : (fun i => (p i).1) ∈ C := ⟨fun i => (hp' i).1.1,hs⟩
  exact hu.not_ge ((hmin hpc).trans hw)

end OMA.R_finance_convex_body_complete_mixability_R2_H1_R1
