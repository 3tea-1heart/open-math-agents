import OMAReductions.R_finance_convex_body_complete_mixability_R2
import Mathlib

/-!
# Finite directional tests for the full simplex step

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
The original Wang statement is by @nlhoahiep. This file uses the merged
reduction in #399162, without invoking its conditional conclusion.

H1 concerns planar polygons and H2 concerns higher-dimensional polytopes.
Each asks for one tuple for each finite list of projected absolute deviations
minus a single fixed quadratic term. A normal in the list must support the
polytope at some offset. A supporting plane can be redundant. Multipliers
are absorbed into the forms and their offsets. Neither hypothesis requires
a coupling or a choice consistent between tests.

The proof retains the test normals while approximating the body. A
finite-dimensional separation argument then gives one law with one-sided
inequalities on all rows. A reverse trace bound forces equality of every
projected law, hence of the full marginals. This yields the uniform law
itself as the allowed marginal in the parent step.

Full derivation, the converse, the finite candidate lemma and related work
including Cramer-Wold and lift zonoids:
https://github.com/Magicalliuning/math-research-supplements/blob/37a700ffcc9df32cee95b69098024c50cff7cdde/increments/geom/Widths.md
The two finite-test inequalities remain open.
-/

namespace OMA.R_finance_convex_body_complete_mixability_R2_H2_R1

open OMA.S_finance_convex_body_complete_mixability
open OMA.R_finance_convex_body_complete_mixability_R2
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

def H1 : Prop :=
  ∀ (d : ℕ), d = 2 →
    ∀ S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)),
    let P := {x : EuclideanSpace ℝ (Fin d) | ∀ a ∈ S, a.1 x ≤ a.2}
    IsConvexBody P →
    (∀ a ∈ S, ∃ x ∈ P, a.1 x = a.2) →
    ∀ (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)), (∀ i, ∃ t, ((q i).1,t) ∈ S) →
    let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    ∃ x : Fin (d+1) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ P) ∧
      (∑ i, x i) = (d+1) • (∫ z, z ∂uniformOn P) ∧
      (∑ i, f (x i)) ≤ ((d+1:ℕ):ℝ) * ∫ z, f z ∂uniformOn P

def H2 : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    ∀ S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)),
    let P := {x : EuclideanSpace ℝ (Fin d) | ∀ a ∈ S, a.1 x ≤ a.2}
    IsConvexBody P →
    (∀ a ∈ S, ∃ x ∈ P, a.1 x = a.2) →
    ∀ (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)), (∀ i, ∃ t, ((q i).1,t) ∈ S) →
    let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    ∃ x : Fin (d+1) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ P) ∧
      (∑ i, x i) = (d+1) • (∫ z, z ∂uniformOn P) ∧
      (∑ i, f (x i)) ≤ ((d+1:ℕ):ℝ) * ∫ z, f z ∂uniformOn P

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

section RealLine
variable {μ ν : Measure ℝ} {B : ℝ}
lemma abs_int [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
    Integrable (fun x => |x-t|) μ := by
  apply Integrable.of_bound (by fun_prop) (B+|t|)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (add_le_add hx le_rfl)

lemma sq_int [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) :
    Integrable (fun x => x^2) μ := by
  apply Integrable.of_bound (by fun_prop) (B^2)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx _)

lemma pot_cont [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) : Continuous (fun t => ∫ x, |x-t| ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,
    ← integral_sub (abs_int hμ s) (abs_int hμ t),← Real.norm_eq_abs]
  have ht := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => |x-s| - |x-t|) (C := |s-t|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_left,
        abs_sub_comm]))
  simpa only [probReal_univ,mul_one] using ht

lemma area_id {x : ℝ} (hx : |x| ≤ B) :
    (∫ t in -B..B, |x-t|) = x^2+B^2 := by
  have hc : Continuous (fun t => |x-t|) := by fun_prop
  obtain ⟨l,r⟩ := abs_le.mp hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-B) x) (hc.intervalIntegrable x B)]
  have h1 : (∫ t in -B..x, |x-t|) = ∫ t in -B..x, x-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le l] at ht
    exact abs_of_nonneg (sub_nonneg.mpr ht.2)
  have h2 : (∫ t in x..B, |x-t|) = ∫ t in x..B, t-x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le r] at ht
    exact (abs_of_nonpos (sub_nonpos.mpr ht.1)).trans (neg_sub _ _)
  rw [h1,h2,intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  change (x - -B)*x - (∫ t in -B..x, t) + ((∫ t in x..B, t) - (B-x)*x) = _
  rw [integral_id,integral_id]
  ring

lemma area_pot [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (hb : 0 < B) :
    (∫ t in -B..B, (∫ x, |x-t| ∂μ)) = (∫ x, x^2 ∂μ) + B^2 := by
  have hle : -B ≤ B := by linarith
  let ρ : Measure ℝ := volume.restrict (Ioc (-B) B)
  have : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hi : Integrable (Function.uncurry fun t x : ℝ => |x-t|) (ρ.prod μ) := by
    apply Integrable.of_bound (by unfold Function.uncurry; fun_prop) (B+B)
    have hh : ∀ᵐ t ∂ρ, |t| ≤ B := (ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => abs_le.mpr ⟨ht.1.le,ht.2⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
      Measure.quasiMeasurePreserving_snd.ae hμ] with p hp hq
    rw [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hq hp)
  rw [intervalIntegral.integral_of_le hle]
  rw [integral_integral_swap hi]
  have he : (∫ x, ∫ t, |x-t| ∂ρ ∂μ) = (∫ x, x^2+B^2 ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    rw [← area_id hx,intervalIntegral.integral_of_le hle]
  rw [he,integral_add (sq_int hμ) (integrable_const _),integral_const,probReal_univ,one_smul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem square_le (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, (∫ x, |x-t| ∂μ) ≤ (∫ x, |x-t| ∂ν)) : (∫ x, x^2 ∂μ) ≤ ∫ x, x^2 ∂ν := by
  let R := |B|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : B ≤ R := (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
  have he := intervalIntegral.integral_mono_on (μ := volume) (show -R ≤ R by linarith)
    ((pot_cont hm).intervalIntegrable _ _) ((pot_cont hn).intervalIntegrable _ _)
    (fun t _ => h t)
  rw [area_pot (hm.mono fun _ hx => hx.trans hb) hr,
    area_pot (hn.mono fun _ hx => hx.trans hb) hr] at he
  exact le_of_add_le_add_right he

theorem pot_exact (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, (∫ x, |x-t| ∂μ) ≤ (∫ x, |x-t| ∂ν))
    (hs : (∫ x, x^2 ∂ν) ≤ ∫ x, x^2 ∂μ) (t : ℝ) : (∫ x, |x-t| ∂μ) = (∫ x, |x-t| ∂ν) := by
  let R := |B|+|t|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : B ≤ R := by unfold R; linarith [le_abs_self B,abs_nonneg t]
  have ht : t ∈ Icc (-R) R := abs_le.mp (by unfold R; linarith [abs_nonneg B])
  refine (h t).eq_or_lt.resolve_right fun hlt => ?_
  have he := intervalIntegral.integral_pos (f := fun u => (∫ x, |x-u| ∂ν) - (∫ x, |x-u| ∂μ))
    (show -R < R by linarith) ((pot_cont hn).sub (pot_cont hm)).continuousOn
    (fun u _ => sub_nonneg.mpr (h u)) ⟨t,ht,sub_pos.mpr hlt⟩
  rw [intervalIntegral.integral_sub ((pot_cont hn).intervalIntegrable _ _)
    ((pot_cont hm).intervalIntegrable _ _),area_pot (hn.mono fun _ hx => hx.trans hb) hr,
      area_pot (hm.mono fun _ hx => hx.trans hb) hr] at he
  linarith

lemma law_of_pot (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t : ℝ, (∫ x, |x-t| ∂μ) = ∫ x, |x-t| ∂ν) : μ = ν := by
  let eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let diff (t : ℝ) (n : ℕ) (x : ℝ) := (|x-(t+eps n)|-|x-t|) / eps n
  let signAt (t x : ℝ) := if x ≤ t then (1:ℝ) else -1
  have eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

  have diff_le (t : ℝ) (n : ℕ) (x : ℝ) : ‖diff t n x‖ ≤ 1 := by
    unfold diff
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (eps_pos n),div_le_iff₀ (eps_pos n),one_mul]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [show x-(t+eps n)-(x-t) = -eps n by ring,abs_neg,abs_of_pos (eps_pos n)]

  have diff_lim (t x : ℝ) : Tendsto (fun n => diff t n x) atTop (𝓝 (signAt t x)) := by
    apply tendsto_const_nhds.congr'
    by_cases h : x ≤ t
    · filter_upwards with n
      unfold diff signAt
      rw [if_pos h,abs_of_nonpos (by linarith [eps_pos n] : x-(t+eps n) ≤ 0),
        abs_of_nonpos (sub_nonpos.mpr h),eq_div_iff (eps_pos n).ne']
      ring
    have he : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [he.eventually_lt_const (sub_pos.mpr (lt_of_not_ge h))] with n hn
    unfold diff signAt
    rw [if_neg h,abs_of_nonneg (by linarith : 0 ≤ x-(t+eps n)),
      abs_of_nonneg (by linarith : 0 ≤ x-t),eq_div_iff (eps_pos n).ne']
    ring

  have pot_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
      Tendsto (fun n => ((∫ x, |x-(t+eps n)| ∂μ)-(∫ x, |x-t| ∂μ)) / eps n) atTop
        (𝓝 (2 * μ.real (Iic t) - 1)) := by
    have hlim : Tendsto (fun n => ∫ x, diff t n x ∂μ) atTop (𝓝 (∫ x, signAt t x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (show Continuous (diff t n) by unfold diff; fun_prop).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall (diff_le t n))
        (Eventually.of_forall (diff_lim t))
    have ht : (∫ x, signAt t x ∂μ) = 2 * μ.real (Iic t) - 1 := by
      have he : signAt t = fun x => (Iic t).indicator (fun _ => (2:ℝ)) x - 1 := by
        funext x
        by_cases h : x ≤ t
        · unfold signAt
          rw [if_pos h,indicator_of_mem (show x ∈ Iic t from h)]; norm_num
        · unfold signAt
          rw [if_neg h,indicator_of_notMem (show x ∉ Iic t from h)]; norm_num
      rw [he,integral_sub ((integrable_const _).indicator measurableSet_Iic)
        (integrable_const _),integral_indicator measurableSet_Iic,
        setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_comm]
    rw [ht] at hlim
    apply hlim.congr'
    filter_upwards with n
    rw [← integral_sub (abs_int hm _) (abs_int hm _),← integral_div]

  apply Measure.ext_of_Iic
  intro t
  have ht := pot_deriv hm t
  simp only [h] at ht
  have he := tendsto_nhds_unique ht (pot_deriv hn t)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (Iic t) = ν.real (Iic t)
  linarith

end RealLine

section VectorLaw
variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
lemma proj_bound (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K)
    (hn : ∀ᵐ x ∂ν, x ∈ K) (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) :
    ∃ B, (∀ᵐ x ∂μ.map L, |x| ≤ B) ∧ ∀ᵐ x ∂ν.map L, |x| ≤ B := by
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn L.continuous.continuousOn
  have ht (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : |L x| ≤ B := hb x hx
  have hc : MeasurableSet {x : ℝ | |x| ≤ B} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  exact ⟨B,(ae_map_iff L.continuous.measurable.aemeasurable hc).mpr (hm.mono ht),
    (ae_map_iff L.continuous.measurable.aemeasurable hc).mpr (hn.mono ht)⟩

lemma map_sq (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) (μ : Measure ((EuclideanSpace ℝ (Fin d)))) :
    (∫ x, x^2 ∂μ.map L) = ∫ x, (L x)^2 ∂μ :=
  integral_map L.continuous.measurable.aemeasurable
    (show Continuous fun x : ℝ => x^2 by fun_prop).aestronglyMeasurable

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma coordinate_sum (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
    (∫ x, ‖A x‖^2 ∂μ) = ∑ i : Fin d, ∫ x, (A x i)^2 ∂μ := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ (fun i _ =>
    int_on_support hk hm (show Continuous fun x => (A x i)^2 by fun_prop))

theorem trace_unique (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) (t : ℝ), (∫ x, |L x-t| ∂μ) ≤ ∫ x, |L x-t| ∂ν)
    (he : (∫ x, ‖x‖^2 ∂ν) ≤ ∫ x, ‖x‖^2 ∂μ) : μ = ν := by
  have proj (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) (t : ℝ) : (∫ x, |x-t| ∂μ.map L) ≤ ∫ x, |x-t| ∂ν.map L := by
    have hc : Continuous fun x : ℝ => |x-t| := by fun_prop
    rw [integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    exact h L t
  have variance (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) :
      (∫ x, (L x)^2 ∂μ) ≤ ∫ x, (L x)^2 ∂ν := by
    have := Measure.isProbabilityMeasure_map (μ := μ) L.continuous.measurable.aemeasurable
    have := Measure.isProbabilityMeasure_map (μ := ν) L.continuous.measurable.aemeasurable
    obtain ⟨B,hμ,hν⟩ := proj_bound hk hm hn L
    rw [← map_sq,← map_sq]
    exact square_le hμ hν (proj L)
  have lift (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
      (∫ x, ‖A x‖^2 ∂μ) ≤ ∫ x, ‖A x‖^2 ∂ν := by
    rw [coordinate_sum hk hm A,coordinate_sum hk hn A]
    exact Finset.sum_le_sum fun i _ => variance ((EuclideanSpace.proj i).comp A)
  let residual (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d)) :=
    (‖v‖^2 : ℝ) • ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ (Fin d))) - (innerSL ℝ v).smulRight v
  let energy (x : EuclideanSpace ℝ (Fin d)) := ‖x‖^2
  have energy_cont : Continuous energy := by unfold energy; fun_prop
  have residual_norm (v x : EuclideanSpace ℝ (Fin d)) :
      ‖residual v x‖^2 = (‖v‖^2)^2 * energy x - ‖v‖^2 * ⟪v,x⟫^2 := by
    change ‖(‖v‖^2 : ℝ) • x - ⟪v,x⟫ • v‖^2 = _
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),mul_pow (|⟪v,x⟫|),sq_abs]
    unfold energy
    ring

  have residual_mean {μ : Measure ((EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, x ∈ K) (v : EuclideanSpace ℝ (Fin d)) :
      (∫ x, ‖residual v x‖^2 ∂μ) = (‖v‖^2)^2 * (∫ x, energy x ∂μ)
        - ‖v‖^2 * ∫ x, ⟪v,x⟫^2 ∂μ := by
    simp only [residual_norm]
    have hi := int_on_support hk hm (show Continuous (fun x => ⟪v,x⟫^2) by fun_prop)
    rw [integral_sub ((int_on_support hk hm energy_cont).const_mul _) (hi.const_mul _),
      integral_const_mul,integral_const_mul]

  have reverse (v : EuclideanSpace ℝ (Fin d)) :
      (∫ x, ⟪v,x⟫^2 ∂ν) ≤ ∫ x, ⟪v,x⟫^2 ∂μ := by
    by_cases hv : v = 0
    · simp [hv]
    have hle := lift (residual v)
    rw [residual_mean hm,residual_mean hn] at hle
    change (∫ x, energy x ∂ν) ≤ ∫ x, energy x ∂μ at he
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (‖v‖^2))]
  apply Measure.ext_of_charFunDual
  funext L
  let v := (InnerProductSpace.toDual ℝ ((EuclideanSpace ℝ (Fin d)))).symm L
  have hv (x : EuclideanSpace ℝ (Fin d)) : L x = ⟪v,x⟫ :=
    (congrArg (fun f : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) => f x) ((InnerProductSpace.toDual ℝ ((EuclideanSpace ℝ (Fin d)))).apply_symm_apply L)).symm
  have := Measure.isProbabilityMeasure_map (μ := μ) L.continuous.measurable.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) L.continuous.measurable.aemeasurable
  obtain ⟨B,hμ,hν⟩ := proj_bound hk hm hn L
  have hs : (∫ x, x^2 ∂ν.map L) ≤ ∫ x, x^2 ∂μ.map L := by
    rw [map_sq,map_sq]
    simp only [hv]
    exact reverse v
  have hp := law_of_pot hμ hν (pot_exact hμ hν (proj L) hs)
  have hc := congrArg (fun σ => charFunDual σ (ContinuousLinearMap.id ℝ ℝ)) hp
  simp only [charFunDual_map] at hc
  exact hc

end VectorLaw

section Recovery
variable {d n : ℕ} {K : Set ((EuclideanSpace ℝ (Fin d)))}

set_option maxHeartbeats 1400000 in
lemma recover (hk : IsConvexBody K) (hn : 0 < n)
    (h : ∀ (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)),
      let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
      ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ K) ∧
        (∑ i, x i) = n • (∫ z, z ∂uniformOn K) ∧
        (∑ i, f (x i)) ≤ (n:ℝ) * ∫ z, f z ∂uniformOn K) :
    ∃ π : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x => x i) = uniformOn K) ∧
      ∀ᵐ x ∂π, (∀ i, x i ∈ K) ∧ ∑ i, x i = n • ∫ z, z ∂uniformOn K := by
  have := uniformOn_probability hk
  let c₀ := ∫ z, z ∂uniformOn K
  let C : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • c₀}
  have hc : IsCompact C := fixedSum_compact hk.1 _
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let width (q : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) := |q.1 x - q.2|
  let energy (x : EuclideanSpace ℝ (Fin d)) := ‖x‖^2
  let price (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (x : EuclideanSpace ℝ (Fin d)) :=
    match q with
    | none => -energy x
    | some a => width a x
  let pay (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (x : EuclideanSpace ℝ (Fin d)) :=
    price q x - ∫ y, price q y ∂uniformOn K
  have price_cont (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : Continuous (price q) := by
    cases q with
    | none => exact (show Continuous energy by unfold energy; fun_prop).neg
    | some a => exact (show Continuous (width a) by unfold width; fun_prop)
  have pay_cont (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : Continuous (pay q) :=
    (price_cont q).sub continuous_const
  have at_center (q : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) : pay (some q) c₀ ≤ 0 := by
    change |q.1 c₀ - q.2| - (∫ x, |q.1 x - q.2| ∂uniformOn K) ≤ 0
    rw [sub_nonpos,← Real.norm_eq_abs]
    have hi := q.1.integrable_comp (id_int hk)
    have he : q.1 c₀-q.2 = ∫ x, q.1 x - q.2 ∂uniformOn K := by
      rw [integral_sub hi (integrable_const _),q.1.integral_comp_comm (id_int hk),
        integral_const,probReal_univ,one_smul]
    rw [he]
    exact norm_integral_le_integral_norm (fun x => q.1 x - q.2)
  let weightE (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (w : ℝ) :=
    match q with
    | none => w
    | some _ => 0
  let scaledCut (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (w c : ℝ) : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ) :=
    match q with
    | none => (0,0)
    | some (L,t) => ((w/c) • L, (w/c)*t)
  have split_price (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (x : EuclideanSpace ℝ (Fin d)) :
      w * price q x = c * width (scaledCut q w c) x - weightE q w * energy x := by
    rcases q with _|⟨L,t⟩
    · simp [price,weightE,scaledCut,width]
    · change w * |L x - t| = c * |(w/c) * L x - (w/c)*t| - 0*energy x
      rw [zero_mul,sub_zero,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hw hc.le),
        ← mul_assoc,mul_div_cancel₀ _ hc.ne']

  have aggregate (I : Type) [Fintype I] (q : I → Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (w : I → ℝ)
      (hw : ∀ j, 0 ≤ w j) :
      ∃ x ∈ C, ∑ i, ∑ j, w j * pay (q j) (x i) ≤ 0 := by
    let score (r : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) := (∑ j, width (r j) x) - energy x
    let c := ∑ j, weightE (q j) (w j)
    have hn₀ (i) : 0 ≤ weightE (q i) (w i) := by
      have hi := hw i
      unfold weightE
      split <;> first | assumption | exact le_rfl
    have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hn₀ i
    rcases hc.eq_or_lt with h0|hp
    · refine ⟨fun _ => c₀,⟨fun _ => center_mem hk,by simp⟩,?_⟩
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      have he : weightE (q j) (w j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ => hn₀ k)).mp
          h0.symm j (Finset.mem_univ _)
      cases hj : q j with
      | none =>
        rw [hj] at he
        change w j = 0 at he
        rw [he,zero_mul]
      | some u => exact mul_nonpos_of_nonneg_of_nonpos (hw j) (at_center u)
    let r (j : I) := scaledCut (q j) (w j) c
    have he (x) : (∑ j, w j * price (q j) x) = c * score r x  := by
      have heq : ∑ j, weightE (q j) (w j) = c := rfl
      simp only [fun j => split_price (q j) hp (hw j) x,Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Finset.sum_mul,heq,score,mul_sub,r]
    have he' : (∑ j, w j * ∫ y, price (q j) y ∂uniformOn K) =
        c * ∫ y, score r y ∂uniformOn K := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ (fun i _ =>
        (int_on_body hk (price_cont (q i))).const_mul (w i))]
      simp only [he]
    obtain ⟨x,hx,hx₀,hb⟩ := h I r
    refine ⟨x,⟨hx,hx₀⟩,?_⟩
    have eq (z) : (∑ j, w j * pay (q j) z) =
        c * (score r z - ∫ y, score r y ∂uniformOn K) := by
      simp only [pay,mul_sub,Finset.sum_sub_distrib,he,he']
    simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hb)

  have : NeZero n := ⟨hn.ne'⟩
  let T (r : Fin n × Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : BoundedContinuousFunction C ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : C => pay r.2 (x.val r.1),
      (pay_cont _).comp ((continuous_apply r.1).comp continuous_subtype_val)⟩
  have hT (s : Finset (Fin n × Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)))) (a : ↥s → ℝ) (ha : ∀ i, 0 ≤ a i) :
      ∃ x : C, ∑ i : ↥s, a i * T i.val x ≤ 0 := by
    obtain ⟨x,hx,hl⟩ := aggregate ↥s (fun j => j.val.2) a ha
    let S (k : Fin n) := ∑ j : ↥s, a j * pay j.val.2 (x (j.val.1+k))
    have hle : ∑ k, S k ≤ ∑ _ : Fin n, (0:ℝ) := by
      unfold S
      rw [Finset.sum_comm,Finset.sum_const_zero]
      rw [Finset.sum_comm] at hl
      refine le_trans (le_of_eq ?_) hl
      exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addLeft j.val.1)
        (fun i => a j * pay j.val.2 (x i))
    obtain ⟨k,_,hk'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
    exact ⟨⟨fun i => x (i+k),fun i => hx.1 _,(Equiv.sum_comp (Equiv.addRight k) x).trans hx.2⟩,hk'⟩
  obtain ⟨p,hp⟩ := Positive.simultaneous T hT
  have hm : Measurable (Subtype.val : C → Fin n → EuclideanSpace ℝ (Fin d)) := measurable_subtype_coe
  let π := (p : Measure C).map Subtype.val
  have hπ : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hx : ∀ᵐ x ∂π, x ∈ C := by
    apply (ae_map_iff hm.aemeasurable hc.measurableSet).mpr
    exact Eventually.of_forall fun x => x.property
  refine ⟨π,hπ,fun i => ?_,hx⟩
  let μ := π.map (fun x => x i)
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  have hh : ∀ᵐ x ∂μ, x ∈ K :=
    (ae_map_iff (μ := π) (f := fun x => x i) (p := fun x => x ∈ K)
      (measurable_pi_apply i).aemeasurable hk.1.measurableSet).mpr
      (hx.mono fun _ ht => ht.1 i)
  have hl (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) :
      (∫ x, price q x ∂μ) ≤ ∫ x, price q x ∂uniformOn K := by
    have he : (∫ x, pay q x ∂μ) ≤ 0 := by
      have hf : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) => pay q (x i) :=
        (pay_cont q).comp (continuous_apply i)
      unfold μ π
      rw [integral_map (measurable_pi_apply i).aemeasurable
        (pay_cont q).aestronglyMeasurable,integral_map hm.aemeasurable hf.aestronglyMeasurable]
      exact hp (i,q)
    unfold pay at he
    rw [integral_sub (int_on_support hk.1 hh (price_cont q)) (integrable_const _),
      integral_const,probReal_univ,one_smul] at he
    exact sub_nonpos.mp he
  apply trace_unique hk.1 hh (uniformOn_ae hk.1) (fun L t => hl (some (L,t)))
  have ht := hl none
  change (∫ x, -energy x ∂μ) ≤ ∫ x, -energy x ∂uniformOn K at ht
  rw [integral_neg,integral_neg,neg_le_neg_iff] at ht
  exact ht

end Recovery

section Limit

set_option maxHeartbeats 1400000 in
lemma approach (h₁ : H1) (h₂ : H2) (d : ℕ) (hd : 2 ≤ d)
    (K : Set ((EuclideanSpace ℝ (Fin d)))) (hk : IsConvexBody K)
    (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) :
    let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
    ∃ x : Fin (d+1) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ K) ∧
      (∑ i, x i) = (d+1) • (∫ z, z ∂uniformOn K) ∧
      (∑ i, f (x i)) ≤ ((d+1:ℕ):ℝ) * ∫ z, f z ∂uniformOn K := by
  classical
  let poly (S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) := {x : EuclideanSpace ℝ (Fin d) | ∀ a ∈ S, a.1 x ≤ a.2}
  let touches (a : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) := (∀ y ∈ K, a.1 y ≤ a.2) ∧ (∃ x ∈ K, a.1 x = a.2)
  let eps (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)
  have eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity
  have eps_zero : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have poly_closed (S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : IsClosed (poly S) := by
    simp only [poly,ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le q.1.continuous continuous_const

  have poly_convex (S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : Convex ℝ (poly S) := by
    intro x hx y hy a b ha hb he q hq
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hh := add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
      (mul_le_mul_of_nonneg_left (hy q hq) hb)
    rwa [← add_mul,he,one_mul] at hh

  have supporting (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) :
      ∃ t, touches (L,t) := by
    obtain ⟨x,hx,h⟩ := hk.1.exists_isMaxOn (hk.2.2.mono interior_subset)
      L.continuous.continuousOn
    exact ⟨L x,fun _ hy => h hy,x,hx,rfl⟩

  have supporting_subset {S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))} (hs : ∀ a ∈ S, touches a) :
      K ⊆ poly S := fun _ hx a ha => (hs a ha).1 _ hx

  have exclude_outside {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) :
      ∃ a : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ), touches a ∧ a.2 < a.1 x := by
    obtain ⟨L,c,h₁,h₂⟩ := geometric_hahn_banach_point_closed hk.2.1 hk.1.isClosed hx
    obtain ⟨t,ht⟩ := supporting (-L)
    obtain ⟨y,hy,he⟩ := ht.2
    refine ⟨_,ht,?_⟩
    change (-L) y = t at he
    exact he.symm.trans_lt (neg_lt_neg (h₁.trans (h₂ y hy)))

  have clip {B : Set ((EuclideanSpace ℝ (Fin d)))} (hb : IsCompact B) {δ : ℝ} (hδ : 0 < δ) :
      ∃ S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)), (∀ a ∈ S, touches a) ∧
        ∀ x ∈ B, x ∈ poly S → infDist x K < δ := by
    classical
    let A := B ∩ {x | δ ≤ infDist x K}
    let U (a : {a : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ) // touches a}) := {x | a.val.2 < a.val.1 x}
    have ho (a) : IsOpen (U a) := isOpen_lt continuous_const a.val.1.continuous
    have hc : IsCompact A := hb.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
    have hu : A ⊆ ⋃ a, U a := by
      intro x hx
      have hn : x ∉ K := fun h => hδ.not_ge
        ((show δ ≤ infDist x K from hx.2).trans_eq (infDist_zero_of_mem h))
      obtain ⟨a,ha,he⟩ := exclude_outside hn
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,he⟩
    obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hu
    refine ⟨s.image Subtype.val,?_,?_⟩
    · intro a ha
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      exact b.property
    · intro x hx ht
      by_contra! he
      obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hs (show x ∈ A from ⟨hx,he⟩))
      exact (show a.val.2 < a.val.1 x from h).not_ge (ht a.val (Finset.mem_image_of_mem _ ha))

  have box :
      ∃ S : Finset (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)), (∀ a ∈ S, touches a) ∧ IsCompact (poly S) := by
    classical
    let L (i : Fin d) : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) := EuclideanSpace.proj i
    choose b hb using fun i => supporting (L i)
    choose c hc using fun i => supporting (-L i)
    let S := (Finset.univ.image fun i => (L i,b i)) ∪
      (Finset.univ.image fun i => (-L i,c i))
    refine ⟨S,?_,?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h|h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hb i
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hc i
    let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
    have he : IsCompact (E.symm '' Icc (-c) b) := isCompact_Icc.image E.symm.continuous
    apply he.of_isClosed_subset (poly_closed S)
    intro x hx
    refine ⟨E x,⟨?_,?_⟩,E.symm_apply_apply x⟩
    · intro i
      have hl : -(L i x) ≤ c i := hx (-L i,c i)
        (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
      exact neg_le.mp hl
    · intro i
      exact hx (L i,b i)
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))

  obtain ⟨A,ha,hc⟩ := box
  choose t ht using fun i => supporting (q i).1
  let Q := Finset.univ.image (fun i => ((q i).1,t i))
  choose C hm hn using fun m => clip hc (eps_pos m)
  let S (m : ℕ) := A ∪ Q ∪ C m
  have hs (m) : ∀ a ∈ S m, touches a := by
    intro a h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact ha a h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ht i
    exact hm m a h
  have hb (m) : poly (S m) ⊆ poly A := fun x hx a h =>
    hx a (Finset.mem_union_left _ (Finset.mem_union_left _ h))

  have hinside (m) := supporting_subset (hs m)
  have hclose (m) (x) (hx : x ∈ poly (S m)) : infDist x K < eps m :=
    hn m x (hb m hx) (fun a ha' => hx a (Finset.mem_union_right _ ha'))
  have hbody (m) : IsConvexBody (poly (S m)) :=
    ⟨hc.of_isClosed_subset (poly_closed _) (hb m),poly_convex _,
      hk.2.2.mono (interior_mono (hinside m))⟩
  have htouch (m) (a) (h : a ∈ S m) : ∃ x ∈ poly (S m), a.1 x = a.2 := by
    obtain ⟨x,hx,he⟩ := (hs m a h).2
    exact ⟨x,hinside m hx,he⟩
  have hlist (m) (i : I) : ∃ t, ((q i).1,t) ∈ S m :=
    ⟨t i,Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  have limit_mem {z : ℕ → EuclideanSpace ℝ (Fin d)}
      {y : EuclideanSpace ℝ (Fin d)} {φ : ℕ → ℕ} (hz : ∀ m, z m ∈ poly (S (φ m)))
      (hφ : Tendsto φ atTop atTop) (hy : Tendsto z atTop (𝓝 y)) : y ∈ K := by
    have he : Tendsto (fun m => infDist (z m) K) atTop (𝓝 (infDist y K)) :=
      ((continuous_infDist_pt K).tendsto y).comp hy
    have hl : infDist y K ≤ 0 :=
      le_of_tendsto_of_tendsto he (eps_zero.comp hφ)
        (Eventually.of_forall fun m => (hclose _ _ (hz m)).le)
    have hu := (mem_closure_iff_infDist_zero (hk.2.2.mono interior_subset)).mpr
      (hl.antisymm infDist_nonneg)
    rwa [hk.1.isClosed.closure_eq] at hu

  have stable (x : EuclideanSpace ℝ (Fin d)) :
      ∀ᶠ m in atTop, x ∈ poly (S m) ↔ x ∈ K := by
    by_cases hx : x ∈ K
    · exact Eventually.of_forall fun m => iff_of_true (hinside m hx) hx
    have hp : 0 < infDist x K :=
      (infDist_pos_iff_notMem_closure (hk.2.2.mono interior_subset)).mp
        (by rwa [hk.1.isClosed.closure_eq])
    filter_upwards [eps_zero.eventually_lt_const hp] with m hm
    exact iff_of_false (fun hh => (hclose m x hh).not_ge hm.le) hx

  have raw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E}
      (hf : Continuous f) :
      Tendsto (fun m => ∫ x in poly (S m), f x) atTop (𝓝 (∫ x in K, f x)) := by
    have hi : Integrable ((poly A).indicator (fun x => ‖f x‖)) :=
      (hf.norm.continuousOn.integrableOn_compact hc).integrable_indicator
        hc.measurableSet
    have hm (m) : AEStronglyMeasurable ((poly (S m)).indicator f) volume :=
      hf.aestronglyMeasurable.indicator (poly_closed _).measurableSet
    have hh (m) : ∀ᵐ x ∂volume, ‖(poly (S m)).indicator f x‖ ≤
        (poly A).indicator (fun x => ‖f x‖) x := by
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ poly (S m)
      · rw [indicator_of_mem hx,indicator_of_mem (hb m hx)]
      rw [indicator_of_notMem hx,norm_zero]
      exact indicator_nonneg (fun x _ => norm_nonneg (f x)) x
    have hl : ∀ᵐ x ∂volume, Tendsto (fun m => (poly (S m)).indicator f x) atTop
        (𝓝 (K.indicator f x)) := by
      apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [stable x] with m hm
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,indicator_of_mem (hm.mpr hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (hm.not.mpr hx)]
    simpa only [integral_indicator hk.1.measurableSet,
      integral_indicator (poly_closed _).measurableSet] using
        tendsto_integral_of_dominated_convergence _ hm hi hh hl

  have average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E}
      (hf : Continuous f) :
      Tendsto (fun m => ∫ x, f x ∂uniformOn (poly (S m))) atTop
        (𝓝 (∫ x, f x ∂uniformOn K)) := by
    have hv : Tendsto (fun m => (volume (poly (S m))).toReal) atTop
        (𝓝 (volume K).toReal) := by
      simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def] using
        raw (continuous_const (y := (1:ℝ)))
    have hn : (volume K).toReal ≠ 0 := (body_real_pos hk).ne'
    simpa only [uniformOn,integral_smul_measure,ENNReal.toReal_inv] using
      (hv.inv₀ hn).smul (raw hf)

  let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
  have hf : Continuous f := by unfold f; fun_prop
  have pick (m : ℕ) :
      ∃ x : Fin (d+1) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ poly (S m)) ∧
        (∑ i, x i) = (d+1) • (∫ z, z ∂uniformOn (poly (S m))) ∧
        (∑ i, f (x i)) ≤ ((d+1:ℕ):ℝ) * ∫ z, f z ∂uniformOn (poly (S m)) := by
    rcases hd.eq_or_lt with h|h
    · exact h₁ d h.symm (S m) (hbody m) (htouch m) I q (hlist m)
    · exact h₂ d h (S m) (hbody m) (htouch m) I q (hlist m)
  choose p hp he hv using pick
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_pi_infinite (fun _ : Fin (d+1) => hc)).isSeqCompact
    (x := p) (fun m i => hb m (hp m i))
  refine ⟨x,?_,?_,?_⟩
  · intro i
    exact limit_mem (fun m => hp (φ m) i) hφ.tendsto_atTop
      (((continuous_apply i).tendsto x).comp hl)
  · have hsum : Continuous fun y : Fin (d+1) → EuclideanSpace ℝ (Fin d) => ∑ i, y i :=
      continuous_finsetSum _ fun _ _ => continuous_apply _
    have ht' : Tendsto (fun m => (d+1) • ∫ z, z ∂uniformOn (poly (S (φ m)))) atTop
        (𝓝 ((d+1) • ∫ z, z ∂uniformOn K)) :=
      ((average (f := fun z => z) continuous_id).comp hφ.tendsto_atTop).const_smul (d+1)
    exact tendsto_nhds_unique ((hsum.tendsto x).comp hl)
      (ht'.congr' (Eventually.of_forall fun m => (he (φ m)).symm))
  · have hcost : Continuous fun y : Fin (d+1) → EuclideanSpace ℝ (Fin d) => ∑ i, f (y i) :=
      continuous_finsetSum _ fun _ _ => hf.comp (continuous_apply _)
    exact le_of_tendsto_of_tendsto ((hcost.tendsto x).comp hl)
      (((average hf).comp hφ.tendsto_atTop).const_mul ((d+1:ℕ):ℝ))
      (Eventually.of_forall fun m => hv (φ m))

end Limit

theorem main : H1 → H2 → OMA.R_finance_convex_body_complete_mixability_R2.H2 := by
  intro h₁ h₂ d k K A hd he hk _ _ _ _ _
  obtain ⟨π,hπ,hm,hs⟩ := recover (n := k+2) hk (by omega)
    (by rw [he]; exact approach h₁ h₂ d hd K hk)
  exact ⟨uniformOn K,π,uniformOn_probability hk,hπ,Measure.restrict_le_self,hm,hs⟩

end OMA.R_finance_convex_body_complete_mixability_R2_H2_R1
