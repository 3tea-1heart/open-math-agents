import OMAReductions.R_g_two_sided_simes_R1
import Mathlib

/-!
# Two-sided Gaussian Simes inequality for independent groups of signed copies

Let X be a centered Gaussian vector of dimension m ≥ 4. Suppose its covariance
matrix is positive semidefinite with unit diagonal and entries in {−1, 0, 1}.
For 0 < α < 1, the probability that at least k of the two-sided normal
p-values of X are at most kα/m for some 1 ≤ k ≤ m is at most α.
We prove equality and deduce H1.

## Scope
This proof settles neither H2 nor the full conjecture.

## Credit
This is a Lean proof of a known case. Xianyang Zhang (2026), Exact Simes
inequalities for two-sided Gaussian tests, arXiv 2611.02513, equation (2.2)
and Lemma A.3, proves equality for independent groups of signed copies
by setting one group's p-values to zero at a time. R. J. Simes (1986),
An improved Bonferroni procedure for multiple tests of significance,
proved equality for independent uniform p-values. No priority is claimed.

## Outline
Let r be the largest qualifying rank, or zero if none qualifies.
For r > 0, exactly r indices meet its cutoff. Give each a share of 1/r.
Give every other index zero. The sum of all shares is the rejection indicator.
For each i, set the p-values at correlations ±1 with i to zero and recompute r.
This positive rank is independent of the original uniform p-value at i.
Using that p-value with the recomputed rank preserves its share almost surely.
The mean share is α/m, so summing over the m indices gives α.
-/

namespace SimesSignedCopies

open OMA.S_g_two_sided_simes
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

noncomputable section

variable {m : ℕ}

def winners (t : ℝ) (p : Fin m → ℝ) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => p i ≤ k * t

def ranks (t : ℝ) (p : Fin m → ℝ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun k => k ≤ (winners t p k).card

lemma ranks_mem {t : ℝ} {p : Fin m → ℝ} {k : ℕ} :
    k ∈ ranks t p ↔ k ≤ m ∧ k ≤ (winners t p k).card := by
  simp [ranks]

lemma ranks_nonempty (t : ℝ) (p : Fin m → ℝ) : (ranks t p).Nonempty :=
  ⟨0, ranks_mem.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

def stepRank (t : ℝ) (p : Fin m → ℝ) : ℕ :=
  (ranks t p).max' (ranks_nonempty t p)

lemma rank_spec (t : ℝ) (p : Fin m → ℝ) :
    stepRank t p ≤ m ∧ stepRank t p ≤ (winners t p (stepRank t p)).card :=
  ranks_mem.mp (Finset.max'_mem _ (ranks_nonempty t p))

lemma le_stepRank {t : ℝ} {p : Fin m → ℝ} {k : ℕ}
    (h : k ≤ (winners t p k).card) : k ≤ stepRank t p := by
  have hcard : (winners t p k).card ≤ m := by
    simpa using Finset.card_le_univ (winners t p k)
  exact Finset.le_max' _ _ (ranks_mem.mpr ⟨h.trans hcard, h⟩)

lemma winners_mono {t : ℝ} (ht : 0 ≤ t) (p : Fin m → ℝ) {k l : ℕ} (h : k ≤ l) :
    winners t p k ⊆ winners t p l := by
  intro i hi
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht)

lemma count_winners {t : ℝ} (ht : 0 ≤ t) (p : Fin m → ℝ) :
    (winners t p (stepRank t p)).card = stepRank t p :=
  le_antisymm (le_stepRank (Finset.card_le_card (winners_mono ht p (rank_spec t p).2)))
    (rank_spec t p).2

lemma rejects_iff (α : ℝ) (p : Fin m → ℝ) :
    rejects α p ↔ 1 ≤ stepRank (α / m) p := by
  constructor
  · rintro ⟨k, hk, _, h⟩
    apply hk.trans
    apply le_stepRank
    simpa only [winners, mul_div_assoc] using h
  · intro h
    obtain ⟨hl, hw⟩ := rank_spec (α / m) p
    exact ⟨_, h, hl, by simpa only [winners, mul_div_assoc] using hw⟩

def share (t u : ℝ) (k : ℕ) : ℝ := if u ≤ k * t then 1 / (k : ℝ) else 0

lemma restore {t : ℝ} (ht : 0 ≤ t) (p q : Fin m → ℝ) (i : Fin m)
    (h : ∀ j, q j = p j ∨ (q j = 0 ∧ p j = p i)) :
    share t (p i) (stepRank t q) = share t (p i) (stepRank t p) := by
  have hle : stepRank t p ≤ stepRank t q := by
    apply le_stepRank
    refine (rank_spec t p).2.trans (Finset.card_le_card ?_)
    intro j hj
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases h j with he | ⟨he, _⟩
    · exact he.symm ▸ hj
    · rw [he]
      exact mul_nonneg (Nat.cast_nonneg _) ht
  by_cases hi : p i ≤ stepRank t q * t
  · have hge : stepRank t q ≤ stepRank t p := by
      apply le_stepRank
      refine (rank_spec t q).2.trans (Finset.card_le_card ?_)
      intro j hj
      simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases h j with he | ⟨_, he⟩
      · rwa [← he]
      · rwa [he]
    rw [le_antisymm hge hle]
  · have hi' : ¬ p i ≤ stepRank t p * t :=
      fun hp => hi (hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) ht))
    simp only [share, if_neg hi, if_neg hi']

lemma share_sum (α : ℝ) (ha : 0 < α) (p : Fin m → ℝ) :
    (∑ i, share (α / m) (p i) (stepRank (α / m) p)) =
    if 1 ≤ stepRank (α / m) p then (1 : ℝ) else 0 := by
  have ht : 0 ≤ α / m := by positivity
  simp only [share, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change ((winners (α / m) p (stepRank (α / m) p)).card : ℝ) * _ = _
  rw [count_winners ht]
  split_ifs with h
  · have hn : (stepRank (α / m) p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h
    rw [one_div, mul_inv_cancel₀ hn]
  · have hz : stepRank (α / m) p = 0 := by omega
    simp [hz]

section Arbitrary
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma rank_meas (t : ℝ) {p : Ω → Fin m → ℝ} (hp : ∀ i, Measurable fun x => p x i) :
    Measurable fun x => stepRank t (p x) := by
  classical
  have hw (k : ℕ) : Measurable fun x => (winners t (p x) k).card := by
    have aux (i : Fin m) : Measurable fun x => if p x i ≤ k * t then (1 : ℕ) else 0 :=
      Measurable.ite (measurableSet_le (hp i) measurable_const) measurable_const measurable_const
    simpa only [Finset.sum_boole, Nat.cast_id, winners] using
      Finset.measurable_fun_sum Finset.univ (fun i _ => aux i)
  have he (k : ℕ) : MeasurableSet {x | k ≤ (winners t (p x) k).card} :=
    measurableSet_le measurable_const (hw k)
  apply measurable_to_countable'
  intro k
  have eq : (fun x => stepRank t (p x)) ⁻¹' {k} =
      {x | k ≤ (winners t (p x) k).card} ∩
        ⋂ l : ℕ, ({x | l ≤ (winners t (p x) l).card}ᶜ ∪ {x | l ≤ k}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_union, mem_compl_iff]
    constructor
    · intro hk
      subst k
      exact ⟨(rank_spec t _).2, fun l => or_iff_not_imp_left.mpr (fun hl => le_stepRank (not_not.mp hl))⟩
    · rintro ⟨hl, hu⟩
      exact le_antisymm ((hu _).resolve_left (not_not.mpr (rank_spec t _).2)) (le_stepRank hl)
  rw [eq]
  exact (he k).inter (MeasurableSet.iInter fun l => (he l).compl.union
    (by by_cases h : l ≤ k <;> simp [h]))

omit [MeasurableSpace Ω] in
lemma share_pieces (t : ℝ) (U : Ω → ℝ) {D : Ω → ℕ} {s : Finset ℕ}
    (hmem : ∀ x, D x ∈ s) :
    (fun x => share t (U x) (D x)) = fun x => ∑ k ∈ s,
      {y | U y ≤ k * t ∧ D y = k}.indicator (fun _ => 1 / (k : ℝ)) x := by
  funext x
  rw [Finset.sum_eq_single_of_mem (D x) (hmem x)]
  · simp [Set.indicator, share]
  · intro k _ hk
    exact Set.indicator_of_notMem (fun h => hk h.2.symm) _

lemma mean_share {t : ℝ} {U : Ω → ℝ} {D : Ω → ℕ}
    (hU : Measurable U) (hD : Measurable D) (hmem : ∀ x, D x ∈ Finset.Icc 1 m)
    (hprob : ∀ k ∈ Finset.Icc 1 m, μ.real {x | U x ≤ k * t ∧ D x = k} =
        (k * t) * μ.real {x | D x = k}) :
    Integrable (fun x => share t (U x) (D x)) μ ∧
    (∫ x, share t (U x) (D x) ∂μ) = t := by
  classical
  let A (k : ℕ) := {x | U x ≤ k * t ∧ D x = k}
  let B (k : ℕ) := {x | D x = k}
  have hB (k : ℕ) : MeasurableSet (B k) := hD (measurableSet_singleton k)
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_le hU measurable_const).inter (hB k)
  let f (k : ℕ) := (A k).indicator (fun _ => 1 / (k : ℝ))
  let g (k : ℕ) := (B k).indicator (fun _ => t)
  have hf (k : ℕ) (_ : k ∈ Finset.Icc 1 m) : Integrable (f k) μ :=
    (integrable_const _).indicator (hA k)
  have hg (k : ℕ) (_ : k ∈ Finset.Icc 1 m) : Integrable (g k) μ :=
    (integrable_const _).indicator (hB k)
  have fs : (fun x => share t (U x) (D x)) =
      fun x => ∑ k ∈ Finset.Icc 1 m, f k x := share_pieces t U hmem
  have gs : (fun x => ∑ k ∈ Finset.Icc 1 m, g k x) = fun _ => t := by
    funext x
    rw [Finset.sum_eq_single_of_mem (D x) (hmem x)]
    · simp [g, B]
    · intro k _ hk
      exact Set.indicator_of_notMem (fun h => hk h.symm) _
  rw [fs]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  calc
    _ = ∑ k ∈ Finset.Icc 1 m, ∫ x, f k x ∂μ := integral_finsetSum _ hf
    _ = ∑ k ∈ Finset.Icc 1 m, ∫ x, g k x ∂μ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
      have hp : μ.real (A k) = (k * t) * μ.real (B k) := hprob k hk
      simp only [f, g, integral_indicator (hA k), integral_indicator (hB k), setIntegral_const,
        smul_eq_mul, hp]
      field_simp
    _ = ∫ x, ∑ k ∈ Finset.Icc 1 m, g k x ∂μ := (integral_finsetSum _ hg).symm
    _ = t := by rw [gs]; simp

end Arbitrary

open scoped Topology

def normalTail (a : ℝ) : ℝ := (gaussianReal 0 1).real {z | a < |z|}

lemma tail_anti : Antitone normalTail := by
  intro a b hab
  exact measureReal_mono (show {z : ℝ | b < |z|} ⊆ {z : ℝ | a < |z|} from
    fun _ hz => hab.trans_lt hz)

lemma tail_limit {l : Filter ℝ} [l.IsCountablyGenerated] {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ᵐ z ∂gaussianReal 0 1, ∀ᶠ b in l, (b < |z| ↔ z ∈ s)) :
    Tendsto normalTail l (𝓝 ((gaussianReal 0 1).real s)) := by
  let γ := gaussianReal 0 1
  let f (b : ℝ) := {z : ℝ | b < |z|}.indicator (fun _ => (1 : ℝ))
  let g := s.indicator (fun _ => (1 : ℝ))
  have hf (b : ℝ) : MeasurableSet {z : ℝ | b < |z|} :=
    measurableSet_lt measurable_const measurable_id.abs
  have hlim : Tendsto (fun b => ∫ z, f b z ∂γ) l (𝓝 (∫ z, g z ∂γ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun b => (measurable_const.indicator (hf b)).aestronglyMeasurable
    · refine Eventually.of_forall fun b => Eventually.of_forall fun z => ?_
      simp only [f, Set.indicator]
      split <;> simp
    · exact integrable_const _
    · filter_upwards [h] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with b hb
      have he : z ∈ {y : ℝ | b < |y|} ↔ z ∈ s := hb
      by_cases hz : z ∈ s
      · exact (Set.indicator_of_mem hz (fun _ => (1 : ℝ))).trans
          (Set.indicator_of_mem (he.mpr hz) (fun _ => (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem hz (fun _ => (1 : ℝ))).trans
          (Set.indicator_of_notMem (mt he.mp hz) (fun _ => (1 : ℝ))).symm
  unfold normalTail
  simpa only [f, g, γ, integral_indicator (hf _), integral_indicator hs,
    setIntegral_const, smul_eq_mul, mul_one] using hlim

lemma tail_cont : Continuous normalTail := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tail_limit (s := {z : ℝ | a < |z|}) (measurableSet_lt measurable_const measurable_id.abs)
  have hdiff (b : ℝ) : ∀ᵐ z ∂gaussianReal 0 1, z ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [hdiff a, hdiff (-a)] with z hz hn
  have hne : a ≠ |z| := by
    rcases le_total 0 z with hp | hp
    · rwa [abs_of_nonneg hp, ne_comm]
    · rw [abs_of_nonpos hp]
      exact fun h => hn (by rw [h, neg_neg])
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [gt_mem_nhds h] with b hb
    exact iff_of_true hb h
  · filter_upwards [lt_mem_nhds h] with b hb
    exact iff_of_false (not_lt.mpr (le_of_lt hb)) (not_lt.mpr h.le)

lemma tail_top : Tendsto normalTail atTop (𝓝 0) := by
  have hh : (gaussianReal 0 1).real ∅ = 0 := by simp
  rw [← hh]
  apply tail_limit MeasurableSet.empty
  refine Eventually.of_forall fun z => ?_
  filter_upwards [eventually_ge_atTop |z|] with b hb
  exact iff_of_false (not_lt.mpr hb) (notMem_empty z)

lemma tail_zero : normalTail 0 = 1 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : {z : ℝ | 0 < |z|} = ({0} : Set ℝ)ᶜ := by ext z; simp [abs_pos]
  rw [normalTail, h, measureReal_compl (measurableSet_singleton _), probReal_univ,
    measureReal_def, measure_singleton, ENNReal.toReal_zero, sub_zero]

lemma tail_exists {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ∃ a, normalTail a = v := by
  obtain ⟨b, hb, hpos⟩ := ((tail_top.eventually (gt_mem_nhds hv)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc' hpos tail_cont.continuousOn
    (show v ∈ Icc (normalTail b) (normalTail 0) from ⟨le_of_lt hb, by rw [tail_zero]; exact hv1.le⟩)
  exact ⟨a, ha⟩

lemma real_preimage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, measureReal_def, Measure.map_apply hf hs]

lemma p_tail (z : ℝ) : twoSidedP z = normalTail |z| := by
  let γ := gaussianReal 0 1
  have hn : γ.map (fun y : ℝ => -y) = γ := by
    simp only [γ, gaussianReal_map_neg, neg_zero]
  have he : {y : ℝ | |z| < |y|} =
      Ioi |z| ∪ ((fun y : ℝ => -y) ⁻¹' Ioi |z|) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_preimage, lt_abs]
  have hd : Disjoint (Ioi |z|) ((fun y : ℝ => -y) ⁻¹' Ioi |z|) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hy'
    change |z| < y at hy
    change |z| < -y at hy'
    linarith [abs_nonneg z]
  have hm : γ.real ((fun y : ℝ => -y) ⁻¹' Ioi |z|) = γ.real (Ioi |z|) := by
    rw [← real_preimage (measurable_neg) measurableSet_Ioi, hn]
  change 2 * γ.real (Ioi |z|) = γ.real {y : ℝ | |z| < |y|}
  rw [he, measureReal_union hd (measurable_neg measurableSet_Ioi), hm, two_mul]

lemma p_meas : Measurable twoSidedP := by
  rw [show twoSidedP = fun z => normalTail |z| from funext p_tail]
  exact tail_cont.measurable.comp measurable_id.abs

lemma calibration {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (gaussianReal 0 1).real {z | twoSidedP z ≤ u} = u := by
  let A := {z | twoSidedP z ≤ u}
  apply le_antisymm
  · by_contra! hab
    obtain ⟨v, huv, hv⟩ := exists_between hab
    obtain ⟨a, ha⟩ := tail_exists (hu.trans huv) (hv.trans_le measureReal_le_one)
    have hsub : A ⊆ {z : ℝ | a < |z|} := by
      intro z hz
      change twoSidedP z ≤ u at hz
      rw [p_tail] at hz
      exact lt_of_not_ge fun h => huv.not_ge (ha ▸ (tail_anti h).trans hz)
    exact hv.not_ge (ha ▸ (show (gaussianReal 0 1).real A ≤ normalTail a from measureReal_mono hsub))
  · obtain ⟨a, ha⟩ := tail_exists hu hu1
    have hsub : {z : ℝ | a < |z|} ⊆ A := by
      intro z hz
      change twoSidedP z ≤ u
      rw [p_tail, ← ha]
      exact tail_anti (le_of_lt hz)
    exact ha.ge.trans (show normalTail a ≤ (gaussianReal 0 1).real A from measureReal_mono hsub)

def mask (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin m))
    (j : Fin m) : ℝ := if R i j = 0 then x j else 0

def force (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (y : Fin m → ℝ)
    (j : Fin m) : ℝ := if R i j = 0 then twoSidedP (y j) else 0

lemma force_meas (R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    Measurable fun y => force R i y j := by
  by_cases h : R i j = 0
  · simp only [force, if_pos h]
    exact p_meas.comp (measurable_pi_apply j)
  · simp only [force, if_neg h]
    exact measurable_const

lemma forced_rank (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (hd : R i i = 1)
    (y : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stepRank t (force R i y) ∈ Finset.Icc 1 m := by
  refine Finset.mem_Icc.mpr ⟨le_stepRank ?_, (rank_spec _ _).1⟩
  apply Finset.card_pos.mpr
  exact ⟨i, by simp [winners, force, hd, ht]⟩

lemma eval_meas (i : Fin m) :
    Measurable fun x : EuclideanSpace ℝ (Fin m) => x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).measurable

lemma mask_meas (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Measurable (mask R i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : R i j = 0
  · simp only [mask, if_pos h]
    exact eval_meas j
  · simp only [mask, if_neg h]
    exact measurable_const

lemma forced_share (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m)
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hd : R i i = 1) (hind : IndepFun (fun x : EuclideanSpace ℝ (Fin m) => x i) (mask R i) μ)
    (hmarg : μ.map (fun x => x i) = gaussianReal 0 1)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => share (α / m) (twoSidedP (x i))
      (stepRank (α / m) (force R i (mask R i x)))) μ ∧
    (∫ x : EuclideanSpace ℝ (Fin m), share (α / m) (twoSidedP (x i))
      (stepRank (α / m) (force R i (mask R i x))) ∂μ) = α / m := by
  let t := α / (m : ℝ)
  let d := fun y => stepRank t (force R i y)
  have hm : 0 < m := (Nat.zero_le i.val).trans_lt i.isLt
  have hm' : 0 < (m : ℝ) := by positivity
  have ht : 0 < t := div_pos ha hm'
  have hd' : Measurable d := rank_meas _ (force_meas R i)
  refine mean_share (p_meas.comp (eval_meas i)) (hd'.comp (mask_meas R i))
    (fun x => forced_rank R i hd _ ht.le) ?_
  intro k hk
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hu : k * t < 1 := by
    calc
      _ ≤ m * t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) ht.le
      _ = α := mul_div_cancel₀ _ hm'.ne'
      _ < 1 := hb
  let S := {z | twoSidedP z ≤ k * t}
  let T := {y | d y = k}
  have hs : MeasurableSet S := measurableSet_le p_meas measurable_const
  have hT : MeasurableSet T := hd' (measurableSet_singleton _)
  have hmar : μ.real ((fun x : EuclideanSpace ℝ (Fin m) => x i) ⁻¹' S) = k * t := by
    rw [← real_preimage (eval_meas i) hs, hmarg]
    exact calibration (mul_pos hk' ht) hu
  change μ.real (((fun x : EuclideanSpace ℝ (Fin m) => x i) ⁻¹' S) ∩ (mask R i ⁻¹' T)) =
    k * t * μ.real (mask R i ⁻¹' T)
  have hprod : μ.real (((fun x : EuclideanSpace ℝ (Fin m) => x i) ⁻¹' S) ∩ (mask R i ⁻¹' T)) =
      μ.real ((fun x : EuclideanSpace ℝ (Fin m) => x i) ⁻¹' S) * μ.real (mask R i ⁻¹' T) := by
    simp only [measureReal_def, hind.measure_inter_preimage_eq_mul S T hs hT, ENNReal.toReal_mul]
  rw [hprod, hmar]

lemma eval_law (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (hd : ∀ i, R i i = 1) (i : Fin m) :
    (multivariateGaussian 0 R).map (fun x => x i) = gaussianReal 0 1 := by
  simpa [hd] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) (i := i) hR).map_eq

open scoped ProbabilityTheory

lemma same_abs (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (hd : ∀ i, R i i = 1) (i j : Fin m) (h : R i j = 1 ∨ R i j = -1) :
    ∀ᵐ x ∂multivariateGaussian 0 R, |x j| = |x i| := by
  let μ := multivariateGaussian 0 R
  let X (k : Fin m) := fun x : EuclideanSpace ℝ (Fin m) => x k
  have hp (k : Fin m) : MemLp (X k) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by norm_num)
  have hv (k : Fin m) : Var[X k; μ] = 1 :=
    (variance_eval_multivariateGaussian hR k).trans (hd k)
  have he (k : Fin m) : ∫ x, X k x ∂μ = 0 := by
    change ∫ x, (EuclideanSpace.proj k : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) x
      ∂multivariateGaussian 0 R = 0
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, map_zero]
  have hint (k : Fin m) := (hp k).integrable (by norm_num)
  have hc : cov[X i, X j; μ] = R i j := covariance_eval_multivariateGaussian hR i j
  rcases h with h | h
  · have hz : Var[X i - X j; μ] = 0 := by
      rw [variance_sub (hp i) (hp j), hv i, hv j, hc, h]
      norm_num
    filter_upwards [ae_eq_integral_of_variance_eq_zero ((hp i).sub (hp j)) hz] with x hx
    have heq : X i x - X j x = 0 := by
      calc
        _ = ∫ z, X i z - X j z ∂μ := hx
        _ = (∫ z, X i z ∂μ) - ∫ z, X j z ∂μ := integral_sub (hint i) (hint j)
        _ = 0 := by rw [he, he, sub_zero]
    exact congrArg abs (sub_eq_zero.mp heq).symm
  · have hz : Var[X i + X j; μ] = 0 := by
      rw [variance_add (hp i) (hp j), hv i, hv j, hc, h]
      norm_num
    filter_upwards [ae_eq_integral_of_variance_eq_zero ((hp i).add (hp j)) hz] with x hx
    have heq : X i x + X j x = 0 := by
      calc
        _ = ∫ z, X i z + X j z ∂μ := hx
        _ = (∫ z, X i z ∂μ) + ∫ z, X j z ∂μ := integral_add (hint i) (hint j)
        _ = 0 := by rw [he, he, add_zero]
    have hh : X j x = -X i x := by linarith only [heq]
    exact (congrArg abs hh).trans (abs_neg _)

lemma char_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E}
    {f : E → F} (hf : Measurable f) (L : StrongDual ℝ F) (A : StrongDual ℝ E)
    (he : ∀ x, L (f x) = A x) :
    charFunDual (μ.map f) L = charFunDual μ A := by
  unfold charFunDual
  rw [integral_map hf.aemeasurable _]
  swap
  · fun_prop
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) (he x)

lemma dual_factor (R : Matrix (Fin m) (Fin m) ℝ)
    (A B : StrongDual ℝ (EuclideanSpace ℝ (Fin m)))
    (h : cov[⇑A, ⇑B; multivariateGaussian 0 R] = 0) :
    charFunDual (multivariateGaussian 0 R) (A + B) =
      charFunDual (multivariateGaussian 0 R) A * charFunDual (multivariateGaussian 0 R) B := by
  let μ := multivariateGaussian 0 R
  have h0 : ∫ x, id x ∂μ = 0 := integral_id_multivariateGaussian'
  have hv : Var[⇑(A + B); μ] = Var[⇑A; μ] + Var[⇑B; μ] := by
    change Var[⇑A + ⇑B; μ] = _
    rw [variance_add (IsGaussian.memLp_dual μ A 2 (by norm_num))
      (IsGaussian.memLp_dual μ B 2 (by norm_num)), h, mul_zero, add_zero]
  rw [IsGaussian.charFunDual_eq_of_integral_eq_zero h0,
    IsGaussian.charFunDual_eq_of_integral_eq_zero h0,
    IsGaussian.charFunDual_eq_of_integral_eq_zero h0, hv, ← Complex.exp_add]
  push_cast
  ring_nf

lemma expand_mask (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (i : Fin m) (b : StrongDual ℝ (Fin m → ℝ)) :
    ∃ B : StrongDual ℝ (EuclideanSpace ℝ (Fin m)),
      (∀ x, b (mask R i x) = B x) ∧
      cov[fun x : EuclideanSpace ℝ (Fin m) => x i, ⇑B; multivariateGaussian 0 R] = 0 := by
  let μ := multivariateGaussian 0 R
  let e (j : Fin m) : Fin m → ℝ := Pi.single j 1
  let c (j : Fin m) : ℝ := if R i j = 0 then b (e j) else 0
  let D (j : Fin m) : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := c j • EuclideanSpace.proj j
  have hd (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) : D j x = c j * x j := rfl
  refine ⟨∑ j, D j, ?_, ?_⟩
  · intro x
    have hy : mask R i x = ∑ j, mask R i x j • e j := by
      ext j
      simp [Finset.sum_apply, e, Pi.single_apply]
    rw [hy, map_sum, sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul, hd]
    by_cases h : R i j = 0 <;> simp [mask, c, h, mul_comm]
  · have heq : (⇑(∑ j, D j)) = fun x => ∑ j, D j x := by
      funext x
      rw [sum_apply]
    have hp (j : Fin m) : MemLp (⇑(D j)) 2 μ :=
      IsGaussian.memLp_dual μ (D j) 2 (by norm_num)
    have hi : MemLp (fun x : EuclideanSpace ℝ (Fin m) => x i) 2 μ :=
      IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by norm_num)
    rw [heq, covariance_fun_sum_right hp hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    change cov[fun x : EuclideanSpace ℝ (Fin m) => x i,
      fun x : EuclideanSpace ℝ (Fin m) => c j * x j; multivariateGaussian 0 R] = 0
    rw [covariance_const_mul_right, covariance_eval_multivariateGaussian hR]
    by_cases h : R i j = 0 <;> simp [c, h]

lemma mask_indep (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef) (i : Fin m) :
    IndepFun (fun x : EuclideanSpace ℝ (Fin m) => x i) (mask R i)
      (multivariateGaussian 0 R) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (eval_meas i).aemeasurable
    (mask_meas R i).aemeasurable).mpr
  apply Measure.ext_of_charFunDual
  funext L
  let a := L.comp (ContinuousLinearMap.inl ℝ ℝ (Fin m → ℝ))
  let b := L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))
  let A : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := a 1 • EuclideanSpace.proj i
  have ha (x : EuclideanSpace ℝ (Fin m)) : a (x i) = A x := by
    change a (x i) = a 1 * x i
    rw [mul_comm]
    simpa only [smul_eq_mul, mul_one] using a.map_smul (x i) (1 : ℝ)
  obtain ⟨B, hb, hc⟩ := expand_mask R hR i b
  have hab (x : EuclideanSpace ℝ (Fin m)) : L (x i, mask R i x) = (A + B) x := by
    have hpair : (x i, mask R i x) = (x i, (0 : Fin m → ℝ)) + ((0 : ℝ), mask R i x) := by simp
    rw [hpair, map_add]
    exact congrArg₂ (· + ·) (ha x) (hb x)
  rw [charFunDual_prod, char_map ((eval_meas i).prodMk (mask_meas R i)) L (A + B) hab,
    char_map (eval_meas i) a A ha, char_map (mask_meas R i) b B hb]
  apply dual_factor
  change cov[fun x : EuclideanSpace ℝ (Fin m) => a 1 * x i, ⇑B; multivariateGaussian 0 R] = 0
  rw [covariance_const_mul_left, hc, mul_zero]

/-- A row supported on signed copies has an exact contribution, regardless
of the covariance structure among the other coordinates. -/
theorem copy_row_share (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosSemidef) (hd : ∀ i, R i i = 1) (i : Fin m)
    (hc : ∀ j, R i j = -1 ∨ R i j = 0 ∨ R i j = 1)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) =>
      share (α / m) (twoSidedP (x i)) (stepRank (α / m) (fun j => twoSidedP (x j))))
      (multivariateGaussian 0 R) ∧
    (∫ x : EuclideanSpace ℝ (Fin m), share (α / m) (twoSidedP (x i))
      (stepRank (α / m) (fun j => twoSidedP (x j))) ∂multivariateGaussian 0 R) = α / m := by
  let μ := multivariateGaussian 0 R
  let p := fun x : EuclideanSpace ℝ (Fin m) => fun j => twoSidedP (x j)
  let q := fun x => force R i (mask R i x)
  have hq : ∀ᵐ x ∂μ, ∀ j, q x j = p x j ∨ (q x j = 0 ∧ p x j = p x i) := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : R i j = 0
    · exact Eventually.of_forall fun x => Or.inl (by simp [q, force, mask, h, p])
    · have hsign : R i j = 1 ∨ R i j = -1 := by
        rcases hc j with he | he | he
        · exact Or.inr he
        · exact (h he).elim
        · exact Or.inl he
      filter_upwards [same_abs R hR hd i j hsign] with x hx
      exact Or.inr ⟨by simp [q, force, h], by simp only [p, twoSidedP, hx]⟩
  have hs : (fun x => share (α / m) (p x i) (stepRank (α / m) (q x))) =ᵐ[μ]
      fun x => share (α / m) (p x i) (stepRank (α / m) (p x)) := by
    filter_upwards [hq] with x hx
    exact restore (by positivity) _ _ _ hx
  obtain ⟨hint, heq⟩ := forced_share R i (hd i) (mask_indep R hR i) (eval_law R hR hd i) α ha hb
  exact ⟨hint.congr hs, (integral_congr_ae hs).symm.trans heq⟩

theorem copy_exact (m : ℕ) (hm : 0 < m) (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosSemidef) (hd : ∀ i, R i i = 1)
    (hc : ∀ i j, R i j = -1 ∨ R i j = 0 ∨ R i j = 1)
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    multivariateGaussian 0 R
      {x | rejects α (fun i : Fin m => twoSidedP (x i))} = ENNReal.ofReal α := by
  classical
  let μ := multivariateGaussian 0 R
  let p := fun x : EuclideanSpace ℝ (Fin m) => fun i => twoSidedP (x i)
  have hp (i : Fin m) : Measurable fun x => p x i := p_meas.comp (eval_meas i)
  let A := {x | rejects α (p x)}
  have hA : MeasurableSet A := by
    simp only [A, rejects_iff]
    exact measurableSet_le measurable_const (rank_meas _ hp)
  let f (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :=
    share (α / m) (p x i) (stepRank (α / m) (p x))
  have hf (i : Fin m) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = α / m :=
    copy_row_share R hR hd i (hc i) α ha hb
  have hsum : (A.indicator (fun _ => (1 : ℝ))) =ᵐ[μ] fun x => ∑ i, f i x := by
    refine Eventually.of_forall fun x => ?_
    calc
      _ = if 1 ≤ stepRank (α / m) (p x) then (1 : ℝ) else 0 := by
        simp only [Set.indicator, A, mem_ofPred_eq, rejects_iff]
      _ = ∑ i, f i x := (share_sum α ha (p x)).symm
  have hreal : μ.real A = α := by
    calc
      _ = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ := by
        rw [integral_indicator hA, setIntegral_const]
        simp
      _ = ∫ x, ∑ i, f i x ∂μ := integral_congr_ae hsum
      _ = ∑ i, ∫ x, f i x ∂μ := integral_finsetSum _ (fun i _ => (hf i).1)
      _ = ∑ _i : Fin m, α / m := Finset.sum_congr rfl fun i _ => (hf i).2
      _ = α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (by positivity)
  have he := congrArg ENNReal.ofReal hreal
  rw [ofReal_measureReal] at he
  exact he

end

end SimesSignedCopies

theorem OMA.solution : OMA.R_g_two_sided_simes_R1.H1 := fun m hm R hR hd hc α ha hb => (SimesSignedCopies.copy_exact m (by omega) R hR hd hc α ha hb).le
