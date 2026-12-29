import OMAStatements.S_mo_440511_c2

namespace OMA.P_mo_440511_c2

open MeasureTheory Set OMA.S_mo_440511_c2
open scoped ENNReal NNReal

lemma strong_weak {f : ℝ → ℝ} (hf : Measurable f) {p : ℝ≥0∞} (h1 : 1 ≤ p) (h2 : p < ∞)
    (h : StrongType f p p) : WeakType f p p := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun g hg t => le_trans ?_ (hC g hg)⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos h1).ne'
  have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 h2.ne
  have hm : Measurable (T f g) := (hf.comp (measurable_id.add hg)).sub hf
  have := mul_meas_ge_le_pow_eLpNorm' (μ := volume) hp0 h2.ne hm.aestronglyMeasurable (t : ℝ≥0∞)
  have h3 : ((t : ℝ≥0∞) ^ p.toReal * volume {x | (t : ℝ) < |T f g x|}) ≤
      eLpNorm (T f g) p volume ^ p.toReal := by
    refine le_trans ?_ this
    refine mul_le_mul_right (measure_mono fun x hx => ?_) _
    have hx' : (t : ℝ) < |T f g x| := hx
    change (t : ℝ≥0∞) ≤ ‖T f g x‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hx'.le
  have h4 := ENNReal.rpow_le_rpow h3 (z := 1 / p.toReal) (by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel hpp.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h4
  exact h4

lemma null_piece {f : ℝ → ℝ} (hf : Measurable f) {p : ℝ≥0∞} (h1 : 1 ≤ p) (h2 : p < ∞) {C : ℝ≥0}
    (hC : ∀ g : ℝ → ℝ, Measurable g → ∀ t : ℝ≥0,
      t * volume {x : ℝ | (t : ℝ) < |T f g x|} ^ (1 / p.toReal) ≤ C * eLpNorm g p volume)
    (y : ℝ) (r : ℝ≥0) (hr : 0 < r) :
    volume {x : ℝ | (r : ℝ) < |y - x| ∧ |y - x| ≤ 2 * r ∧ (2 * C + 1) * |y - x| < |f y - f x|} = 0 := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos h1).ne'
  have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 h2.ne
  set A := {x : ℝ | (r : ℝ) < |y - x| ∧ |y - x| ≤ 2 * r ∧ (2 * C + 1) * |y - x| < |f y - f x|} with hA
  have m1 : Measurable fun x : ℝ => |y - x| := by fun_prop
  have m2 : Measurable fun x : ℝ => |f y - f x| := by fun_prop
  have mA : MeasurableSet A :=
    (measurableSet_lt measurable_const m1).inter
      ((measurableSet_le m1 measurable_const).inter (measurableSet_lt (m1.const_mul _) m2))
  have fA : volume A ≠ ∞ := by
    refine ((measure_mono (t := Metric.closedBall y (2 * r)) ?_).trans_lt
      measure_closedBall_lt_top).ne
    intro x hx
    rw [Metric.mem_closedBall, dist_comm, Real.dist_eq]
    exact hx.2.1
  have key := hC (A.indicator fun x => y - x) ((measurable_const.sub measurable_id).indicator mA)
    ((2 * C + 1) * r)
  have k1 : A ⊆ {x : ℝ | (((2 * C + 1) * r : ℝ≥0) : ℝ) < |T f (A.indicator fun x => y - x) x|} := by
    intro x hx
    have : T f (A.indicator fun x => y - x) x = f y - f x := by
      simp [T, indicator_of_mem hx]
    rw [mem_ofPred_eq, this]
    refine lt_trans ?_ hx.2.2
    push_cast
    have := hx.1
    gcongr
  have k2 : eLpNorm (A.indicator fun x => y - x) p volume ≤
      ((2 * r : ℝ≥0) : ℝ≥0∞) * volume A ^ (1 / p.toReal) := by
    refine le_trans (eLpNorm_mono_ae (g := A.indicator fun _ => (((2 * r : ℝ≥0)) : ℝ)) ?_)
      ((eLpNorm_indicator_const_le _ _).trans ?_)
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs, NNReal.abs_eq]
        push_cast
        exact hx.2.1
      · simp [indicator_of_notMem hx]
    · rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_coe_nnreal]
  have k3 : (((2 * C + 1) * r : ℝ≥0) : ℝ≥0∞) * volume A ^ (1 / p.toReal) ≤
      ((C * (2 * r) : ℝ≥0) : ℝ≥0∞) * volume A ^ (1 / p.toReal) := by
    refine le_trans (by gcongr) (key.trans ?_)
    rw [ENNReal.coe_mul C, mul_assoc]
    gcongr
  by_contra h0
  have v0 : volume A ^ (1 / p.toReal) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, h0, fA]
  have v1 : volume A ^ (1 / p.toReal) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) fA
  rw [ENNReal.mul_le_mul_iff_left v0 v1, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at k3
  push_cast at k3
  have : (0 : ℝ) < r := hr
  nlinarith

lemma weak_lip {f : ℝ → ℝ} (hf : Measurable f) {p : ℝ≥0∞} (h1 : 1 ≤ p) (h2 : p < ∞)
    (h : WeakType f p p) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨C, hC⟩ := h
  have ae : ∀ y : ℝ, ∀ᵐ x : ℝ, |f y - f x| ≤ (2 * C + 1) * |y - x| := by
    intro y
    have h0 : ∀ n : ℤ, ∀ᵐ x : ℝ, ¬ ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < |y - x| ∧
        |y - x| ≤ 2 * (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ∧ (2 * C + 1) * |y - x| < |f y - f x|) := by
      intro n
      have := null_piece hf h1 h2 hC y ((2 : ℝ≥0) ^ n) (by positivity)
      rw [ae_iff]
      simpa only [not_not] using this
    filter_upwards [ae_all_iff.2 h0] with x hx
    by_contra hlt
    push Not at hlt
    have hxy : 0 < |y - x| := by
      rw [abs_pos]
      intro h
      have : x = y := by linarith
      subst this
      simp at hlt
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hxy (one_lt_two (α := ℝ))
    refine hx n ⟨by push_cast; exact hn1, ?_, hlt⟩
    push_cast
    rw [zpow_add_one₀ (by norm_num)] at hn2
    linarith
  refine ⟨2 * C + 1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  have hK : (0 : ℝ) < 2 * C + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd := Measure.dense_of_ae ((ae a).and (ae b))
  obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ := hd.exists_dist_lt a (ε := ε / (2 * (2 * C + 1))) (by positivity)
  rw [Real.dist_eq] at hx
  have e1 : |f a - f b| ≤ |f a - f x| + |f b - f x| := by
    rw [abs_sub_comm (f b)]
    exact abs_sub_le _ _ _
  have e2 : |b - x| ≤ |a - b| + |a - x| := by
    rw [abs_sub_comm a b]
    exact abs_sub_le _ _ _
  have e3 : (2 * C + 1) * |a - x| ≤ ε / 2 := by
    calc (2 * C + 1) * |a - x| ≤ (2 * C + 1) * (ε / (2 * (2 * C + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left e2 hK.le]

lemma lip_strong {f : ℝ → ℝ} (p : ℝ≥0∞) (h : ∃ K : ℝ≥0, LipschitzWith K f) : StrongType f p p := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun g _ => ?_⟩
  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (f := T f g) (g := g) (c := K)
    (Filter.Eventually.of_forall fun x => ?_) p
  · simpa [ENNReal.smul_def] using this
  · have := hK.dist_le_mul (x + g x) x
    rw [← NNReal.coe_le_coe]
    simpa [T, Real.dist_eq] using this

noncomputable def hh : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun t => t ^ (-(1 / 2) : ℝ)

noncomputable def ff (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, hh t

lemma hh_int : Integrable hh := by
  unfold hh
  rw [integrable_indicator_iff measurableSet_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

lemma ff_sub (a b : ℝ) : ff b - ff a = ∫ t in a..b, hh t :=
  intervalIntegral.integral_interval_sub_left hh_int.intervalIntegrable hh_int.intervalIntegrable

lemma ff_cont : Continuous ff :=
  intervalIntegral.continuous_primitive (fun _ _ => hh_int.intervalIntegrable) 0

lemma ff_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ff x = 2 * √x := by
  have : ff x = ∫ t in (0 : ℝ)..x, t ^ (-(1 / 2) : ℝ) := by
    unfold ff
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le h0] at ht
    exact indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.trans h1⟩) _
  rw [this, integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow,
    Real.zero_rpow (by norm_num)]
  norm_num
  ring

lemma ff_ac : AbsCont ff := by
  intro ε hε
  have hfin : ∫⁻ x, ‖hh x‖ₑ ≠ ∞ := hh_int.2.ne
  obtain ⟨δ, hδ, H⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  have hm0 : min δ 1 ≠ 0 := (lt_min hδ one_pos).ne'
  have hmt : min δ 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨(min δ 1).toReal, ENNReal.toReal_pos hm0 hmt, fun n a b hab hd hs => ?_⟩
  have hvol : volume (⋃ i, Ioo (a i) (b i)) < δ := by
    refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    simp only [Real.volume_Ioo]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (hab i)]
    refine lt_of_lt_of_le ?_ (min_le_left δ 1)
    exact (ENNReal.ofReal_lt_iff_lt_toReal
      (Finset.sum_nonneg fun i _ => sub_nonneg.2 (hab i)) hmt).2 hs
  have h2 := H _ hvol
  rw [lintegral_iUnion (fun i => measurableSet_Ioo) hd, tsum_fintype] at h2
  have h3 : ENNReal.ofReal (∑ i, |ff (b i) - ff (a i)|) ≤
      ∑ i, ∫⁻ x in Ioo (a i) (b i), ‖hh x‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ff_sub, intervalIntegral.integral_of_le (hab i), integral_Ioc_eq_integral_Ioo,
      ← Real.enorm_eq_ofReal_abs]
    exact enorm_integral_le_lintegral_enorm _
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (h3.trans_lt h2)

lemma ff_not_lip : ¬ ∃ K : ℝ≥0, LipschitzWith K ff := by
  rintro ⟨K, hK⟩
  have hK0 : (0 : ℝ) ≤ K := K.2
  have h := hK.dist_le_mul ((1 / ((K : ℝ) + 1)) ^ 2) 0
  have hle : 1 / ((K : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hp : 0 < 1 / ((K : ℝ) + 1) := by positivity
  rw [Real.dist_eq, Real.dist_eq, ff_eq (by positivity) (pow_le_one₀ hp.le hle),
    ff_eq le_rfl zero_le_one, Real.sqrt_sq hp.le, Real.sqrt_zero, mul_zero, sub_zero, sub_zero,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
  have e : ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) = 1 := by field_simp
  nlinarith

/-! The function for the second question. -/

noncomputable def uu (x : ℝ) : ℝ := if 0 ≤ x ∧ Even ⌊x⌋ then 1 / ((⌊x⌋ : ℝ) + 1) else 0

lemma uu_meas : Measurable uu := by
  have hfl : Measurable fun x : ℝ => ⌊x⌋ := Int.measurable_floor
  have h2 : Measurable fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ) := (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hfl
  refine Measurable.ite ?_ (measurable_const.div (h2.add measurable_const)) measurable_const
  exact measurableSet_Ici.inter (hfl (MeasurableSpace.measurableSet_top (s := {n : ℤ | Even n})))

lemma uu_nonneg (x : ℝ) : 0 ≤ uu x := by
  unfold uu
  split_ifs with h
  · have : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.2 h.1
    positivity
  · exact le_rfl

/-- If `uu v < uu u` and `t < uu u`, then an endpoint `k ≤ 1 / t` lies between `u` and `v`. -/
lemma uu_near {u v t d : ℝ} (ht : 0 < t) (h : t < uu u) (hne : uu u ≠ uu v) (hd : |u - v| ≤ d) :
    t < 1 ∧ ∃ k : ℕ, (k : ℝ) ≤ 1 / t ∧ |u - k| ≤ d ∧ |v - k| ≤ d := by
  have hu : 0 ≤ u ∧ Even ⌊u⌋ := by
    by_contra hc
    simp only [uu, if_neg hc] at h
    linarith
  have h0 : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.2 hu.1
  have h0' : (0 : ℝ) ≤ ⌊u⌋ := by exact_mod_cast h0
  have hv : uu u = 1 / ((⌊u⌋ : ℝ) + 1) := by simp only [uu, if_pos hu]
  rw [hv, lt_div_iff₀ (by positivity)] at h
  have hb : (⌊u⌋ : ℝ) + 1 ≤ 1 / t := by
    rw [le_div_iff₀ ht]
    linarith
  have hfl : ⌊v⌋ ≠ ⌊u⌋ := by
    intro he
    apply hne
    have : 0 ≤ v := by
      rw [← Int.floor_nonneg, he]
      exact h0
    simp only [uu, he, this, hu, true_and]
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
  have hm' : (⌊u⌋ : ℝ) = m := by rw [hm]; simp
  have f1 := Int.floor_le u
  have f2 := Int.lt_floor_add_one u
  rw [hm'] at f1 f2 hb
  rw [abs_le] at hd
  rcases lt_or_gt_of_ne hfl with hl | hl
  · have : v < m := by
      rw [← hm']
      exact Int.floor_lt.1 hl
    refine ⟨m, by linarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hd.1, hd.2]
  · have : (m : ℝ) + 1 ≤ v := by
      have := Int.le_floor.1 (Int.add_one_le_iff.2 hl)
      push_cast at this
      rwa [hm'] at this
    refine ⟨m + 1, by push_cast; linarith, ?_, ?_⟩ <;> push_cast <;> rw [abs_le] <;>
      constructor <;> linarith [hd.1, hd.2]

lemma uu_weak : WeakType uu ∞ 1 := by
  refine ⟨4, fun g _ t => ?_⟩
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, eLpNorm_exponent_top]
  rcases eq_or_ne (eLpNormEssSup g volume) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  rcases eq_or_lt_of_le (zero_le (a := t)) with ht | ht
  · simp [← ht]
  have ht' : (0 : ℝ) < t := ht
  set d := (eLpNormEssSup g volume).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hg : ∀ᵐ x : ℝ, |g x| ≤ d := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx
    have := ENNReal.toReal_mono htop hx
    simpa using this
  have hnear : ∀ x, |g x| ≤ d → (t : ℝ) < |T uu g x| →
      (t : ℝ) < 1 ∧ ∃ k : ℕ, (k : ℝ) ≤ 1 / t ∧ |x - k| ≤ d := by
    intro x hx hT
    unfold T at hT
    have h1 := uu_nonneg x
    have h2 := uu_nonneg (x + g x)
    have hne : uu (x + g x) ≠ uu x := by
      intro he
      rw [he] at hT
      simp at hT
    rcases lt_abs.1 hT with h | h
    · obtain ⟨a, k, b, _, c⟩ := uu_near ht' (u := x + g x) (v := x) (d := d) (by linarith) hne
        (by simpa using hx)
      exact ⟨a, k, b, c⟩
    · obtain ⟨a, k, b, c, _⟩ := uu_near ht' (u := x) (v := x + g x) (d := d) (by linarith) hne.symm
        (by simpa using hx)
      exact ⟨a, k, b, c⟩
  rw [← ENNReal.ofReal_toReal htop, ← hd]
  by_cases h1 : (t : ℝ) < 1
  · have hsub : volume {x : ℝ | (t : ℝ) < |T uu g x|} ≤
        volume (⋃ k ∈ Finset.range (⌊1 / (t : ℝ)⌋₊ + 1), Metric.closedBall (k : ℝ) d) := by
      refine measure_mono_ae ?_
      filter_upwards [hg] with x hx hT
      obtain ⟨-, k, hk, hk2⟩ := hnear x hx hT
      refine mem_iUnion₂.2 ⟨k, ?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.le_floor hk
      · rwa [Metric.mem_closedBall, Real.dist_eq]
    have hc : (t : ℝ) * ((⌊1 / (t : ℝ)⌋₊ + 1 : ℕ) * (2 * d)) ≤ 4 * d := by
      have hf : (⌊1 / (t : ℝ)⌋₊ : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
      have : (t : ℝ) * (⌊1 / (t : ℝ)⌋₊ + 1) ≤ 2 := by
        have e : (t : ℝ) * (1 / t) = 1 := by field_simp
        nlinarith
      push_cast
      nlinarith
    calc (t : ℝ≥0∞) * volume {x : ℝ | (t : ℝ) < |T uu g x|}
        ≤ t * ∑ k ∈ Finset.range (⌊1 / (t : ℝ)⌋₊ + 1), volume (Metric.closedBall (k : ℝ) d) := by
          gcongr
          exact hsub.trans (measure_biUnion_finset_le _ _)
      _ = ENNReal.ofReal ((t : ℝ) * ((⌊1 / (t : ℝ)⌋₊ + 1 : ℕ) * (2 * d))) := by
          simp only [Real.volume_closedBall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul ht'.le, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (4 * d) := ENNReal.ofReal_le_ofReal hc
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num
  · have : volume {x : ℝ | (t : ℝ) < |T uu g x|} = 0 := by
      rw [← nonpos_iff_eq_zero, ← measure_empty (μ := (volume : Measure ℝ))]
      refine measure_mono_ae ?_
      filter_upwards [hg] with x hx hT
      exact absurd (hnear x hx hT).1 h1
    rw [this, mul_zero]
    exact zero_le

lemma uu_step (i : ℕ) : 1 / ((i : ℝ) + 2) ≤ dist (uu ((i + 1 : ℕ) : ℝ)) (uu (i : ℝ)) := by
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hle : 1 / ((i : ℝ) + 2) ≤ 1 / ((i : ℝ) + 1) := by gcongr; norm_num
  have hval : ∀ n : ℕ, uu (n : ℝ) = if Even n then 1 / ((n : ℝ) + 1) else 0 := by
    intro n
    simp [uu]
  rw [hval, hval, Real.dist_eq]
  rcases Nat.even_or_odd i with h | h
  · have h' : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using h
    rw [if_pos h, if_neg h', zero_sub, abs_neg, abs_of_pos (by positivity)]
    exact hle
  · have h' : Even (i + 1) := h.add_one
    rw [if_pos h', if_neg (Nat.not_even_iff_odd.2 h), sub_zero, abs_of_pos (by positivity)]
    push_cast
    rw [add_assoc]
    norm_num

lemma uu_not_bv : ¬ BoundedVariationOn uu univ := by
  intro h
  have hb : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) ≤ (eVariationOn uu univ).toReal := by
    intro n
    have h1 := eVariationOn.sum_le (f := uu) (s := univ) (n := n) (u := fun i : ℕ => (i : ℝ))
      Nat.mono_cast (fun _ => mem_univ _)
    refine (Finset.sum_le_sum fun i _ => uu_step i).trans ?_
    have h2 := ENNReal.toReal_mono h h1
    rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at h2
    simpa only [dist_edist] using h2
  have hs : Summable fun i : ℕ => 1 / ((i : ℝ) + 2) :=
    summable_of_sum_range_le (fun i => by positivity) hb
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 ?_)
  simpa using hs

end OMA.P_mo_440511_c2

theorem OMA.solution : type_of% @OMA.S_mo_440511_c2.main := by
  open OMA.P_mo_440511_c2 in
  refine ⟨fun H => ?_, fun H => ?_, fun f hf => ⟨weak_lip hf le_rfl ENNReal.one_lt_top, fun h => ?_⟩,
    fun f hf p h1 h2 => ⟨fun h => weak_lip hf h1 h2 (strong_weak hf h1 h2 h), lip_strong p⟩⟩
  · have hm := ff_cont.measurable
    exact ff_not_lip (weak_lip hm le_rfl ENNReal.one_lt_top
      (strong_weak hm le_rfl ENNReal.one_lt_top ((H ff hm).1 ff_ac)))
  · exact uu_not_bv ((H uu uu_meas).2 uu_weak)
  · exact strong_weak hf le_rfl ENNReal.one_lt_top (lip_strong 1 h)
