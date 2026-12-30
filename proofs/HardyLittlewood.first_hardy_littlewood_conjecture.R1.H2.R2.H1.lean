-- Credit: @dynamicwebpaige
import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2

/-!
Proof of `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2.H1`.
For `2 ≤ a ≤ c`, the integrand `t ↦ 1 / (Real.log t) ^ d` is continuous and antitone on `[a, c]`,
which yields `(c - a) / (Real.log c) ^ d ≤ ∫ t in a..c, 1 / t.log ^ d ≤ (c - a) / (Real.log a) ^ d`.
Taking `a = 2, c = n` gives divergence to `+∞`, while taking `a = ⌊n / 2⌋, c = n` and squeezing
the normalized dyadic difference gives the limit `1 / 2`.
-/

namespace OMAProof.HardyLittlewoodH1

open Filter MeasureTheory
open scoped Topology

private lemma continuousOn_inv_log_pow (d : ℕ) {a c : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ => 1 / t.log ^ d) (Set.Icc a c) := by
  refine continuousOn_const.div ?_ (fun t ht => ?_)
  · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : t ≠ 0))).pow d
  · exact (pow_pos (Real.log_pos (by linarith [ht.1])) d).ne'

private lemma integral_bounds (d : ℕ) {a c : ℝ} (ha : 2 ≤ a) (hac : a ≤ c) :
    (c - a) / c.log ^ d ≤ (∫ t in a..c, 1 / t.log ^ d) ∧
    (∫ t in a..c, 1 / t.log ^ d) ≤ (c - a) / a.log ^ d := by
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t.log ^ d) volume a c :=
    (continuousOn_inv_log_pow d ha).intervalIntegrable_of_Icc hac
  have hlo : (c - a) / c.log ^ d = ∫ _ in a..c, (1 / c.log ^ d) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
  have hhi : (c - a) / a.log ^ d = ∫ _ in a..c, (1 / a.log ^ d) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
  constructor
  · rw [hlo]
    refine intervalIntegral.integral_mono_on hac intervalIntegrable_const hint (fun t ht => ?_)
    have hlogt : 0 < t.log := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le (pow_pos hlogt d)
      (pow_le_pow_left₀ hlogt.le (Real.log_le_log (by linarith [ht.1]) ht.2) d)
  · rw [hhi]
    refine intervalIntegral.integral_mono_on hac hint intervalIntegrable_const (fun t ht => ?_)
    have hloga : 0 < a.log := Real.log_pos (by linarith)
    exact one_div_le_one_div_of_le (pow_pos hloga d)
      (pow_le_pow_left₀ hloga.le (Real.log_le_log (by linarith) ht.1) d)

private lemma tendsto_log_mul_div_log_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log (b * n) / Real.log (a * n)) atTop (𝓝 1) := by
  have ha_top : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hlog_top : Tendsto (fun n : ℕ => Real.log (a * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ha_top
  have hlim : Tendsto (fun n : ℕ => Real.log (b / a) / Real.log (a * (n : ℝ)) + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop hlog_top).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [ha_top.eventually (eventually_gt_atTop 1)] with n hn
  have hne : Real.log (a * (n : ℝ)) ≠ 0 := (Real.log_pos hn).ne'
  have hmul : b * (n : ℝ) = (b / a) * (a * (n : ℝ)) := by field_simp
  rw [hmul, Real.log_mul (div_pos hb ha).ne' (by linarith), add_div, div_self hne]

private lemma tendsto_half_ratio :
    Tendsto (fun n : ℕ => ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hinv_n : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add hinv_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    rw [le_div_iff₀ hn_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hge : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    rw [div_le_iff₀ hn_pos]
    have h1 : ((1 / 2 : ℝ) + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 2 + 1 := by field_simp
    linarith

private lemma tendsto_log_div_log_half {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log (b * n) / Real.log ((n / 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n : ℕ => Real.log (b * n) / Real.log (1 * (n : ℝ))) atTop (𝓝 1) :=
    tendsto_log_mul_div_log_mul one_pos hb
  have hhi : Tendsto (fun n : ℕ => Real.log (b * n) / Real.log ((1 / 4 : ℝ) * (n : ℝ))) atTop (𝓝 1) :=
    tendsto_log_mul_div_log_mul (by norm_num) hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 4,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually (eventually_gt_atTop 1)] with n hn hbn
    have h2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    have hle : ((n / 2 : ℕ) : ℝ) ≤ 1 * (n : ℝ) := by
      rw [one_mul]; exact_mod_cast Nat.div_le_self n 2
    exact div_le_div_of_nonneg_left (Real.log_pos hbn).le (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hle)
  · filter_upwards [eventually_ge_atTop 8,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually (eventually_gt_atTop 1)] with n hn hbn
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hge : (1 / 4 : ℝ) * (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 4 * (n / 2) := by omega
      have h' : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact div_le_div_of_nonneg_left (Real.log_pos hbn).le (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hge)

private lemma tendsto_integral_atTop (d : ℕ) :
    Tendsto (fun n : ℕ => ∫ t in (2 : ℝ)..n, 1 / t.log ^ d) atTop atTop := by
  have hzero : Tendsto (fun x : ℝ => x.log ^ d / (1 * x + (-2))) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) d one_ne_zero
  have hnhds : Tendsto (fun x : ℝ => x.log ^ d / (1 * x + (-2))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos (by linarith)) d) (by linarith)
  have hinv : Tendsto (fun x : ℝ => (x - 2) / x.log ^ d) atTop atTop := by
    refine (hnhds.inv_tendsto_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x _
    simp [inv_div]
    ring
  refine tendsto_atTop_mono' atTop ?_ (hinv.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (integral_bounds d le_rfl (by exact_mod_cast hn)).1

private lemma tendsto_dyadic_integral (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      ((∫ t in (2 : ℝ)..n, 1 / t.log ^ d) - (∫ t in (2 : ℝ)..((n / 2 : ℕ) : ℝ), 1 / t.log ^ d)) *
        Real.log (b * n) ^ d / n) atTop (𝓝 (1 / 2)) := by
  have hlog_n : Tendsto (fun n : ℕ => Real.log (b * n) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul] using tendsto_log_mul_div_log_mul one_pos hb
  have hlo : Tendsto (fun n : ℕ =>
      (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (n : ℝ)) * (Real.log (b * n) / Real.log (n : ℝ)) ^ d)
      atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_half_ratio.mul (hlog_n.pow d)
  have hhi : Tendsto (fun n : ℕ =>
      (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (n : ℝ)) *
        (Real.log (b * n) / Real.log ((n / 2 : ℕ) : ℝ)) ^ d)
      atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_half_ratio.mul ((tendsto_log_div_log_half hb).pow d)
  have hdiff : ∀ᶠ n : ℕ in atTop,
      (∫ t in (2 : ℝ)..n, 1 / t.log ^ d) - (∫ t in (2 : ℝ)..((n / 2 : ℕ) : ℝ), 1 / t.log ^ d) =
        ∫ t in ((n / 2 : ℕ) : ℝ)..n, 1 / t.log ^ d := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    have hle : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    have h1 : IntervalIntegrable (fun t : ℝ => 1 / t.log ^ d) volume (2 : ℝ) ((n / 2 : ℕ) : ℝ) :=
      (continuousOn_inv_log_pow d le_rfl).intervalIntegrable_of_Icc h2
    have h2' : IntervalIntegrable (fun t : ℝ => 1 / t.log ^ d) volume ((n / 2 : ℕ) : ℝ) n :=
      (continuousOn_inv_log_pow d h2).intervalIntegrable_of_Icc hle
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 4, hdiff,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually (eventually_gt_atTop 1)] with n hn hd hbn
    have h2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    have hle : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    have hbd := (integral_bounds d h2 hle).1
    have hpos : 0 ≤ Real.log (b * n) ^ d / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact div_nonneg (pow_nonneg (Real.log_pos hbn).le d) this.le
    rw [hd, mul_div_assoc]
    calc (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (n : ℝ)) * (Real.log (b * n) / Real.log (n : ℝ)) ^ d
        = (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (Real.log (n : ℝ)) ^ d) * (Real.log (b * n) ^ d / (n : ℝ)) := by
          rw [div_pow]; ring
      _ ≤ (∫ t in ((n / 2 : ℕ) : ℝ)..n, 1 / t.log ^ d) * (Real.log (b * n) ^ d / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbd hpos
  · filter_upwards [eventually_ge_atTop 4, hdiff,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually (eventually_gt_atTop 1)] with n hn hd hbn
    have h2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    have hle : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    have hbd := (integral_bounds d h2 hle).2
    have hpos : 0 ≤ Real.log (b * n) ^ d / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact div_nonneg (pow_nonneg (Real.log_pos hbn).le d) this.le
    rw [hd, mul_div_assoc]
    calc (∫ t in ((n / 2 : ℕ) : ℝ)..n, 1 / t.log ^ d) * (Real.log (b * n) ^ d / (n : ℝ))
        ≤ (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (Real.log ((n / 2 : ℕ) : ℝ)) ^ d) *
            (Real.log (b * n) ^ d / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbd hpos
      _ = (((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / (n : ℝ)) *
            (Real.log (b * n) / Real.log ((n / 2 : ℕ) : ℝ)) ^ d := by
          rw [div_pow]; ring

end OMAProof.HardyLittlewoodH1

open OMAProof.HardyLittlewoodH1 in
theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2.H1 := by
  intro d
  exact ⟨tendsto_integral_atTop d, fun _ hb => tendsto_dyadic_integral d hb⟩
