import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1

-- Proof of Erdos5.erdos_5.variants.hildebrand_maier_measure.R1.H1.R1.H1.R1.H4: a one-dimensional Maynard weight.
-- The weight 1/(1+Au) is that of the earlier proof of this step (itself a reuse, Apache-2.0, of
-- proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H3.lean); here it is cut where 1 + A u reaches
-- s = r^(1/4), with A = 2 log r, so the integrals of g and g^2 are explicit and the two moment inequalities
-- follow from pointwise bounds.
import Mathlib

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1.H4 := by
  open MeasureTheory Set in
  refine ⟨1 / 32, 1 / 16, by norm_num, by norm_num, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 4)] with r h4
  have hr := (Real.exp_pos 4).trans_le h4
  obtain ⟨A, hA⟩ : ∃ A : ℝ, Real.log r = A / 2 := ⟨2 * Real.log r, by ring⟩
  have hA8 : 8 ≤ A := by linarith [(Real.le_log_iff_exp_le hr).2 h4]
  have hA0 : 0 < A := by linarith
  set s := (r : ℝ) ^ (1 / 4 : ℝ) with hs
  have hls : Real.log s = A / 8 := by rw [hs, Real.log_rpow hr, hA]; ring
  have hs2 : 2 ≤ s := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr _ : 0 < s)]
  have hw : s⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hs2
  let g : ℝ → ℝ := fun u => (Ico 1 s).indicator (·⁻¹) (1 + A * u)
  have h01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u => by
    simp only [g, indicator_apply]
    split_ifs with h
    exacts [⟨inv_nonneg.2 (zero_le_one.trans h.1), inv_le_one_of_one_le₀ h.1⟩, by simp]
  have h0 : ∀ u, u < 0 ∨ s ≤ u → g u = 0 := fun u hu => indicator_of_notMem (fun h => by
    rcases hu with hu | hu <;> nlinarith [h.1, h.2]) _
  have key : ∀ f : ℝ → ℝ, ∫ u, (Ico 1 s).indicator f (1 + A * u) = A⁻¹ * ∫ x in (1:ℝ)..s, f x := fun f => by
    rw [Measure.integral_comp_mul_left (fun x => (Ico 1 s).indicator f (1 + x)), integral_add_left_eq_self,
      integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), abs_of_pos (inv_pos.2 hA0), smul_eq_mul]
  have hα : ∫ u, g u = 1 / 8 := by
    rw [key, integral_inv_of_pos one_pos (by linarith), div_one, hls]; field_simp
  have hγ : ∫ u, g u ^ 2 = A⁻¹ * (1 - s⁻¹) := by
    have e : ∀ u, g u ^ 2 = (Ico 1 s).indicator (· ^ (-2 : ℤ)) (1 + A * u) := fun u => by
      simp only [g, indicator_apply]
      split_ifs <;> simp [zpow_neg]
    rw [funext e, key, integral_zpow (.inr ⟨by decide, notMem_uIcc_of_lt one_pos (by linarith)⟩)]
    norm_num [div_neg]
  have hL : Real.log r * (A⁻¹ * (1 - s⁻¹)) = (1 - s⁻¹) / 2 := by rw [hA]; field_simp
  refine ⟨g, (measurable_inv.indicator measurableSet_Ico).comp (by fun_prop), h01, fun a ha b _ hab => ?_, h0, ?_⟩
  · have h2 : 1 + A * a ≤ 1 + A * b := by gcongr
    refine indicator_apply_le' (fun h => ?_) fun _ => (h01 a).1
    have h1 : 1 ≤ 1 + A * a := le_add_of_nonneg_right (mul_nonneg hA0.le ha)
    simp only [g, indicator_of_mem (show 1 + A * a ∈ Ico 1 s from ⟨h1, h2.trans_lt h.2⟩)]
    exact inv_anti₀ (by linarith) h2
  dsimp only
  rw [hγ, hα, show (r : ℝ) ^ (1 / 2 : ℝ) = s ^ 2 by rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (inv_le_iff_one_le_mul₀' (by linarith)).2 ?_
    rw [mul_assoc, hL]; linarith
  · have : ∫ u, u * g u ^ 2 ≤ ∫ u, A⁻¹ * g u := by
      refine integral_mono_of_nonneg (.of_forall fun u => ?_)
        ((Integrable.of_integral_ne_zero (by rw [hα]; norm_num)).const_mul _) (.of_forall fun u => ?_)
      · rcases lt_or_ge u 0 with h | h
        · simp [h0 u (.inl h)]
        · positivity
      · have hx : (1 + A * u) * g u ≤ 1 := by
          simp only [g, indicator_apply]
          split_ifs
          exacts [mul_inv_le_one, by simp]
        show u * g u ^ 2 ≤ A⁻¹ * g u
        rw [inv_mul_eq_div, le_div_iff₀ hA0]
        nlinarith [mul_le_mul_of_nonneg_right hx (h01 u).1, sq_nonneg (g u)]
    rw [integral_const_mul, hα] at this
    linarith [mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hA0.le)]
  · rw [← hγ, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun u => by positivity)
      ((Integrable.of_integral_ne_zero (by rw [hγ]; exact (mul_pos (inv_pos.2 hA0) (by linarith)).ne')).const_mul _)
      (.of_forall fun u => ?_)
    by_cases h : u < 0 ∨ s ≤ u
    · simp [h0 u h]
    push Not at h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2.le 2) (sq_nonneg _)
  · rw [mul_assoc, hL]; linarith [inv_nonneg.2 (zero_le_two.trans hs2)]
  · rw [mul_assoc, hL]; linarith
