import OMAReductions.R_mo_495431_R1_H2_R1_H1_R1

-- Step mo-495431.R1.H2.R1.H1.R1.H1
-- Credit: @Whiteoak789
-- Source: https://mathoverflow.net/questions/495431

open NumberField NumberField.InfinitePlace Module

theorem OMA.solution : OMA.R_mo_495431_R1_H2_R1_H1_R1.H1 := by
  intro p k _ _ _ hfin _ hdisc _ hp3
  subst hp3
  exfalso
  have hb := abs_discr_ge' k
  have hr := card_add_two_mul_card_eq_rank k
  rw [hfin] at hr
  rw [hfin, hdisc] at hb
  have hc : nrComplexPlaces k ≤ 1 := by omega
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hpos : (0:ℝ) < Real.pi := Real.pi_pos
  have hden : (4 / Real.pi) ^ (2 * nrComplexPlaces k) ≤ 16 / 9 := by
    have h1 : 4 / Real.pi ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have h0 : 0 ≤ 4 / Real.pi := by positivity
    interval_cases nrComplexPlaces k
    · norm_num
    · calc (4 / Real.pi) ^ (2 * 1) ≤ (4 / 3 : ℝ) ^ (2 * 1) := by gcongr
        _ = 16 / 9 := by norm_num
  have hd0 : 0 < (4 / Real.pi) ^ (2 * nrComplexPlaces k) := by positivity
  rw [div_le_iff₀ (by positivity)] at hb
  norm_num [Nat.factorial] at hb
  nlinarith
