import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro τ hτ ht
  have hs : (3:ℝ)^(10/9:ℝ) ≤ 17/5 := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hh : Real.sqrt 3 ≤ 7/4 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sqrt_nonneg (3:ℝ)]
  have hr : τ^(8/9:ℝ) ≤ 1/1300 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤8/9)).trans
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num : (0:ℝ)≤1/3390)]
    norm_num
  have hcoef : 90*(Real.sqrt 3)^2+2*Real.sqrt 3*(8/5) ≤ 1378/5 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    linarith only [hh]
  have hlin := mul_le_mul (show 2*Real.sqrt 3*20 ≤ 70 by linarith only [hh]) hr
    (Real.rpow_nonneg hτ.le _) (by norm_num : (0:ℝ)≤70)
  have hτs : 2*τ*(3:ℝ)^(10/9:ℝ) ≤ 2*(1/3390)*(17/5) :=
    mul_le_mul (show 2*τ ≤ 2*(1/3390) by linarith) hs (by positivity) (by norm_num)
  have hquad := mul_le_mul hτs hcoef (by positivity) (by norm_num : (0:ℝ)≤2*(1/3390)*(17/5))
  linarith only [hlin,hquad]
