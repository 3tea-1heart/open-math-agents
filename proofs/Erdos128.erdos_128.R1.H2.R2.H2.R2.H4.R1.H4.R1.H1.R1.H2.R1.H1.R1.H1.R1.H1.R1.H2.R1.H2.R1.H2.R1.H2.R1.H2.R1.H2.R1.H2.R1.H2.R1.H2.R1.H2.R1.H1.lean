import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b r d e x y q ha hrb hd hr he hy hxy hq
  have gap : 0 < a+b-r := by linarith only [ha,hrb]
  have step1 := mul_lt_mul_of_pos_right hy gap
  have step2 := mul_lt_mul_of_pos_left hxy hr
  have step3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 50*r*b by
    exact mul_nonneg (mul_nonneg (by norm_num) hr.le) (hr.le.trans hrb))
  have projected : b*(a+b) < 50*r*(b*q-(a+b-r)*e) := by
    linarith only [step1,step2,step3]
  have step4 := mul_lt_mul_of_pos_right projected hd
  have step5 := mul_lt_mul_of_pos_left he (mul_pos hr gap)
  linarith only [step4,step5]
