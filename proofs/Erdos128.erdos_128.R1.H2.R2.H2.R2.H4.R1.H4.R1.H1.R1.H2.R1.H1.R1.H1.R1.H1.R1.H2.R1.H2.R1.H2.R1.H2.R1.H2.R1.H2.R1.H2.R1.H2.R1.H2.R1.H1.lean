import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b r e x y K hr hrb ha hy hxy hK
  have hbr : 0 < b := hr.trans_le hrb
  have hgap : 0 < a+b-r := by linarith only [ha,hrb]
  have hfirst := mul_lt_mul_of_pos_right hy hgap
  have hsecond := mul_lt_mul_of_pos_left hxy hr
  have hthird := mul_le_mul_of_nonneg_left hK (show 0 ≤ 50*r*b by positivity)
  linarith only [hfirst,hsecond,hthird]
