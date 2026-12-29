import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b r d e x y U V c k g ha hr hrb hd hg hgb he hy hxy hU hv hcut hsum
  have hb := hr.trans_le hrb
  have hgap : 0 < a+b-r := by linarith only [ha,hrb]
  have hc1 : b*(x+y+e) ≤ b*(c-k) := by
    exact mul_le_mul_of_nonneg_left (by linarith only [hU,hv,hsum]) hb.le
  have hc2 : b*(x+y+e) ≤ b*(c-2*k)+g*(e+k) := by
    have h1 := mul_le_mul_of_nonneg_left hsum hb.le
    have h2 := mul_nonneg (sub_nonneg.mpr hgb) (sub_nonneg.mpr hv.le)
    linarith only [h1,h2,hcut]
  have hc := le_min hc1 hc2
  have step1 := mul_lt_mul_of_pos_right hy hgap
  have step2 := mul_lt_mul_of_pos_left hxy hr
  have projected : b*(a+b) < 50*r*(b*(x+y+e)-(a+b-r)*e) := by
    linarith only [step1,step2]
  have step3 := mul_lt_mul_of_pos_right projected hd
  have step4 := mul_lt_mul_of_pos_left he (mul_pos hr hgap)
  have step5 : b*(a+b)*d+a*r*(a+b-r) < 50*r*d*(b*(x+y+e)) := by
    linarith only [step3,step4]
  have step7 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 50*r*d by positivity)
  exact step5.trans_le step7
