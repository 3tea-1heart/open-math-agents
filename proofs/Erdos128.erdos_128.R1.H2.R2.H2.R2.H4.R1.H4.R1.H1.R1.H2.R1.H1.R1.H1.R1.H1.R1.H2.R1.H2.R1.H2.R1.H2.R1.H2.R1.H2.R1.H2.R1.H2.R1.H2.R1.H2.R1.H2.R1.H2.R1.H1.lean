import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b r e x y U V c k q f hr hrab hq u0 v0 hv hu total hc
  have kv : max 0 k ≤ V := max_le v0 hv.le
  have hmass : e+x+y ≤ c-max 0 k*(if f then 2 else 1) := by
    cases f
    · simp only [Bool.false_eq_true, if_false, mul_one]
      linarith only [total,kv,u0]
    · simp only [if_true]
      have ku : max 0 k ≤ U := max_le u0 (hu rfl).le
      linarith only [total,kv,ku]
  have hx := mul_le_mul_of_nonneg_left hq (show 0 ≤ a+b-r by linarith only [hrab])
  have hs := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hr)
  linarith only [hc,hx,hs]
