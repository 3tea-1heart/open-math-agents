import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! The integer mass and edge bounds exclude orders twelve through twenty-one. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b r hn hn21 hab hb ha hheavy hsum hpart hp ht hc
  have hb7 : b ≤ 7 := by omega
  interval_cases n <;> interval_cases b <;> interval_cases a <;>
    norm_num at * <;> omega
