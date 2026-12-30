import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro n a b k hn hn18 hab hb hsum hr hk hcov hcut
  have hb6 : b ≤ 6 := by omega
  interval_cases n <;> interval_cases b <;> (try norm_num at hcut) <;> omega
