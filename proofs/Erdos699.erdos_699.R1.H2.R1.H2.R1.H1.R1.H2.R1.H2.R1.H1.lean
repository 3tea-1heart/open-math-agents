import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro n p q a b h1 h2 h3
  exfalso
  have h4 : Nat.log 2 n < 10 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
  omega
