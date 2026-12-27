import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H3_R1.H1 := by
  intro n _ hn _ hrem
  have hlt : n < 1024 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hrem
  omega
