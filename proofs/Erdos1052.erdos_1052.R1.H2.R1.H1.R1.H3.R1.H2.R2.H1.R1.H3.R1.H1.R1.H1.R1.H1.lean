import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H3.R1.H1.R1.H1.R1.H1: 14155777 ∈ S forces 14155777^2 ∣ n, impossible for 0 < n ≤ 300.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2 S hS _ _ h14 _ _
  unfold Erdos1052.IsUnitaryPerfect at h2
  exfalso
  have hd : 14155777 ^ 2 ∣ n := ((hS 14155777).1 h14).2.2
  have hle := Nat.le_of_dvd h2.2 hd
  norm_num at hle
  omega
