import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H1.R2.H4.R1.H1.R1.H1: 20 ≤ v₂(n) forces 2^20 ∣ n, impossible for 0 < n ≤ 300.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1.H1 := by
  intro n h1 h2 _ S _ hv U _ _
  unfold Erdos1052.IsUnitaryPerfect at h2
  exfalso
  have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h3 := Nat.le_of_dvd h2.2 hd
  have h4 : 2 ^ 20 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) hv
  have h5 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega
