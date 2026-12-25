import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H1_R1

-- Step Erdos242.erdos_242.R1.H1.R2.H1.R1.H1: vacuous: p = 1 mod 120 and p <= 300 leaves p in {1, 121, 241}; 1 and 121 are not prime, and 11 | 242 contradicts the hypothesis for 241.

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1.H1 := by
  intro p hp hpr h24 h5 hq
  exfalso
  have : p = 1 ∨ p = 121 ∨ p = 241 := by omega
  rcases this with rfl | rfl | rfl
  · norm_num at hpr
  · norm_num at hpr
  · exact (hq 11 (by norm_num)).1 (by norm_num)
