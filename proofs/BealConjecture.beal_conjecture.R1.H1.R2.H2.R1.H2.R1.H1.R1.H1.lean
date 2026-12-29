import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro u v s t hu hv hvu _ _ _ hs _ _ _ _ _ _ _ _ _ _ huv _ _ _ _ _
  have h1 : 3 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hs 3
  omega
