import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro u v a b hu hv hvu _ ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ huv _ _
  have h1 : 7 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left ha 4
  omega
