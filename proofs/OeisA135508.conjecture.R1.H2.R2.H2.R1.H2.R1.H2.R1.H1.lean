import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _ _ _ _ large
  have lower : 1000000 ≤ (p - 2).minFac := large
  have upper := Nat.minFac_le (show 0 < p - 2 by omega)
  omega
