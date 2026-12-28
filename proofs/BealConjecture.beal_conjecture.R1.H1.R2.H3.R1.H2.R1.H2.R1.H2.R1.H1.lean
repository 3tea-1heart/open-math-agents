import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b t ha u x y _ _ _ _ _ _ _ _ _ _ _ haxy hx _ _ _ _ _ _ hy127 _ _ _ _ _ _
  have habs : a = 7 * x.natAbs * y.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs haxy
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  have hmul : 7 * 1 * 127 ≤ 7 * x.natAbs * y.natAbs :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 7 hx1) hy127
  omega
