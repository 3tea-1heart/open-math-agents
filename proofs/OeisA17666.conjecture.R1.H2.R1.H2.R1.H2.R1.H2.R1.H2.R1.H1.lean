import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA17666.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p e m h300 h600 _ _ _ _ _ hp hp4 he5 _ _ hnm
  exfalso
  have hp2 : 2 ≤ p := hp.two_le
  have hp5 : 5 ≤ p := by omega
  have hpe : 5 ^ 5 ≤ p ^ e :=
    le_trans (Nat.pow_le_pow_right (by omega) he5) (Nat.pow_le_pow_left hp5 e)
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hnm
    omega
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hm0)
  have hle : p ^ e ≤ n := by
    rw [hnm]
    exact Nat.le_mul_of_pos_right _ hm1
  omega
