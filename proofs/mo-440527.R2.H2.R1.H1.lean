import OMAReductions.R_mo_440527_R2_H2_R1

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_mo_440527_R2_H2_R1.H1 := by
  intro G _ _ small _ _ n hn horder
  have h : 362880 ≤ n.factorial := calc
    362880 = Nat.factorial 9 := by decide
    _ ≤ n.factorial := Nat.factorial_le hn
  omega
