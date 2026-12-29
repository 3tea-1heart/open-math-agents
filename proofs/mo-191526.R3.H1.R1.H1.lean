import OMAReductions.R_mo_191526_R3_H1_R1

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_mo_191526_R3_H1_R1.H1 := by
  intro F hsmall _ hsize
  rw [hsize] at hsmall
  exact False.elim ((by decide : ¬ (196 : ℕ) ≤ 10) hsmall)
