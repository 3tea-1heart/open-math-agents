import OMAReductions.R_oeis_a350072_R2_H2_R1_H1_R2_H2_R1

-- Credit: @ErwinTxp
-- The lower bound inherited from the parent already excludes this whole interval.

theorem OMA.solution : OMA.R_oeis_a350072_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro p r b hsmall _ hlarge
  exact False.elim (Nat.not_le_of_lt (by decide : 300 < 2898242) (hlarge.trans hsmall))
