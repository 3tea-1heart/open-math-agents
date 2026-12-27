import OMAReductions.R_mo_231303_R1_H2_R1_H1_R1

/-!
This branch of the dimension split is empty. The parent already
restricts the dimension to at most two.
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_mo_231303_R1_H2_R1_H1_R1.H2 := by
  intro n hlarge X _ _ _ _ A hsmall
  exact False.elim ((not_le_of_gt hlarge) (hsmall.trans (by decide)))
