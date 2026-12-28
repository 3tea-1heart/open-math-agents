import OMAReductions.R_OeisA280864_conjecture_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_OeisA280864_conjecture_R1_H2_R1.H2 := by
  intro a hlarge ha
  have hstart : a 0 = 1 := ha.1
  omega
