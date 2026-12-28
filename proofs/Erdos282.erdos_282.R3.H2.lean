import OMAReductions.R_Erdos282_erdos_282_R3

-- Credit: @adavidzh
-- Source: https://erdosproblems.com/282

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R3.H2 := by
  intro x hx hd h
  exact (h inferInstance).elim

