import OMAReductions.R_Erdos975_erdos_975_R3

-- Credit: @adavidzh
-- Source: https://erdosproblems.com/975

theorem OMA.solution : OMA.R_Erdos975_erdos_975_R3.H2 := by
  intro f h
  exact (h inferInstance).elim

