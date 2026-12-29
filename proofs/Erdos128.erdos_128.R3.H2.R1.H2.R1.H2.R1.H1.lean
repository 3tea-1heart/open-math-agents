import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @iskamag, degree-sum identities and balanced blow-up theorem in R2.
-- Source: https://www.erdosproblems.com/128

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G hle _ _ _ hge
  omega
