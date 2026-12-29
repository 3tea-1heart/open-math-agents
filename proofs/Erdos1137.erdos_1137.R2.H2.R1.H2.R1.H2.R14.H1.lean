import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R14
import Mathlib

-- Credit: @adavidzh
-- Source: https://www.erdosproblems.com/1137

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R14.H1 := by
  intro M hmod hodd
  rcases hodd with ⟨k, hk⟩
  omega
