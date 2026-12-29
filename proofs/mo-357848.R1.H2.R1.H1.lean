import OMAReductions.R_mo_357848_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Both cubic forms represent five over the integers. -/

theorem OMA.solution : OMA.R_mo_357848_R1_H2_R1.H1 := by
  intro p _ _ _ hp
  subst p
  constructor
  · exact fun _ => ⟨1, 1, by norm_num⟩
  · exact fun _ => ⟨-1, 1, by norm_num⟩
