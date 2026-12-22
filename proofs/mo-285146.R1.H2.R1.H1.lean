import OMAReductions.R_mo_285146_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_285146_R1_H2_R1.H1 := by
  intro R instC instN instD _
  exact ⟨R, instC, instD, instN, RingHom.id R, Function.surjective_id⟩
