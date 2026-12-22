import OMAReductions.R_mo_188657_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_188657_R1_H1_R1.H1 := by
  intro X _ _ hne _ f hf _ _ _ _ _
  subst hf
  exact ⟨Classical.choice hne, rfl⟩
