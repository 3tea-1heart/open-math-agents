import OMAReductions.R_OeisA153330_conjecture4_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! At zero both filters count the same occurrences. -/

theorem OMA.solution : OMA.R_OeisA153330_conjecture4_R3_H1_R1_H1_R1.H1 := by
  intro value hn hp _ _ cutoff _
  rw [le_antisymm hn hp, neg_zero]
