import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro α σ _ _ M small large
  have impossible : (13 : ℕ) ≤ 10 := large.trans small
  exact False.elim ((by decide : ¬ (13 : ℕ) ≤ 10) impossible)
