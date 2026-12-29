import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro P Q upper _ _ _ _ _ _ lower
  have h : (11 : ℕ) ≤ 3 := lower.trans upper
  exact False.elim ((by decide : ¬ (11 : ℕ) ≤ 3) h)
