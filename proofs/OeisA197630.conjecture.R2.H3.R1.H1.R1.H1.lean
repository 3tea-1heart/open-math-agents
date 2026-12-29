import OMAReductions.R_OeisA197630_conjecture_R2_H3_R1_H1_R1

-- Step OeisA197630.conjecture.R2.H3.R1.H1.R1.H1: vacuous window: p <= 300 contradicts the lower bound 1000.

theorem OMA.solution : OMA.R_OeisA197630_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro p h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1000 := by decide +kernel
  omega
