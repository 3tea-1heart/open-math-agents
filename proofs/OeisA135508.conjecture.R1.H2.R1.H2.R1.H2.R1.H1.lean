import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA135508.conjecture.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window: q <= 300 contradicts the lower bound 1000000 on (a multiple of) q.

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q s h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1000000 := by decide +kernel
  omega
