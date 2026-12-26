import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Step Selfridge.selfridge_conjecture.R1.H2.R1.H1.R1.H2.R1.H1: vacuous window: k <= 300 contradicts the lower bound 1024 on (a multiple of) k.

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k p h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1024 := by decide +kernel
  omega
