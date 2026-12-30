import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1

-- Step oeis-a307792.R1.H1.R2.H1.R1.H1.R1.H1: vacuous window: a <= 300 contradicts the lower bound 10 ^ 98.

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro a h0
  intros
  exfalso
  have hb : (300 : ℕ) < 10 ^ 98 := by decide +kernel
  omega
