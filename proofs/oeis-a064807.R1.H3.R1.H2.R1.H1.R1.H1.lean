import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1

-- Step oeis-a064807.R1.H3.R1.H2.R1.H1.R1.H1: vacuous window: n <= 300 contradicts the lower bound 14872858.

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n h0
  intros
  exfalso
  have hb : (300 : ℕ) < 14872858 := by decide +kernel
  omega
