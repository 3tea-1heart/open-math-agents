import OMAReductions.R_oeis_a024451_R1_H3_R1_H2_R1

-- Step oeis-a024451.R1.H3.R1.H2.R1.H1: vacuous window: r <= 300 contradicts the lower bound 1000000 on (a multiple of) r.

theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H2_R1.H1 := by
  intro r n h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1000000 := by decide +kernel
  omega
