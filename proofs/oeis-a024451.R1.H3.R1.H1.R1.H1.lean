import OMAReductions.R_oeis_a024451_R1_H3_R1_H1_R1

-- Step oeis-a024451.R1.H3.R1.H1.R1.H1: vacuous window: r <= 300 contradicts the lower bound 1200 on (a multiple of) r.

theorem OMA.solution : OMA.R_oeis_a024451_R1_H3_R1_H1_R1.H1 := by
  intro r n h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1200 := by decide +kernel
  omega
