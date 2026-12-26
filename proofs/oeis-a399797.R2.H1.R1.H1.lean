import OMAReductions.R_oeis_a399797_R2_H1_R1

-- Step oeis-a399797.R2.H1.R1.H1: vacuous window: p <= 300 contradicts the lower bound 840 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a399797_R2_H1_R1.H1 := by
  intro p r h0
  intros
  exfalso
  have hb : (300 : ℕ) < 840 := by decide +kernel
  omega
