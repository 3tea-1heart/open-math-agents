import OMAReductions.R_oeis_a069051_R2_H1_R1

-- Step oeis-a069051.R2.H1.R1.H1: vacuous window: p <= 300 contradicts the lower bound 3511 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a069051_R2_H1_R1.H1 := by
  intro p n h0
  intros
  exfalso
  have hb : (300 : ℕ) < 3511 := by decide +kernel
  omega
