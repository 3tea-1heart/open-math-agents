import OMAReductions.R_oeis_a069803_R2_H2_R1

-- Step oeis-a069803.R2.H2.R1.H1: vacuous window: p <= 300 contradicts the lower bound 100000 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a069803_R2_H2_R1.H1 := by
  intro p q h0
  intros
  exfalso
  have hb : (300 : ℕ) < 100000 := by decide +kernel
  omega
