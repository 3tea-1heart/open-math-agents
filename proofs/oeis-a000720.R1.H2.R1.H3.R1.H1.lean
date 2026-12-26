import OMAReductions.R_oeis_a000720_R1_H2_R1_H3_R1

-- Step oeis-a000720.R1.H2.R1.H3.R1.H1: vacuous window: x <= 300 contradicts the lower bound 3158 on (a multiple of) x.

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H3_R1.H1 := by
  intro x y h0
  intros
  exfalso
  have hb : (300 : ℕ) < 3158 := by decide +kernel
  omega
