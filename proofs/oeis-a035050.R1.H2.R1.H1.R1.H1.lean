import OMAReductions.R_oeis_a035050_R1_H2_R1_H1_R1

-- Step oeis-a035050.R1.H2.R1.H1.R1.H1: vacuous window: level <= 300 contradicts the lower bound 20909 on (a multiple of) level.

theorem OMA.solution : OMA.R_oeis_a035050_R1_H2_R1_H1_R1.H1 := by
  intro level least h0
  intros
  exfalso
  have hb : (300 : ℕ) < 20909 := by decide +kernel
  omega
