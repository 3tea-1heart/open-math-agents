import OMAReductions.R_oeis_a046232_R1_H2_R1

-- Step oeis-a046232.R1.H2.R1.H1: finite window: no k <= 300 with k % 4 = 3 has k^3 palindromic in base 4 (kernel check per case).

theorem OMA.solution : OMA.R_oeis_a046232_R1_H2_R1.H1 := by
  intro k hk hmod
  interval_cases k <;> revert hmod <;> decide +kernel
