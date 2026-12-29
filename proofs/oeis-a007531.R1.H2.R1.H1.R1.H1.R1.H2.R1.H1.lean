import OMAReductions.R_oeis_a007531_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a007531.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @oneski

/-!
Already k ≥ 4097 and k + 1 < n force n ≥ 4099, beyond this branch.
-/

theorem OMA.solution : OMA.R_oeis_a007531_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n k _ hn hk hkn
  exfalso
  omega
