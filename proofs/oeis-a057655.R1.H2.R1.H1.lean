import OMAReductions.R_oeis_a057655_R1_H2_R1

-- Step oeis-a057655.R1.H2.R1.H1: vacuous. The hypotheses ε ≤ 0 and 0 < ε contradict each other.

theorem OMA.solution : OMA.R_oeis_a057655_R1_H2_R1.H1 := by
  intro ε h1 h2
  exact absurd h2 (not_lt.mpr h1)
