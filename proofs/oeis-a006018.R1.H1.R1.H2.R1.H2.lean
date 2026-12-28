import OMAReductions.R_oeis_a006018_R1_H1_R1_H2_R1

-- Credit: @SultanovIlnur
-- Step oeis-a006018.R1.H1.R1.H2.R1.H2: vacuous. The table hypothesis gives C 0 0 = 2,
-- which contradicts 300 < C 0 0.

theorem OMA.solution : OMA.R_oeis_a006018_R1_H1_R1_H2_R1.H2 := by
  intro C h1 h2
  have h0 := (h2.1 0).1
  rw [if_pos rfl] at h0
  exact absurd (h1.trans_eq h0) (by decide)
