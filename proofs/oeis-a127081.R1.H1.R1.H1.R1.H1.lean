import OMAReductions.R_oeis_a127081_R1_H1_R1_H1_R1

-- Step oeis-a127081.R1.H1.R1.H1.R1.H1
-- Credit: @oneski

/-!
The cutoff in the small branch already implies the claimed bound.
-/

theorem OMA.solution : OMA.R_oeis_a127081_R1_H1_R1_H1_R1.H1 := by
  intro I _ _ _ h _ _
  exact Nat.le_trans h (by decide)
