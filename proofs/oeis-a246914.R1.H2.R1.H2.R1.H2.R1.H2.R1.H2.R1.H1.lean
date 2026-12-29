import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a246914.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @oneski

/-!
The upper cutoff is already smaller than the inherited lower bound.
-/

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k _ hi _ _ _ h
  have lt : 600 < (10 : ℕ)^189 := by decide
  exact ((Nat.not_lt_of_ge hi) (lt.trans h)).elim
