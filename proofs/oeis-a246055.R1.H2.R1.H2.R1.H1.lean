import OMAReductions.R_oeis_a246055_R1_H2_R1_H2_R1

-- Step oeis-a246055.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a246055.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ x : ℝ, x ≤ 0 → 369 / 884 < x → x < 1679 / 3844 →

theorem OMA.solution : OMA.R_oeis_a246055_R1_H2_R1_H2_R1.H1 := by
  intro x h1 h2
  exfalso
  linarith
