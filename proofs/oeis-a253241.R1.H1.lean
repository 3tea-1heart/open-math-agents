import OMAReductions.R_oeis_a253241_R1
import Mathlib

-- Step oeis-a253241.R1.H1: the first 26 iterates are computed by the kernel and none is a base-12 palindrome.

open OMA.S_oeis_a253241 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a253241_R1.H1 := by
  intro k hk
  interval_cases k <;> decide +kernel
