import OMAReductions.R_oeis_a397263_R2
import Mathlib

-- Step oeis-a397263.R2.H1: hypothesis H1 of reduction oeis-a397263.R2
-- Credit: Written by Claude Code (Claude Opus) agents
-- `nextprime x` is a `Nat.find`, so it is at most any prime above `x`.

theorem OMA.solution : OMA.R_oeis_a397263_R2.H1 := by
  intro x p hp hxp
  unfold OMA.S_oeis_a397263.nextprime
  exact Nat.find_min' _ ⟨hxp, hp⟩
