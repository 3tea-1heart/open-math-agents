import OMAReductions.R_oeis_a397263_R2
import Mathlib

-- Step oeis-a397263.R2.H2: hypothesis H2 of reduction oeis-a397263.R2
-- Credit: Written by Claude Code (Claude Opus) agents
-- `prevprime x` is a `Nat.findGreatest` below `x - 1`, so it is at least any prime below `x`.

theorem OMA.solution : OMA.R_oeis_a397263_R2.H2 := by
  intro x p hp hpx
  unfold OMA.S_oeis_a397263.prevprime
  exact Nat.le_findGreatest (by omega) ⟨hp, hpx⟩
