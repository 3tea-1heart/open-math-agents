import OMAReductions.R_oeis_a176268_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a176268_R1_H1_R1.H1 := by
  intro L hL _ T
  subst hL
  refine ⟨T, le_rfl, {0}, by simp, ?_⟩
  intro x hx
  simp only [Finset.mem_singleton] at hx
  subst hx
  exact ⟨Nat.zero_le _, fun i hi => by omega⟩
