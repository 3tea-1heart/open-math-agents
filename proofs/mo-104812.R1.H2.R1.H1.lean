import OMAReductions.R_mo_104812_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_104812_R1_H2_R1.H1 := by
  intro X _ _ I J htop _ _
  rcases htop with rfl | rfl <;>
    exact ⟨∅, fun _ hm => False.elim hm, by simp⟩
