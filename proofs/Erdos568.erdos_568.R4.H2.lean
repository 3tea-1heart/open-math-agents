import OMAReductions.R_Erdos568_erdos_568_R4
import Mathlib

-- Credit: @jmillertasirio
/-! The empty graph embeds in every color class, even at order zero. -/

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R4.H2 := by
  intro V _ G empty _ _
  letI : IsEmpty V := not_nonempty_iff.mp empty
  refine ⟨1, one_pos, ?_⟩
  intro n H _ _
  have h : SimpleGraph.graphRamsey G H = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold SimpleGraph.graphRamsey
    apply Nat.sInf_le
    intro C
    exact Or.inl SimpleGraph.IsContained.of_isEmpty
  rw [h, Nat.cast_zero, one_mul]
  exact Nat.cast_nonneg _
