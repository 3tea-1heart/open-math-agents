import OMAReductions.R_Erdos28_erdos_28_R4
import Mathlib

-- Credit: @jmillertasirio
/-! An asymptotic basis of order two cannot be empty. -/
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R4.H2 := by
  intro A h empty
  have eq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp empty
  subst A
  have all : (Set.univ : Set ℕ).Finite := by simpa using h
  exact (Set.infinite_univ all).elim
