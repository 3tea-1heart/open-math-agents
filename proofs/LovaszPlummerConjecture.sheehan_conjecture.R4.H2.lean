import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R4
import Mathlib

-- Credit: @jmillertasirio
/-! Exclude a based Hamiltonian cycle on no vertices. -/

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R4.H2 := by
  intro V _ _ G _ empty _ v
  exact (empty ⟨v⟩).elim
