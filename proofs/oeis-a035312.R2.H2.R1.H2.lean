import OMAReductions.R_oeis_a035312_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! At the apex there is no earlier row to collide with. -/

open OMA.S_oeis_a035312

private theorem apex {T : ℕ → ℕ → ℕ} (hT : IsZorach T) : T 0 0 = 1 := by
  have hone : Admissible T 0 1 := by
    refine ⟨le_rfl, ?_⟩
    intro k _ i hi
    exact (Nat.not_lt_zero i hi).elim
  exact le_antisymm (le_of_not_gt fun h => (hT 0).2.1 1 h hone) (hT 0).1.1

theorem OMA.solution : OMA.R_oeis_a035312_R2_H2_R1.H2 := by
  intro T h hT
  rw [apex hT] at h
  omega
