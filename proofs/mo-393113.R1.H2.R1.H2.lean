import OMAReductions.R_mo_393113_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Run zero starts at position zero and has positive length. -/

open OMA.S_mo_393113

private theorem first_symbol {s : ℕ → ℕ} (hs : IsKolakoski s) : s 0 = 1 := by
  have hpos : 0 < s 0 := by
    rcases hs.1 0 with h | h <;> omega
  simpa [runStart] using hs.2 0 0 hpos

theorem OMA.solution : OMA.R_mo_393113_R1_H2_R1.H2 := by
  intro s h hs
  rw [first_symbol hs] at h
  omega
