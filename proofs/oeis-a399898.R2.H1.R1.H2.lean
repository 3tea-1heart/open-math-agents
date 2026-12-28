import OMAReductions.R_oeis_a399898_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! In row zero, the first two choices are unconstrained by any earlier row. -/

open OMA.S_oeis_a399898

private theorem initial_pair {g : ℕ → ℕ → ℕ} (hg : IsConstruction g) :
    g 0 0 = 2 ∧ g 0 1 = 1 := by
  obtain ⟨k, hk, hx, he⟩ := hg 0 0
  have hk1 : k = 1 := by
    have hu : k ≤ 1 := hk.2 (by simp [Fresh])
    have hl : 0 < k := hk.1.1
    omega
  subst hk1
  have hu : g 0 0 ≤ 2 := hx.2 (by simp [Helper, Fresh, Available])
  have hl : 0 < g 0 0 := hx.1.1.1
  have hn : g 0 0 ≠ 1 := hx.1.2.1
  exact ⟨by omega, he⟩

theorem OMA.solution : OMA.R_oeis_a399898_R2_H1_R1.H2 := by
  intro g h hg
  rw [(initial_pair hg).1] at h
  omega
