import OMAReductions.R_oeis_a254337_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Zero is always admissible in the first position. -/

open OMA.S_oeis_a254337

private theorem first_zero {a : ℕ → ℕ} (h : IsLexEarliest a) : a 0 = 0 := by
  by_contra! hn
  rcases h.2 0 0 (Nat.pos_of_ne_zero hn) with ⟨k, hk, _⟩ | ⟨i, hi, hp⟩
  · omega
  · obtain rfl : i = 0 := by omega
    exact Nat.not_prime_zero (by simpa using hp)

theorem OMA.solution : OMA.R_oeis_a254337_R1_H2_R1.H2 := by
  intro a h ha
  rw [first_zero ha] at h
  omega
