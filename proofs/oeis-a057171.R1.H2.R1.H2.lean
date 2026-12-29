import OMAReductions.R_oeis_a057171_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The least exponent giving a prime quotient is five. -/

open OMA.S_oeis_a057171

private theorem first_exponent (a : ℕ → ℕ) (ha : StrictMono a)
    (hr : Set.range a = {k : ℕ | isExponent k}) : a 0 = 5 := by
  have h5 : 5 ∈ Set.range a := by
    rw [hr]
    exact ⟨521, by decide +kernel, by decide⟩
  obtain ⟨i, hi⟩ := h5
  have upper := ha.monotone (Nat.zero_le i)
  rw [hi] at upper
  have h0 : isExponent (a 0) := by
    change a 0 ∈ {k : ℕ | isExponent k}
    rw [← hr]
    exact ⟨0, rfl⟩
  obtain ⟨p, hp, he⟩ := h0
  have h2 := hp.two_le
  have h21 : p ≠ 21 := fun h => (by decide : ¬ Nat.Prime 21) (h ▸ hp)
  generalize a 0 = k at *
  interval_cases k <;> norm_num at he <;> omega

theorem OMA.solution : OMA.R_oeis_a057171_R1_H2_R1.H2 := by
  intro a h ha hr
  rw [first_exponent a ha hr] at h
  omega
