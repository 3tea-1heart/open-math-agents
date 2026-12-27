import OMAReductions.R_oeis_a377078_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Even if there are no valid sequences, the infimum in ℕ at the first position is zero. -/

open OMA.S_oeis_a377078

private theorem initial_zero (a : ℕ → ℕ) (ha : IsLexEarliest a) : a 0 = 0 := by
  rw [ha 0]
  let T := {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < 0, f i = a i) ∧ f 0 = v}
  change sInf T = 0
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h, Nat.sInf_empty]
  · obtain ⟨f, hf, _, he⟩ := Nat.sInf_mem h
    exact he.symm.trans hf.1

theorem OMA.solution : OMA.R_oeis_a377078_R1_H2_R1.H2 := by
  intro a h ha
  have hz := initial_zero a ha
  omega
