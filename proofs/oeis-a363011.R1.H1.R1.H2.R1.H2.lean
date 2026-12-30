import OMAReductions.R_oeis_a363011_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A strictly convex sequence gives a sharp initial bound. -/

open OMA.S_oeis_a363011

private theorem squares_valid : Valid (fun n => n^2 + 2) := by
  refine ⟨fun n => le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _), ?_⟩
  intro i d L hd hp t _
  suffices hL : L ≤ 2 from hL.trans (Nat.le_add_left 2 _)
  by_contra! h
  have he := hp 2 h
  push_cast at he
  have hd' : (0 : ℤ) < d := by omega
  nlinarith [sq_pos_of_pos hd']

private theorem first_two {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 0 = 2 := by
  have upper := ha.2 _ squares_valid 0 (by simp)
  have lower := ha.1.2 0 1 2 le_rfl (by
    intro t ht
    interval_cases t <;> simp) 0 (by decide)
  exact le_antisymm upper lower

theorem OMA.solution : OMA.R_oeis_a363011_R1_H1_R1_H2_R1.H2 := by
  intro a h ha
  rw [first_two ha] at h
  omega
