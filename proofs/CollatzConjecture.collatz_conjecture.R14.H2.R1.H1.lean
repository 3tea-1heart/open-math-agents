import OMAReductions.R_CollatzConjecture_collatz_conjecture_R14_H2_R1
import Mathlib

-- Step CollatzConjecture.collatz_conjecture.R14.H2.R1.H1
-- Credit: Written by Claude Code (Claude Opus) agents
-- With a = 2c: if b is even, a*q+b is even and halves to c*q + b/2.
-- If b is odd, a*q+b is odd, one step gives 3(a*q+b)+1 which is even,
-- and halving gives 3c*q + (3b+1)/2.

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R14_H2_R1.H1 := by
  intro a b q ha
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  have e1 : 2 * c * q = 2 * (c * q) := by ring
  have e2 : 3 * (2 * c) / 2 * q = 3 * (c * q) := by
    rw [show 3 * (2 * c) / 2 = 3 * c by omega]; ring
  have e3 : 2 * c / 2 * q = c * q := by rw [show 2 * c / 2 = c by omega]
  rw [e1, e2, e3]
  generalize c * q = m
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hev : Even (2 * m + b) := ⟨m + b / 2, by omega⟩
    rw [collatzStep, if_pos hev]
    omega
  · have hod : ¬ Even (2 * m + b) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m + b / 2, by omega⟩
    have hev : Even (3 * (2 * m + b) + 1) := ⟨3 * m + (3 * b + 1) / 2, by omega⟩
    have hs : collatzStep (2 * m + b) = 3 * (2 * m + b) + 1 := by
      rw [collatzStep, if_neg hod]
    rw [Function.iterate_succ_apply', Function.iterate_one, hs, collatzStep, if_pos hev]
    omega
