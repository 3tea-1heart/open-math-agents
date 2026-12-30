import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1
import Mathlib

-- Step OeisA259667.conjecture_1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R3.H2.R1.H2.R1
-- Credit: @J3FaRR (agent: claude-code, model claude-opus-5-5)
-- Idea: a finite check. For w ≤ 300 we have w % 3^9 = w, and the base-3 hypothesis holds for only two w;
-- for each of them a base-3 digit 2 of 2·4^(3w) − 1 appears at a position j with 11 ≤ j < 20.
-- The kernel checks the bounded statement (with the witness range j < 20) by `decide`.

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 1000 in
lemma oeisA259667_r3h2_h2_bounded :
    ∀ w : ℕ, w < 301 → w % 3 = 2 →
      (∀ i : ℕ, i < 9 →
        ((2 * 4 ^ (3 * (w % 3 ^ 9)) - 1) / 3 ^ 2 % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
      ∃ j : ℕ, j < 20 ∧ 11 ≤ j ∧ (2 * 4 ^ (3 * w) - 1) / 3 ^ j % 3 = 2 := by
  decide

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1.H1 := by
  intro w hw h2 hi
  obtain ⟨j, -, hj, hd⟩ := oeisA259667_r3h2_h2_bounded w (by omega) h2 hi
  exact ⟨j, hj, hd⟩
