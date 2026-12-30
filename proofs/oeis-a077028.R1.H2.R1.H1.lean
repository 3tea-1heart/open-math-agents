import OMAReductions.R_oeis_a077028_R1_H2_R1

-- Step oeis-a077028.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a077028.R1.H2.R1
-- Credit: @gwr0-0
-- H1 := ∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → 999 < n → n ≤ 1499 →
--         ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a077028_R1_H2_R1.H1 := by
  intro n _ _ _ _ _ _ _
  interval_cases n <;> first | (use 2; norm_num; done) | (use 6; norm_num; done) | (use 1; norm_num; done) | (use 4; norm_num; done) | (use 3; norm_num; done) | (use 12; norm_num; done) | (use 18; norm_num; done) | (use 9; norm_num; done) | (use 10; norm_num; done) | (use 8; norm_num; done) | (use 5; norm_num; done) | (use 7; norm_num; done) | (use 24; norm_num; done) | (use 36; norm_num; done) | (use 15; norm_num; done) | (use 30; norm_num; done) | (use 48; norm_num; done) | (use 20; norm_num; done) | (use 14; norm_num; done) | (use 60; norm_num; done) | (use 42; norm_num; done) | (use 22; norm_num; done) | (use 21; norm_num; done) | (use 54; norm_num; done) | (use 27; norm_num; done) | (use 26; norm_num; done) | (use 16; norm_num; done)
