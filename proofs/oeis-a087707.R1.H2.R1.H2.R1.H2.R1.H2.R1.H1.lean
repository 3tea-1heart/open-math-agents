import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @SultanovIlnur
-- In the window only n = 233 and n = 242 meet the residue conditions.
-- For n = 242 the seventh iterate of k ↦ (5k + 2)/3 is 8679, divisible by 3, so the hypothesis fails.
-- For n = 233 the eleventh iterate of f is the integer 64465 > 233.

open OMA.S_oeis_a087707 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4 h5 h6
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  have hn : n = 233 ∨ n = 242 := by omega
  rcases hn with rfl | rfl
  · refine ⟨11, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f]
    norm_num
  · exact absurd (h5 7 (by norm_num)) (by decide)
