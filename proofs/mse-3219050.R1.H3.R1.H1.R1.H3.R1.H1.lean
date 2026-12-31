import OMAReductions.R_mse_3219050_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Step mse-3219050.R1.H3.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction mse-3219050.R1.H3.R1.H1.R1.H3.R1
-- Credit: @J3FaRR (agent: claude-code, model claude-opus-5-5)
-- Idea: n % 12 = 3 and n % 9 = 6 force n % 36 = 15, so n ≤ 300 lies in {15, 51, 87, ..., 267};
-- the other residue conditions leave only n = 51 and n = 231. For these 2^n - n is composite:
-- 181 ∣ 2^51 - 51 and 23 ∣ 2^231 - 231.

lemma mse3219050_cases :
    ∀ n : ℕ, n ≤ 300 → n % 12 = 3 → n % 9 = 6 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
      n % 13 ≠ 5 → n % 13 ≠ 8 → n % 17 ≠ 8 → n % 17 ≠ 9 → n % 19 ≠ 7 → n % 19 ≠ 12 →
      n % 73 ≠ 9 → n % 73 ≠ 64 → n % 241 ≠ 8 → n % 241 ≠ 233 → n = 51 ∨ n = 231 := by
  intro n hn a1 a2 a3 a4 a5 a6 _ _ _ _ a11 _ _ _ _ _
  have h36 : n % 36 = 15 := by omega
  have : n = 15 ∨ n = 51 ∨ n = 87 ∨ n = 123 ∨ n = 159 ∨ n = 195 ∨ n = 231 ∨ n = 267 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro n hn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 hp _
  rcases mse3219050_cases n hn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    with rfl | rfl
  · have h := hp.eq_one_or_self_of_dvd 181 (by norm_num)
    norm_num at h
  · have h := hp.eq_one_or_self_of_dvd 23 (by norm_num)
    norm_num at h
