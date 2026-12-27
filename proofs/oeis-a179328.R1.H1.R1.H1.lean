import OMAReductions.R_oeis_a179328_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a179328_R1_H1_R1.H1 := by
  intro n m ⟨hn, hm7⟩
  subst hn
  refine ⟨7, by norm_num, hm7, ?_⟩
  have hc7 : Nat.count Nat.Prime 7 = 3 := by decide
  have hp0 : Nat.nth Nat.Prime 0 = 2 := by
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hc]
    exact Nat.nth_count (by norm_num : Nat.Prime 2)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := by
    have hc : Nat.count Nat.Prime 5 = 2 := by decide
    rw [← hc]
    exact Nat.nth_count (by norm_num : Nat.Prime 5)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := by
    have hc : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← hc]
    exact Nat.nth_count (by norm_num : Nat.Prime 11)
  rw [hc7, show 3 - 1 = 2 by rfl, show 3 + 1 = 4 by rfl, hp0, hp2, hp4]
  have hrat : (((7 - 5 : ℕ) : ℚ) / ((11 - 7 : ℕ) : ℚ)) = (1 : ℚ) / 2 := by norm_num
  rw [hrat]
  norm_num
