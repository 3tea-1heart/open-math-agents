import OMAReductions.R_oeis_a303543_R1
import Mathlib
-- Step oeis-a303543.R1.H1: hypothesis H1 of reduction oeis-a303543.R1
-- Credit: @josusanmartin
-- Explicit witnesses for every n from 2 to 300 were found by search and are checked by kernel evaluation, with Catalan numbers computed as central binomials over k+1.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, n ≤ 1 ∨ ∃ a < 6, ∃ b < 18, ∃ k < 7, ∃ m < 7, 0 < k ∧ 0 < m ∧ a ^ 2 + b ^ 2 + catalan k
  + catalan m = n := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (n ≤ 1 ∨ ∃ a < 6, ∃ b < 18, ∃ k < 7, ∃ m < 7, 0 < k ∧ 0 < m ∧ a ^ 2 + b ^ 2 + catalan k +
        catalan m = n) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a303543_R1.H1 := fun n h h1 => by
  obtain ⟨a, -, b, -, k, -, m, -, c⟩ := (T n h).resolve_left (by omega)
  exact ⟨a, b, k, m, c⟩
