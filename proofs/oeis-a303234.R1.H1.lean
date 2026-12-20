import OMAReductions.R_oeis_a303234_R1
import Mathlib
-- Step oeis-a303234.R1.H1: an explicit table of two terms x(x+1)/2 + 2^y summing to n for each 1 < n <= 300, checked by the kernel.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, 1 < n → ∃ x < 25, ∃ y < 9, ∃ u < 25, ∃ v < 9, x * (x + 1) / 2 + 2 ^ y + (u * (u + 1) /
  2 + 2 ^ v) = n := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (1 < n → ∃ x < 25, ∃ y < 9, ∃ u < 25, ∃ v < 9, x * (x + 1) / 2 + 2 ^ y + (u * (u + 1) / 2 +
        2 ^ v) = n) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a303234_R1.H1 := fun n h1 hn =>
  let ⟨x, _, y, _, u, _, v, _, h⟩ := T n hn h1
  ⟨_, _, ⟨x, y, rfl⟩, ⟨u, v, rfl⟩, h⟩
