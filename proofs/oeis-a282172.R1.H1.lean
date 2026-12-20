import OMAReductions.R_oeis_a282172_R1
import Mathlib
-- Step oeis-a282172.R1.H1: an explicit table of five tetrahedral numbers for each n <= 300, checked by the kernel.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, ∃ a < 12, ∃ b ≤ a, ∃ c ≤ b, ∃ d ≤ c, ∃ e ≤ d, n = a * (a + 1) * (a + 2) / 6 + b * (b +
  1) * (b + 2) / 6 + c * (c + 1) * (c + 2) / 6 + d * (d + 1) * (d + 2) / 6 + e * (e + 1) * (e +
  2) / 6 := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (∃ a < 12, ∃ b ≤ a, ∃ c ≤ b, ∃ d ≤ c, ∃ e ≤ d, n = a * (a + 1) * (a + 2) / 6 + b * (b + 1)
        * (b + 2) / 6 + c * (c + 1) * (c + 2) / 6 + d * (d + 1) * (d + 2) / 6 + e * (e + 1) * (e
        + 2) / 6) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a282172_R1.H1 := fun n hn =>
  let ⟨a, _, b, _, c, _, d, _, e, _, h⟩ := T n hn
  ⟨a, b, c, d, e, h⟩
