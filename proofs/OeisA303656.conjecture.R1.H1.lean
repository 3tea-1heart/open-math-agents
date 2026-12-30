import OMAReductions.R_OeisA303656_conjecture_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 500, 1 < n → ∃ c < 6, ∃ d < 4, ∃ a < 23, a ^ 2 + 3 ^ c + 5 ^ d ≤ n ∧ (n - (a ^ 2 + 3 ^ c +
  5 ^ d)).sqrt ^ 2 = n - (a ^ 2 + 3 ^ c + 5 ^ d) := by
  have h : ∀ c < 21, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 500 < n ∨
      (1 < n → ∃ c < 6, ∃ d < 4, ∃ a < 23, a ^ 2 + 3 ^ c + 5 ^ d ≤ n ∧ (n - (a ^ 2 + 3 ^ c + 5 ^
        d)).sqrt ^ 2 = n - (a ^ 2 + 3 ^ c + 5 ^ d)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_OeisA303656_conjecture_R1.H1 := fun n h1 hn => by
  obtain ⟨c, _, d, _, a, _, h, e⟩ := T n hn h1
  generalize (n - (a ^ 2 + 3 ^ c + 5 ^ d)).sqrt = b at e
  exact ⟨a, b, c, d, by omega⟩
