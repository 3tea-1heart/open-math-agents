import OMAReductions.R_mo_334474_R1
import Mathlib.Tactic
import Mathlib
-- Step mo-334474.R1.H1: hypothesis H1 of reduction mo-334474.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (x, y, a, b, c, d) packed 19 bits per n into one natural number, each checked by `decide`.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, 1 < n → ∃ a < 5, ∃ b < 4, ∃ c < 5, ∃ d < 3, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2
  ≤ n ∧ ∃ x < 32, x ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 ≤ n ∧ (n - (x ^ 2 + (2 ^ a *
  3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2)).sqrt ^ 2 = n - (x ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^
  d) ^ 2) := by
  have h : ∀ c < 41, ∀ n < 25 * c + 25, n < 25 * c ∨ 1000 < n ∨
      (1 < n → ∃ a < 5, ∃ b < 4, ∃ c < 5, ∃ d < 3, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 ≤ n
        ∧ ∃ x < 32, x ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 ≤ n ∧ (n - (x ^ 2 + (2 ^ a
        * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2)).sqrt ^ 2 = n - (x ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c
        * 5 ^ d) ^ 2)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_mo_334474_R1.H1 := fun n h1 h2 => by
  obtain ⟨a, _, b, _, c, _, d, _, -, x, _, h, e⟩ := T n h2 h1
  generalize (n - (x ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2)).sqrt = y at e
  exact ⟨x, y, a, b, c, d, by omega⟩
