import OMAReductions.R_oeis_a300751_R1
import Mathlib
-- Step oeis-a300751.R1.H1: hypothesis H1 of reduction oeis-a300751.R1
-- Credit: @AbelCz

set_option synthInstance.maxSize 4096 in

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 250, 0 < n → ∃ x < 16, ∃ y < 16, ∃ z < 16, 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5
  * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) ∧ x ^ 2 + y ^ 2 + z ^ 2 ≤ n ∧ (n - (x ^ 2 +
  y ^ 2 + z ^ 2)).sqrt ^ 2 = n - (x ^ 2 + y ^ 2 + z ^ 2) := by
  have h : ∀ c < 11, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 250 < n ∨
      (0 < n → ∃ x < 16, ∃ y < 16, ∃ z < 16, 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z)
        ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) ∧ x ^ 2 + y ^ 2 + z ^ 2 ≤ n ∧ (n - (x ^ 2
        + y ^ 2 + z ^ 2)).sqrt ^ 2 = n - (x ^ 2 + y ^ 2 + z ^ 2)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a300751_R1.H1 := fun n hn h0 => by
  obtain ⟨x, _, y, _, z, _, p, c, d, h, e⟩ := T n hn h0
  generalize (n - (x ^ 2 + y ^ 2 + z ^ 2)).sqrt = w at e
  exact ⟨x, y, z, w, by omega, p, c, d⟩
