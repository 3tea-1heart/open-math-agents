import OMAReductions.R_oeis_a278560_R1
import Mathlib
-- Witness table (w, x, y, z, s) for n = 0..300: n = w^2+x^2+y^2+z^2 and x+3y+5z = s^2.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, ∃ x < 18, ∃ y < 18, ∃ z < 18, IsSquare (x + 3 * y + 5 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 ≤ n
  ∧ (n - (x ^ 2 + y ^ 2 + z ^ 2)).sqrt ^ 2 = n - (x ^ 2 + y ^ 2 + z ^ 2) := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (∃ x < 18, ∃ y < 18, ∃ z < 18, IsSquare (x + 3 * y + 5 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 ≤ n ∧
        (n - (x ^ 2 + y ^ 2 + z ^ 2)).sqrt ^ 2 = n - (x ^ 2 + y ^ 2 + z ^ 2)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a278560_R1.H1 := fun n hn => by
  obtain ⟨x, _, y, _, z, _, c, h, e⟩ := T n hn
  generalize (n - (x ^ 2 + y ^ 2 + z ^ 2)).sqrt = w at e
  exact ⟨w, _, ⟨x, y, z, rfl, c⟩, by omega⟩
