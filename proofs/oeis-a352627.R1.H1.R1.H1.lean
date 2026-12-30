import OMAReductions.R_oeis_a352627_R1_H1_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T : ∀ a < 21, ∀ b < 100, (100 * a + b) % 4 ≠ 1 ∨ 2000 < 100 * a + b ∨ ∃ c < 7, ∃ d < 5, ∃ e < 32, 2 *
  e ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 ≤ 100 * a + b ∧ (100 * a + b - (2 * e ^ 2 + c ^ 4 + 4
  * d ^ 4 + c ^ 2 * d ^ 2)).sqrt ^ 2 = 100 * a + b - (2 * e ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^
  2) := by
  intro a h
  interval_cases a <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a352627_R1_H1_R1.H1 := fun n h4 hn => by
  have h := T
    (n / 100) (by omega) (n % 100) (by omega)
  rw [Nat.div_add_mod] at h
  obtain ⟨c, _, d, _, e, _, h, g⟩ := (h.resolve_left (by omega)).resolve_left (by omega)
  generalize (n - (2 * e ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2)).sqrt = a at g
  exact ⟨a, e, c, d, by omega⟩
