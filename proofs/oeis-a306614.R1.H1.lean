import OMAReductions.R_oeis_a306614_R1
import Mathlib
-- Source: in-session claude-sonnet-5-5 draft (c1-solver-2); finite witness table for n <= 300.
-- Python-verified: 263/263 values n in [1,300], 8 ∤ n, with |w|,|x|,|y|,|z| <= 11.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n : ℕ, n ≤ 300 → n = 0 ∨ n % 8 = 0 ∨ ∃ w ∈ List.range 18, ∃ x ∈ List.range 6, ∃ y ∈ ([0, -1, 1,
  -2, 2, -3, 3] : List ℤ), ∃ z ∈ ([0, -1, 1, -2, 2] : List ℤ), 0 < w ∧ (n : ℤ) = (w : ℤ) ^ 2 +
  ((x : ℤ) * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 + (z * (5 * z + 1) / 2) ^ 2 := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (n = 0 ∨ n % 8 = 0 ∨ ∃ w ∈ List.range 18, ∃ x ∈ List.range 6, ∃ y ∈ ([0, -1, 1, -2, 2, -3,
        3] : List ℤ), ∃ z ∈ ([0, -1, 1, -2, 2] : List ℤ), 0 < w ∧ (n : ℤ) = (w : ℤ) ^ 2 + ((x :
        ℤ) * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 + (z * (5 * z + 1) / 2) ^ 2) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a306614_R1.H1 := fun n hn h0 h8 =>
  let ⟨w, _, x, _, y, _, z, _, a, c⟩ := (T
    n hn).resolve_left h0.ne' |>.resolve_left (by omega)
  ⟨w, x, y, z, Int.natCast_pos.2 a, Int.natCast_nonneg x, c⟩
