import OMAReductions.R_oeis_a306790_R1
import Mathlib
-- Step oeis-a306790.R1.H1: hypothesis H1 of reduction oeis-a306790.R1
-- Credit: @josusanmartin
-- Explicit witnesses for every n from 1 to 300 were found by search and are checked by kernel evaluation.

set_option maxHeartbeats 4000000 in
theorem T : ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ s ∈ ([1, -1] : List ℤ), ∃ k ∈ List.range 15, ∃ y ∈ List.range 8, ∃ z
  ∈ List.range 12, s * (k : ℤ) ≠ 0 ∧ s * (k : ℤ) * (3 * (s * (k : ℤ)) + 1) / 2 + ((y : ℤ) * (y +
  1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (0 < n → ∃ s ∈ ([1, -1] : List ℤ), ∃ k ∈ List.range 15, ∃ y ∈ List.range 8, ∃ z ∈
        List.range 12, s * (k : ℤ) ≠ 0 ∧ s * (k : ℤ) * (3 * (s * (k : ℤ)) + 1) / 2 + ((y : ℤ) *
        (y + 1) * (y + 2)) / 2 + ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a306790_R1.H1 := fun n hn h0 =>
  let ⟨s, _, k, _, y, _, z, _, a, b⟩ := T n hn h0
  ⟨s * k, y, z, a, b⟩
