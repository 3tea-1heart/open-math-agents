import OMAReductions.R_oeis_a306225_R1
import Mathlib
-- Step oeis-a306225.R1.H1: hypothesis H1 of reduction oeis-a306225.R1
-- Credit: @muhuuh

set_option synthInstance.maxSize 4096 in

set_option maxHeartbeats 4000000 in
theorem T : ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ w ∈ List.range 2, ∃ x ∈ List.range 4, (w = 0 ∨ w = 1) ∧ w ≤ x ∧ ∃ s
  ∈ ([1, -1] : List ℤ), ∃ k ∈ List.range 15, ∃ t ∈ ([1, -1] : List ℤ), ∃ l ∈ List.range 15, s * k
  * (3 * (s * k) - 1) / 2 < t * l * (3 * (t * l) - 1) / 2 ∧ (n : ℤ) = w + x ^ 5 + s * k * (3 * (s
  * k) - 1) / 2 + t * l * (3 * (t * l) - 1) / 2 := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (0 < n → ∃ w ∈ List.range 2, ∃ x ∈ List.range 4, (w = 0 ∨ w = 1) ∧ w ≤ x ∧ ∃ s ∈ ([1, -1] :
        List ℤ), ∃ k ∈ List.range 15, ∃ t ∈ ([1, -1] : List ℤ), ∃ l ∈ List.range 15, s * k * (3 *
        (s * k) - 1) / 2 < t * l * (3 * (t * l) - 1) / 2 ∧ (n : ℤ) = w + x ^ 5 + s * k * (3 * (s
        * k) - 1) / 2 + t * l * (3 * (t * l) - 1) / 2) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a306225_R1.H1 := fun n hn h0 =>
  let ⟨w, _, x, _, a, b, s, _, k, _, t, _, l, _, c, d⟩ := T
    n hn h0
  ⟨w, x, s * k, t * l, a, b, c, d⟩
