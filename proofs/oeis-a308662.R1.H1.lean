import OMAReductions.R_oeis_a308662_R1
import Mathlib
-- Step oeis-a308662.R1.H1
-- Credit: @faddat

set_option maxHeartbeats 4000000 in
theorem T : ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ a ∈ List.range 5, ∃ b ∈ List.range 2, (2 ^ a * 5 ^ b) ^ 2 ≤ n ∧ ∃ s
  ∈ ([1, -1] : List ℤ), ∃ k ∈ List.range 11, ∃ t ∈ ([1, -1] : List ℤ), ∃ l ∈ List.range 11, (n :
  ℤ) = ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + s * (k : ℤ) * (3 * (s * (k : ℤ)) + 1) + t * (l : ℤ) * (3 * (t
  * (l : ℤ)) + 2) := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (0 < n → ∃ a ∈ List.range 5, ∃ b ∈ List.range 2, (2 ^ a * 5 ^ b) ^ 2 ≤ n ∧ ∃ s ∈ ([1, -1] :
        List ℤ), ∃ k ∈ List.range 11, ∃ t ∈ ([1, -1] : List ℤ), ∃ l ∈ List.range 11, (n : ℤ) =
        ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + s * (k : ℤ) * (3 * (s * (k : ℤ)) + 1) + t * (l : ℤ) * (3 * (t
        * (l : ℤ)) + 2)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a308662_R1.H1 := fun n hn h0 =>
  let ⟨a, _, b, _, _, s, _, k, _, t, _, l, _, e⟩ := T n hn h0
  ⟨a, b, s * k, t * l, e⟩
