import OMAReductions.R_oeis_a308621_R1
import Mathlib
-- Mixed-radix certificates for 1 through 1000. The four fields have
-- bounds 16, 45, 10 and 2. Each record occupies one base-10080 digit.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, 0 < n → ∃ c < 10, ∃ d < 2, ∃ a < 45, ∃ b < a + 1, n = a * (a + 1) / 2 + b * (b + 1) /
  2 + 2 ^ c * 5 ^ (3 * d) := by
  have h : ∀ c < 41, ∀ n < 25 * c + 25, n < 25 * c ∨ 1000 < n ∨
      (0 < n → ∃ c < 10, ∃ d < 2, ∃ a < 45, ∃ b < a + 1, n = a * (a + 1) / 2 + b * (b + 1) / 2 +
        2 ^ c * 5 ^ (3 * d)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a308621_R1.H1 := fun n h1 h2 =>
  let ⟨c, _, d, _, a, _, b, _, h⟩ := T n h2 h1
  ⟨a, b, c, d, h⟩
