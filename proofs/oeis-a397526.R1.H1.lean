import OMAReductions.R_oeis_a397526_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 200, 0 < n → ∃ p < 6 * n, pr p = true ∧ pr (6 * n - p) = true ∧ pr (2 * p + 1) = true ∧ pr
  (4 * (6 * n - p) + 1) = true := by
  have h : ∀ c < 9, ∀ n < 25 * c + 25, n < 25 * c ∨ 200 < n ∨
      (0 < n → ∃ p < 6 * n, pr p = true ∧ pr (6 * n - p) = true ∧ pr (2 * p + 1) = true ∧ pr (4 *
        (6 * n - p) + 1) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a397526_R1.H1 := fun n hn h0 =>
  let ⟨p, _, a, b, c, d⟩ := T n hn h0
  ⟨p, _, pr_prime _ a, pr_prime _ b, by omega, pr_prime _ c, pr_prime _ d⟩
