import OMAReductions.R_oeis_a088018_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, n ≤ 6 ∨ ∃ k < 150, k + 2 ≤ n ∧ pr (n + k) = true ∧ pr (n + k + 2) = true := by
  have h : ∀ c < 41, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 1000 < n ∨
      (n ≤ 6 ∨ ∃ k < 150, k + 2 ≤ n ∧ pr (n + k) = true ∧ pr (n + k + 2) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a088018_R1.H1 := fun n h1 h2 => by
  obtain ⟨k, -, a, b, c⟩ := (T n h2).resolve_left (by omega)
  exact ⟨_, by omega, by omega, pr_prime _ b, pr_prime _ c⟩
