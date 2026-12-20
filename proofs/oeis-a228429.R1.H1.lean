import OMAReductions.R_oeis_a228429_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 300, n ≤ 1 ∨ ∃ x < 100, 0 < x ∧ x < n ∧ pr (OMA.S_oeis_a228429.p 39 x +
  OMA.S_oeis_a228429.p 40 (n - x)) = true := by
  have h : ∀ c < 13, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 300 < n ∨
      (n ≤ 1 ∨ ∃ x < 100, 0 < x ∧ x < n ∧ pr (OMA.S_oeis_a228429.p 39 x + OMA.S_oeis_a228429.p 40
        (n - x)) = true) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a228429_R1.H1 := fun n h1 h2 => by
  obtain ⟨x, -, a, b, c⟩ := (T n h2).resolve_left (by omega)
  exact ⟨x, n - x, a, by omega, by omega, pr_prime _ c⟩
