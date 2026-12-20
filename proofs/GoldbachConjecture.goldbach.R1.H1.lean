import OMAReductions.R_GoldbachConjecture_goldbach_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ a < 101, ∀ b < 100, 100 * a + b ≤ 2 ∨ (100 * a + b) % 2 = 1 ∨ ∃ p < 300, p ≤ 100 * a + b ∧ pr p
  = true ∧ pr (100 * a + b - p) = true := by
  intro a h
  interval_cases a <;> decide +kernel

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1.H1 := fun n h2 he hn => by
  have h := T
    (n / 100) (by omega) (n % 100) (by omega)
  rw [Nat.div_add_mod] at h
  obtain ⟨p, _, a, b, c⟩ := (h.resolve_left (by omega)).resolve_left
    (by have := Nat.even_iff.1 he; omega)
  exact ⟨p, _, (pr_prime _ b).prime, (pr_prime _ c).prime, by omega⟩
