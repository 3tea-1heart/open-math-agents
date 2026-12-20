import OMAReductions.R_oeis_a037020_R1
import Mathlib
-- Step oeis-a037020.R1.H1: hypothesis H1 of reduction oeis-a037020.R1
-- Credit: @mkahugu
-- H1 := ∀ m : ℕ, 8 ≤ m → Even m → m ≤ 1000 →     ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q + r

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a037020_R1.H1 := fun m h1 e h2 => by
  obtain ⟨q, -, a, b, c⟩ := (((by decide +kernel : ∀ m ≤ 1000, m < 8 ∨ m % 2 = 1 ∨ ∃ q < 74, 2 * q < m ∧
    pr q = true ∧ pr (m - q) = true) m h2).resolve_left (by omega)).resolve_left
      (by have := Nat.even_iff.1 e; omega)
  exact ⟨q, _, pr_prime _ b, pr_prime _ c, by omega, by omega⟩
