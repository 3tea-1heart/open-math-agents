import OMAReductions.R_oeis_a159805_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




theorem OMA.solution : OMA.R_oeis_a159805_R1.H1 := fun m h1 h2 => by
  obtain ⟨k, -, a, b⟩ := ((by decide +kernel : ∀ m ≤ 200, m < 1 ∨ ∃ k < 39, k + 2 ≤ 2 * m ∧
    pr ((2 * m) ^ 2 - 1 - k) = true) m h2).resolve_left (by omega)
  have := pow_pos (by omega : 0 < 2 * m) 2
  exact Nat.succ_le_of_lt (Finset.card_pos.2 ⟨_, Finset.mem_filter.2
    ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, pr_prime _ b⟩⟩)
