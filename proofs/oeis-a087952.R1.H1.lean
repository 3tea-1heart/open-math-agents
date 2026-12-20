import OMAReductions.R_oeis_a087952_R1
import Mathlib
-- Step oeis-a087952.R1.H1: hypothesis H1 of reduction oeis-a087952.R1
-- Credit: @ehsanmok

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a087952_R1.H1 := fun n h h1 => by
  obtain ⟨j, a, b⟩ := ((by decide +kernel : ∀ n ≤ 250, n ≤ 1 ∨ ∃ j < n,
    pr ((n + j) * n + 1) = true) n h).resolve_left (by omega)
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a)
  exact ⟨_, pr_prime _ b, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1], by nlinarith,
    by nlinarith⟩
