import OMAReductions.R_oeis_a302983_R1
import Mathlib.Tactic
import Mathlib
-- Step oeis-a302983.R1.H1: hypothesis H1 of reduction oeis-a302983.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (x, y, z, w) packed 16 bits per n into one natural number, each checked by `decide`.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 1000, 3 < n → ∃ z < 10, ∃ w < 9, ∃ y < 23, 2 ^ z + 3 * 2 ^ w + 2 * y ^ 2 ≤ n ∧ (n - (2 ^ z
  + 3 * 2 ^ w + 2 * y ^ 2)).sqrt ^ 2 = n - (2 ^ z + 3 * 2 ^ w + 2 * y ^ 2) := by
  have h : ∀ c < 41, ∀ n < 25 * c + 25, n < 25 * c ∨ 1000 < n ∨
      (3 < n → ∃ z < 10, ∃ w < 9, ∃ y < 23, 2 ^ z + 3 * 2 ^ w + 2 * y ^ 2 ≤ n ∧ (n - (2 ^ z + 3 *
        2 ^ w + 2 * y ^ 2)).sqrt ^ 2 = n - (2 ^ z + 3 * 2 ^ w + 2 * y ^ 2)) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a302983_R1.H1 := fun n h1 h2 =>
  let ⟨z, _, w, _, y, _, a, b⟩ := T n h2 h1
  ⟨(n - (2 ^ z + 3 * 2 ^ w + 2 * y ^ 2)).sqrt, y, z, w, by omega⟩
