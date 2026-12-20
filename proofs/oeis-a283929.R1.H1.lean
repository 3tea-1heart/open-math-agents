import OMAReductions.R_oeis_a283929_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a283929_R1.H1 := fun n h h1 => by
  obtain ⟨q, -, p, -, a, b, c, d, e, f⟩ := ((by decide +kernel : ∀ n ≤ 300, n ≤ 30 ∨ ∃ q < 60, ∃ p < 8, p < q ∧
    pr p = true ∧ pr q = true ∧ p * q ≤ n ∧ pr (n - p * q) = true ∧
      (pr (n - p * q - 2) = true ∨ pr (n - p * q + 2) = true)) n h).resolve_left (by omega)
  exact ⟨_, p, q, pr_prime _ e, f.imp (pr_prime _) (pr_prime _), pr_prime _ b, pr_prime _ c, a, by omega⟩
