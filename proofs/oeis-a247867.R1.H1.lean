import OMAReductions.R_oeis_a247867_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem np {p d : ℕ} (hp : p.Prime) (a : 1 < d) (b : d < p) (c : p % d = 0) : False :=
  (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)).elim (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := fun k hk h1 h2 h5 =>
  ((by decide +kernel : ∀ k ≤ 1000, 5 ≤ k → (∃ d < 32, 1 < d ∧ d < k ∧ k % d = 0) ∨
    (∃ d < 32, 1 < d ∧ d < k + 2 ∧ (k + 2) % d = 0) ∨ ∃ i < 40,
      pr ((k ^ 3).sqrt + i) = true ∧ k ^ 3 ≤ ((k ^ 3).sqrt + i) ^ 2 ∧
        ((k ^ 3).sqrt + i) ^ 2 ≤ k ^ 2 * (k + 2)) k hk h5).elim
  (fun ⟨d, _, a, b, c⟩ => (np h1 a b c).elim) fun h => h.elim
  (fun ⟨d, _, a, b, c⟩ => (np h2 a b c).elim) fun ⟨_, _, a, b⟩ => ⟨_, pr_prime _ a, b⟩
