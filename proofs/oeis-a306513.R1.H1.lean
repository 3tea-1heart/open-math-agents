import OMAReductions.R_oeis_a306513_R1
import Mathlib
-- Step oeis-a306513.R1.H1
-- Credit: @walterreade

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a306513_R1.H1 := fun n h1 hn =>
  ((by decide +kernel : ∀ n ≤ 300, 1 ≤ n → n = 1 ∨ n = 2 ∨ ∃ p < 2 * n, pr p = true ∧
    pr (2 * n + 2 - p) = true ∧ p ≠ 2 * n + 2 - p) n hn h1).elim
  (fun h => ⟨1, 2, by subst h; decide⟩) fun h => h.elim (fun h => ⟨3, 4, by subst h; decide⟩)
  fun ⟨p, _, a, b, c⟩ => ⟨p, _, (pr_prime _ a).pos, (pr_prime _ b).pos,
    (Nat.coprime_primes (pr_prime _ a) (pr_prime _ b)).2 c, by
      rw [Nat.totient_prime (pr_prime _ a), Nat.totient_prime (pr_prime _ b)]
      have := (pr_prime _ a).two_le
      have := (pr_prime _ b).two_le
      omega⟩
