import OMAReductions.R_oeis_a228430_R1_H1_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && if x < 10201 then
    (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
  else Nat.blt x 100020001 && Nat.beq (x.gcd (Nat.factorial 10000)) 1
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq] at h
  split_ifs at h
  · simp only [List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
    exact Nat.prime_def_le_sqrt.2
      ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    by_contra hn
    have := Nat.minFac_sq_le_self (by omega) hn
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x)
      (Nat.dvd_factorial (Nat.minFac_pos x) (by nlinarith : x.minFac ≤ 10000))
    rw [Nat.eq_of_beq_eq_true h.2.2] at hd
    exact (Nat.minFac_prime (by omega)).one_lt.ne' (Nat.dvd_one.1 hd)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a228430_R1_H1_R1.H2 := by
  have h := (by decide +kernel : ∀ n ≤ 300, n < 151 ∨ (∃ x < 101, 0 < x ∧
    pr (x ^ 4 + (n - x) * (n - x + 1) / 2) = true) ∧ ∃ x < 101, 0 < x ∧
      pr (x ^ 3 + (n - x) * (n - x + 1) / 2) = true)
  refine ⟨fun n h1 h2 => ⟨fun _ => by omega, fun _ => ?_⟩, fun n h1 h2 _ => ?_⟩
  · obtain ⟨⟨x, _, a, c⟩, -⟩ := (h n h2).resolve_left (by omega)
    exact ⟨x, n - x, a, by omega, by omega, pr_prime _ c⟩
  · obtain ⟨-, x, _, a, c⟩ := (h n h2).resolve_left (by omega)
    exact ⟨x, n - x, a, by omega, by omega, pr_prime _ c⟩
