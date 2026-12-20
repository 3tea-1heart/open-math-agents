import OMAReductions.R_oeis_a356741_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && if x < 3025 then
    (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
  else Nat.blt x 9006001 && Nat.beq (x.gcd (Nat.factorial 3000)) 1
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
      (Nat.dvd_factorial (Nat.minFac_pos x) (by nlinarith : x.minFac ≤ 3000))
    rw [Nat.eq_of_beq_eq_true h.2.2] at hd
    exact (Nat.minFac_prime (by omega)).one_lt.ne' (Nat.dvd_one.1 hd)


theorem OMA.solution : OMA.R_oeis_a356741_R1.H1 := fun q hq h2 h => by
  obtain ⟨d, -, a, b, c⟩ | ⟨p, -, a, b⟩ := ((by decide +kernel : ∀ q ≤ 1000, q = 2 ∨
    (∃ d < 32, 1 < d ∧ d < q ∧ q % d = 0) ∨ ∃ p < 18, pr p = true ∧
      pr (q + primorial p) = true) q h).resolve_left h2
  · have := hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)
    omega
  · exact ⟨p, pr_prime _ a, pr_prime _ b⟩
