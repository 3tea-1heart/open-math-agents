import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1.H1 :=
  by
  intro t n e hprod hpr hn odd hcard hc
  have dv : ∀ p ∈ t, p ∣ n := fun p hp => hprod ▸ Finset.dvd_prod_of_mem _ hp
  have eqn : ∑ p ∈ t, e p * (n / p : ℕ) = 1 := by
    have b : ∀ p ∈ t, 385 * (n / p) ≤
        35 * n + (if p = 5 then 42 * n else 0) + if p = 7 then 20 * n else 0 := fun p hp => by
      obtain ⟨pp, p5⟩ := hpr p hp
      by_cases h : p < 11
      · interval_cases p <;> norm_num at pp <;> split_ifs <;> omega
      have := Nat.div_le_div_left (a := n) (not_lt.1 h) (by omega)
      split_ifs <;> omega
    have s := Finset.sum_le_sum b
    rw [← Finset.mul_sum] at s
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq'] at s
    have := Nat.mul_le_mul_right (35 * n) hcard
    have h3 := hprod ▸ Finset.prod_primes_dvd (∑ p ∈ t, e p * (n / p : ℕ) - 1).natAbs
      (fun p hp => (hpr p hp).1.prime) fun p hp => Int.natCast_dvd.1 <| Int.ModEq.dvd <|
        Int.ModEq.symm <| (Int.sum_modEq_single (absurd hp) fun q hq h =>
          Int.modEq_zero_iff_dvd.2 ((Int.natCast_dvd_natCast.2 (Nat.dvd_div_of_mul_dvd
            (((Nat.coprime_primes (hpr q hq).1 (hpr p hp).1).2 h).mul_dvd_of_dvd_of_dvd
              (dv q hq) (dv p hp)))).mul_left (e q))).trans
          (by rcases hc p hp with ⟨h, -, m⟩ | ⟨h, -, m⟩ <;> simpa [h] using m.neg)
    have h2 := (Int.natAbs_sum_le t _).trans (Finset.sum_le_sum fun p hp =>
      show (e p * (n / p : ℕ)).natAbs ≤ n / p by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        rcases hc p hp with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
    have := Nat.eq_zero_of_dvd_of_lt h3 (by split_ifs at s <;> omega)
    omega
  have E : ∀ m : ℤ, (∀ p ∈ t, e p * (n / p : ℕ) % m = 1 % m) → (t.card : ℤ) % m = 1 % m :=
    fun m h => by
      have := Int.ModEq.sum h
      rw [eqn] at this
      simpa [Int.ModEq] using this.symm
  refine ⟨eqn, ?_, fun h4 => ?_⟩
  · have := E 2 fun p hp => by
      have := Nat.odd_iff.1 (Odd.of_dvd_nat odd (Nat.div_dvd_of_dvd (dv p hp)))
      rcases hc p hp with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    omega
  · have := E 4 fun p hp => by
      have := Nat.odd_iff.1 (Odd.of_dvd_nat odd (dv p hp))
      have := Nat.mul_div_cancel' (dv p hp)
      have : (4 : ℤ) ∣ (p + e p) * (n / p : ℕ) := Dvd.dvd.mul_right (by
        rcases hc p hp with ⟨h, d, -⟩ | ⟨h, d, -⟩ <;> rw [h] <;>
          have := mt (Nat.dvd_trans · d) (by omega : ¬ 4 ∣ n - 1) <;> omega) _
      rw [add_mul] at this
      omega
    omega
