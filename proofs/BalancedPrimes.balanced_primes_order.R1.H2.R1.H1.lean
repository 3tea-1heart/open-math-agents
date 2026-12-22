import OMAReductions.R_BalancedPrimes_balanced_primes_order_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_BalancedPrimes_balanced_primes_order_R1_H2_R1.H1 := by
  intro s d M r hs _ hM hloc B
  subst hs
  have hcop : r.Coprime M := by
    by_contra hnc
    let q := (Nat.gcd r M).minFac
    have hq_pr : q.Prime := Nat.minFac_prime hnc
    have hq_gcd : q ∣ Nat.gcd r M := Nat.minFac_dvd (Nat.gcd r M)
    have hq_r : q ∣ r := dvd_trans hq_gcd (Nat.gcd_dvd_left r M)
    have hq_M : q ∣ M := dvd_trans hq_gcd (Nat.gcd_dvd_right r M)
    rcases hloc q hq_pr with ⟨t, ht⟩
    have h0 := ht 0 (le_refl 0)
    simp only [zero_mul, add_zero] at h0
    exact h0 (dvd_add (dvd_mul_of_dvd_left hq_M t) hq_r)
  obtain ⟨p, hp_gt, hp_pr, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (M * B + r) (Nat.ne_of_gt hM) hcop
  have hrp : r ≤ p := by omega
  have hdvd : M ∣ p - r := (Nat.modEq_iff_dvd' hrp).mp hp_mod.symm
  rcases hdvd with ⟨t, ht⟩
  have hp_eq : p = M * t + r := by omega
  have htB : t ≥ B := by
    by_contra hlt
    have hle_t : t + 1 ≤ B := by omega
    have hmul : M * (t + 1) ≤ M * B := Nat.mul_le_mul_left M hle_t
    have : M * t + M ≤ M * B := by simpa [Nat.mul_add] using hmul
    omega
  refine ⟨t, htB, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simpa [hp_eq] using hp_pr
