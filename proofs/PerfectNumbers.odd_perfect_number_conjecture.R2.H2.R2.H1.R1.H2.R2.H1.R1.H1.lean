import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1

/-!
# The fourth-power divisor bound for 625 ≤ D ≤ 925

The least prime factor must be 5 and its fourth power already exceeds
half the upper bound. The divisor sum of 625 is squarefree, whereas
every prime factor of Y is required to occur at least twice.
-/

open ArithmeticFunction

private lemma forceD (D : ℕ) (lo : 625 ≤ D) (hi : D ≤ 925)
    (odd : Odd D) (three : ¬3 ∣ D)
    (four : ∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) : D = 625 := by
  let p := D.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ D := Nat.minFac_dvd D
  have p4 := four p hp pd
  have small : p ≤ 5 := by
    by_contra! h
    have := (Nat.pow_le_pow_left (show 6 ≤ p by omega) 4).trans (Nat.le_of_dvd (by omega) p4)
    norm_num at this
    omega
  have cases : ∀ i : Fin 6, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 := by
    decide
  rcases cases ⟨p, by omega⟩ hp with h | h | h
  · change p = 2 at h
    rw [h] at pd
    exact absurd pd (by rw [Nat.odd_iff] at odd; omega)
  · change p = 3 at h
    exact (three (h ▸ pd)).elim
  · change p = 5 at h
    rw [h] at p4
    change 625 ∣ D at p4
    omega

private lemma sum625 : sigma 1 625 = 781 := by
  rw [show (625 : ℕ) = 5^4 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1.H1 := by
  intro D lo hi odd three four Y hY _ _ hsq _
  have hd := forceD D lo hi odd three four
  rw [hd, sum625] at hY ⊢
  have one : Y = 1 := by
    by_contra ne
    have hp := Nat.minFac_prime ne
    have h := (hsq _ hp (Nat.minFac_dvd Y)).2.1.trans hY
    have small : Y.minFac < 28 := by
      by_contra! ge
      have := (Nat.pow_le_pow_left ge 2).trans (Nat.le_of_dvd (by decide) h)
      norm_num at this
    have sf : ∀ i : Fin 28, 2 ≤ i.val → ¬ i.val^2 ∣ 781 := by decide +kernel
    exact sf ⟨_, small⟩ hp.two_le h
  rw [one, sigma_one_apply]
  simp
