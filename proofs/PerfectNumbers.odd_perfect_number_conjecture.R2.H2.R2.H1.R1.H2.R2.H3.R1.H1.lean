import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1

-- Step PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H2.R2.H3.R1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1.H1 := by
  intro D hDlo hDhi hDodd h3 h4 _ s hs hs5 hsmod hs2div
  have hDne : D ≠ 1 := by omega
  obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hDne
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hDodd
    obtain ⟨m, hm⟩ := hrdvd
    omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    exact h3 hrdvd
  have hr4ne : r ≠ 4 := by
    rintro rfl
    exact absurd hrp (by decide)
  have hr5 : 5 ≤ r := by
    have := hrp.two_le
    omega
  have hr4dvd : r ^ 4 ∣ D := h4 r hrp hrdvd
  have hr4le : r ^ 4 ≤ 925 := (Nat.le_of_dvd (by omega) hr4dvd).trans hDhi
  have hreq : r = 5 := by
    by_contra hne
    have hr6 : 6 ≤ r := by omega
    have hpow : 6 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr6 4
    omega
  subst hreq
  have hDeq : D = 625 := by
    obtain ⟨k, hk⟩ := hr4dvd
    omega
  subst hDeq
  have hsig : ArithmeticFunction.sigma 1 625 = 781 := by
    have h5 : Nat.Prime 5 := by decide
    have h625 : (625 : ℕ) = 5 ^ 4 := by norm_num
    rw [h625, ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow h5]
    simp [Finset.sum_range_succ]
  rw [hsig] at hs2div
  have hsdiv : s ∣ 11 * 71 := dvd_trans (dvd_pow_self s (by decide : 2 ≠ 0)) hs2div
  exfalso
  rcases hs.dvd_mul.mp hsdiv with h11 | h71
  · have hs11 : s = 11 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 11)).mp h11
    subst hs11
    obtain ⟨k, hk⟩ := hs2div
    omega
  · have hs71 : s = 71 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 71)).mp h71
    subst hs71
    obtain ⟨k, hk⟩ := hs2div
    omega
