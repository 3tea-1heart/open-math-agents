import OMAReductions.R_mse_4877902_R1

open OMA.S_mse_4877902

private lemma card_divisors_prime_pow' {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hp0 : p ≠ 0 := hp.ne_zero
    rw [Nat.card_divisors (pow_ne_zero k hp0), Nat.primeFactors_prime_pow hk hp,
        Finset.prod_singleton, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

theorem OMA.solution : OMA.R_mse_4877902_R1.H2 := by
  intro n hn hhc
  by_contra hodd
  have hodd_nat : n % 2 = 1 := by
    rw [Nat.even_iff] at hodd
    omega
  have hge3 : 3 ≤ n := by omega
  have hfac : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    by_contra hlt
    have hp2 : p = 2 := by omega
    subst hp2
    have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
    omega
  obtain ⟨q, hq_mem⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
  have hq_ge3 : 3 ≤ q := hfac q hq_mem
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  let m : ℕ := 2 * (n / q)
  have hm_pos : 0 < m := by
    have : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    omega
  have hm_lt : m < n := by
    have hmul : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd
    have hpos_div : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    change 2 * (n / q) < n
    nlinarith
  have hm_card : n.divisors.card ≤ m.divisors.card := by
    let e := n.factorization q
    let r := n / q ^ e
    have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq_prime (by omega) hq_dvd
    have hq_pow_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
    have hr_cop : Nat.Coprime r q := (Nat.coprime_ordCompl hq_prime (by omega)).symm
    have hr_odd : Nat.Coprime r 2 := by
      have hrdvd : r ∣ n := Nat.div_dvd_of_dvd hq_pow_dvd
      refine Nat.coprime_two_right.mpr ?_
      rw [Nat.odd_iff]
      by_contra h
      have h2r : 2 ∣ r := by omega
      have h2n : 2 ∣ n := h2r.trans hrdvd
      omega
    have h2_cop_q : Nat.Coprime 2 q := by
      refine Nat.coprime_two_left.mpr ?_
      rw [Nat.odd_iff]
      by_contra h
      have h2q : 2 ∣ q := by omega
      have hq2 : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2q
      omega
    have hmul_pow : q ^ e * r = n := Nat.mul_div_cancel' hq_pow_dvd
    have hm_eq : m = 2 * (q ^ (e - 1) * r) := by
      have hqe : q ^ e = q * q ^ (e - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0) with ⟨k, hk⟩
        rw [hk, Nat.succ_sub_one, pow_succ']
      have hnq : n / q = q ^ (e - 1) * r := by
        apply Nat.eq_of_mul_eq_mul_left hq_prime.pos
        rw [Nat.mul_div_cancel' hq_dvd, ← mul_assoc, ← hqe, hmul_pow]
      change 2 * (n / q) = 2 * (q ^ (e - 1) * r)
      rw [hnq]
    have hdn : n.divisors.card = (e + 1) * r.divisors.card := by
      rw [← hmul_pow, Nat.Coprime.card_divisors_mul (hr_cop.symm.pow_left e),
          card_divisors_prime_pow' hq_prime]
    have hdm : m.divisors.card = 2 * e * r.divisors.card := by
      have hcop_m2 : Nat.Coprime 2 (q ^ (e - 1) * r) :=
        (h2_cop_q.pow_right _).mul_right hr_odd.symm
      rw [hm_eq, Nat.Coprime.card_divisors_mul hcop_m2,
          Nat.Coprime.card_divisors_mul (hr_cop.symm.pow_left _),
          card_divisors_prime_pow' hq_prime,
          (show (2 : ℕ).divisors.card = 2 by decide)]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0) with ⟨k, hk⟩
      simp [hk, mul_assoc]
    rw [hdn, hdm]
    exact Nat.mul_le_mul_right _ (by omega)
  exact not_lt_of_ge hm_card (hhc.2 m hm_pos hm_lt)
