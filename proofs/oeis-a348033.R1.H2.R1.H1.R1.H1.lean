import OMAReductions.R_oeis_a348033_R1_H2_R1_H1_R1

section

open ArithmeticFunction Finset

/-- For odd `n` and a prime factor `p`, `1 + p + ... + p ^ e` is even exactly when `e` is odd. -/
private lemma two_dvd_iff {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) (e : ℕ) :
    2 ∣ ∑ k ∈ range (e + 1), p ^ k ↔ Odd e := by
  rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even, odd_sum_iff_odd_card_odd]
  simp [(hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).pow, Nat.odd_add_one]

theorem OMA.solution : OMA.R_oeis_a348033_R1_H2_R1_H1_R1.H1 :=
  by
  intro u v hu hv heq
  -- write `σ (v ^ 2)` as a square times a squarefree number `a`; `a` turns out to be the prime `q`
  obtain ⟨a, b, hM, ha⟩ := Nat.sq_mul_squarefree (sigma 1 (v ^ 2))
  have hS : ¬ 2 ∣ sigma 1 (v ^ 2) := by
    rw [sigma_one_apply, Nat.sum_divisors hv.pow.pos.ne', Nat.prime_two.prime.dvd_finsetProd_iff]
    rintro ⟨p, hp, h⟩
    rw [two_dvd_iff hv.pow hp, Nat.factorization_pow] at h
    exact Nat.not_odd_iff_even.2 (even_two_mul _) h
  have hN : v ^ 2 * sigma 1 (v ^ 2) = (v * b) ^ 2 * a := by rw [← hM]; ring
  have ho : Odd ((v * b) ^ 2 * a) := hN ▸ hv.pow.mul (Nat.odd_iff.2 (by omega))
  rw [hN, sigma_one_apply, Nat.sum_divisors ho.pos.ne', mul_assoc] at heq
  have hf (p : ℕ) : ((v * b) ^ 2 * a).factorization p
      = 2 * (v * b).factorization p + a.factorization p := by
    rw [Nat.factorization_mul (left_ne_zero_of_mul ho.pos.ne') ha.ne_zero, Nat.factorization_pow]
    rfl
  have h4 : ¬ 4 ∣ 2 * (u ^ 2 * v ^ 2) := by
    obtain ⟨k, hk⟩ := (hu.pow (n := 2)).mul (hv.pow (n := 2))
    omega
  obtain ⟨q, hq, h2⟩ := Nat.prime_two.prime.exists_mem_finset_dvd (heq ▸ dvd_mul_right 2 _)
  have he := (two_dvd_iff ho hq _).1 h2
  have haq : a.primeFactors = {q} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun p hp => ?_⟩
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      intro h
      rw [hf, h] at he
      exact Nat.not_odd_iff_even.2 (even_two_mul _) he
    · have hp' := Nat.primeFactors_mono (dvd_mul_left a ((v * b) ^ 2)) ho.pos.ne' hp
      -- a second odd exponent would make the divisor sum divisible by four
      by_contra hne
      apply h4
      rw [← heq]
      refine dvd_trans ?_ (prod_dvd_prod_of_subset {p, q} _ _ (by simp [insert_subset_iff, hp', hq]))
      rw [prod_pair hne]
      refine mul_dvd_mul ((two_dvd_iff ho hp' _).2 ?_) h2
      rw [hf, Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
      exact odd_two_mul_add_one _
  have hA := Nat.prod_primeFactors_of_squarefree ha
  rw [haq, prod_singleton] at hA
  subst hA
  refine ⟨q, b, Nat.prime_of_mem_primeFactors hq, ?_, by rw [← hM, mul_comm]⟩
  by_contra h
  have h3 : q % 4 = 3 := by
    have := Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    omega
  apply h4
  rw [← heq]
  refine dvd_trans ?_ (dvd_prod_of_mem _ hq)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod q, h3]
  change ∑ k ∈ range _, (-1 : ZMod 4) ^ k = 0
  rw [neg_one_geom_sum, if_pos he.add_one]

end
