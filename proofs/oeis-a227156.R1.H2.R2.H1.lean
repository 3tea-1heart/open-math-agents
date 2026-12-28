import OMAReductions.R_oeis_a227156_R1_H2_R2

-- Step oeis-a227156.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a227156.R1.H2.R2
-- Credit: @chrisneeley

namespace OMA.P_oeis_a227156_R1_H2_R2_H1

theorem isSquare_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, Even (n.factorization p)) : IsSquare n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_add]
  congr 1
  obtain ⟨k, hk⟩ := h p
  omega

theorem odd_sq_mod_eight {u : ℕ} (hu : u % 2 = 1) : u * u % 8 = 1 := by
  have h : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases h with h | h | h | h <;> rw [h]

end OMA.P_oeis_a227156_R1_H2_R2_H1

open OMA.P_oeis_a227156_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a227156_R1_H2_R2.H1 := by
  intro m hm hsmall hlarge
  have hm0 : m ≠ 0 := by omega
  apply isSquare_of_even_factorization hm0
  intro p
  by_contra hodd
  have hpos : m.factorization p ≠ 0 := by
    intro h0
    exact hodd (by rw [h0]; exact ⟨0, rfl⟩)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpos)
  have hdvd : p ∣ m := Nat.dvd_of_factorization_pos hpos
  have hbig : m < p * p := by
    by_contra! hle
    exact hodd (hsmall p hp hle)
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  have hfac : ∀ q, m.factorization q = p.factorization q + c.factorization q := by
    intro q
    rw [hc, Nat.factorization_mul hp.ne_zero hc0]
    rfl
  have hsq : IsSquare c := by
    apply isSquare_of_even_factorization hc0
    intro q
    by_cases hq : q.Prime
    · by_cases hqc : q ∣ c
      · have hle : q * p ≤ m := by
          rw [hc, mul_comm p c]
          exact Nat.mul_le_mul_right p (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hqc)
        have hqp : q < p := by
          by_contra! hge
          have : p * p ≤ q * p := Nat.mul_le_mul_right p hge
          omega
        have hqq : q * q ≤ m := (Nat.mul_le_mul_left q hqp.le).trans hle
        have he := hsmall q hq hqq
        rw [hfac, hp.factorization, Finsupp.single_apply, if_neg hqp.ne', zero_add] at he
        exact he
      · rw [Nat.factorization_eq_zero_of_not_dvd hqc]; exact ⟨0, rfl⟩
    · rw [Nat.factorization_eq_zero_of_not_prime c hq]; exact ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := hsq
  have huodd : u % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ u := by omega
    have : 2 ∣ m := by
      rw [hc, hu]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2 u) p
    omega
  have hc8 : c % 8 = 1 := by rw [hu]; exact odd_sq_mod_eight huodd
  have hp8 : p % 8 = 1 := by
    rw [hc, Nat.mul_mod, hc8] at hm
    simpa using hm
  exact hlarge ⟨p, hp, hbig, hp8, ⟨c, hc⟩⟩
