import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H2_R1

-- Credit: @SultanovIlnur
-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R2.H2.R1.H1: vacuous window.
-- n is odd and 3 does not divide n, so every prime factor of n is at least 5. Then
-- n ≥ 5 ^ (number of prime factors with multiplicity) ≥ 5 ^ 4 = 625 > 300.

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H2_R1.H1 := by
  intro n _ _ _ hn hodd _ _ hlen _ _ _ _ h3
  exfalso
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have key : ∀ r ∈ n.primeFactorsList, 5 ≤ r := by
    intro r hr
    have hp := Nat.prime_of_mem_primeFactorsList hr
    have hd := Nat.dvd_of_mem_primeFactorsList hr
    have h2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
    have h3' : r ≠ 3 := by rintro rfl; exact h3 hd
    have h4 : r ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    have := hp.two_le
    omega
  have hb := List.pow_card_le_prod n.primeFactorsList 5 key
  rw [Nat.prod_primeFactorsList hn0] at hb
  have h625 : 5 ^ 4 ≤ 5 ^ n.primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) hlen
  omega
