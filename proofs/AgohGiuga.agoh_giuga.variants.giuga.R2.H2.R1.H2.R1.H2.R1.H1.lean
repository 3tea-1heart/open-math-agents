import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H2_R1_H2_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H2.R1.H2.R1.H2.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hle _ _ _ _ _ _ hcard _ _ _ _ _ _ _
  have hne : n ≠ 0 := by
    rintro rfl
    simp at hcard
  have hprod : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h9 : 2 ^ 9 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
