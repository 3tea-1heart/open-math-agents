import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1: n has at least 2^13 > 300 as a divisor-product of its 13 distinct primes, impossible for n ≤ 300.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n h1 h2 hc
  unfold Erdos1052.IsUnitaryPerfect at h2
  exfalso
  have hprod : 2 ^ n.primeFactors.card ≤ n := by
    have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 2 (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact h.trans (Nat.le_of_dvd h2.2 (Nat.prod_primeFactors_dvd n))
  rw [hc] at hprod
  norm_num at hprod
  omega
