import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R4.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: the at least 7 odd prime factors of n multiply to at least 3^7 > 300, impossible for n ≤ 300.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 hc _
  unfold Erdos1052.IsUnitaryPerfect at h2
  have hcard : 7 ≤ (n.primeFactors.erase 2).card := by
    have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    omega
  have h3 : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p := by
    intro p hp
    have hne := Finset.ne_of_mem_erase hp
    have h2le := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
    omega
  have hpow := Finset.pow_card_le_prod (n.primeFactors.erase 2) (fun p => p) 3 h3
  have hdvd : ∏ p ∈ n.primeFactors.erase 2, p ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.erase_subset 2 _)).trans (Nat.prod_primeFactors_dvd n)
  have hle := hpow.trans (Nat.le_of_dvd h2.2 hdvd)
  have h37 : 3 ^ 7 ≤ 3 ^ (n.primeFactors.erase 2).card := Nat.pow_le_pow_right (by norm_num) hcard
  have h5 : (3 : ℕ) ^ 7 = 2187 := by norm_num
  omega
