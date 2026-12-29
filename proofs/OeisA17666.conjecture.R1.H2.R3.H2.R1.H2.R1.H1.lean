import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1

-- Step OeisA17666.conjecture.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H2.R3.H2.R1.H2.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n k hn _ hodd _ _ hcard _ _
  exfalso
  have h0 : 0 < n := by omega
  have hle : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd h0 (Nat.prod_primeFactors_dvd n)
  have h3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 := hpp.two_le
    rcases Nat.eq_or_lt_of_le hp2 with h | h
    · exfalso
      have : 2 ∣ n := h ▸ Nat.dvd_of_mem_primeFactors hp
      rw [Nat.odd_iff] at hodd
      omega
    · omega
  have hpow : 3 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' h3
  have h16 : 3 ^ 16 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  have : (3 : ℕ) ^ 16 = 43046721 := by norm_num
  omega
