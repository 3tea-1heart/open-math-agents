import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

-- Step OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1: n ≤ 300 is a positive multiple of the product of its distinct primes, so 2^card ≤ 300 and card ≤ 8, contradicting the hypothesis on card.

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n h1 hsq hc
  intros
  exfalso
  have hc' : 9 ≤ n.primeFactors.card := by omega
  have hn : n ≠ 0 := hsq.ne_zero
  have hprod : 2 ^ n.primeFactors.card ≤ n := by
    have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 2 (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact h.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
  have h9 : 2 ^ 9 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h512 : (2 : ℕ) ^ 9 = 512 := by norm_num
  omega
