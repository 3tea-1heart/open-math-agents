import OMAReductions.R_oeis_a215174_R2_H4_R1

-- Step oeis-a215174.R2.H4.R1.H1: vacuous: m <= 300 has 2^(#prime factors) <= m, so fewer than 9 prime factors.

theorem OMA.solution : OMA.R_oeis_a215174_R2_H4_R1.H1 := by
  intro m hm hc
  exfalso
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp at hc
  have h := Finset.pow_card_le_prod m.primeFactors (fun p => p) 2
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 := h.trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd m))
  have hk : 2 ^ 9 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hc
  norm_num at hk
  omega
