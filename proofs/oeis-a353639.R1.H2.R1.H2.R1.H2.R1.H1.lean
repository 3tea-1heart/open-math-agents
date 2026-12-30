import OMAReductions.R_oeis_a353639_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a353639_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a353639_R1_H2_R1_H2_R1_H2_R1.H1
  intro n e h1 h2 h3 h4 h5 _
  have hd : n.primeFactors.prod id ∣ n := Nat.prod_primeFactors_dvd n
  have hle : 2 ^ n.primeFactors.card ≤ n.primeFactors.prod id :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h6 := Nat.le_of_dvd (by omega) hd
  have h7 : 2 ^ 166 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h4
  have h8 : (600:ℕ) < 2 ^ 166 := by norm_num
  omega
