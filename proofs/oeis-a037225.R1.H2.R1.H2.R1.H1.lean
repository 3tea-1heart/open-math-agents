import OMAReductions.R_oeis_a037225_R1_H2_R1_H2_R1

-- Credit: @Stewasev

theorem OMA.solution : OMA.R_oeis_a037225_R1_H2_R1_H2_R1.H1 := by
  intro n hn _ _ hcard
  exfalso
  set m := 2 * n + 1 with hm_def
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ 601 := by omega
  have hm_odd : ¬ 2 ∣ m := by omega
  have hprod_dvd : ∏ p ∈ m.primeFactors, p ∣ m :=
    Nat.prod_primeFactors_dvd m
  have hprod_le : ∏ p ∈ m.primeFactors, p ≤ 601 :=
    (Nat.le_of_dvd hm_pos hprod_dvd).trans hm_le
  have hge3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => hm_odd (h ▸ hp_dvd)
    have := hp_prime.two_le
    omega
  let S : Finset ℕ := {3, 5, 7}
  have hsub : (∏ p ∈ m.primeFactors \ S, p) * (∏ p ∈ m.primeFactors ∩ S, p) =
      ∏ p ∈ m.primeFactors, p := by
    rw [mul_comm, Finset.prod_inter_mul_prod_sdiff]
  have hge11 : ∀ p ∈ m.primeFactors \ S, 11 ≤ p := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp3 : 3 ≤ p := hge3 p hp.1
    have hpS : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
      simpa [S] using hp.2
    by_contra hlt
    have hlt' : p < 11 := by omega
    interval_cases p <;> first | exact absurd hp_prime (by decide) | omega
  have hcard_inter : (m.primeFactors ∩ S).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hcard_diff_add : (m.primeFactors ∩ S).card + (m.primeFactors \ S).card =
      m.primeFactors.card :=
    Finset.card_inter_add_card_sdiff m.primeFactors S
  have hdiff_prod : 11 ^ (m.primeFactors \ S).card ≤ ∏ p ∈ m.primeFactors \ S, p := by
    calc 11 ^ (m.primeFactors \ S).card
        = ∏ _p ∈ m.primeFactors \ S, 11 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors \ S, p := Finset.prod_le_prod' hge11
  have hinter_prod : 3 ^ (m.primeFactors ∩ S).card ≤ ∏ p ∈ m.primeFactors ∩ S, p := by
    calc 3 ^ (m.primeFactors ∩ S).card
        = ∏ _p ∈ m.primeFactors ∩ S, 3 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors ∩ S, p := by
          apply Finset.prod_le_prod'
          intro p hp
          exact hge3 p (Finset.mem_inter.mp hp).1
  have hk : (m.primeFactors ∩ S).card = 0 ∨
      (m.primeFactors ∩ S).card = 1 ∨
      (m.primeFactors ∩ S).card = 2 ∨
      (m.primeFactors ∩ S).card = 3 := by omega
  rcases hk with h0 | h1 | h2 | h3
  · have hd : 4 ≤ (m.primeFactors \ S).card := by omega
    have h11 : 11 ^ 4 ≤ 11 ^ (m.primeFactors \ S).card := Nat.pow_le_pow_right (by omega) hd
    have hp1 : 1 ≤ ∏ p ∈ m.primeFactors ∩ S, p := by rw [h0] at hinter_prod; simpa using hinter_prod
    have := Nat.mul_le_mul (h11.trans hdiff_prod) hp1
    omega
  · have hd : 3 ≤ (m.primeFactors \ S).card := by omega
    have h11 : 11 ^ 3 ≤ 11 ^ (m.primeFactors \ S).card := Nat.pow_le_pow_right (by omega) hd
    have hp1 : 3 ≤ ∏ p ∈ m.primeFactors ∩ S, p := by rw [h1] at hinter_prod; simpa using hinter_prod
    have := Nat.mul_le_mul (h11.trans hdiff_prod) hp1
    omega
  · have hd : 2 ≤ (m.primeFactors \ S).card := by omega
    have h11 : 11 ^ 2 ≤ 11 ^ (m.primeFactors \ S).card := Nat.pow_le_pow_right (by omega) hd
    have hp1 : 9 ≤ ∏ p ∈ m.primeFactors ∩ S, p := by rw [h2] at hinter_prod; simpa using hinter_prod
    have := Nat.mul_le_mul (h11.trans hdiff_prod) hp1
    omega
  · have hd : 1 ≤ (m.primeFactors \ S).card := by omega
    have h11 : 11 ≤ 11 ^ (m.primeFactors \ S).card := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 11) hd
    have heq : m.primeFactors ∩ S = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3]; decide)
    have hp1 : ∏ p ∈ m.primeFactors ∩ S, p = 105 := by rw [heq]; decide
    have := Nat.mul_le_mul (h11.trans hdiff_prod) hp1.ge
    omega
