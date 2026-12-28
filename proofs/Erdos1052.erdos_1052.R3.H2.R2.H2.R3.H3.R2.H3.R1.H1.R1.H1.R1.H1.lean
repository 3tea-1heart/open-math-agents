import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n →     ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card=4 →     n.factorization 2 % 4=2 → n=87360

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ hc h2
  exfalso
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hc
  have hmem : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
      p.Prime ∧ p ≠ 2 := by
    intro p hp
    have h3 := Finset.mem_erase.1 (Finset.mem_filter.1 hp).1
    exact ⟨Nat.prime_of_mem_primeFactors h3.2, h3.1⟩
  have hd : ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1), p ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _
      (fun p hp => (Finset.mem_erase.1 (Finset.mem_filter.1 hp).1).2)).trans
      (Nat.prod_primeFactors_dvd n)
  have h4 : 2 ^ 2 ∣ n :=
    (pow_dvd_pow 2 (by omega : 2 ≤ n.factorization 2)).trans (Nat.ordProj_dvd n 2)
  have hco : Nat.Coprime (2 ^ 2)
      (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1), p) :=
    Nat.Coprime.prod_right fun p hp =>
      Nat.Coprime.pow_left 2
        ((Nat.coprime_primes Nat.prime_two (hmem p hp).1).2 (Ne.symm (hmem p hp).2))
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hco h4 hd)
  have h81 := Finset.pow_card_le_prod
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) (fun p => p) 3
    (fun p hp => by
      have h5 := (hmem p hp).1.two_le
      have h6 := (hmem p hp).2
      omega)
  rw [hc] at h81
  omega
