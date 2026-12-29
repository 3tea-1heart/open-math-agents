import OMAReductions.R_oeis_a239546_R2_H3_R1_H2_R1

-- Step oeis-a239546.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a239546.R2.H3.R1.H2.R1
-- Credit: @SultanovIlnur

theorem OMA.solution : OMA.R_oeis_a239546_R2_H3_R1_H2_R1.H1 := by
  intro t d k hlo hhi hodd _ _ _ _ hpf
  exfalso
  have ht0 : t ≠ 0 := by omega
  have hge3 : ∀ p ∈ t.primeFactors, 3 ≤ p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨m, hm⟩ := hodd
      obtain ⟨q, hq⟩ := hdvd
      omega
    have := hprime.two_le
    omega
  have hpow : 3 ^ t.primeFactors.card ≤ ∏ p ∈ t.primeFactors, p := by
    calc 3 ^ t.primeFactors.card = ∏ _p ∈ t.primeFactors, (3 : ℕ) := by simp
      _ ≤ ∏ p ∈ t.primeFactors, p := Finset.prod_le_prod' hge3
  have hprod : ∏ p ∈ t.primeFactors, p ≤ t :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd t)
  have h39 : 3 ^ 9 ≤ 3 ^ t.primeFactors.card := Nat.pow_le_pow_right (by omega) hpf
  omega
