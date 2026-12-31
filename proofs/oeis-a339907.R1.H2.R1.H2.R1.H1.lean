import OMAReductions.R_oeis_a339907_R1_H2_R1_H2_R1

-- Step oeis-a339907.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a339907.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → Odd n → Squarefree n → 15 ≤ n.primeFactors.card →     2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

theorem OMA.solution : OMA.R_oeis_a339907_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hle _ _ hcard
  have h1 : 2 ^ n.primeFactors.card ≤ n.primeFactors.prod id := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : n.primeFactors.prod id ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h3 : 600 < 2 ^ 15 := by decide
  have h4 : 2 ^ 15 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by decide) hcard
  omega

