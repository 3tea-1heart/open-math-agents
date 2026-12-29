import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step OeisA76495.conjecture.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → Odd n → ¬ IsSquare n → 54 ≤ n.primeFactors.card →     Odd k → 5 ≤ k →     (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧       (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →     sigma 1 n ≠ k*n+5

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n k hlo hle _ _ hcard
  have h1 : 2 ^ n.primeFactors.card ≤ n.primeFactors.prod id := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : n.primeFactors.prod id ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h3 : 600 < 2 ^ 10 := by decide
  have h4 : 2 ^ 10 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

