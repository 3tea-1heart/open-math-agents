import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R2_H4_R1_H1_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R2.H4.R1.H1.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R2.H4.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, n ≤ 150 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →     65 ≤ n.primeFactors.card →     (∀ p ∈ n.primeFactors, 5 ≤ p) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     (∃ k p q m D A L : ℕ,       2 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧       p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧       (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧       m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧       L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧       A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧       Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧       m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧       (A * p - m) * (A * q - m) = m ^ 2 - A ∧       q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧       2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧       (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧       ¬ (3 ∣ L) ∧ (∀ r ∈ m.primeFactors, r % 6 = 5) ∧       2 * m * L ≤ p * q ∧ A * L < q ∧ 2 * m * L < q ^ 2) →     False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R2_H4_R1_H1_R1.H1 := by
  intro n hn _ hs _ _ hc h
  have hp := Finset.prod_le_prod (g := fun p => p) (fun _ _ => Nat.zero_le 5) h
  rw [Finset.prod_const, Nat.prod_primeFactors_of_squarefree hs] at hp
  have : 5 ^ 65 ≤ 150 := (Nat.pow_le_pow_right (by decide) hc).trans (hp.trans hn)
  exact absurd this (by decide)
