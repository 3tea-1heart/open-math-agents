import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1_H2_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →     n % 4 = 1 → 5 ∉ n.primeFactors →     100000000 * k < 5000 * n.primeFactors.card + 141005000 →     (∃ p ∈ n.primeFactors, p % 4 = 1) →     4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →     (∀ p ∈ n.primeFactors, 5 ≤ p) →     (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →     (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →     2 ≤ k → n.primeFactors.card % 4 = (k + 1) % 4 →     (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 →     (∑ p ∈ n.primeFactors, p ≡ k + n [MOD 24]) →     (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ _ _ _ _ _ hbound _ _ _ _ _ hk _ _ _ _
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hd
    omega
  have hcard : n.primeFactors.card ≤ n + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  omega

