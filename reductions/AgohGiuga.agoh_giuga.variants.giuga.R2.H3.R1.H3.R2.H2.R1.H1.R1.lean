import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1_H1_R1

open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n.Composite → Squarefree n → Odd n → n % 12 = 11 →
    n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 144 = 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n.Composite → Squarefree n → Odd n → n % 12 = 11 →
    n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 144 = 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1_H1_R1
