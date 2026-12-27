import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → n ∈ A →
    (∀ a ∈ A, n < a * a) →
    (∀ p : ℕ, p.Prime → p ∣ n → p < n →
      n = p * 5 ∨ n = p * 11 ∨ ∃ a ∈ A, ¬ p ∣ a ∧ a * p ≤ n) →
    ∀ U : ℕ → Finset ℕ,
      (∀ k m : ℕ, m ∈ U k ↔ 0 < m ∧ m ≤ k ∧ ∀ d : ℕ, d ∣ m → 1 < d → d * d.minFac ≤ k) →
      (∑ a ∈ A ∩ U n, (U (n / a)).card) ≤ (U n).card →
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → n ∈ A →
    (∀ a ∈ A, n < a * a) →
    (∀ p : ℕ, p.Prime → p ∣ n → p < n →
      n = p * 5 ∨ n = p * 11 ∨ ∃ a ∈ A, ¬ p ∣ a ∧ a * p ≤ n) →
    ∀ U : ℕ → Finset ℕ,
      (∀ k m : ℕ, m ∈ U k ↔ 0 < m ∧ m ≤ k ∧ ∀ d : ℕ, d ∣ m → 1 < d → d * d.minFac ≤ k) →
      (∑ a ∈ A ∩ U n, (U (n / a)).card) ≤ (U n).card →
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos542_erdos_542_variants_only_two_R2_H2_R1
