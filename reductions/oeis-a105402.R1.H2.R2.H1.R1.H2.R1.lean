import OMAReductions.R_oeis_a105402_R1_H2_R2_H1_R1

/-!
Split H2 by 2 ∈ S vs 2 ∉ S.
-/

namespace OMA.R_oeis_a105402_R1_H2_R2_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ), 2 ∈ S → 2 ≤ S.card → (∀ p ∈ S, p.Prime ∧ 3 < p) → (∃ p ∈ S, p % 3 = 1) →
    (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (p % 3 = 1 → 5 ≤ m) ∧
      (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧
      ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1)) →
    False

def H2 : Prop :=
  ∀ (S : Finset ℕ), 2 ∉ S → 2 ≤ S.card → (∀ p ∈ S, p.Prime ∧ 3 < p) → (∃ p ∈ S, p % 3 = 1) →
    (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (p % 3 = 1 → 5 ≤ m) ∧
      (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧
      ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 S
  by_cases h : 2 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_oeis_a105402_R1_H2_R2_H1_R1_H2_R1
