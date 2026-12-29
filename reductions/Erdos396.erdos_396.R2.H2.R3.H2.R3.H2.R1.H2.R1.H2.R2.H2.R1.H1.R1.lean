import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      4 * ((range (M * T)).filter fun s =>
        M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p ≤ Nat.sqrt (M * T) ∧
          ∀ d ∈ Nat.digits p (s / p), 2 * d < p).card ≤ T

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      4 * ((range (M * T)).filter fun s =>
        M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p ≤ Nat.sqrt (M * T) ∧
          ∀ d ∈ Nat.digits p (s / p), 2 * d < p).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
