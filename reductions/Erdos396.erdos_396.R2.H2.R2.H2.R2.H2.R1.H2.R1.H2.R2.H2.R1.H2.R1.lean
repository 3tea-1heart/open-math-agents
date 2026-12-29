import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B₂ : ℕ, ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
      ∃ E₂ : Finset ℕ, E₂ ⊆ Finset.range T ∧ 4 * E₂.card ≤ T ∧
        ∀ t < T, t ∉ E₂ → ∀ p : ℕ, p.Prime → B < p → Nat.sqrt (M * T) < p →
          ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
            p ≤ 2 * ((M * (t + 1) - 1 - i) / p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B₂ : ℕ, ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
      ∃ E₂ : Finset ℕ, E₂ ⊆ Finset.range T ∧ 4 * E₂.card ≤ T ∧
        ∀ t < T, t ∉ E₂ → ∀ p : ℕ, p.Prime → B < p → Nat.sqrt (M * T) < p →
          ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
            p ≤ 2 * ((M * (t + 1) - 1 - i) / p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
