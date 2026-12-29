import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2

/-!
Split H2 by 2 ∈ Q vs 2 ∉ Q.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (Q : Finset ℕ), 2 ∈ Q → (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (∀ p ∈ Q, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ Q) →
    (∀ l ∈ Q, ¬ l ^ 2 ∣ ∏ p ∈ Q, (p + 1)) →
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1) →
    5 ∈ Q → 7 ∈ Q → 11 ∈ Q → 13 ∈ Q → 17 ∉ Q →
    2 ^ 121 * 243 * (∏ p ∈ Q, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ Q, (p + 1)) →
    256 * (∏ p ∈ Q, (p + 1)) < 486 * (∏ p ∈ Q, p) → False

def H2 : Prop :=
  ∀ (Q : Finset ℕ), 2 ∉ Q → (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (∀ p ∈ Q, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ Q) →
    (∀ l ∈ Q, ¬ l ^ 2 ∣ ∏ p ∈ Q, (p + 1)) →
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1) →
    5 ∈ Q → 7 ∈ Q → 11 ∈ Q → 13 ∈ Q → 17 ∉ Q →
    2 ^ 121 * 243 * (∏ p ∈ Q, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ Q, (p + 1)) →
    256 * (∏ p ∈ Q, (p + 1)) < 486 * (∏ p ∈ Q, p) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro h1 h2 Q
  by_cases h : 2 ∈ Q
  · exact h1 Q h
  · exact h2 Q (h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2_H2_R1
