import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2_H2_R1

/-!
Split H2 by 2 ∈ P vs 2 ∉ P.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (P : Finset ℕ), 2 ∈ P → (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p + 1 → c ∣ q + 1 → p = q) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) →
    (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) →
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) →
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128 →
    P.filter (· ≤ 47) = ({5, 7, 11, 13, 19, 31, 37, 43, 47} : Finset ℕ) →
    False

def H2 : Prop :=
  ∀ (P : Finset ℕ), 2 ∉ P → (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p + 1 → c ∣ q + 1 → p = q) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) →
    (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) →
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) →
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128 →
    P.filter (· ≤ 47) = ({5, 7, 11, 13, 19, 31, 37, 43, 47} : Finset ℕ) →
    False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2 P
  by_cases h : 2 ∈ P
  · exact h1 P h
  · exact h2 P (h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2_H2_R1_H2_R1
