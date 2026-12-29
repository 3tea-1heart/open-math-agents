import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1

/-!
Split the 37-absent next-11 residual case by membership of 103 and 191 in P
so each leaf checks only its own disjoint subset of W99.HighParts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∉ P → 103 ∈ P → False

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∉ P → 103 ∉ P → 191 ∈ P → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∉ P → 103 ∉ P → 191 ∉ P → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1.H3 := by
  intro h1 h2 h3 a P hp large hP eq hq hmod pos neg h17 h37
  by_cases h103 : 103 ∈ P
  · exact h1 a P hp large hP eq hq hmod pos neg h17 h37 h103
  · by_cases h191 : 191 ∈ P
    · exact h2 a P hp large hP eq hq hmod pos neg h17 h37 h103 h191
    · exact h3 a P hp large hP eq hq hmod pos neg h17 h37 h103 h191

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1
