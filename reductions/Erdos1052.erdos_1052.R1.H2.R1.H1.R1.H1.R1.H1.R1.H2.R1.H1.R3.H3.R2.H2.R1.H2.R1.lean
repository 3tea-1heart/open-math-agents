import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1

/-!
Split the 37-in-P next-11 residual case by membership of 47, 43, and 61 in P
so each leaf checks only its own disjoint subset of W99.HighParts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∈ P → 47 ∈ P → 43 ∈ P → False

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∈ P → 47 ∈ P → 43 ∉ P → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∈ P → 47 ∉ P → 61 ∈ P → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∈ P → 47 ∉ P → 61 ∉ P → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 a P hp large hP eq hq hmod pos neg h17 h37
  by_cases h47 : 47 ∈ P
  · by_cases h43 : 43 ∈ P
    · exact h1 a P hp large hP eq hq hmod pos neg h17 h37 h47 h43
    · exact h2 a P hp large hP eq hq hmod pos neg h17 h37 h47 h43
  · by_cases h61 : 61 ∈ P
    · exact h3 a P hp large hP eq hq hmod pos neg h17 h37 h47 h61
    · exact h4 a P hp large hP eq hq hmod pos neg h17 h37 h47 h61

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H2_R1
