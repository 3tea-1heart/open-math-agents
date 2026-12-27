import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (a : ℕ), a ≤ 300 → ∀ (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    (∑ p ∈ P, (p + 1).factorization 2) + 7 = a →
    (∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3) = 4 →
    (P.filter (fun p => p % 3 = 2)).card ≤ 2 → False

def H2 : Prop :=
  ∀ (a : ℕ), 300 < a → ∀ (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    (∑ p ∈ P, (p + 1).factorization 2) + 7 = a →
    (∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3) = 4 →
    (P.filter (fun p => p % 3 = 2)).card ≤ 2 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1.H1 := by
  intro h1 h2 a
  by_cases h : a ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1_H1_R1
