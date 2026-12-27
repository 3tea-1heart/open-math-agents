import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R2

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n →
    a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    2 ≤ S.card → n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B →
    n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 →
    5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ n.primeFactors,
      r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ n.factorization r) →
    (∀ p ∈ S, p ∣ 2 ^ a + 1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p ^ k ∣ a →
      p ∣ 2 ^ a + 1 → 16 * p ^ k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2 ^ a + 1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a / 4 → 22129 ≤ B) ∧ (1929 ∣ a / 4 → 61729 ≤ B) ∧
      (6067 ∣ a / 4 → 291217 ≤ B) ∧ (9413 ∣ a / 4 → 903649 ≤ B)) →
    (∀ p ∈ ({241, 433, 1297, 3889, 38737, 30433969} : Finset ℕ), n.factorization p % 2 = 1) →
    5 ^ 2 ∣ n → 7 ^ 2 ∣ n → 11 ^ 3 ∣ n → 59 ^ 2 ∣ n →
    (∀ r ∈ ({5, 11, 59} : Finset ℕ), r ≠ q → n.factorization r % 2 = 0) →
    ∀ k : ℕ, 4 ≤ k → 3 ^ k ∣ a → 3 ^ k ≤ M

open scoped BigOperators

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n →
    a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    2 ≤ S.card → n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B →
    n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 →
    5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ n.primeFactors,
      r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ n.factorization r) →
    (∀ p ∈ S, p ∣ 2 ^ a + 1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p ^ k ∣ a →
      p ∣ 2 ^ a + 1 → 16 * p ^ k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2 ^ a + 1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a / 4 → 22129 ≤ B) ∧ (1929 ∣ a / 4 → 61729 ≤ B) ∧
      (6067 ∣ a / 4 → 291217 ≤ B) ∧ (9413 ∣ a / 4 → 903649 ≤ B)) →
    (∀ p ∈ ({241, 433, 1297, 3889, 38737, 30433969} : Finset ℕ), n.factorization p % 2 = 1) →
    5 ^ 2 ∣ n → 7 ^ 2 ∣ n → 11 ^ 3 ∣ n → 59 ^ 2 ∣ n →
    (∀ r ∈ ({5, 11, 59} : Finset ℕ), r ≠ q → n.factorization r % 2 = 0) →
    ∀ k : ℕ, 4 ≤ k → 3 ^ k ∣ a → 3 ^ k ≤ M

open scoped BigOperators

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R2.H2 := by
  intro h1 h2 B
  by_cases h : B ≤ 300
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R2_H2_R1
