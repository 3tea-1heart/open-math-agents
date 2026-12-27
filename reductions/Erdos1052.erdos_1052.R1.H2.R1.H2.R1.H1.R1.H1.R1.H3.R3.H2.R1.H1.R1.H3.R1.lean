import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1

/-!
Split H3 at r.val = 140000.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1

def H1 : Prop :=
  ∀ r : Fin 280000, r.val ≤ 140000 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r.val ∧ r.val ∣ p^n.factorization p+1 ∧
      ¬ r.val ∣ n.factorization p ∧ p ≡ (p%r.val)^r.val [MOD r.val^2]) →
    S.card = 8 → (∃ s ∈ S, s ∈ ({6841,10321,15391,17839,22531,30781,35311} : Finset ℕ) ∧
      n.factorization (2*s-1) = 1 ∧ n.factorization (4*s-3) = 1 ∧
      n.factorization (8*s-1) = 1 ∧ n.factorization s % 8 ≠ 4) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ B

def H2 : Prop :=
  ∀ r : Fin 280000, 140000 < r.val → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r.val ∧ r.val ∣ p^n.factorization p+1 ∧
      ¬ r.val ∣ n.factorization p ∧ p ≡ (p%r.val)^r.val [MOD r.val^2]) →
    S.card = 8 → (∃ s ∈ S, s ∈ ({6841,10321,15391,17839,22531,30781,35311} : Finset ℕ) ∧
      n.factorization (2*s-1) = 1 ∧ n.factorization (4*s-3) = 1 ∧
      n.factorization (8*s-1) = 1 ∧ n.factorization s % 8 ≠ 4) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1.H3 := by
  intro h1 h2 r
  by_cases h : r.val ≤ 140000
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H3_R1
