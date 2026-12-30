import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = k ∧ q ∣ 1 + p)).card ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = k ∧ q ∣ 1 + p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R1_H2_R1
