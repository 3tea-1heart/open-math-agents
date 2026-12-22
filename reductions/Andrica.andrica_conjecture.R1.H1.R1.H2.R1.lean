import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1

namespace OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k ≤ 40 →
    ∃ p : ℕ, k * (k + 1) < p ∧ p < (k + 1) ^ 2 ∧
      (p % 6 = 1 ∨ p % 6 = 5) ∧
      ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p

def H2 : Prop :=
  ∀ k : ℕ, 40 < k →
    ∃ p : ℕ, k * (k + 1) < p ∧ p < (k + 1) ^ 2 ∧
      (p % 6 = 1 ∨ p % 6 = 5) ∧
      ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p

theorem main :
    H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  by_cases h40 : k ≤ 40
  · exact h1 k hk h40
  · exact h2 k (by omega)

end OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1
