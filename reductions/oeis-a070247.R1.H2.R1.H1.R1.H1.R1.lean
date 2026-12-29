import OMAReductions.R_oeis_a070247_R1_H2_R1_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a070247_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → (k = 24 ∨ k = 32 ∨ k = 34 ∨ k = 36 ∨ k = 42 ∨ k = 44 ∨
    k = 52 ∨ k = 56 ∨ k = 60 ∨ k = 70 ∨ k = 74 ∨ k = 76 ∨
    k = 78 ∨ k = 82 ∨ k = 84 ∨ k = 86) →
    ¬ (10 ^ (2 ^ k) + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (k = 24 ∨ k = 32 ∨ k = 34 ∨ k = 36 ∨ k = 42 ∨ k = 44 ∨
    k = 52 ∨ k = 56 ∨ k = 60 ∨ k = 70 ∨ k = 74 ∨ k = 76 ∨
    k = 78 ∨ k = 82 ∨ k = 84 ∨ k = 86) →
    ¬ (10 ^ (2 ^ k) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a070247_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a070247_R1_H2_R1_H1_R1_H1_R1
