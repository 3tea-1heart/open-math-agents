import OMAReductions.R_oeis_a237819_R1_H2_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a237819_R1_H2_R2_H3_R1

open Filter

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 10 ^ 21 < n →
    ∃ q : ℕ, q.Prime ∧ (2 * q + 1).Prime ∧ q ^ 2 ≤ n ∧
      max 65536 q ≤ n - q ^ 2 ∧ (n - q ^ 2) ^ 10 ≤ q ^ 19

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 10 ^ 21 < n →
    ∃ q : ℕ, q.Prime ∧ (2 * q + 1).Prime ∧ q ^ 2 ≤ n ∧
      max 65536 q ≤ n - q ^ 2 ∧ (n - q ^ 2) ^ 10 ≤ q ^ 19

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R2.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237819_R1_H2_R2_H3_R1
