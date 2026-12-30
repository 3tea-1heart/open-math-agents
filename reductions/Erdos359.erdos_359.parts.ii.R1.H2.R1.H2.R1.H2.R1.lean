import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1

/-!
Split H2 at A 0 = 300.
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A : ℕ → ℕ, A 0 ≤ 300 → Erdos359.IsGoodFor A 1 → ∀ L : ℕ, 1 < L →
    ∃ M K : ℕ, ∀ n ≥ K, ∃ m : ℕ, L * n ≤ m ∧ m ≤ M * n ∧
      A n * m ≤ 2 * A m * n

def H2 : Prop :=
  ∀ A : ℕ → ℕ, 300 < A 0 → Erdos359.IsGoodFor A 1 → ∀ L : ℕ, 1 < L →
    ∃ M K : ℕ, ∀ n ≥ K, ∃ m : ℕ, L * n ≤ m ∧ m ≤ M * n ∧
      A n * m ≤ 2 * A m * n

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A
  by_cases h : A 0 ≤ 300
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1_H2_R1
