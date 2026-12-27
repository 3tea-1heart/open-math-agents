import OMAReductions.R_Erdos839_erdos_839_parts_i_R1_H2_R2

/-!
Split H2 at S 0 = 300.
-/

namespace OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2_H2_R1

open OMA.R_Erdos839_erdos_839_parts_i_R1

def H1 : Prop :=
  ∀ S : ℕ → ℕ, S 0 ≤ 300 → S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    ¬ Monotone (fun n : ℕ => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n)) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

def H2 : Prop :=
  ∀ S : ℕ → ℕ, 300 < S 0 → S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    ¬ Monotone (fun n : ℕ => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n)) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2.H2 := by
  intro h1 h2 S
  by_cases h : S 0 ≤ 300
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2_H2_R1
