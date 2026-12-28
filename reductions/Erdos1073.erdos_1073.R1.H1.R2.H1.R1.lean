import OMAReductions.R_Erdos1073_erdos_1073_R1_H1_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R2_H1_R1

open Nat Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∀ᶠ t : ℕ in atTop,
    ((Finset.range (t ^ k)).filter fun n => t < n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < t ^ k ∧ n + t < q ∧
        p * q ∣ n ! + 1 ∧ ∀ m < n, ¬ p * q ∣ m ! + 1).card ≤ t

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ᶠ t : ℕ in atTop,
    ((Finset.range (t ^ k)).filter fun n => t < n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < t ^ k ∧ n + t < q ∧
        p * q ∣ n ! + 1 ∧ ∀ m < n, ¬ p * q ∣ m ! + 1).card ≤ t

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1_H1_R2.H1 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1073_erdos_1073_R1_H1_R2_H1_R1
