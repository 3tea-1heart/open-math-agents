import OMAReductions.R_Erdos1073_erdos_1073_R1_H1_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R2_H2_R1

open Nat Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t < n →
    ((n ! + 1).primeFactors.filter fun p => n + t < p ∧ p < t ^ k).card ≤ t

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t < n →
    ((n ! + 1).primeFactors.filter fun p => n + t < p ∧ p < t ^ k).card ≤ t

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1_H1_R2.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1073_erdos_1073_R1_H1_R2_H2_R1
