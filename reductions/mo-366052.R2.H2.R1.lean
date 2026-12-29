import OMAReductions.R_mo_366052_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mo_366052_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (p a : Fin k → ℕ), Function.Injective p →
    (∀ i, (p i).Prime ∧ Odd (p i)) → (∃ i, p i = 11) →
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) ≠ 7 * ∏ i, p i ^ (2 * a i)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (p a : Fin k → ℕ), Function.Injective p →
    (∀ i, (p i).Prime ∧ Odd (p i)) → (∃ i, p i = 11) →
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) ≠ 7 * ∏ i, p i ^ (2 * a i)

theorem main : H1 → H2 → OMA.R_mo_366052_R2.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_366052_R2_H2_R1
