import OMAReductions.R_mo_76372_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_76372_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
    ∀ (s : Finset (Fin (m + 1))) (c : Fin (m + 1) → ℚ),
      3 ≤ s.card → (∀ j ∈ s, c j ≠ 0) →
        (∑ j ∈ s, (c j : ℝ) * ∏ k ∈ s.erase j, Real.log (p k)) ≠ 0

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
    ∀ (s : Finset (Fin (m + 1))) (c : Fin (m + 1) → ℚ),
      3 ≤ s.card → (∀ j ∈ s, c j ≠ 0) →
        (∑ j ∈ s, (c j : ℝ) * ∏ k ∈ s.erase j, Real.log (p k)) ≠ 0

theorem main : H1 → H2 → OMA.R_mo_76372_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_76372_R1_H2_R1
