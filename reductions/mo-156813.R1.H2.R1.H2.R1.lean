import OMAReductions.R_mo_156813_R1_H2_R1

/-!
Split H2 by (1 : ℕ) ∈ A vs (1 : ℕ) ∉ A.
-/

namespace OMA.R_mo_156813_R1_H2_R1_H2_R1

open Filter Asymptotics OMA.S_mo_156813

def H1 : Prop :=
  ∀ (A : Set ℕ) (C : ℝ), (1 : ℕ) ∈ A → A ⊆ Set.Ioi 0 → 0 < C → C ≤ 1 →
    (∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ)) →
    (∀ B : ℕ, ∃ n : ℕ, B < r23 A n) →
    ((fun n : ℕ ↦ (r23 A n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n))) →
    ((fun n : ℕ ↦ 2 * (({a : ℕ | a ∈ A ∧ 4 * a ≤ n}.ncard : ℕ) : ℝ) -
      3 * (({a : ℕ | a ∈ A ∧ 9 * a ≤ n}.ncard : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(n : ℝ))) →
    ¬ ((fun n : ℕ ↦ (∑ m ∈ Finset.range (2 * n + 1 + 1), (r23 A m : ℝ)) -
        2 * (∑ m ∈ Finset.range (n + 1), (r23 A m : ℝ))) =o[atTop]
      (fun n : ℕ ↦ ‖((2 * n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (2 * n + 1 : ℕ))‖ +
        ‖(n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)‖))

def H2 : Prop :=
  ∀ (A : Set ℕ) (C : ℝ), (1 : ℕ) ∉ A → A ⊆ Set.Ioi 0 → 0 < C → C ≤ 1 →
    (∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ)) →
    (∀ B : ℕ, ∃ n : ℕ, B < r23 A n) →
    ((fun n : ℕ ↦ (r23 A n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n))) →
    ((fun n : ℕ ↦ 2 * (({a : ℕ | a ∈ A ∧ 4 * a ≤ n}.ncard : ℕ) : ℝ) -
      3 * (({a : ℕ | a ∈ A ∧ 9 * a ≤ n}.ncard : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(n : ℝ))) →
    ¬ ((fun n : ℕ ↦ (∑ m ∈ Finset.range (2 * n + 1 + 1), (r23 A m : ℝ)) -
        2 * (∑ m ∈ Finset.range (n + 1), (r23 A m : ℝ))) =o[atTop]
      (fun n : ℕ ↦ ‖((2 * n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (2 * n + 1 : ℕ))‖ +
        ‖(n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)‖))

theorem main : H1 → H2 → OMA.R_mo_156813_R1_H2_R1.H2 := by
  intro h1 h2 A C
  by_cases h : (1 : ℕ) ∈ A
  · exact h1 A C h
  · exact h2 A C (h)

end OMA.R_mo_156813_R1_H2_R1_H2_R1
