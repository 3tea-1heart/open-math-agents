import OMAReductions.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1_H2_R1

open Erdos342 OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsUlamSequence a → ∀ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) →
    ∀ i, a i ≠ 2 → 76/100 < Int.fract (t * a i) →
      ¬ ((19/20 : ℝ) < Int.fract (t * a i) ∧ ∃ k, a k = a i + 2) →
      (¬ ∃ k, a k = a i + 1) →
      ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
        Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsUlamSequence a → ∀ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) →
    ∀ i, a i ≠ 2 → 76/100 < Int.fract (t * a i) →
      ¬ ((19/20 : ℝ) < Int.fract (t * a i) ∧ ∃ k, a k = a i + 2) →
      (¬ ∃ k, a k = a i + 1) →
      ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
        Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100)

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1_H2_R1
