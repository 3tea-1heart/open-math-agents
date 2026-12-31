import OMAReductions.R_Erdos342_erdos_342_parts_i_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_Erdos342_erdos_342_parts_i_R1_H1_R1

open Erdos342

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsUlamSequence a → ∀ N : ℕ, ∃ B : ℕ, N ≤ B ∧ ∃ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) ∧
    ∀ k, B ≤ a k → a k ≤ 512*B+8 →
      Int.fract (t * a k) ∈ Set.Icc (31/100 : ℝ) (69/100)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsUlamSequence a → ∀ N : ℕ, ∃ B : ℕ, N ≤ B ∧ ∃ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) ∧
    ∀ k, B ≤ a k → a k ≤ 512*B+8 →
      Int.fract (t * a k) ∈ Set.Icc (31/100 : ℝ) (69/100)

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_i_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos342_erdos_342_parts_i_R1_H1_R1
