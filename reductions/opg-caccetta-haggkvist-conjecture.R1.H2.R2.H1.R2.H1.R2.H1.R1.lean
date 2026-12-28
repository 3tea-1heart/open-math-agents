import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2

/-!
Split H1 at Fintype.card I = 10.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2_H1_R1

open Finset
open scoped Matrix

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ) (x : I → ℝ), Fintype.card I ≤ 10 → (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    (∀ i, 0 < x i) → M *ᵥ x = (fun _ => 1) →
    (¬ ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a) →
    (∃ i j k l, 0 < M i j ∧ 0 < M j k ∧ 0 < M k l ∧ 0 < M l i ∧
      ¬ ∃ t, 0 < M i t ∧ 0 < M k t) →
    ∃ z : I → ℝ, (∑ i, z i) < 0 ∧ ∀ i, 0 ≤ (M *ᵥ z) i

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ) (x : I → ℝ), 10 < Fintype.card I → (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    (∀ i, 0 < x i) → M *ᵥ x = (fun _ => 1) →
    (¬ ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a) →
    (∃ i j k l, 0 < M i j ∧ 0 < M j k ∧ 0 < M k l ∧ 0 < M l i ∧
      ¬ ∃ t, 0 < M i t ∧ 0 < M k t) →
    ∃ z : I → ℝ, (∑ i, z i) < 0 ∧ ∀ i, 0 ≤ (M *ᵥ z) i

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2.H1 := by
  intro h1 h2 I _ _ _ M x
  by_cases h : Fintype.card I ≤ 10
  · exact h1 I M x h
  · exact h2 I M x (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2_H1_R1
