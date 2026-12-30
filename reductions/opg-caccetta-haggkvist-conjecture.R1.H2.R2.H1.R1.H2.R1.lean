import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1

/-!
Split H2 at Fintype.card I = 10.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1_H2_R1

open Finset
open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ), Fintype.card I ≤ 10 → 4 ≤ Fintype.card I → Fintype.card I % 2 = 1 →
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) → (∀ i, ∃ j, 0 < M i j) →
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ), 10 < Fintype.card I → 4 ≤ Fintype.card I → Fintype.card I % 2 = 1 →
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) → (∀ i, ∃ j, 0 < M i j) →
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 I _ _ _ M
  by_cases h : Fintype.card I ≤ 10
  · exact h1 I M h
  · exact h2 I M (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1_H2_R1
