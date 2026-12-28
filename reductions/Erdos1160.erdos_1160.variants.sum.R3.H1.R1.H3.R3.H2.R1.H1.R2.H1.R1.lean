import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2

/-!
Split H1 at Nat.card S = 100.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H1_R1

open Erdos1160 CategoryTheory Finset

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → ¬ IsMulCommutative S →
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → ¬ IsMulCommutative S →
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H1_R1
