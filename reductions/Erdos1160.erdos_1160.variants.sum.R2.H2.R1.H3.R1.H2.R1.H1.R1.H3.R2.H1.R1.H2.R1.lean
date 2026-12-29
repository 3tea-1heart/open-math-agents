import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1

/-!
Split H2 at Nat.card S = 100.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1_H2_R1

open Equiv Equiv.Perm

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → ¬ IsMulCommutative S → Even (Nat.card S) →
    (∀ n : ℕ, 5 ≤ n → IsEmpty (S ≃* alternatingGroup (Fin n))) →
    (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → ¬ IsMulCommutative S → Even (Nat.card S) →
    (∀ n : ℕ, 5 ≤ n → IsEmpty (S ≃* alternatingGroup (Fin n))) →
    (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1_H2_R1
