import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1

/-!
Split H1 at Nat.card G = 100.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1_H1_R1

open CategoryTheory

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 100 → ¬ IsMulCommutative G → Even (Nat.card G)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], 100 < Nat.card G → ¬ IsMulCommutative G → Even (Nat.card G)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 G _ _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1_H1_R1
