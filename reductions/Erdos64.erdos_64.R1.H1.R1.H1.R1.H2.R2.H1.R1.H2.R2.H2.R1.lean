import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2

/-!
Split H2 at Nat.card S = 100.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → Odd (Nat.card S) →
    ∀ a b : S, a * b = b * a

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → Odd (Nat.card S) →
    ∀ a b : S, a * b = b * a

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2.H2 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R2_H2_R1
