import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1

/-!
Split H1 by Nat.card G ≤ 100 vs 100 < Nat.card G.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (G : FiniteGrp.{0}), Nat.card G ≤ 100 → Odd (Nat.card G) → Group.IsSolvable G

def H2 : Prop :=
  ∀ (G : FiniteGrp.{0}), 100 < Nat.card G → Odd (Nat.card G) → Group.IsSolvable G

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H1_R1.H1 := by
  intro h1 h2 G
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H1_R1
