import OMAReductions.R_Erdos849_erdos_849_R1_H2_R2_H1_R1

/-!
Split H3 at X = 0.
-/

namespace OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ X Y : ℤ, X ≤ 0 → X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 1 ∨
    X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 9 →
    |X| ≤ 3 ∧ |Y| ≤ 2

def H2 : Prop :=
  ∀ X Y : ℤ, 0 < X → X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 1 ∨
    X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 9 →
    |X| ≤ 3 ∧ |Y| ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 X Y
  rcases le_or_gt X 0 with hle | hgt
  · exact h1 X Y hle
  · exact h2 X Y hgt

end OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1_H3_R1
