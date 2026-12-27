import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1

/-!
Split H1 at X = 0.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ X Y : ℤ, X ≤ 0 → X ≠ 0 → Y ≠ 0 → (30 : ℤ) ∣ X →
    (X ^ 5 + Y ^ 3 = 1 ∨ X ^ 5 + Y ^ 3 = -1) → False

def H2 : Prop :=
  ∀ X Y : ℤ, 0 < X → X ≠ 0 → Y ≠ 0 → (30 : ℤ) ∣ X →
    (X ^ 5 + Y ^ 3 = 1 ∨ X ^ 5 + Y ^ 3 = -1) → False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 X Y
  rcases le_or_gt X 0 with hle | hgt
  · exact h1 X Y hle
  · exact h2 X Y hgt

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2_H2_R1_H1_R1
