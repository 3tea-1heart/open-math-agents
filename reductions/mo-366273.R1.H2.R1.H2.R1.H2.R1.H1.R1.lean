import OMAReductions.R_mo_366273_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at a = 0.
-/

namespace OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_366273

def H1 : Prop :=
  ∀ a d : ℤ, a ≤ 0 → Odd d →
    (¬ ∃ u v : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g u + g v) →
    ∃ x y w : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

def H2 : Prop :=
  ∀ a d : ℤ, 0 < a → Odd d →
    (¬ ∃ u v : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g u + g v) →
    ∃ x y w : ℤ, (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2 = g x + g y + g w

theorem main : H1 → H2 → OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a d
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a d hle
  · exact h2 a d hgt

end OMA.R_mo_366273_R1_H2_R1_H2_R1_H2_R1_H1_R1
