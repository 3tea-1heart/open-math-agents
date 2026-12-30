import OMAReductions.R_mo_350204_R1

/-!
Split H1 at q = 0.
-/

namespace OMA.R_mo_350204_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 5 + b ^ 5) / (c ^ 5 + d ^ 5)

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 5 + b ^ 5) / (c ^ 5 + d ^ 5)

theorem main : H1 → H2 → OMA.R_mo_350204_R1.H1 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_mo_350204_R1_H1_R1
