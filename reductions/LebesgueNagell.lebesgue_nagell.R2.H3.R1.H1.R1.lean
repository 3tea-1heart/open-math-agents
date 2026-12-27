import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H3_R1

/-!
Split H1 at x = 0.
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R2_H3_R1_H1_R1

open Zsqrtd

def H1 : Prop :=
  ∀ x y : ℤ, x ≤ 0 → 1 < y → x ^ 2 - 2 = y ^ 19 → x % 191 ∉ ([12, 24, 57, 125] : List ℤ)

def H2 : Prop :=
  ∀ x y : ℤ, 0 < x → 1 < y → x ^ 2 - 2 = y ^ 19 → x % 191 ∉ ([12, 24, 57, 125] : List ℤ)

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R2_H3_R1.H1 := by
  intro h1 h2 x y
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x y hle
  · exact h2 x y hgt

end OMA.R_LebesgueNagell_lebesgue_nagell_R2_H3_R1_H1_R1
