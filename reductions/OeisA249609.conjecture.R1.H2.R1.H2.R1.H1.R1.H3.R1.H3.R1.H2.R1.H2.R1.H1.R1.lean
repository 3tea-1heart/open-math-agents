import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
Split H1 at j = 355.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ j ∈ ([180, 186, 208, 211, 262, 271, 274, 285, 341, 349, 352, 355, 356, 369, 376, 401, 411,
      442, 472, 480, 492, 501, 505, 516] : List ℕ), j ≤ 355 → (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ j ∈ ([180, 186, 208, 211, 262, 271, 274, 285, 341, 349, 352, 355, 356, 369, 376, 401, 411,
      442, 472, 480, 492, 501, 505, 516] : List ℕ), 355 < j → (Nat.digits 2 ((2 ^ (25990745 + 30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hmem
  by_cases h : j ≤ 355
  · exact h1 j hmem h
  · exact h2 j hmem (Nat.lt_of_not_ge h)

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
