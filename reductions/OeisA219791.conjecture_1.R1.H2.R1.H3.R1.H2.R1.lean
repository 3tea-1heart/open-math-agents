import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1

/-!
Refine H2 at m = 10000600.
-/

namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 5000300 < m → m ≤ 10000600 → ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1)

def H2 : Prop :=
  ∀ m : ℕ, 10000600 < m → ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10000600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1_H2_R1
