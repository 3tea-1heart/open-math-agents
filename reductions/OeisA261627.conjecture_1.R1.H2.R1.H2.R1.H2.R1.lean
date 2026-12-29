import OMAReductions.R_OeisA261627_conjecture_1_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1000000600.
-/

namespace OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500000300 < m → m ≤ 1000000600 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m + 2 ∧ q + p = 2 * m + 2

def H2 : Prop :=
  ∀ m : ℕ, 1000000600 < m → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m + 2 ∧ q + p = 2 * m + 2

theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1000000600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H2_R1_H2_R1
