import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 728.
-/

namespace OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1_H2_R1

open Classical

def H1 : Prop :=
  ∀ n : ℕ, 364 < n → n ≤ 728 → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧
      Nat.Prime (x^8+(2*n+1-x)^8)

def H2 : Prop :=
  ∀ n : ℕ, 728 < n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧
      Nat.Prime (x^8+(2*n+1-x)^8)

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 728
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1_H2_R1
