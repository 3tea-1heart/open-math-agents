import OMAReductions.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1

/-!
Refine H2 at i = 600.
-/

namespace OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1_H2_R1

open OeisA120424

def H1 : Prop :=
  ∀ i k : ℕ, 300 < i → i ≤ 600 → 9 ≤ i → f (a i) = 2 ^ (k + 1) →
    ∃ j l : ℕ, i < j ∧ f (a j) = 2 ^ (l + 1)

def H2 : Prop :=
  ∀ i k : ℕ, 600 < i → 9 ≤ i → f (a i) = 2 ^ (k + 1) →
    ∃ j l : ℕ, i < j ∧ f (a j) = 2 ^ (l + 1)

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 i k hlo
  by_cases h : i ≤ 600
  · exact h1 i k hlo h
  · exact h2 i k (Nat.lt_of_not_ge h)

end OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1_H2_R1
