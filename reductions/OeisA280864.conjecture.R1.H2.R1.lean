import OMAReductions.R_OeisA280864_conjecture_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_OeisA280864_conjecture_R1_H2_R1

open OeisA280864

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → OeisA280864.FollowsRule a →
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃ n, p ∣ a n ∧ (∀ i < n, ¬ p ∣ a i) ∧ a n ≠ p

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → OeisA280864.FollowsRule a →
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃ n, p ∣ a n ∧ (∀ i < n, ¬ p ∣ a i) ∧ a n ≠ p

theorem main : H1 → H2 → OMA.R_OeisA280864_conjecture_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_OeisA280864_conjecture_R1_H2_R1
