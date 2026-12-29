import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1

/-!
Refine H2 at e = 8000000000000000600.
-/

namespace OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 4000000000000000300 < e → e ≤ 8000000000000000600 → Even e →
    ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧
      (p ≤ 128 ∨ 16 * p < e)

def H2 : Prop :=
  ∀ e : ℕ, 8000000000000000600 < e → Even e →
    ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧
      (p ≤ 128 ∨ 16 * p < e)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 e hlo
  by_cases h : e ≤ 8000000000000000600
  · exact h1 e hlo h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1_H2_R1
