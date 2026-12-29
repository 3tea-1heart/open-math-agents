import OMAReductions.R_oeis_a257856_R1_H2_R1

/-!
Refine H2 at a = 600.
-/

namespace OMA.R_oeis_a257856_R1_H2_R1_H2_R1

open OMA.S_oeis_a257856

def H1 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 600 → 2 ≤ b → b < a → a.Coprime b →
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ prime (a * k) - prime (b * k) = 4 * t ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 600 < a → 2 ≤ b → b < a → a.Coprime b →
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ prime (a * k) - prime (b * k) = 4 * t ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a257856_R1_H2_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 600
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257856_R1_H2_R1_H2_R1
