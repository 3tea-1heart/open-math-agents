import OMAReductions.R_oeis_a321616_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a321616_R1_H2_R1

def H1 : Prop :=
  ∀ p a b : ℕ, p ≤ 300 → p.Prime → 2 ≤ b → b + 3 ≤ a → Odd (a - b) → a.Coprime b →
    ¬ (IsSquare a ∧ IsSquare b) → p = a ^ 2 + b ^ 2 →
    ¬ ((a ^ p - b ^ p) / (a - b)).Prime

def H2 : Prop :=
  ∀ p a b : ℕ, 300 < p → p.Prime → 2 ≤ b → b + 3 ≤ a → Odd (a - b) → a.Coprime b →
    ¬ (IsSquare a ∧ IsSquare b) → p = a ^ 2 + b ^ 2 →
    ¬ ((a ^ p - b ^ p) / (a - b)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a321616_R1.H2 := by
  intro h1 h2 p a b
  by_cases h : p ≤ 300
  · exact h1 p a b h
  · exact h2 p a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321616_R1_H2_R1
