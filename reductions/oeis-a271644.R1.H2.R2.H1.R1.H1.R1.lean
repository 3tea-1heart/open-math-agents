import OMAReductions.R_oeis_a271644_R1_H2_R2_H1_R1

/-!
Bisect H1 band (10000, 11000] at p = 10500.
-/

namespace OMA.R_oeis_a271644_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 10000 < p → p ≤ 10500 → p.Prime → (p % 40 = 31 ∨ p % 40 = 39) →
    ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

def H2 : Prop :=
  ∀ p : ℕ, 10500 < p → p ≤ 11000 → p.Prime → (p % 40 = 31 ∨ p % 40 = 39) →
    ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

theorem main : H1 → H2 → OMA.R_oeis_a271644_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 10500
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a271644_R1_H2_R2_H1_R1_H1_R1
