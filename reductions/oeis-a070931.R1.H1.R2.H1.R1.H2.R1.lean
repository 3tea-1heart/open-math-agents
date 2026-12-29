import OMAReductions.R_oeis_a070931_R1_H1_R2_H1_R1

/-!
Refine H2 at u = 600.
-/

namespace OMA.R_oeis_a070931_R1_H1_R2_H1_R1_H2_R1

open OMA.S_oeis_a070931

def H1 : Prop :=
  ∀ u z : ℕ, 300 < u → u ≤ 600 → 5 ≤ u → Even u →
    (∀ p : ℕ, p.Prime → p ∣ u^3+1 →
      (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+1 ∨ p % 12 = 1)) →
    z^2 ≠ u^5 + u^3 + 1

def H2 : Prop :=
  ∀ u z : ℕ, 600 < u → 5 ≤ u → Even u →
    (∀ p : ℕ, p.Prime → p ∣ u^3+1 →
      (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+1 ∨ p % 12 = 1)) →
    z^2 ≠ u^5 + u^3 + 1

theorem main : H1 → H2 → OMA.R_oeis_a070931_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 u z hlo
  by_cases h : u ≤ 600
  · exact h1 u z hlo h
  · exact h2 u z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a070931_R1_H1_R2_H1_R1_H2_R1
