import OMAReductions.R_oeis_a383131_R1_H1_R1

/-!
Split H1 at x = 0.
-/

namespace OMA.R_oeis_a383131_R1_H1_R1_H1_R1

open OMA.S_oeis_a383131 (f)

def H1 : Prop :=
  ∀ (x : ℤ), x ≤ 0 → ∀ (p : ℕ), x ≠ 0 → 0 < p → f^[p] x = x →
    x = 1 ∨ x = 4 ∨ x = -2

def H2 : Prop :=
  ∀ (x : ℤ), 0 < x → ∀ (p : ℕ), x ≠ 0 → 0 < p → f^[p] x = x →
    x = 1 ∨ x = 4 ∨ x = -2

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1_H1_R1.H1 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_oeis_a383131_R1_H1_R1_H1_R1
