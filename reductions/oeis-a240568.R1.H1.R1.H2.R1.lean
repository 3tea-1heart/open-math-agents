import OMAReductions.R_oeis_a240568_R1_H1_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_oeis_a240568_R1_H1_R1_H2_R1

open OMA.S_oeis_a240568

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 468049 ≤ x →
    x / (Real.log x - 1 - 1 / Real.log x) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 468049 ≤ x →
    x / (Real.log x - 1 - 1 / Real.log x) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a240568_R1_H1_R1.H2 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_oeis_a240568_R1_H1_R1_H2_R1
