import OMAReductions.R_mo_301662_R2

/-!
Split H1 at x = 0.
-/

namespace OMA.R_mo_301662_R2_H1_R1

open Real

def H1 : Prop :=
  ∀ x a : ℝ, x ≤ 0 → 59 ≤ x → 1 < a → 4 < log x * (log a) ^ 2 →
    (Nat.primeCounting ⌊a * x⌋₊ : ℝ) < a * (Nat.primeCounting ⌊x⌋₊ : ℝ)

def H2 : Prop :=
  ∀ x a : ℝ, 0 < x → 59 ≤ x → 1 < a → 4 < log x * (log a) ^ 2 →
    (Nat.primeCounting ⌊a * x⌋₊ : ℝ) < a * (Nat.primeCounting ⌊x⌋₊ : ℝ)

theorem main : H1 → H2 → OMA.R_mo_301662_R2.H1 := by
  intro h1 h2 x a
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x a hle
  · exact h2 x a hgt

end OMA.R_mo_301662_R2_H1_R1
