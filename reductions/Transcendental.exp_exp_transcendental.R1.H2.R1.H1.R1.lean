import OMAReductions.R_Transcendental_exp_exp_transcendental_R1_H2_R1

/-!
Split H1 at m = 0.
-/

namespace OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1_H1_R1

open Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ m q : ℤ, m ≤ 0 → 4455977 ≤ q → (q : ℝ) * Real.exp (Real.exp 1) ≠ m

def H2 : Prop :=
  ∀ m q : ℤ, 0 < m → 4455977 ≤ q → (q : ℝ) * Real.exp (Real.exp 1) ≠ m

theorem main : H1 → H2 → OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1.H1 := by
  intro h1 h2 m q
  rcases le_or_gt m 0 with hle | hgt
  · exact h1 m q hle
  · exact h2 m q hgt

end OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1_H1_R1
