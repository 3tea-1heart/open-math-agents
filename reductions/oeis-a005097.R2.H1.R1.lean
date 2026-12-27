import OMAReductions.R_oeis_a005097_R2

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a005097_R2_H1_R1

open Finset OMA.S_oeis_a005097

def H1 : Prop :=
  ∀ (x r : ℕ), x ≤ 300 → 450 ≤ x → (r = 1 ∨ r = 2) →
    (x : ℝ) / (2 * Real.log x) <
      (((Icc 1 x).filter (fun p => p.Prime ∧ p % 3 = r)).card : ℝ)

def H2 : Prop :=
  ∀ (x r : ℕ), 300 < x → 450 ≤ x → (r = 1 ∨ r = 2) →
    (x : ℝ) / (2 * Real.log x) <
      (((Icc 1 x).filter (fun p => p.Prime ∧ p % 3 = r)).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a005097_R2.H1 := by
  intro h1 h2 x r
  by_cases h : x ≤ 300
  · exact h1 x r h
  · exact h2 x r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005097_R2_H1_R1
