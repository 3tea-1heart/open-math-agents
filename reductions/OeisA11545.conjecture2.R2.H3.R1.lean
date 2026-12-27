import OMAReductions.R_OeisA11545_conjecture2_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_OeisA11545_conjecture2_R2_H3_R1

open Real Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (r : ℚ), 0 < n → r.den = (10 : ℕ)^n →
    (∃ (i a : ℕ) (b : ℤ), a * b.natAbs ≤ 2 ∧
      r.num = (a : ℤ) * (Real.convergent π (i + 1)).num +
        b * (Real.convergent π i).num ∧
      (r.den : ℤ) = (a : ℤ) * ((Real.convergent π (i + 1)).den : ℤ) +
        b * ((Real.convergent π i).den : ℤ)) →
    π < (r : ℝ) → (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r : ℝ) - π

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (r : ℚ), 0 < n → r.den = (10 : ℕ)^n →
    (∃ (i a : ℕ) (b : ℤ), a * b.natAbs ≤ 2 ∧
      r.num = (a : ℤ) * (Real.convergent π (i + 1)).num +
        b * (Real.convergent π i).num ∧
      (r.den : ℤ) = (a : ℤ) * ((Real.convergent π (i + 1)).den : ℤ) +
        b * ((Real.convergent π i).den : ℤ)) →
    π < (r : ℝ) → (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r : ℝ) - π

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R2.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA11545_conjecture2_R2_H3_R1
