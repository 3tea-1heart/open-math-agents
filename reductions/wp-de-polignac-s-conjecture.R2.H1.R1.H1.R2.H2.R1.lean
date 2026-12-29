import OMAReductions.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R2

/-!
Bisect H2 band (0, 300] at d = 150.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R2_H2_R1

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 150 → Even d →
    ∃ᶠ N : ℕ in atTop,
      (∑ z ∈ (range N ×ˢ range N) with
          z.1 < z.2 ∧ z.1 * z.2 < N ∧ (z.1 * z.2 - d).Prime,
        (μ z.2 : ℝ) * (Real.log z.2 - Real.log z.1) / ↑(z.1 * z.2)) ≤
      (∑ p ∈ range N with p.Prime, (1 : ℝ) / p) / 4

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → Even d →
    ∃ᶠ N : ℕ in atTop,
      (∑ z ∈ (range N ×ˢ range N) with
          z.1 < z.2 ∧ z.1 * z.2 < N ∧ (z.1 * z.2 - d).Prime,
        (μ z.2 : ℝ) * (Real.log z.2 - Real.log z.1) / ↑(z.1 * z.2)) ≤
      (∑ p ∈ range N with p.Prime, (1 : ℝ) / p) / 4

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 150
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R2_H2_R1
