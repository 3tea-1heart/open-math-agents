import OMAReductions.R_Green23_green_23_R1_H2_R1

/-!
Split H1 by ‖f 0‖ ≤ 1 vs 1 < ‖f 0‖.
-/

namespace OMA.R_Green23_green_23_R1_H2_R1_H1_R1

open MeasureTheory Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (f : ℕ → ℂ), ‖f 0‖ ≤ 1 → (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
    (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
    (∀ q : ℕ, 0 < q → ∀ a : ℕ,
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)) →
    ∀ (Q : ℕ), 1 ≤ Q → ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
      Tendsto (fun N : ℕ =>
        ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
                ((2 * m * n : ℕ) : ℝ))| / δ))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n))))
        atTop (nhds 0)

def H2 : Prop :=
  ∀ (f : ℕ → ℂ), 1 < ‖f 0‖ → (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
    (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
    (∀ q : ℕ, 0 < q → ∀ a : ℕ,
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)) →
    ∀ (Q : ℕ), 1 ≤ Q → ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
      Tendsto (fun N : ℕ =>
        ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (min 1 (2 - 2 * |Real.log (((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
                ((2 * m * n : ℕ) : ℝ))| / δ))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n))))
        atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_Green23_green_23_R1_H2_R1.H1 := by
  intro h1 h2 f
  by_cases h : ‖f 0‖ ≤ 1
  · exact h1 f h
  · exact h2 f (lt_of_not_ge h)

end OMA.R_Green23_green_23_R1_H2_R1_H1_R1
