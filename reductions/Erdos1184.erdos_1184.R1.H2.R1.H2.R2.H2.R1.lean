import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2

/-!
Split H2 by ρ 1 ≤ 1 vs 1 < ρ 1.
-/

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H2_R1

open Filter MeasureTheory
open scoped BigOperators

def H1 : Prop :=
  ∀ (ρ : ℝ → ℝ), ρ 1 ≤ 1 → Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → k ^ 2 < n → n ≤ k ^ M →
    |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤ 1 / (b : ℝ)

def H2 : Prop :=
  ∀ (ρ : ℝ → ℝ), 1 < ρ 1 → Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → k ^ 2 < n → n ≤ k ^ M →
    |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤ 1 / (b : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 ρ
  by_cases h : ρ 1 ≤ 1
  · exact h1 ρ h
  · exact h2 ρ (lt_of_not_ge h)

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H2_R1
