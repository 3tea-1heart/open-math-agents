import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R2_H2_R1

open Filter Topology Metric

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ∀ R : ℝ, 0 < R → ∃ (P : Polynomial ℂ) (g : ℂ → ℂ),
      P.eval 3 ≠ 0 ∧ AnalyticOnNhd ℂ g (ball 3 R) ∧
      ∃ᶠ z in 𝓝[≠] (3 : ℂ), g z = P.eval z * E.LSeries z

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], 2 < Module.finrank ℚ K → ∀ R : ℝ, 0 < R → ∃ (P : Polynomial ℂ) (g : ℂ → ℂ),
      P.eval 3 ≠ 0 ∧ AnalyticOnNhd ℂ g (ball 3 R) ∧
      ∃ᶠ z in 𝓝[≠] (3 : ℂ), g z = P.eval z * E.LSeries z

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R2.H2 := by
  intro h1 h2 K _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R2_H2_R1
