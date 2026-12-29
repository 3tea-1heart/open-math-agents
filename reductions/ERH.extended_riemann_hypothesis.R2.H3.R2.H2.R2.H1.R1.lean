import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R2

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R2_H1_R1

open Complex Filter Set NumberField Asymptotics
open NumberField.InfinitePlace
open scoped NumberField Topology NNReal ENNReal Classical
open Complex Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 2 → 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ σ : ℝ, 0 < σ → σ < 1 → σ ≠ 1 / 2 → Φ σ ≠ 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K → 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ σ : ℝ, 0 < σ → σ < 1 → σ ≠ 1 / 2 → Φ σ ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R2.H1 := by
  intro h1 h2 K _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R2_H1_R1
