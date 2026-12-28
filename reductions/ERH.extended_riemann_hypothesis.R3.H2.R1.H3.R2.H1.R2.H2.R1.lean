import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2_H2_R1

open Complex Filter Set NumberField
open scoped Topology NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Module.finrank ℚ K ≤ 2 → (IsTotallyReal K ∨ IsCMField K) →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisorsAntidiagonal,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2) =
          if n = 1 then 1 else 0) →
      ∀ σ : ℝ, 1 / 2 < σ →
        Summable (fun n : ℕ =>
          ‖∑ i ∈ Finset.range (n + 1), a (i + 1)‖ * ((n : ℝ) + 1) ^ (-σ - 1))

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], 2 < Module.finrank ℚ K → (IsTotallyReal K ∨ IsCMField K) →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisorsAntidiagonal,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2) =
          if n = 1 then 1 else 0) →
      ∀ σ : ℝ, 1 / 2 < σ →
        Summable (fun n : ℕ =>
          ‖∑ i ∈ Finset.range (n + 1), a (i + 1)‖ * ((n : ℝ) + 1) ^ (-σ - 1))

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2_H2_R1
