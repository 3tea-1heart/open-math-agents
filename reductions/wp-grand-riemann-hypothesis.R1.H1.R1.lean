import OMAReductions.R_wp_grand_riemann_hypothesis_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1

open NumberField IsDedekindDomain
open OMA.S_wp_grand_riemann_hypothesis

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 1 → ℂ) (ω : (Adeles K)ˣ → ℂ), Module.finrank ℚ K ≤ 2 → IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ z : ℂ, 1 < z.re →
        F z = ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) →
    ∀ s : ℂ, s ∉ E → 1 / 2 < s.re → F s = 0 →
      (∀ (F' : ℂ → ℂ) (E' : Finset ℂ), DifferentiableOn ℂ F' (↑E')ᶜ →
        (∀ z : ℂ, 1 < z.re → F' z = partialLFunction K 1 S c z) → s ∉ E' → F' s = 0) →
      False

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 1 → ℂ) (ω : (Adeles K)ˣ → ℂ), 2 < Module.finrank ℚ K → IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ z : ℂ, 1 < z.re →
        F z = ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) →
    ∀ s : ℂ, s ∉ E → 1 / 2 < s.re → F s = 0 →
      (∀ (F' : ℂ → ℂ) (E' : Finset ℂ), DifferentiableOn ℂ F' (↑E')ᶜ →
        (∀ z : ℂ, 1 < z.re → F' z = partialLFunction K 1 S c z) → s ∉ E' → F' s = 0) →
      False

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R1.H1 := by
  intro h1 h2 K _ _ φ ω
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K φ ω h
  · exact h2 K φ ω (Nat.lt_of_not_ge h)

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1
