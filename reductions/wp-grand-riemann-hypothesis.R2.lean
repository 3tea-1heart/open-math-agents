import OMAStatements.S_wp_grand_riemann_hypothesis

-- Reduction wp-grand-riemann-hypothesis.R2 of Grand Riemann hypothesis
-- Credit: @adavidzh

namespace OMA.R_wp_grand_riemann_hypothesis_R2
open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain MeasureTheory
open scoped Topology

/-- Even residues. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n % 2 = 0 → 1 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
      ∀ s : ℂ, s ∉ E → 1 / 2 ≤ s.re → F s = 0 → s.re = 1 / 2

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
      ∀ s : ℂ, s ∉ E → 1 / 2 ≤ s.re → F s = 0 → s.re = 1 / 2

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_grand_riemann_hypothesis.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 n
  by_cases hc : n % 2 = 0
  · exact @h1 K _inst1 _inst2 n hc
  · exact @h2 K _inst1 _inst2 n hc

end OMA.R_wp_grand_riemann_hypothesis_R2
