import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H1_R1

/-!
Split H2 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ), Module.finrank ℚ K ≤ 2 → Function.Injective χ → (∀ g h : M ≃ₐ[K] M, g * h = h * g) → (∃ g, χ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
          ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
            f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
            f p s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ), 2 < Module.finrank ℚ K → Function.Injective χ → (∀ g h : M ≃ₐ[K] M, g * h = h * g) → (∃ g, χ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
          ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
            f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
            f p s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1.H2 := by
  intro h1 h2 K M _ _ _ _ _ _ _ χ
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K M χ h
  · exact h2 K M χ (Nat.lt_of_not_ge h)

end OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1
