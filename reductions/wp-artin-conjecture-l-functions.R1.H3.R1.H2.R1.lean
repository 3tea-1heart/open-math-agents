import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H3_R1

/-!
Split H2 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (d : ℕ), Module.finrank ℚ K ≤ 2 → 3 ≤ d →
    ∀ (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
      Function.Injective ρ → IsIrreducibleRep ρ →
      (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) →
      6 ≤ Nat.card (M ≃ₐ[K] M) → d + 1 ≤ Nat.card (M ≃ₐ[K] M) →
      ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
        (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
          q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
          IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (d : ℕ), 2 < Module.finrank ℚ K → 3 ≤ d →
    ∀ (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
      Function.Injective ρ → IsIrreducibleRep ρ →
      (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) →
      6 ≤ Nat.card (M ≃ₐ[K] M) → d + 1 ≤ Nat.card (M ≃ₐ[K] M) →
      ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
        (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
          q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
          IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1.H2 := by
  intro h1 h2 K M _ _ _ _ _ _ _ d
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K M d h
  · exact h2 K M d (Nat.lt_of_not_ge h)

end OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1_H2_R1
