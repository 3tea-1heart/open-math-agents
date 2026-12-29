import OMAReductions.R_wp_brumer_stark_conjecture_R1

/-!
Split H2 by Module.finrank ℚ k ≤ 2 vs 2 < Module.finrank ℚ k.
-/

namespace OMA.R_wp_brumer_stark_conjecture_R1_H2_R1

open NumberField IsDedekindDomain Classical OMA.S_wp_brumer_stark_conjecture
open scoped nonZeroDivisors

def H1 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], Module.finrank ℚ k ≤ 2 → (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

def H2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], 2 < Module.finrank ℚ k → (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

theorem main : H1 → H2 → OMA.R_wp_brumer_stark_conjecture_R1.H2 := by
  intro h1 h2 k K _ _ _ _ _ _
  by_cases h : Module.finrank ℚ k ≤ 2
  · exact h1 k K h
  · exact h2 k K (Nat.lt_of_not_ge h)

end OMA.R_wp_brumer_stark_conjecture_R1_H2_R1
