import OMAReductions.R_arxiv_2405_05677_R1

/-!
Split H1 at α = 0.
-/

namespace OMA.R_arxiv_2405_05677_R1_H1_R1

open Filter Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2405_05677
open scoped BigOperators Classical ENNReal NNReal Topology

def H1 : Prop :=
  ∀ (α : ℝ), α ≤ 0 → 1 < α → α < 2 →
    ∀ (μ : ℕ → ℝ), IsOffspringLaw α μ →
    ∀ (p0 : ℝ), 0 ≤ p0 → p0 < 1 →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
          ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
            (∀ f : RootedSpace → ℝ, IsTest f → AEMeasurable (f ∘ limit) P) →
            ∀ Q : (n : ℕ) → DiscreteCode n → RootedSpace,
              (∀ n ≥ 2, ∀ D : DiscreteCode n, 0 < sampleWeight μ p0 D →
                CVSRealization α D (Q n D)) →
              ∀ f : RootedSpace → ℝ, IsTest f →
                Tendsto (quadExpectation μ p0 Q f)
                  (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < sampleMass μ p0 n})
                  (𝓝 (∫ ω, f (limit ω) ∂P))

def H2 : Prop :=
  ∀ (α : ℝ), 0 < α → 1 < α → α < 2 →
    ∀ (μ : ℕ → ℝ), IsOffspringLaw α μ →
    ∀ (p0 : ℝ), 0 ≤ p0 → p0 < 1 →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
          ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
            (∀ f : RootedSpace → ℝ, IsTest f → AEMeasurable (f ∘ limit) P) →
            ∀ Q : (n : ℕ) → DiscreteCode n → RootedSpace,
              (∀ n ≥ 2, ∀ D : DiscreteCode n, 0 < sampleWeight μ p0 D →
                CVSRealization α D (Q n D)) →
              ∀ f : RootedSpace → ℝ, IsTest f →
                Tendsto (quadExpectation μ p0 Q f)
                  (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < sampleMass μ p0 n})
                  (𝓝 (∫ ω, f (limit ω) ∂P))

theorem main : H1 → H2 → OMA.R_arxiv_2405_05677_R1.H1 := by
  intro h1 h2 α
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α hle
  · exact h2 α hgt

end OMA.R_arxiv_2405_05677_R1_H1_R1
