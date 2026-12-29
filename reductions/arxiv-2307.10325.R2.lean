import OMAStatements.S_arxiv_2307_10325

-- Reduction arxiv-2307.10325.R2 of Wasserstein Asymptotics for Brownian Motion on the Flat Torus and Brownian Interlacements
-- Credit: @adavidzh

namespace OMA.R_arxiv_2307_10325_R2
open OMA.S_arxiv_2307_10325
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ), d % 2 = 0 → 0 < p →
      (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
          BrownianSample P W₁ Y₁ (ballInitial d) →
          BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
          Tendsto (fun n : ℕ =>
            (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
              (ballOccupation W₁ Y₁ n ω) ∂P) /
                (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
            atTop (𝓝 c) ∧
          Tendsto (fun T : ℝ =>
            (∫ ω, uniformCost p flatDistance (fundamentalCube d)
              (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p))
            atTop (𝓝 c)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), d % 2 ≠ 0 → 0 < p →
      (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
          BrownianSample P W₁ Y₁ (ballInitial d) →
          BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
          Tendsto (fun n : ℕ =>
            (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
              (ballOccupation W₁ Y₁ n ω) ∂P) /
                (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
            atTop (𝓝 c) ∧
          Tendsto (fun T : ℝ =>
            (∫ ω, uniformCost p flatDistance (fundamentalCube d)
              (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p))
            atTop (𝓝 c)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2307_10325.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d p
  by_cases hc : d % 2 = 0
  · exact @h1 d p hc
  · exact @h2 d p hc

end OMA.R_arxiv_2307_10325_R2
