import OMAStatements.S_arxiv_1807_04860

-- Reduction arxiv-1807.04860.R2 of Large deviations and continuity estimates for the derivative of a random model of $\log |ζ|$ on the critical line
-- Credit: @adavidzh

namespace OMA.R_arxiv_1807_04860_R2
open OMA.S_arxiv_1807_04860

/-- First half. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasureTheory.MeasureSpace Ω] [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)] (θ : ℕ → Ω → ℝ), Nonempty Ω → ProbabilityTheory.iIndepFun θ (MeasureTheory.volume : MeasureTheory.Measure Ω) →
      (∀ p, MeasureTheory.pdf.IsUniform (θ p) (Set.Icc (0 : ℝ) (2 * Real.pi))
        (MeasureTheory.volume : MeasureTheory.Measure Ω)) →
      ∀ ε : ℝ, 0 < ε → ∃ K T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        (MeasureTheory.volume : MeasureTheory.Measure Ω)
          {ω | K < |M (fun p => θ p ω) T - m T|} ≤ ENNReal.ofReal ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureTheory.MeasureSpace Ω] [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)] (θ : ℕ → Ω → ℝ), ¬ Nonempty Ω → ProbabilityTheory.iIndepFun θ (MeasureTheory.volume : MeasureTheory.Measure Ω) →
      (∀ p, MeasureTheory.pdf.IsUniform (θ p) (Set.Icc (0 : ℝ) (2 * Real.pi))
        (MeasureTheory.volume : MeasureTheory.Measure Ω)) →
      ∀ ε : ℝ, 0 < ε → ∃ K T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        (MeasureTheory.volume : MeasureTheory.Measure Ω)
          {ω | K < |M (fun p => θ p ω) T - m T|} ≤ ENNReal.ofReal ε

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1807_04860.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro Ω _inst1 _inst2 θ
  by_cases hc : Nonempty Ω
  · exact @h1 Ω _inst1 _inst2 θ hc
  · exact @h2 Ω _inst1 _inst2 θ hc

end OMA.R_arxiv_1807_04860_R2
