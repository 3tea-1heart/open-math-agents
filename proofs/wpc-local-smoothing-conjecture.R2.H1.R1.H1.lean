import OMAReductions.R_wpc_local_smoothing_conjecture_R2_H1_R1

-- Step wpc-local-smoothing-conjecture.R2.H1.R1.H1: hypothesis H1 of reduction wpc-local-smoothing-conjecture.R2.H1.R1
-- Credit: @benfavre
-- H1 := ∀ p α : ℝ, p ≤ 0 → (4 : ℝ) ≤ p → (1 : ℝ) / 2 - 2 / p < α → 0 < α →     ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space 2) ℂ, f ≠ 0 →       MemLp (besselPotential α f) (ENNReal.ofReal p) ∧       MemLp (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)         (ENNReal.ofReal p) (observationMeasure 2) ∧       eLpNorm (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)         (ENNReal.ofReal p) (observationMeasure 2) ≤       ENNReal.ofReal C *         eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R2_H1_R1.H1 := by
  intro p α hp0 hp4
  linarith

