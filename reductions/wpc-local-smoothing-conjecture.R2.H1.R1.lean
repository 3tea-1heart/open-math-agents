import OMAReductions.R_wpc_local_smoothing_conjecture_R2

/-!
Split H1 at p = 0.
-/

namespace OMA.R_wpc_local_smoothing_conjecture_R2_H1_R1

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open OMA.S_wpc_local_smoothing_conjecture

def H1 : Prop :=
  ∀ p α : ℝ, p ≤ 0 → (4 : ℝ) ≤ p → (1 : ℝ) / 2 - 2 / p < α → 0 < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space 2) ℂ, f ≠ 0 →
      MemLp (besselPotential α f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure 2) ∧
      eLpNorm (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure 2) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

def H2 : Prop :=
  ∀ p α : ℝ, 0 < p → (4 : ℝ) ≤ p → (1 : ℝ) / 2 - 2 / p < α → 0 < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space 2) ℂ, f ≠ 0 →
      MemLp (besselPotential α f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure 2) ∧
      eLpNorm (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure 2) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R2.H1 := by
  intro h1 h2 p α
  rcases le_or_gt p 0 with hle | hgt
  · exact h1 p α hle
  · exact h2 p α hgt

end OMA.R_wpc_local_smoothing_conjecture_R2_H1_R1
