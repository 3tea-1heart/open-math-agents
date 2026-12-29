import OMAReductions.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1

import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1_H2

open OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1
open OMA.S_arxiv_1909_04872 MeasureTheory Set Filter
open OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1 (contDiff_gradient)
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

theorem trace_extension : H2 := by
  intro n Ω u r Du F
  dsimp only
  intro hu hr hF hidentity
  let μ : Measure (Space n) := volume.restrict Ω
  obtain ⟨hu, hDu, happ⟩ := hu
  let K : ℝ := (eLpNorm r 2 μ).toReal + (eLpNorm F 2 μ).toReal + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  suffices hzero : |(∫ z, u z * r z ∂μ) - ∫ z, ⟪Du z, F z⟫_ℝ ∂μ| ≤ 0 by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / K
  have hδ : 0 < δ := div_pos hε hK
  obtain ⟨θ, hθ, hcs, hsub, hv, hg⟩ := happ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hθdiff := (contDiff_gradient (k := 0) (by exact hθ.of_le (by simp))).continuous
  have hvLp : MemLp (fun z => u z - θ z) 2 μ :=
    ⟨hu.aestronglyMeasurable.sub hθ.continuous.aestronglyMeasurable,
      hv.trans (by simp)⟩
  have hgLp : MemLp (fun z => Du z - OMA.S_arxiv_1909_04872.gradient θ z) 2 μ :=
    ⟨hDu.aestronglyMeasurable.sub hθdiff.aestronglyMeasurable, hg.trans (by simp)⟩
  have hθLp : MemLp θ 2 μ := hθ.continuous.memLp_of_hasCompactSupport hcs
  have hgradLp : MemLp (OMA.S_arxiv_1909_04872.gradient θ) 2 μ := by
    have heq : OMA.S_arxiv_1909_04872.gradient θ =
        Du - (fun z => Du z - OMA.S_arxiv_1909_04872.gradient θ z) := by
      funext z
      simp [Pi.sub_apply]
    rw [heq]
    exact hDu.sub hgLp
  have hvbd := l2_real_le hvLp hδ.le hv.le
  have hgbd := l2_real_le hgLp hδ.le hg.le
  have hp := (mul_l2_bound hvLp hr).trans
    (mul_le_mul_of_nonneg_right hvbd ENNReal.toReal_nonneg)
  have hg' := (inner_l2_bound hgLp hF).trans
    (mul_le_mul_of_nonneg_right hgbd ENNReal.toReal_nonneg)
  simp only [sub_mul, inner_sub_left] at hp hg'
  rw [integral_sub (show Integrable (fun z => u z * r z) μ from hu.integrable_mul hr)
    (show Integrable (fun z => θ z * r z) μ from hθLp.integrable_mul hr)] at hp
  rw [integral_sub (integrable_inner_l2 hDu hF) (integrable_inner_l2 hgradLp hF)] at hg'
  have heq := hidentity θ ⟨hθ, hcs, hsub⟩
  have htotal : |(∫ z, u z * r z ∂μ) - ∫ z, ⟪Du z, F z⟫_ℝ ∂μ| ≤
      δ * (eLpNorm r 2 μ).toReal + δ * (eLpNorm F 2 μ).toReal := by
    rw [abs_le] at hp hg' ⊢
    constructor <;> linarith
  refine htotal.trans ?_
  have hδε : δ * K = ε := div_mul_cancel₀ ε hK.ne'
  dsimp only [K] at hδε
  nlinarith [hδ.le]

end
end OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1_H2.trace_extension
