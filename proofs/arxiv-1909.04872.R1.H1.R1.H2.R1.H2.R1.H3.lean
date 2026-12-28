import OMAReductions.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1

import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1_H3

open OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1
open OMA.S_arxiv_1909_04872 MeasureTheory Set Filter
open OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1 (contDiff_gradient)
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

theorem detect_nonnegative : H3 := by
  intro n μ hμ f hf htest
  letI : IsFiniteMeasure μ := hμ
  have hfi := (hf.mono_exponent (by simp : (1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞))).integrable le_rfl
  refine ae_nonneg_of_forall_setIntegral_nonneg hfi fun s hs _ => ?_
  let i : Space n → ℝ := s.indicator fun _ => 1
  have hi : MemLp i 2 μ := (memLp_const 1).indicator hs
  let A : ℝ := (eLpNorm i 2 μ).toReal
  let B : ℝ := (eLpNorm f ∞ μ).toReal
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := min 1 (ε / ((B + 1) * (2 * A + 1)))
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  obtain ⟨g, hgc, hgs, hap⟩ :=
    hi.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
  have hg : MemLp g 2 μ := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hϕ : ContDiff ℝ ∞ (fun z => g z * g z) := hgs.mul hgs
  have hgc' : HasCompactSupport (fun z => g z * g z) := hgc.mul_right
  have hpos := htest _ hϕ hgc' (fun z => mul_self_nonneg _)
  have hdiff : (eLpNorm (i - g) 2 μ).toReal ≤ δ := l2_real_le (hi.sub hg) hδ.le hap
  have hsum := hi.add hg
  have hgn : (eLpNorm g 2 μ).toReal ≤ A + δ := by
    have heq : g = i + -(i - g) := by ext z; simp
    have hn := eLpNorm_add_le hi.aestronglyMeasurable (hi.sub hg).aestronglyMeasurable.neg
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [← heq, eLpNorm_neg] at hn
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi.eLpNorm_ne_top,
      (hi.sub hg).eLpNorm_ne_top⟩) hn
    rw [ENNReal.toReal_add hi.eLpNorm_ne_top (hi.sub hg).eLpNorm_ne_top] at h
    linarith
  have hsumN : (eLpNorm (i + g) 2 μ).toReal ≤ 2 * A + 1 := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hi.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hi.aestronglyMeasurable hg.aestronglyMeasurable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    rw [ENNReal.toReal_add hi.eLpNorm_ne_top hg.eLpNorm_ne_top] at h
    dsimp only [A] at hgn ⊢
    linarith
  have hprod : MemLp (f * (i + g)) 2 μ := hsum.mul hf
  have hprodN : (eLpNorm (f * (i + g)) 2 μ).toReal ≤ B * (2 * A + 1) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hsum.eLpNorm_ne_top)
      (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hsum.aestronglyMeasurable f)
    rw [ENNReal.toReal_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsumN hB)
  have hbound := (mul_l2_bound hprod (hi.sub hg)).trans
    (mul_le_mul hprodN hdiff ENNReal.toReal_nonneg (by positivity))
  have herror : B * (2 * A + 1) * δ ≤ ε := by
    have hd := min_le_right 1 (ε / ((B + 1) * (2 * A + 1)))
    have h := (le_div_iff₀ (show 0 < (B + 1) * (2 * A + 1) by positivity)).mp hd
    calc
      B * (2 * A + 1) * δ ≤ (B + 1) * (2 * A + 1) * δ := by gcongr; linarith
      _ ≤ ε := by simpa [mul_comm] using h
  have hpoint : (fun z => (f * (i + g)) z * (i - g) z) =
      fun z => s.indicator f z - f z * (g z * g z) := by
    funext z
    by_cases hz : z ∈ s
    · simp [i, hz]
      ring
    · simp [i, hz]
      ring
  have hgTop : MemLp g ∞ μ := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hggTop : MemLp (fun z => g z * g z) ∞ μ := hgTop.mul hgTop
  have hterm : Integrable (fun z => f z * (g z * g z)) μ := hfi.mul_of_top_left hggTop
  rw [hpoint, integral_sub (hfi.indicator hs) hterm] at hbound
  rw [integral_indicator hs] at hbound
  have hbound' := (abs_le.mp (hbound.trans herror)).1
  linarith

end
end OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1_H3.detect_nonnegative
