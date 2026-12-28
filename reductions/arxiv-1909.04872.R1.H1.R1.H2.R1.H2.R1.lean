import OMAReductions.R_arxiv_1909_04872_R1_H1_R1_H2_R1

import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1

open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_l2_bound {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hEq : (∫ x, ⟪f x, g x⟫_ℝ ∂μ) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [hEq]
  simpa only [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_congr_ae hg.coeFn_toLp]
    using abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

lemma mul_l2_bound {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  simpa [mul_comm] using inner_l2_bound hf hg

lemma integrable_inner_l2 {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  apply (integrable_congr ?_).mp (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g))
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

omit [InnerProductSpace ℝ E] in
lemma l2_real_le {f : X → E} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : eLpNorm f 2 μ ≤ ENNReal.ofReal ε) : (eLpNorm f 2 μ).toReal ≤ ε :=
  (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top hε).mp hle

end

noncomputable section

open OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1 (continuous_laplacian)
open OMA.S_arxiv_1909_04872

variable {n : ℕ}

-- The remaining Dirichlet estimate only concerns smooth data. In particular
-- it has no distributional supersolution and no unknown Sobolev boundary value.
-- For a positive Dirichlet potential p, convex truncation gives the required
-- tests, with flux grad (p - φ). The weighted Green estimate supplies c.
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∃ c : ℝ, 0 < c ∧
      ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∀ z ∈ Ω, 0 ≤ ψ z) →
        let μ := volume.restrict Ω
        let d := fun z => Metric.infDist z (frontier Ω)
        ∀ ε > 0, ∃ (φ : Space n → ℝ) (F : Space n → Space n),
          ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          (∀ z ∈ Ω, 0 ≤ φ z) ∧
          (∀ z ∈ Ω, c * (∫ y, d y * ψ y ∂μ) * d z - ε ≤ φ z) ∧
          MemLp F 2 μ ∧ (eLpNorm F 2 μ).toReal ≤ ε ∧
          (∀ z ∈ Ω, 0 ≤ ψ z + Laplacian.laplacian φ z) ∧
          ∀ θ : Space n → ℝ, (ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω) →
            (∫ z, θ z * (ψ z + Laplacian.laplacian φ z) ∂μ) =
              ∫ z, ⟪OMA.S_arxiv_1909_04872.gradient θ z, F z⟫_ℝ ∂μ

def H2 : Prop :=
  ∀ n : ℕ, ∀ Ω : Set (Space n), ∀ (u r : Space n → ℝ) (Du F : Space n → Space n),
    let μ := volume.restrict Ω
    HasZeroTraceGradient Ω u Du → MemLp r 2 μ → MemLp F 2 μ →
    (∀ θ : Space n → ℝ, (ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω) →
      (∫ z, θ z * r z ∂μ) = ∫ z, ⟪OMA.S_arxiv_1909_04872.gradient θ z, F z⟫_ℝ ∂μ) →
    (∫ z, u z * r z ∂μ) = ∫ z, ⟪Du z, F z⟫_ℝ ∂μ

def H3 : Prop :=
  ∀ n : ℕ, ∀ (μ : Measure (Space n)), IsFiniteMeasure μ →
    ∀ f : Space n → ℝ, MemLp f ∞ μ →
      (∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∀ z, 0 ≤ ψ z) → 0 ≤ ∫ z, f z * ψ z ∂μ) →
      ∀ᵐ z ∂μ, 0 ≤ f z
private lemma continuous_top {Ω : Set (Space n)} (hb : Bornology.IsBounded Ω)
    {f : Space n → ℝ} (hf : Continuous f) : MemLp f ∞ (volume.restrict Ω) := by
  have hc := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨C, hC⟩ := hc.bddAbove_image hf.norm.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem₀ (μ := volume) (by
      exact (isClosed_closure : IsClosed (closure Ω)).measurableSet.nullMeasurableSet)).mono
      fun z hz => hC ⟨z, hz, rfl⟩) |>.mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1.H2 := by
  intro hdiri htrace hdetect n hn Ω hΩ
  obtain ⟨c, hc, htests⟩ := hdiri n hn Ω hΩ
  refine ⟨c, hc, ?_⟩
  intro v u h Du
  dsimp only
  intro hv hu huv hh hhn hdh hs
  let μ : Measure (Space n) := volume.restrict Ω
  let d : Space n → ℝ := fun z => Metric.infDist z (frontier Ω)
  have hμ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.2.2.1.measure_lt_top⟩
  letI : IsFiniteMeasure μ := hμ
  have haΩ : ∀ᵐ z ∂μ, z ∈ Ω := ae_restrict_mem hΩ.1.measurableSet
  have hdm : MemLp d ∞ μ := continuous_top hΩ.2.2.1 (Metric.continuous_infDist_pt _)
  let M : ℝ := ∫ z, d z * h z ∂μ
  have hW : MemLp (fun z => c * M * d z) ∞ μ := hdm.const_mul _
  have hresult := hdetect n μ hμ (fun z => v z - c * M * d z) (hv.sub hW)
  refine (hresult ?_).mono fun z hz => sub_nonneg.mp hz
  intro ψ hψ hψc hψn
  have hψm : MemLp ψ ∞ μ := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hhi : Integrable h μ := hh.integrable (by simp)
  have hmassn : 0 ≤ ∫ z, h z ∂μ := integral_nonneg_of_ae hhn
  let P : ℝ := ∫ z, d z * ψ z ∂μ
  let K : ℝ := (∫ z, h z ∂μ) + (eLpNorm Du 2 μ).toReal + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / K
  have hδ : 0 < δ := div_pos hε hK
  obtain ⟨φ, F, hφ, hφc, hφs, hφn, hφlb, hF, hFn, hrn, hflux⟩ :=
    htests ψ hψ hψc (fun z _ => hψn z) δ hδ
  let L : Space n → ℝ := Laplacian.laplacian φ
  let r : Space n → ℝ := fun z => ψ z + L z
  have hLm : MemLp L ∞ μ := continuous_top hΩ.2.2.1 (continuous_laplacian hφ)
  have hrm : MemLp r ∞ μ := hψm.add hLm
  have hr2 : MemLp r 2 μ := hrm.mono_exponent (by simp)
  have hv2 : MemLp v 2 μ := hv.mono_exponent (by simp)
  have hφm : MemLp φ ∞ μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hac : (∫ z, u z * r z ∂μ) = ∫ z, ⟪Du z, F z⟫_ℝ ∂μ :=
    htrace n Ω u r Du F hu hr2 hF hflux
  have herr : -(δ * (eLpNorm Du 2 μ).toReal) ≤ ∫ z, u z * r z ∂μ := by
    rw [hac]
    have H := (inner_l2_bound hu.2.1 hF).trans
      (mul_le_mul_of_nonneg_left hFn ENNReal.toReal_nonneg)
    rw [mul_comm] at H
    exact (abs_le.mp H).1
  have hle : (∫ z, u z * r z ∂μ) ≤ ∫ z, v z * r z ∂μ := by
    refine integral_mono_ae (hu.1.integrable_mul hr2) (hv2.integrable_mul hr2) ?_
    filter_upwards [huv, haΩ] with z hz hzo
    exact mul_le_mul_of_nonneg_right hz (hrn z hzo)
  have hvψ : Integrable (fun z => v z * ψ z) μ :=
    (hv.integrable (by simp)).mul_of_top_left hψm
  have hvL : Integrable (fun z => v z * L z) μ :=
    (hv.integrable (by simp)).mul_of_top_left hLm
  have hvr : (∫ z, v z * r z ∂μ) = (∫ z, v z * ψ z ∂μ) + ∫ z, v z * L z ∂μ := by
    simp only [r, mul_add]
    exact integral_add hvψ hvL
  have hup := hs φ hφ hφc hφs hφn
  change (∫ z, h z * φ z ∂μ) ≤ ∫ z, v z * (-L z) ∂μ at hup
  simp only [mul_neg, integral_neg] at hup
  have hlb : (∫ z, (c * P * d z - δ) * h z ∂μ) ≤ ∫ z, h z * φ z ∂μ := by
    refine integral_mono_ae ((hdh.const_mul (c * P)).sub (hhi.const_mul δ) |>.congr
      (Eventually.of_forall fun z => by simp only [Pi.sub_apply, d]; ring)) (hhi.mul_of_top_left hφm) ?_
    filter_upwards [haΩ, hhn] with z hzo hz
    rw [mul_comm (h z)]
    exact mul_le_mul_of_nonneg_right (hφlb z hzo) hz
  simp_rw [sub_mul, mul_assoc (c * P)] at hlb
  rw [integral_sub (hdh.const_mul _) (hhi.const_mul _), integral_const_mul, integral_const_mul] at hlb
  have hWψ : Integrable (fun z => (c * M * d z) * ψ z) μ :=
    (hW.integrable (by simp)).mul_of_top_left hψm
  simp_rw [sub_mul]
  rw [integral_sub hvψ hWψ]
  simp_rw [mul_assoc (c * M)]
  rw [integral_const_mul]
  change 0 ≤ (∫ z, v z * ψ z ∂μ) - c * M * P + ε
  have hεδ : δ * K = ε := div_mul_cancel₀ ε hK.ne'
  dsimp only [K] at hεδ
  change c * P * M - δ * (∫ z, h z ∂μ) ≤ _ at hlb
  rw [hvr] at hle
  linarith [show c * P * M = c * M * P by ring, show 0 ≤ δ from hδ.le,
    show δ * K = δ * (∫ z, h z ∂μ) + δ * (eLpNorm Du 2 μ).toReal + δ by
      dsimp [K]; ring]

end
end OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1_H2_R1
