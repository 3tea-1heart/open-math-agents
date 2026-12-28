import OMAReductions.R_arxiv_1909_04872_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Splitting the coupled linear Dirichlet estimates in OMA.R_arxiv_1909_04872_R1.H1
into two independent bounds:
- H1: the nonlinear upper interpolation bound (max (u z) 0)^(n + 1) <= C * R^2 * M
  (proved in full in arxiv-1909.04872.R1.H1.R1.H1).
- H2: the Hopf-type linear lower bound (c * R - C) * d z <= u z.

The single remaining open step H2 is strictly easier than
OMA.R_arxiv_1909_04872_R1.H1 because the nonlinear upper interpolation estimate
(requiring Kato inequality, multi-scale boundary barriers, radial kernel
potential bounds, and Besicovitch differentiation) is completely discharged in
H1, leaving only the linear lower bound.
-/

namespace OMA.R_arxiv_1909_04872_R1_H1_R1

open OMA.S_arxiv_1909_04872 OMA.R_arxiv_1909_04872_R1
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

/-- Nonlinear upper interpolation bound for weak solutions with nonnegative
source h and nonnegative absorption g. Proved in arxiv-1909.04872.R1.H1.R1.H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (ℓ : ℝ), 0 < ℓ → ∀ (u g h : Space n → ℝ) (Du : Space n → Space n),
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    HasZeroTraceGradient Ω u Du → MemLp u ⊤ μ → MemLp h ⊤ μ → Integrable g μ →
    (∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ)) →
    Integrable (fun z => d z * h z) μ →
    (∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)) →
    let R := ℓ * (∫ z in Ω, d z * h z)
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, (ℓ * h z) ^ (n - 1) ≤ M) →
      ∀ᵐ z ∂μ, (max (u z) 0) ^ (n + 1) ≤ C * R ^ 2 * M

/-- Hopf-type linear lower bound for weak solutions with singular absorption
bounded above by d^(-γ). Strictly easier than OMA.R_arxiv_1909_04872_R1.H1
since H1 discharges the entire nonlinear upper interpolation estimate. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ℓ : ℝ), 0 < ℓ → ∀ (u g h : Space n → ℝ) (Du : Space n → Space n),
    let μ := volume.restrict Ω
    let d := fun z => Metric.infDist z (frontier Ω)
    HasZeroTraceGradient Ω u Du → MemLp u ⊤ μ → MemLp h ⊤ μ → Integrable g μ →
    (∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ)) →
    Integrable (fun z => d z * h z) μ →
    (∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)) →
    let R := ℓ * (∫ z in Ω, d z * h z)
    ∀ᵐ z ∂μ, (c * R - C) * d z ≤ u z

theorem main : H1 → H2 → OMA.R_arxiv_1909_04872_R1.H1 := by
  intro h1 h2 n hn Ω hΩ γ hγ
  obtain ⟨C₁, hC₁_pos, hup⟩ := h1 n hn Ω hΩ γ hγ
  obtain ⟨c₂, C₂, hc₂_pos, hC₂_pos, hlo⟩ := h2 n hn Ω hΩ γ hγ
  refine ⟨c₂, max C₁ C₂, hc₂_pos, lt_of_lt_of_le hC₁_pos (le_max_left _ _), ?_⟩
  intro ℓ hℓ u g h Du μ d hu hub hhb hg hsign hdhi hweak R
  refine ⟨?_, ?_⟩
  · filter_upwards [hlo ℓ hℓ u g h Du hu hub hhb hg hsign hdhi hweak] with z hz
    have hmax : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hd0 : 0 ≤ d z := Metric.infDist_nonneg
    exact (mul_le_mul_of_nonneg_right (by linarith) hd0).trans hz
  · intro M hM hM_ae
    filter_upwards [hup ℓ hℓ u g h Du hu hub hhb hg hsign hdhi hweak M hM hM_ae] with z hz
    have hmax : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hR2M : 0 ≤ R ^ 2 * M := mul_nonneg (sq_nonneg R) hM
    calc (max (u z) 0) ^ (n + 1) ≤ C₁ * R ^ 2 * M := hz
      _ = C₁ * (R ^ 2 * M) := by ring
      _ ≤ max C₁ C₂ * (R ^ 2 * M) := mul_le_mul_of_nonneg_right hmax hR2M
      _ = max C₁ C₂ * R ^ 2 * M := by ring

end

end OMA.R_arxiv_1909_04872_R1_H1_R1
