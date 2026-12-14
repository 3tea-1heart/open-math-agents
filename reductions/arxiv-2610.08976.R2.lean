import OMAStatements.S_arxiv_2610_08976
import Mathlib

/-!
# Decoupling L2 Functional Calculus from Weak-L1 Multiplier Bounds (arxiv-2610.08976)

Separates the existence of a bounded `L^2` spectral multiplier operator `T` for bounded
measurable symbols (`H1`) from the uniform weak-`L^1` estimate controlled by the localized
Sobolev norm `localSobolevTwo χ F` (`H2`).
-/

namespace OMA.R_arxiv_2610_08976_R2

open scoped ContDiff
open Set MeasureTheory OMA.S_arxiv_2610_08976

/-- Bounded Borel functional calculus: every bounded measurable symbol yields an `L^2` multiplier. -/
def H1 : Prop :=
  ∀ R : SpectralResolution, IsEngelResolution R →
  ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ B : ℝ, ∀ s, ‖F s‖ ≤ B) →
    ∃ T : L2 →L[ℂ] L2, IsMultiplier R F T

/-- Uniform weak-`L^1` bound for spectral multipliers with finite localized Sobolev norm. -/
def H2 : Prop :=
  ∀ R : SpectralResolution, IsEngelResolution R →
  ∀ χ : ℝ → ℂ, χ ≠ 0 → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
    ∃ C : ℝ, 0 < C ∧
      ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ B : ℝ, ∀ s, ‖F s‖ ≤ B) →
        localSobolevTwo χ F < ⊤ →
        ∀ T : L2 →L[ℂ] L2, IsMultiplier R F T →
          ∀ u : L2, MemLp (u : Engel → ℂ) 1 volume →
            weakL1 (T u) ≤ ENNReal.ofReal C * localSobolevTwo χ F *
              eLpNorm (u : Engel → ℂ) 1 volume

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_08976.main := by
  intro h1 h2 R hR χ hχ0 hχC hχS hχpos
  rcases h2 R hR χ hχ0 hχC hχS hχpos with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun F hFm hFb hFsob => ?_⟩
  rcases h1 R hR F hFm hFb with ⟨T, hT⟩
  exact ⟨T, hT, hbd F hFm hFb hFsob T hT⟩

end OMA.R_arxiv_2610_08976_R2
