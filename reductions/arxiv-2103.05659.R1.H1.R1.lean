import OMAReductions.R_arxiv_2103_05659_R1

/-!
# Zero-Euler-Characteristic Reduction for Gromov Minimal Volume in arxiv-2103.05659.R1.H1

Whenever `eulerCharacteristic p g = 0` and `0 ≤ minVol p`, the lower bound
`C₁⁻¹ * eulerCharacteristic p g ≤ minVol p` holds unconditionally for every constant `C₁ : ℝ`,
reducing `arxiv-2103.05659.R1.H1` strictly to manifolds with `0 < eulerCharacteristic p g`.
-/

namespace OMA.R_arxiv_2103_05659_R1_H1_R1

open Manifold Bundle MeasureTheory Set OMA.S_arxiv_2103_05659
open scoped Manifold ContDiff BigOperators

/-- Unconditional lower bound `C₁⁻¹ * χ ≤ minVol` along the `χ = 0` locus. -/
def H1 : Prop :=
  ∀ (C₁ χ mv : ℝ), χ = 0 → 0 ≤ mv → C₁⁻¹ * χ ≤ mv

/-- Universal Gromov minimal-volume lower bound restricted to `0 < eulerCharacteristic p g`. -/
def H2 : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothMetric M) (_ : IsEinstein g) (n : ℕ), 1 ≤ n →
      ∀ (p : Fin n → M) (_ : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ),
        0 < eulerCharacteristic p g → 0 ≤ minVol p →
        C₁⁻¹ * eulerCharacteristic p g ≤ minVol p

theorem main : H1 → H2 → OMA.R_arxiv_2103_05659_R1.H1 := by
  rintro h1 ⟨C₁, hC₁, h2⟩
  refine ⟨C₁, hC₁, fun M _ _ _ _ _ _ g hEin n hn p hcov hchi hmv => ?_⟩
  rcases eq_or_lt_of_le hchi with h0 | hpos
  · exact h1 C₁ _ _ h0.symm hmv
  · exact h2 M g hEin n hn p hcov hpos hmv

end OMA.R_arxiv_2103_05659_R1_H1_R1
