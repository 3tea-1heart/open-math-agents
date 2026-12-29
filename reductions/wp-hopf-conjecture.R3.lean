import OMAStatements.S_wp_hopf_conjecture

-- Reduction wp-hopf-conjecture.R3 of Hopf conjecture on the sign of the Euler characteristic
-- Credit: @adavidzh

namespace OMA.R_wp_hopf_conjecture_R3
open OMA.S_wp_hopf_conjecture
open Manifold AlgebraicTopology
open scoped Manifold ContDiff BigOperators

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M] [IsManifold (𝓡 (2 * d)) ∞ M], d % 2 = 0 → 0 < d → ∀ g : SmoothMetric (2 * d) M,
        let χ := eulerCharacteristic (2 * d) M
        (SectionalSign g (fun s => 0 < s) → 0 < χ) ∧
          (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * χ)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M] [IsManifold (𝓡 (2 * d)) ∞ M], d % 2 ≠ 0 → 0 < d → ∀ g : SmoothMetric (2 * d) M,
        let χ := eulerCharacteristic (2 * d) M
        (SectionalSign g (fun s => 0 < s) → 0 < χ) ∧
          (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * χ)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_hopf_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8
  by_cases hc : d % 2 = 0
  · exact @h1 d M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 hc
  · exact @h2 d M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 hc

end OMA.R_wp_hopf_conjecture_R3
