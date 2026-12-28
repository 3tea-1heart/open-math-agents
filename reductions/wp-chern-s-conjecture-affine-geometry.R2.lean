import OMAStatements.S_wp_chern_s_conjecture_affine_geometry

-- Reduction wp-chern-s-conjecture-affine-geometry.R2 of Chern's conjecture (affine geometry)
-- Credit: @adavidzh

namespace OMA.R_wp_chern_s_conjecture_affine_geometry_R2
open OMA.S_wp_chern_s_conjecture_affine_geometry
open AlgebraicTopology
open scoped BigOperators

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M], n % 2 = 0 → 0 < n → AffineTransitions n M → eulerCharacteristic n M = 0

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M], n % 2 ≠ 0 → 0 < n → AffineTransitions n M → eulerCharacteristic n M = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_chern_s_conjecture_affine_geometry.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7
  by_cases hc : n % 2 = 0
  · exact @h1 n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 hc
  · exact @h2 n M _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 hc

end OMA.R_wp_chern_s_conjecture_affine_geometry_R2
