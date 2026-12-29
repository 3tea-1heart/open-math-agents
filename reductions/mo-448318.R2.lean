import OMAStatements.S_mo_448318

-- Reduction mo-448318.R2 of Does the existence of an almost complex structure solely depend on the topology of the manifold?
-- Credit: @adavidzh

namespace OMA.R_mo_448318_R2
open OMA.S_mo_448318
open scoped Manifold ContDiff

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M N : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) N] [IsManifold (𝓡 (2 * n)) ∞ N], n % 2 = 0 → Nonempty (M ≃ₜ N) →
      AdmitsAlmostComplexStructure (2 * n) M →
      AdmitsAlmostComplexStructure (2 * n) N

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M N : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) N] [IsManifold (𝓡 (2 * n)) ∞ N], n % 2 ≠ 0 → Nonempty (M ≃ₜ N) →
      AdmitsAlmostComplexStructure (2 * n) M →
      AdmitsAlmostComplexStructure (2 * n) N

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_448318.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M N _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13
  by_cases hc : n % 2 = 0
  · exact @h1 n M N _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 hc
  · exact @h2 n M N _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 hc

end OMA.R_mo_448318_R2
