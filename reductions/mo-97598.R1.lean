import OMAStatements.S_mo_97598

-- Reduction mo-97598.R1 of Smooth thickenings of non-smoothable manifolds
-- Credit: @adavidzh

namespace OMA.R_mo_97598_R1
open OMA.S_mo_97598
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (M : Type) (topology : TopologicalSpace M), letI := topology
      Nonempty M ∧ T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M) ∧
        ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
          [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N] [IsManifold (𝓡 (n + 1)) ∞ N],
          ¬ Nonempty (ContinuousMap.HomotopyEquiv M N)

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (M : Type) (topology : TopologicalSpace M), letI := topology
      Nonempty M ∧ T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M) ∧
        ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
          [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N] [IsManifold (𝓡 (n + 1)) ∞ N],
          ¬ Nonempty (ContinuousMap.HomotopyEquiv M N)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_97598.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_97598_R1
