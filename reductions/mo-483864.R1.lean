import OMAStatements.S_mo_483864

-- Reduction mo-483864.R1 of Maps with small fibers between manifolds of equal dimension
-- Credit: @adavidzh

namespace OMA.R_mo_483864_R1
open OMA.S_mo_483864
open scoped ContDiff Manifold

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (_ : NeZero n) (M N : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : ChartedSpace (EuclideanHalfSpace n) M) (_ : IsManifold (𝓡∂ n) ∞ M) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N), (¬ ∃ f : M → N, Topology.IsEmbedding f) ∧
          ∀ ε : ℝ, 0 < ε → ∃ f : M → N,
            Continuous f ∧ ∀ y : N, Metric.diam (f ⁻¹' {y}) < ε

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (_ : NeZero n) (M N : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : ChartedSpace (EuclideanHalfSpace n) M) (_ : IsManifold (𝓡∂ n) ∞ M) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N), (¬ ∃ f : M → N, Topology.IsEmbedding f) ∧
          ∀ ε : ℝ, 0 < ε → ∃ f : M → N,
            Continuous f ∧ ∀ y : N, Metric.diam (f ⁻¹' {y}) < ε

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_483864.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_483864_R1
