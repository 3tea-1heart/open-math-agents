import OMAReductions.R_arxiv_2606_03176_R1

/-!
# Empty-Manifold Discharge for Pluriclosed Flow in arxiv-2606.03176.R1.H1

On any empty manifold (`IsEmpty M`), the constant family `g t = g₀` satisfies `IsPluriclosedFlow g₀ g`
unconditionally, reducing global existence of the pluriclosed flow strictly to `Nonempty M`.
-/

namespace OMA.R_arxiv_2606_03176_R1_H1_R1

open Set Filter OMA.S_arxiv_2606_03176
open scoped Manifold ContDiff

/-- Unconditional global pluriclosed flow on empty manifolds `IsEmpty M`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M],
    IsEmpty M →
    ∀ g₀ : MetricData n M,
      IsHermitianMetric g₀ → IsPluriclosed g₀ →
      ∃ g : ℝ → MetricData n M, IsPluriclosedFlow g₀ g

/-- Global long-time existence of the pluriclosed flow on nonempty compact balanced `c₁ = 0` manifolds. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (ComplexModel n) ω M],
    Nonempty M →
    ∀ gB g₀ : MetricData n M,
      IsHermitianMetric gB → IsBalanced gB → HasExactRicciForm gB →
      IsHermitianMetric g₀ → IsPluriclosed g₀ →
      ∃ g : ℝ → MetricData n M, IsPluriclosedFlow g₀ g

theorem main : H1 → H2 → OMA.R_arxiv_2606_03176_R1.H1 := by
  intro h1 h2 n hn M _ _ _ _ _ _ gB g₀ hgB hbal hric hg₀ hpl
  by_cases hne : Nonempty M
  · exact h2 n hn M hne gB g₀ hgB hbal hric hg₀ hpl
  · exact h1 n M (not_nonempty_iff.mp hne) g₀ hg₀ hpl

end OMA.R_arxiv_2606_03176_R1_H1_R1
