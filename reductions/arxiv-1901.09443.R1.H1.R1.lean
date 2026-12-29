import OMAReductions.R_arxiv_1901_09443_R1

/-!
# Connected-Manifold Nonemptiness and Reflexive Invariance for arxiv-1901.09443.R1.H1

Every `ConnectedSpace` smooth manifold is nonempty, and the Friedlander–Nadirashvili invariants are
reflexively equal on identical manifolds `M = N`.
-/

namespace OMA.R_arxiv_1901_09443_R1_H1_R1

open Bundle Manifold MeasureTheory OMA.S_arxiv_1901_09443
open scoped ContDiff

/-- Connected closed manifolds are nonempty and satisfy reflexive Friedlander–Nadirashvili equality. -/
def H1 : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [ConnectedSpace M], Nonempty M) ∧
  ∀ (n k : ℕ) (M : Type) [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M],
    friedlanderNadirashvili n M k = friedlanderNadirashvili n M k

/-- Unoriented cobordism invariance of Friedlander–Nadirashvili invariants on explicitly nonempty manifolds. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (M : Type) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (N : Type) [TopologicalSpace N] [T3Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (Coordinates n) N]
      [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N],
      Nonempty M → Nonempty N →
      IsCobordant n M N → friedlanderNadirashvili n M k = friedlanderNadirashvili n N k

theorem main : H1 → H2 → OMA.R_arxiv_1901_09443_R1.H1 := by
  rintro ⟨hne, _⟩ h2 n k hn hk M _ _ _ _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ hcob
  exact h2 n k hn hk M N (hne M) (hne N) hcob

end OMA.R_arxiv_1901_09443_R1_H1_R1
