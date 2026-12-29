import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1

/-!
Split H2 by CompactSpace Y vs ¬ CompactSpace Y.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y], CompactSpace Y → FaithfulVAdd ℤ_[p] Y →
    ¬ ∃ y : Y, (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
      Topology.IsEmbedding (fun z : ℤ_[p] => z +ᵥ y)

def H2 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y], ¬ CompactSpace Y → FaithfulVAdd ℤ_[p] Y →
    ¬ ∃ y : Y, (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
      Topology.IsEmbedding (fun z : ℤ_[p] => z +ᵥ y)

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1.H2 := by
  intro h1 h2 Y _ _ _ _ _ p _ _ _
  by_cases h : CompactSpace Y
  · exact h1 p h
  · exact h2 p (h)

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H2_R1
