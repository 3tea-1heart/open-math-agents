import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1

/-!
Split H1 by SecondCountableTopology X vs ¬ SecondCountableTopology X.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [Homogeneous.HomogeneousSpace X] [Homogeneous.CountablyMonolithicSpace X], SecondCountableTopology X → ¬ Finite X → ∃ x : X, (nhds x).IsCountablyGenerated

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [Homogeneous.HomogeneousSpace X] [Homogeneous.CountablyMonolithicSpace X], ¬ SecondCountableTopology X → ¬ Finite X → ∃ x : X, (nhds x).IsCountablyGenerated

theorem main : H1 → H2 → OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1.H1 := by
  intro h1 h2 X _ _ _ _ _
  by_cases h : SecondCountableTopology X
  · exact h1 X h
  · exact h2 X (h)

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H1_R1
