import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1

/-!
Split H2 by SecondCountableTopology X vs ¬ SecondCountableTopology X.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [Homogeneous.HomogeneousSpace X], SecondCountableTopology X → ¬ Finite X → ¬ Homogeneous.CountablyMonolithicSpace X →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [Homogeneous.HomogeneousSpace X], ¬ SecondCountableTopology X → ¬ Finite X → ¬ Homogeneous.CountablyMonolithicSpace X →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

theorem main : H1 → H2 → OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1.H2 := by
  intro h1 h2 X _ _ _ _
  by_cases h : SecondCountableTopology X
  · exact h1 X h
  · exact h2 X (h)

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H2_R1
