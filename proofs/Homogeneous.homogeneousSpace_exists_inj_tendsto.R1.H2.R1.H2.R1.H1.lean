import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H2_R1

-- Step Homogeneous.homogeneousSpace_exists_inj_tendsto.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Homogeneous.homogeneousSpace_exists_inj_tendsto.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]       [Homogeneous.HomogeneousSpace X], SecondCountableTopology X → ¬ Finite X → ¬ Homogeneous.CountablyMonolithicSpace X →       ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1_H2_R1.H1 := by
  intro X _ _ _ _ hsc _ hncm
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  exact False.elim (hncm (Homogeneous.MetrizableSpace.countablyMonolithicSpace X))

