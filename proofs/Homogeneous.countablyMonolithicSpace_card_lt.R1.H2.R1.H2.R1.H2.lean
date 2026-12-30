import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1_H2_R1

/-!
# Proof of `Homogeneous.countablyMonolithicSpace_card_lt.R1.H2.R1.H2.R1.H2`

Any empty topological space is separable since the empty set is countable and vacuously dense,
contradicting `¬ SeparableSpace X`.
-/

theorem OMA.solution : OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1_H2_R1.H2 := by
  intro X _ hne _ _ _ _ hnot
  have : IsEmpty X := not_nonempty_iff.mp hne
  exact absurd ⟨⟨∅, Set.countable_empty, fun x => isEmptyElim x⟩⟩ hnot
