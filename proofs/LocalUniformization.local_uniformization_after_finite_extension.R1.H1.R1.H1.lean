import OMAReductions.R_LocalUniformization_local_uniformization_after_finite_extension_R1_H1_R1

/-!
# Finite field of characteristic zero

A field of characteristic zero is infinite, so the hypothesis `Finite` is contradictory.
-/

theorem OMA.solution : OMA.R_LocalUniformization_local_uniformization_after_finite_extension_R1_H1_R1.H1 := by
  intro k F _ _ _ _ _ 𝒪 _ _ hfin
  have := hfin
  exact (not_finite k).elim
