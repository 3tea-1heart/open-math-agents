import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H1_R1

-- Step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H1.R1
-- Credit: @doncan-orozco
-- An empty vertex type has 0 vertices, which contradicts 5 ≤ Fintype.card V.

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro V _ _ T _ hV _ h5
  have : IsEmpty V := not_nonempty_iff.mp hV
  rw [Fintype.card_eq_zero] at h5
  omega
