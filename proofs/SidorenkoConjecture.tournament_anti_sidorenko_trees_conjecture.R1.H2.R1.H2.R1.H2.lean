import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H2_R1

-- Step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c0efca7fdfbfd2421ea77f129a4af8a4de6ee49/reductions/SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H2.R1.lean
-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404552

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ T _ hne _ hcard
  exfalso
  exact hne (Fintype.card_pos_iff.mp (by omega))
