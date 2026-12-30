import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c0efca7fdfbfd2421ea77f129a4af8a4de6ee49/reductions/SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ T _ empty _ lower
  exact (empty (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 5) lower))).elim
