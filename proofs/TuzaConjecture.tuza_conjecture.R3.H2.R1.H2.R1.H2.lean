import OMAReductions.R_TuzaConjecture_tuza_conjecture_R3_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c0efca7fdfbfd2421ea77f129a4af8a4de6ee49/reductions/TuzaConjecture.tuza_conjecture.R3.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro V _ _ G empty lower
  exact (empty (Fintype.card_pos_iff.mp (lt_trans (by decide : 0 < 10) lower))).elim
