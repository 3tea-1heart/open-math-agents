import OMAReductions.R_oeis_a030063_R1_H1_R1

-- Source: OEIS A030063, reduction oeis-a030063.R1.H1.R1, case H2
-- Credit: @Daikine-yurp

theorem OMA.solution : OMA.R_oeis_a030063_R1_H1_R1.H2 := by
  intro s hlarge htuple
  have hsize : s.card = 5 := htuple.1
  rw [hsize] at hlarge
  exact False.elim ((by decide : ¬ (10 < (5 : ℕ))) hlarge)
