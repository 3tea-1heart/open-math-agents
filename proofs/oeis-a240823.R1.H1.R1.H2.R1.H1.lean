import OMAReductions.R_oeis_a240823_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a240823_R1_H1_R1_H2_R1.H1 := by
  intro q n hn h pos ih bad
  have u := pos (n - 1) (by omega)
  have v := pos (n - 2) (by omega)
  have x := ih (n - q (n - 1)) (by omega)
  have y := ih (n - q (n - 2)) (by omega)
  omega
