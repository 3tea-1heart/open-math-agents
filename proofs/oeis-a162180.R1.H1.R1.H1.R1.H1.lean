import OMAReductions.R_oeis_a162180_R1_H1_R1_H1_R1

/-!
A162180. The small initial state in this branch cannot occur.
One application of the given recurrence gives m 1 = 1 + 1.
-/

theorem OMA.solution : OMA.R_oeis_a162180_R1_H1_R1_H1_R1.H1 := by
  intro m a bound start
  obtain ⟨hm, ha, step⟩ := start
  have first : m 1 = 2 := by
    change m (0 + 1) = 2
    rw [(step 0).1, hm, ha]
  omega
