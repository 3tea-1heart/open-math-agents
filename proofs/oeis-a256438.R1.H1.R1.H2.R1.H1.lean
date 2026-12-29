import OMAReductions.R_oeis_a256438_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a256438_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a256438_R1_H1_R1_H2_R1.H1
  intro n h1 h2 h3 h4
  obtain ⟨r, rfl⟩ := h4
  have hr : r ≤ 15 := by nlinarith
  rw [Nat.odd_iff] at h3
  interval_cases r <;> first | omega | decide +kernel
