import OMAReductions.R_oeis_a000330_R3_H1_R3_H2_R1_H2_R1

-- Step oeis-a000330.R3.H1.R3.H2.R1.H2.R1.H1, from @William7743's reduction.
-- Credit: @yxchen-leo
-- Source: https://oeis.org/A000330 (conjecture of Altug Alkan)
-- All three signed triples were found by searching the cubic identity
-- F(2x+1) = 24 P(x), F(z) = z^3 - z. Only the triples enter the proof.

theorem OMA.solution : OMA.R_oeis_a000330_R3_H1_R3_H2_R1_H2_R1.H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨-10923722844, -12350296304, 14716592254, by decide +kernel⟩
  · exact ⟨1351433932, 6916189973, -6933347412, by decide +kernel⟩
  · exact ⟨-3089211497, -11119869872, 11198782032, by decide +kernel⟩
