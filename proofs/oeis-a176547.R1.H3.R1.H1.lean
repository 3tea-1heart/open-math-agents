import OMAReductions.R_oeis_a176547_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a176547_R1_H3_R1.H1 := by
  intro p h1 h2 _ _ hsq
  exfalso
  obtain ⟨s, hs⟩ := hsq
  rcases Nat.lt_or_ge s 12429 with h | h
  · have : s * s ≤ 12428 * 12428 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : 12429 * 12429 ≤ s * s := Nat.mul_le_mul h h
    omega
