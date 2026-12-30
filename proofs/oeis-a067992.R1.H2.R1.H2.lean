import OMAReductions.R_oeis_a067992_R1_H2_R1

-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a067992_R1_H2_R1.H2 := by
  intro a n ha _ hgreedy _ p x y _ hp _ hy _ _
  by_cases hn : 1 < n
  · have admissibleOne : OMA.S_oeis_a067992.Admissible a 1 1 := by
      intro k hk hklt
      omega
    exact ((hgreedy 1 (by decide) hn).2.2 1 (by decide) ha admissibleOne).elim
  · have hpy : p ≤ p * y := Nat.le_mul_of_pos_right p hy
    refine ⟨1, by decide, by omega, Nat.coprime_one_right _, ?_⟩
    intro k hk hklt
    omega
