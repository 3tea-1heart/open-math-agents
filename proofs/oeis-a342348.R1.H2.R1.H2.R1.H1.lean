import OMAReductions.R_oeis_a342348_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a342348_R1_H2_R1_H2_R1.H1 := by
  intro q r hq hr hbig
  have hrle : r ≤ 12313 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> omega
  have hsmall : 12600 * q + r < 10 ^ 100 := by
    calc
      12600 * q + r ≤ 12600 * 10 + 12313 := by omega
      _ < 10 ^ 100 := by norm_num
  omega
