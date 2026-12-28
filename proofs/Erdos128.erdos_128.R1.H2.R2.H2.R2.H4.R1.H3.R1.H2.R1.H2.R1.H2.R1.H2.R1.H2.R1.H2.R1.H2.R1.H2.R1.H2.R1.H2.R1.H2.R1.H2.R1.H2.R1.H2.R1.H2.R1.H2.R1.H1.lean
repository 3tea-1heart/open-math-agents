import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Clear the three cut denominators and apply the strict edge budget. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n e C q F hGap hBudget hTotal hLower
  have clearCut (i j : Fin 3) (hij : i ≠ j) :
      C j*n^2 < 50*F i*q i j := by
    have hPos : 0 < 50*F i := Nat.mul_pos (by decide) (hGap i)
    rw [Nat.mul_comm (50*F i)]
    exact (Nat.div_lt_iff_lt_mul hPos).mp (hLower i j hij)
  refine ⟨clearCut, ?_⟩
  have cut01 := Nat.mul_lt_mul_of_pos_right (clearCut 0 1 (by decide)) (hGap 1)
  have cut02 := Nat.mul_lt_mul_of_pos_right (clearCut 0 2 (by decide)) (hGap 1)
  have cut12 := Nat.mul_lt_mul_of_pos_right (clearCut 1 2 (by decide)) (hGap 0)
  have factorPos : 0 < F 0*F 1 := Nat.mul_pos (hGap 0) (hGap 1)
  have combined :
      ((C 1+C 2)*F 1+C 2*F 0)*n^2 < (8*(F 0*F 1))*n^2 := by
    calc
      _ = C 1*n^2*F 1 + C 2*n^2*F 1 + C 2*n^2*F 0 := by ring
      _ < 50*F 0*q 0 1*F 1 + 50*F 0*q 0 2*F 1 + 50*F 1*q 1 2*F 0 :=
        Nat.add_lt_add (Nat.add_lt_add cut01 cut02) cut12
      _ = 2*(25*e*(F 0*F 1)) := by rw [← hTotal]; ring
      _ < 2*(4*n^2*(F 0*F 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hBudget factorPos) (by decide)
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right combined
