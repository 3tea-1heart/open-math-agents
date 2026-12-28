import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Use the binomial identity for selecting a marked subset inside a sample. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r k j t hjt
  by_cases hjk : j ≤ k
  · rw [if_pos hjk, ← Nat.descFactorial_mul_descFactorial hjt]
    have hMarked :
        (r - j).choose (k - j) * r.descFactorial j = r.choose k * k.descFactorial j := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      calc
        _ = j.factorial * (r.choose j * (r - j).choose (k - j)) := by ac_rfl
        _ = _ := by rw [← Nat.choose_mul hjk]; ac_rfl
    calc
      _ = ((r - j).choose (k - j) * r.descFactorial j) *
          (r - j).descFactorial (t - j) := by ac_rfl
      _ = _ := by rw [hMarked, Nat.mul_assoc]
  · rw [if_neg hjk, Nat.zero_mul, Nat.descFactorial_of_lt (Nat.lt_of_not_ge hjk),
      Nat.zero_mul, Nat.mul_zero]
