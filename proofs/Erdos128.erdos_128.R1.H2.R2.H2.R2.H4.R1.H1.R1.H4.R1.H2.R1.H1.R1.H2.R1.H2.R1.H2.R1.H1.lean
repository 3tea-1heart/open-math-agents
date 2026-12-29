import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Choose the least index where a finite sequence takes its minimum. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r k j hj
  rcases j with _ | _ | j
  · simp
  · have hr : 1 ≤ r := (le_min_iff.mp hj).1
    by_cases hr1 : r = 1
    · subst r
      simp
    · have hr2 : 2 ≤ r := by omega
      have hrZ : (1 : ℤ) ≤ (r : ℤ)-1 := by omega
      simp [min_eq_right hr2, max_eq_left hrZ, Nat.cast_sub hr]
  · have hr : 2 ≤ r := by omega
    have hj0 : j = 0 := by omega
    subst j
    have hdf (x : ℕ) : x.descFactorial 2 = (x-1)*x := by
      rw [show (2 : ℕ) = 1+1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
    simp only [min_eq_right hr, hdf, Nat.sub_self, Nat.descFactorial_zero, mul_one,
      Nat.cast_mul]
    by_cases hk : 1 ≤ k
    · rw [Nat.cast_sub hk]
      push_cast
      ring
    · have hk0 : k = 0 := by omega
      subst k
      norm_num
