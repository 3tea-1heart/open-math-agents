import OMAStatements.S_oeis_a087214

/-! Multiplying the generating function by its denominator gives a
two-step identity. Subtracting consecutive instances yields the recurrence. -/
open PowerSeries OMA.S_oeis_a087214 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087214.main := by
  have egf : (1 - (1 / 2 : ℚ) • PowerSeries.X ^ 2) * E = PowerSeries.exp ℚ := by
    unfold E
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  have step (m : ℕ) : 2 * a (m + 2) - ((m : ℚ) + 2) * (m + 1) * a m = 2 := by
    have h := congrArg (coeff (m + 2)) egf
    simp [sub_mul, coeff_X_pow_mul', coeff_exp] at h
    unfold a
    rw [Nat.factorial_succ, Nat.factorial_succ] at h ⊢
    push_cast at h ⊢
    field_simp at h
    linarith
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff]
  linear_combination (norm := (push_cast; ring)) step (m+1) - step m
