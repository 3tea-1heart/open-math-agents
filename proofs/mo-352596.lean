import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have hx := h (Real.pi / 2)
    rw [show 2 * (Real.pi / 2) = Real.pi by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at hx
    apply mul_eq_zero.mp
    linarith only [hx]
  · rintro (rfl | rfl) x <;> ring
