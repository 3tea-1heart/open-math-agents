import OMAStatements.S_mo_446552

lemma OMA.penalized_le (x y c : ℝ) (hc : 1 ≤ c) : y - c * |x - y| ≤ x := by
  have h := mul_le_mul_of_nonneg_right hc (abs_nonneg (x - y))
  linarith [neg_abs_le (x - y)]

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⟨x, hx⟩, by simp⟩
  · rintro z ⟨y, rfl⟩
    exact OMA.penalized_le x y n (by exact_mod_cast hn)