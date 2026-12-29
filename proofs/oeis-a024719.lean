import OMAStatements.S_oeis_a024719

-- Credit: @rtflynn (original proof).
open OMA.S_oeis_a024719 in
theorem OMA.solution : type_of% @OMA.S_oeis_a024719.main := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a,Finset.sum_range_succ]
  simp (disch := omega) only [Nat.cast_choose]
  simp only [show ∀ m : ℕ, 3*m-m=2*m by omega]
  simp [mul_add,Nat.factorial_succ]
  field_simp
  ring
