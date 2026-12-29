import OMAStatements.S_oeis_a007051

-- Credit: @oh-meh (original proof).
open OMA.S_oeis_a007051 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007051.main := by
  intro s h1 h n hn
  have ha (k : ℕ) : (a k : ℚ) = (3^k+1)/2 := by
    rw [a,Nat.cast_div (Odd.pow (by decide : Odd 3) : Odd (3^k)).add_one.two_dvd two_ne_zero]
    push_cast
    rfl
  rw [ha]
  induction n, hn using Nat.le_induction with
  | base => norm_num [h1]
  | succ k hk ih =>
    have : (1:ℚ) < 3^k := one_lt_pow₀ (by decide) (by omega)
    rw [h _ (by omega),Nat.add_sub_cancel,ih,pow_succ]
    field_simp (disch := first | positivity | linarith) <;> ring
