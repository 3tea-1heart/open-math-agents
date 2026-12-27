import OMAStatements.S_oeis_a007051

/-! The Möbius recurrence becomes linear after clearing its pole at one.
The substitution using powers of three is also used in the original proof. -/
open OMA.S_oeis_a007051

theorem OMA.solution : type_of% @OMA.S_oeis_a007051.main := by
  intro s h₁ h n hn
  rw [a, Nat.cast_div (Odd.pow (by decide : Odd 3) : Odd (3^n)).add_one.two_dvd two_ne_zero]
  push_cast
  induction n, hn using Nat.le_induction with
  | base => norm_num [h₁]
  | succ k hk ih =>
    rw [h _ (by omega), Nat.add_sub_cancel, ih, pow_succ]
    have := one_lt_pow₀ (by decide : (1 : ℚ) < 3) (by omega : k ≠ 0)
    field_simp (disch := linarith)
    ring
