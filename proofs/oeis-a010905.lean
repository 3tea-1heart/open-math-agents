import OMAStatements.S_oeis_a010905

-- Credit: @ivillar
-- The invariant a(n+1)^2 - 4 a(n) a(n+1) + a(n)^2 = 1 makes the rounding exact.
open OMA.S_oeis_a010905 in
theorem OMA.solution : type_of% @OMA.S_oeis_a010905.main := by
  have step (x y : ℤ) (hx : 4 ≤ x) (h : y^2-4*x*y+x^2=1) :
      ⌊(y:ℚ)^2/x+1/2⌋=4*y-x := by
    qify at hx h
    rw [Int.floor_eq_iff,div_add' _ _ _ (by positivity),le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    push_cast
    constructor <;> linarith
  have key (n : ℕ) : 4≤a n ∧ a n≤a (n+1) ∧ a (n+1)^2-4*a n*a (n+1)+a n^2=1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have e : a (n+1+1)=4*a (n+1)-a n := step _ _ ih.1 ih.2.2
      rw [e]
      exact ⟨by linarith,by linarith,by linear_combination ih.2.2⟩
  rintro (_|_|n) h <;> try omega
  exact step _ _ (key n).1 (key n).2.2
