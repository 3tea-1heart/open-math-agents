import OMAStatements.S_oeis_a267057

open OMA.S_oeis_a267057 PowerSeries Finset

private theorem outside (n : ℕ) (x : ℤ) (h : n < x ∨ x < -(n:ℤ)) :
    state 97 n x = decide (n%2=1) := by
  induction n generalizing x with
  | zero =>
    simp only [state,decide_eq_decide]
    omega
  | succ n ih =>
    rw [state, step, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h
    · rw [h, show (n+1)%2=1 by omega]; rfl
    · rw [h, show (n+1)%2=0 by omega]; rfl

-- At time four the entire configuration is the original seed four places left.
private theorem slide (n : ℕ) (x : ℤ) : state 97 (n+4) x = state 97 n (x+4) := by
  induction n generalizing x with
  | zero =>
    by_cases h : 4 < x ∨ x < -4
    · rw [outside _ _ (by omega), outside 0 _ (by omega)]
    have hx : -4 ≤ x := by omega
    have hy : x ≤ 4 := by omega
    interval_cases x <;> decide
  | succ n ih =>
    change step 97 (state 97 (n+4)) x = step 97 (state 97 n) (x+4)
    simp only [step, ih, show x-1+4=x+4-1 by omega, show x+1+4=x+4+1 by omega]

private theorem jump (n : ℕ) : a (n+4) =
    (if n%2=1 then 11111111 else 0) + 100000000*a n := by
  unfold a rowDigits
  rw [show 2*(n+4)+1 = 8+(2*n+1) by omega, sum_range_add, mul_sum]
  congr 1
  · have e (i : ℕ) (hi : i ∈ range 8) :
        state 97 (n+4) ((↑(n+4:ℕ):ℤ)-i) = decide (n%2=1) := by
      have := mem_range.mp hi
      rw [slide, outside _ _ (by omega)]
    rw [sum_congr rfl (fun i hi => congrArg (fun b : Bool => b.toNat*10^i) (e i hi))]
    by_cases h : n%2=1
    · rw [decide_eq_true h, if_pos h]; rfl
    · rw [decide_eq_false h, if_neg h]; rfl
  · refine sum_congr rfl fun i _ => ?_
    rw [slide, show (↑(n+4:ℕ):ℤ)-↑(8+i:ℕ)+4=(n:ℤ)-i by omega, pow_add]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267057.main := by
  have recn (n : ℕ) (h : 5 < n) :
      (a n : ℤ) = a (n-2)+100000000*a (n-4)-100000000*a (n-6) := by
    obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
    have t := jump (k+2)
    rw [Nat.add_mod_right, show k+2+4 = k+6 by rfl] at t
    simp only [Nat.reduceSubDiff]
    have := jump k
    omega
  refine ⟨recn,?_⟩
  rw [eq_mul_inv_iff_mul_eq (by simp [map_ofNat]),
    show ((1-X)*(1+X)*(1-100*X)*(1+100*X)*(1+10000*X^2) : ℚ⟦X⟧) =
        1-X^2-100000000*X^4+100000000*X^6 by ring]
  ext n
  simp only [A, mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    ← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one, coeff_C]
  by_cases h : n < 6
  · interval_cases n <;> norm_num [show a 0 = 1 by decide, show a 1 = 0 by decide,
      show a 2 = 10100 by decide, show a 3 = 10011 by decide, jump]
  · simp (disch := omega) only [if_pos,if_neg]
    have e := recn n (by omega)
    qify at e
    linarith
