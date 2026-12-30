import OMAStatements.S_oeis_a268542

open OMA.S_oeis_a268542 Finset

private def c (a b : ℕ) : ℚ := a.choose b

-- Shift the upper or lower argument only in directions that
-- keep denominators positive, including outside the support.
private lemma upper (a b : ℕ) :
    c a b = ((a:ℚ)+1-b)/(a+1) * c (a+1) b := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm _ (c _ _)]
  by_cases h : b ≤ a+1
  · simpa only [c,Nat.cast_sub h,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq a b)
  simp [c,Nat.choose_eq_zero_of_lt (show a < b by omega),Nat.choose_eq_zero_of_lt (show a+1 < b by omega)]

private lemma lower (a b : ℕ) :
    c a (b+1) = ((a:ℚ)-b)/(b+1) * c a b := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm _ (c _ _)]
  by_cases h : b ≤ a
  · simpa only [c,Nat.cast_sub h,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq a b)
  simp [c,Nat.choose_eq_zero_of_lt (show a < b+1 by omega),Nat.choose_eq_zero_of_lt (show a < b by omega)]

private lemma both (a b : ℕ) :
    c (a+1) (b+1) = ((a:ℚ)+1)/(b+1)*c a b := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  unfold c
  exact_mod_cast (Nat.add_one_mul_choose_eq a b).symm

private lemma raise (a b : ℕ) :
    c (a+b+1) b = ((a:ℚ)+b+1)/(a+1)*c (a+b) b := by
  rw [upper (a+b) b]
  push_cast
  field_simp
  ring

private def T (n k : ℕ) := c n k * c (n+k) k * c (2*k) n
private def P (m k : ℚ) :=
  (21*m^2+89*m+78)*k^3 + (210*m^3+1310*m^2+2600*m+1608)*k^2
  - (63*m^4+582*m^3+2064*m^2+3213*m+1770)*k + 63*m^4+554*m^3+1775*m^2+2444*m+1212

-- After cancelling three consecutive factors from the certificate,
-- the shifted terms all reduce to multiples of c (m+3) k * c (m+k) k * c (2*k) m.
private def G (m k : ℕ) : ℚ :=
  -2*k*P m k*c (m+3) k*c (m+k) k*c (2*k) (m+2) / ((m+1)*(m+2)*(m+3) : ℚ)

set_option maxHeartbeats 1500000 in
private lemma step (m k : ℕ) :
    -3*(2+3*(m:ℚ))*(4+3*m)*(47+21*m)*T m k
      - (6126+11283*m+6710*m^2+1281*m^3 : ℚ)*T (m+1) k
      - 32*(18+7*(m:ℚ))*(9+3*(m:ℚ)^2+11*m)*T (m+2) k
      + 2*(3+(m:ℚ))^2*(26+21*m)*T (m+3) k = G m (k+1) - G m k := by
  unfold G T
  rw [show 2*(k+1) = 2*k+2 by ring, ← add_assoc m k 1,
    show m+3+k = m+k+3 by omega, show m+2+k = m+k+2 by omega, show m+1+k = m+k+1 by omega,
    upper m k,upper (m+1) k,upper (m+2) k,lower (m+3) k,
    both (2*k+1) (m+1),both (2*k) m,both (m+k) k,
    lower (2*k) (m+2),lower (2*k) (m+1),lower (2*k) m,
    show m+k+3 = m+2+k+1 by omega,raise (m+2) k,
    show m+2+k = m+k+2 by omega,show m+k+2 = m+1+k+1 by omega,raise (m+1) k,
    show m+1+k = m+k+1 by omega,raise m k]
  push_cast
  field_simp
  unfold P
  ring

private lemma sumT (n b : ℕ) (h : n < b) :
    (a n : ℚ) = ∑ k ∈ range b, T n k := by
  unfold a
  push_cast
  apply sum_subset (range_mono h)
  intro k _ hk
  simp only [mem_range] at hk
  simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a268542.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  have h := sum_congr (rfl : range (m+4) = range (m+4)) (fun k _ => step m k)
  rw [sum_range_sub,show G m (m+4)=0 by simp [G,c],
    show G m 0=0 by simp [G]] at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  simp only [Nat.reduceSubDiff]
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp (disch := omega) only [sumT (b:=m+4)]
  linear_combination h
