import OMAStatements.S_oeis_a212696

-- Original Lean proof by @JeremyDevs.

open OMA.S_oeis_a212696 Finset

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

private lemma back (a b : ℕ) :
    c a b = ((b:ℚ)+1)*(a+1-b)/((a+1)*(a+2))*c (a+2) (b+1) := by
  rw [both (a+1) b,upper a b]
  push_cast
  field_simp
  ring

private def T (n k : ℕ) : ℚ :=
  ((n:ℚ)+1)/(2*n+1)*c (n+2*k) (n+k)*(-1)^(n+k)*c (2*n+1) (n+k+1)

private def P (m k : ℚ) :=
  (15*m+36)*k^6 + (55*m^2+212*m+192)*k^5 + (50*m^3+165*m^2+16*m-216)*k^4
  - (25*m^4+510*m^3+2488*m^2+4552*m+2820)*k^3
  - (175*m^5+2180*m^4+10339*m^3+23473*m^2+25567*m+10692)*k^2
  - (320*m^6+4593*m^5+26983*m^4+83061*m^3+141239*m^2+125656*m+45612)*k
  - 140*m^7-2256*m^6-15256*m^5-56020*m^4-120360*m^3-150884*m^2-101844*m-28440

-- Use one binomial from the first summand and one from the last
-- as the common factors of a telescoping identity.
private def G (m k : ℕ) : ℚ :=
  -(k:ℚ)*(4+k+m)*P m k*c (m+2*k) (m+k)*c (2*m+7) (m+k+4)*(-1)^(m+k)
    / (2*(m+3)*(5+2*m)*(7+2*m)*(m+k+1)*(m+k+2) : ℚ)

set_option maxHeartbeats 2500000 in
private lemma step (m k : ℕ) :
    36*(1+2*(m:ℚ))*(2+m)*(3+2*m)*(12+5*m)*T m k
      - 4*(3+2*(m:ℚ))*(186+5*(m:ℚ)^3+72*(m:ℚ)^2+223*m)*T (m+1) k
      - (2+(m:ℚ))*(824+115*(m:ℚ)^3+691*(m:ℚ)^2+1340*m)*T (m+2) k
      + 2*(2+(m:ℚ))*(3+m)*(7+2*m)*(7+5*m)*T (m+3) k = G m (k+1) - G m k := by
  unfold T G
  rw [show m+2*(k+1)=m+2*k+2 by omega,← add_assoc m k 1,
    show m+1+2*k=m+2*k+1 by omega,show m+2+2*k=m+2*k+2 by omega,
    show m+3+2*k=m+2*k+3 by omega,show m+1+k=m+k+1 by omega,
    show m+2+k=m+k+2 by omega,show m+3+k=m+k+3 by omega,
    show 2*(m+1)+1=2*m+3 by omega,show 2*(m+2)+1=2*m+5 by omega,
    show 2*(m+3)+1=2*m+7 by omega,
    both (m+2*k+2) (m+k+2),both (m+2*k+1) (m+k+1),both (m+2*k) (m+k),
    both (m+2*k+1) (m+k),show m+2*k+1=k+(m+k)+1 by omega,raise k (m+k),
    show k+(m+k)=m+2*k by omega,lower (2*m+7) (m+k+4),
    back (2*m+1) (m+k+1),back (2*m+3) (m+k+2),back (2*m+5) (m+k+3)]
  simp only [pow_add (-1:ℚ) (m+k)]
  push_cast
  field_simp
  unfold P
  ring

private lemma sumT (n b : ℕ) (h : n < b) :
    a n = ∑ k ∈ range b, T n k := by
  unfold a
  rw [mul_sum,sum_div,← sum_subset (range_mono h) (f:=T n) (by
    intro k _ hk
    simp only [mem_range] at hk
    simp [T,c,Nat.choose_eq_zero_of_lt (show 2*n+1 < n+k+1 by omega)])]
  refine sum_congr rfl fun k hk => ?_
  have w : (-1:ℚ)^(n-k)=(-1)^(n+k) := by
    rw [show n+k=n-k+2*k by simp only [mem_range] at hk; omega,pow_add,pow_mul]
    norm_num
  rw [w,T]
  unfold c
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a212696.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  have h := sum_congr (rfl : range (m+4) = range (m+4)) (fun k _ => step m k)
  rw [sum_range_sub,
    show G m (m+4)=0 by simp [G,c,Nat.choose_eq_zero_of_lt (show 2*m+7 < m+(m+4)+4 by omega)],
    show G m 0=0 by simp [G]] at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  simp only [Nat.reduceSubDiff]
  push_cast
  simp (disch := omega) only [sumT (b:=m+4)]
  linear_combination h
