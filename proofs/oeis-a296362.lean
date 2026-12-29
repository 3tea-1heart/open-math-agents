import OMAStatements.S_oeis_a296362

-- Credit: @minilozio
open OMA.S_oeis_a296362 PowerSeries Finset

-- B x j is the polynomial binomial (x+j choose j).
private def B (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => B x j * (x+j+1) / (j+1)

private lemma bin (n j : ℕ) : ((n+j).choose j : ℚ) = B n j := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
    rw [B,← ih,Nat.add_succ,eq_div_iff (by positivity)]
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (n+j) j)
    push_cast at h
    exact h.symm.trans (mul_comm _ _)

private def mark (d n : ℕ) : ℚ := if d ∣ n then 1 else 0

-- Sum over divisors of i, keeping the dependence on n only in a polynomial
-- and the divisibility test. The highest binomial factor cancels i+k.
private lemma splitU (i k : ℕ) (hi : 0 < i) : U i k =
    ∑ d ∈ range (i+1), if d ∣ i then
      mark d k * d.totient * B (k/d) (i/d-1) / i else 0 := by
  rw [← sum_filter,Nat.filter_dvd_eq_divisors hi.ne']
  have t : (Nat.gcd i k).divisors = i.divisors.filter (· ∣ k) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,(Nat.gcd_pos_of_pos_left k hi).ne',hi.ne']
  unfold U
  rw [t,div_eq_mul_inv,sum_mul,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : d ∣ k
  · have u := (Nat.mem_divisors.mp hd).1
    have hd' := Nat.pos_of_dvd_of_pos u hi
    obtain ⟨m,rfl⟩ := u
    obtain ⟨l,rfl⟩ := h
    cases m with
    | zero => simp at hi
    | succ m =>
      rw [if_pos (dvd_mul_right _ _),mark,if_pos (dvd_mul_right _ _),← mul_add,
        Nat.mul_div_cancel_left _ hd',Nat.mul_div_cancel_left _ hd',Nat.add_comm _ l,
        bin,B,Nat.succ_sub_one]
      push_cast
      field_simp
      ring
  · simp [mark,h]

private lemma endU (k : ℕ) (h : 0 < k) : U 0 k = 1 := by
  simp only [U,Nat.gcd_zero_left,zero_add,Nat.zero_div,Nat.choose_zero_right,
    Nat.cast_one,mul_one,← Nat.cast_sum,Nat.sum_totient,Nat.cast_zero]
  exact div_self (by positivity)

-- For each divisor class the Newton basis has a geometric generating function.
private noncomputable def S (d j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n then ((n/d+j).choose j : ℚ) else 0

private lemma atS (n d j : ℕ) : coeff n (S d j) = mark d n * B (n/d) j := by
  simp only [S,coeff_mk,mark]
  split
  · rename_i hd
    by_cases h : d = 0
    · simp [h, show B 0 j = 1 by simpa using (bin 0 j).symm]
    rw [bin,Nat.cast_div hd (by positivity),one_mul]
  · exact (zero_mul _).symm

private lemma geomS (d : ℕ) (hd : 0 < d) (j : ℕ) :
    S d j * (1-X^d)^(j+1) = 1 := by
  induction j with
  | zero =>
    rw [pow_one,mul_sub,mul_one]
    ext n
    by_cases h : n < d
    · by_cases e : n = 0
      · simp [S,e,hd.ne']
      · have z : ¬d ∣ n := fun hn => (Nat.le_of_dvd (by omega) hn).not_gt h
        simp [S,coeff_mul_X_pow',coeff_one,not_le.mpr h,z,e]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    simp [coeff_mul_X_pow,S,coeff_one,hd.ne']
  | succ j ih =>
    rw [pow_succ',← mul_assoc]
    refine Eq.trans ?_ ih
    congr 1
    rw [mul_sub,mul_one]
    ext n
    by_cases h : n < d
    · simp [S,coeff_mul_X_pow',not_le.mpr h,Nat.div_eq_of_lt h]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    rw [map_sub,coeff_mul_X_pow]
    simp only [S,coeff_mk,Nat.dvd_add_self_right,Nat.add_div_right _ hd,
      Nat.succ_add,Nat.choose_succ_succ]
    split <;> simp [Nat.add_assoc]

private noncomputable def pieces : ℚ⟦X⟧ :=
  756*S 1 0 + 126*S 1 1 + 2772*S 1 2 + 7623*S 1 3 - 18648*S 1 4
    - 13188*S 1 5 + 18180*S 1 6 + 4032*S 1 7 + 28*S 1 8 + 336*S 3 1
    + 56*S 3 2 + 126*S 2 0 + 63*S 2 1 + 216*S 7 0 + 126*S 4 0
    + 168*S 9 0

set_option maxHeartbeats 3000000 in
private lemma pieces_eq (n : ℕ) (h : 2 ≤ n) :
    126 * a n = coeff n pieces := by
  have p (m : ℕ) : mark 1 m = 1 := by simp [mark]
  have z (m : ℕ) : mark m 0 = 1 := by simp [mark]
  have prune (m k : ℕ) (ht : 0 < m) : mark m (n*k) = mark (m/m.gcd k) n := by
    have hg := Nat.gcd_pos_of_pos_left k ht
    have eq : m/m.gcd k ∣ n ↔ m ∣ n*k := by
      rw [← (Nat.coprime_div_gcd_div_gcd hg).dvd_mul_right (m := n)]
      exact (Nat.mul_dvd_mul_iff_left hg).symm.trans (by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m k),mul_left_comm,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)])
    simp only [mark,eq]
  rw [a,if_neg (by omega)]
  simp only [sum_range_succ,sum_range_zero,Nat.reduceSub,zero_add,endU _ (show 0<n*10 by omega)]
  simp (disch := decide) only [splitU]
  simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd,Nat.reduceDvd,zero_dvd_iff,
    ite_true,ite_false,zero_add,add_zero]
  simp (disch := decide) [pieces,← map_ofNat C,atS,B,p,z,prune,
    show Nat.totient 2 = 1 by decide,
    show Nat.totient 3 = 2 by decide,
    show Nat.totient 4 = 2 by decide,
    show Nat.totient 5 = 4 by decide,
    show Nat.totient 6 = 2 by decide,
    show Nat.totient 7 = 6 by decide,
    show Nat.totient 8 = 4 by decide,
    show Nat.totient 9 = 6 by decide,
    show Nat.totient 10 = 4 by decide]
  ring

private lemma series :
    126 * (X * PowerSeries.mk (fun n => a (n+1))) = pieces - 2772 - 26964*X := by
  ext n
  cases n with
  | zero =>
    simp only [pieces,map_add,map_sub,← map_ofNat C,coeff_C_mul,coeff_C,atS]
    norm_num [B,mark]
  | succ n =>
    have shift (p : ℚ⟦X⟧) : coeff (n+1) (X*p) = coeff n p := by
      simpa only [pow_one] using coeff_X_pow_mul p 1 n
    simp only [← map_ofNat C,coeff_C_mul,map_sub,shift,coeff_mk,coeff_C,coeff_X]
    cases n with
    | zero =>
      simp only [pieces,map_add,map_sub,← map_ofNat C,coeff_C_mul,atS]
      norm_num [a,B,mark]
    | succ n => simpa using pieces_eq (n+2) (by omega)

set_option maxHeartbeats 12000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296362.main := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_
  have h : (126 : ℚ⟦X⟧) ≠ 0 := by
    rw [← map_ofNat C]
    intro he
    have := congrArg (coeff 0) he
    rw [coeff_zero_C,map_zero] at this
    norm_num at this
  apply mul_left_cancel₀ h
  rw [← mul_assoc,series,pieces]
  let b := (1 + (X : ℚ⟦X⟧) + X^2)^3
  let c := 1 + (X : ℚ⟦X⟧)^3 + X^6
  let d := 1 + (X : ℚ⟦X⟧) + X^2 + X^3 + X^4 + X^5 + X^6
  let f := (1 + (X : ℚ⟦X⟧))^2 * (1+X^2)
  have g (m : ℕ) := geomS 1 (by decide) m
  linear_combination
    f*b*c*d * (756*(1-X)^8*g 0 + 126*(1-X)^7*g 1 + 2772*(1-X)^6*g 2
      + 7623*(1-X)^5*g 3 - 18648*(1-X)^4*g 4 - 13188*(1-X)^3*g 5
      + 18180*(1-X)^2*g 6 + 4032*(1-X)*g 7 + 28*g 8)
    + (1-X)^6*f*c*d * (336*(1-X^3)*geomS 3 (by decide) 1 + 56*geomS 3 (by decide) 2)
    + (1-X)^7*(1+X^2)*b*c*d * (126*(1-X^2)*geomS 2 (by decide) 0 + 63*geomS 2 (by decide) 1)
    + (1-X)^8*b*c * (216*f*geomS 7 (by decide) 0 + 126*(1+X)*d*geomS 4 (by decide) 0)
    + 168*(1-X)^8*f*(1+X+X^2)^2*d*geomS 9 (by decide) 0
