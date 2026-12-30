import OMAStatements.S_oeis_a278772

open OMA.S_oeis_a278772 Finset PowerSeries
private abbrev Row := Fin 2 × Fin 2
private abbrev State := Row × Fin 4 × Fin 3
private def move (s : State) (c : Row) : State :=
  (c,inc s.2.1 (decide (code c < code s.1)),cmp s.2.2 c.1 c.2)

private def test (s : State) := ok s.1.1 s.1.2 s.2.1 s.2.2

private def ways (s : State) (n : ℕ) :=
  ∑ y : Fin n → Row, if test s (List.ofFn y) then 1 else 0

private lemma step (s : State) (m : ℕ) :
    ways s (m+1) = ∑ c, ways (move s c) m := by
  rw [ways,← (Fin.consEquiv (fun _ => Row)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

-- Newton coefficients in the order (last row, mistake count, comparison).
-- Each step checks Pascal's identity against the four possible new rows.
private def tab : List (List ℕ) := [
  [0,0,2,14,49,98,117,85,37,9,1],[0,0,0,4,49,171,287,273,157,55,11,1],[0,0,6,22,31,21,7,1],
  [0,1,6,12,11,5,1],[0,0,6,22,31,21,7,1],[1,3,3,1],
  [1,2,1],[1,3,3,1],[],
  [],[],[],
  [0,0,3,17,44,65,57,29,8,1],[0,0,0,10,61,141,167,113,45,10,1],[0,1,8,17,15,6,1],
  [0,2,6,7,4,1],[0,1,8,17,15,6,1],[1,2,1],
  [1,1],[1,2,1],[],
  [],[],[],
  [0,1,3,10,34,60,56,29,8,1],[0,0,1,17,61,95,78,36,9,1],[0,2,8,10,5,1],
  [0,1,5,7,4,1],[0,2,8,10,5,1],[1,1],
  [1,1],[1,1],[],
  [],[],[],
  [0,1,5,15,22,16,6,1],[0,0,3,22,49,51,28,8,1],[0,3,6,4,1],
  [0,2,3,1],[0,3,6,4,1],[1],
  [1],[1],[],
  [],[],[]]

private def cf (s : State) (i : ℕ) :=
  (tab.getD (12*code s.1 + 3*s.2.1.val + s.2.2.val) []).getD i 0

private lemma dataOK : ∀ s, cf s 0 = (if test s [] then 1 else 0) ∧ cf s 12 = 0 ∧
    ∀ i < 12, cf s i + cf s (i+1) = ∑ c, cf (move s c) i := by decide +kernel

private lemma closed (s : State) (n : ℕ) :
    ways s n = ∑ i ∈ range 12, cf s i * n.choose i := by
  induction n generalizing s with
  | zero => simp [ways,sum_range_succ,(dataOK s).1]
  | succ n ih =>
    rw [step]
    simp only [ih]
    rw [sum_comm]
    trans ∑ i ∈ range 12, (cf s i + cf s (i+1))*n.choose i
    · refine sum_congr rfl fun i hi => ?_
      rw [(dataOK s).2.2 i (mem_range.mp hi),sum_mul]
    simp only [sum_range_succ,sum_range_zero,Nat.choose_succ_succ',Nat.choose_zero_right,
      Nat.reduceAdd,(dataOK s).2.1]
    ring

private lemma start (n : ℕ) : a n = ways ((0,0),0,0) n := by
  have h (l : List Row) : valid l = test ((0,0),0,0) l := by
    cases l <;> rfl
  rw [a,card_filter,ways]
  exact sum_congr rfl fun x _ => by rw [h]

private noncomputable def B (j : ℕ) := PowerSeries.mk fun n => (n.choose j : ℚ)

private lemma series (j : ℕ) : B j * (1-X)^(j+1) = X^j := by
  induction j with
  | zero =>
    rw [pow_one,mul_sub,mul_one,pow_zero]
    ext n
    cases n <;> simp [B,coeff_one]
  | succ j ih =>
    have q : B (j+1) * (1-X) = B j * X := by
      rw [mul_sub,mul_one]
      ext n
      cases n <;> simp [B,Nat.choose_succ_succ]
    rw [pow_succ',← mul_assoc,q,pow_succ X]
    linear_combination X * ih

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278772.main := by
  let s : State := ((0,0),0,0)
  have expand : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =
      ∑ i ∈ range 11, C (cf s i : ℚ) * B i := by
    ext n
    have q := closed s n
    rw [sum_range_succ,show cf s 11 = 0 by decide,zero_mul,add_zero] at q
    have h : (if n=0 then (0:ℚ) else a n) = (a n:ℚ) := by
      split
      · subst n; rw [show a 0 = 0 by decide]; rfl
      · rfl
    simp only [map_sum,coeff_C_mul,B,coeff_mk,h]
    rw [start]
    change (ways s n : ℚ) = _
    rw [q]
    simp
  suffices h : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * (1-X)^11 =
      X^2*(2-2*X+7*X^2-14*X^3+12*X^4-5*X^5+X^6) by
    refine ⟨h,?_⟩
    intro n hn
    ring_nf at h
    have e := congrArg (coeff n) h
    have t (p : ℚ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
      simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
    simp (disch := omega) [t,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,if_pos,if_neg] at e
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination e
  rw [expand,sum_mul]
  trans ∑ i ∈ range 11, C (cf s i : ℚ) * X^i * (1-X)^(10-i)
  · refine sum_congr rfl fun i hi => ?_
    have q := mem_range.mp hi
    rw [show 11=i+1+(10-i) by omega,pow_add,← mul_assoc,mul_assoc (C _),series]
  norm_num [sum_range_succ,s,cf,tab,code,List.getD]
  ring
