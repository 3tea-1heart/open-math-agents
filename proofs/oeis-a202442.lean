import OMAStatements.S_oeis_a202442

open OMA.S_oeis_a202442 Finset PowerSeries

private abbrev R := Fin 5 → Fin 2
private abbrev ok (p : R) := ∀ i : Fin 3,
  avoids3 (p ⟨i,by omega⟩) (p ⟨i.val+1,by omega⟩) (p ⟨i.val+2,by omega⟩)
private abbrev fit (p q r : R) := (∀ c,avoids3 (p c) (q c) (r c)) ∧
  ∀ i : Fin 3,avoids3 (p ⟨i,by omega⟩) (q ⟨i.val+1,by omega⟩) (r ⟨i.val+2,by omega⟩)
private instance (a b c) : Decidable (avoids3 a b c) := by unfold avoids3; infer_instance
private abbrev valid (n : ℕ) (x : Fin (n+2) → R) :=
  (∀ i,ok (x i)) ∧ ∀ i : Fin n,
    fit (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ)
private lemma valid_iff (n : ℕ) (x : Fin (n+2) → R) : isValid n x ↔ valid n x := by
  unfold isValid valid fit
  rw [forall_and,forall_comm (α := Fin n) (β := Fin 5)]
  rfl

private def pre {n : ℕ} (r : R) (f : Fin n → R) : Fin (n+1) → R := Fin.cons r f
private lemma peel {n : ℕ} (p q r : R) (x : Fin n → R) :
    valid (n+1) (pre p (pre q (pre r x))) ↔
       (ok p ∧ fit p q r) ∧ valid n (pre q (pre r x)) := by
  unfold valid
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ (n:=n)]
  simp only [Fin.castSucc_zero,Fin.succ_castSucc,pre,Fin.cons_zero,Fin.cons_succ]
  tauto

-- Count extensions of two specified rows.
private def moves (p q : R) := (univ.filter ok).filter (fit p q)
private def Q : ℕ → R → R → ℤ
  | 0,p,q => if ok p ∧ ok q then 1 else 0
  | n+1,p,q => if ok p ∧ ok q then ∑ r ∈ moves p q, Q n q r else 0

private lemma pushQ (n : ℕ) (p q : R) :
    Q (n+1) p q = ∑ r, if ok p ∧ fit p q r then Q n q r else 0 := by
  rw [Q,moves,sum_filter,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun r _ => ?_
  have zero (h : ¬(ok q ∧ ok r)) : Q n q r = 0 := by cases n <;> simp [Q,h]
  by_cases a : ok q ∧ ok r
  · simp only [eq_true a.1, eq_true a.2, and_true, if_true]
    simp only [ite_and]
  simp [zero a]

private lemma ways (n : ℕ) (p q : R) :
    Q n p q = ∑ x : Fin n → R, if valid n (pre p (pre q x)) then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [Q,valid,Fin.forall_fin_succ,pre]
  | succ n ih =>
    rw [pushQ,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R, if valid (n+1) (pre p (pre q (pre r x))) then 1 else 0
    by_cases h : ok p ∧ fit p q r
    · simp only [ih,peel,eq_true h,true_and,if_true]
    simp only [peel,eq_false h,false_and,if_false,sum_const_zero]

private def T (n : ℕ) : ℤ := ∑ p, ∑ q, Q n p q
private lemma total (n : ℕ) (h : n ≠ 0) : (a n : ℤ) = T n := by
  rw [a,if_neg h,Fintype.card_subtype,card_filter,Nat.cast_sum,
    ← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [ways]
  simp only [valid_iff,apply_ite,Nat.cast_one,Nat.cast_zero]
  rfl

-- The seventh-order relation already holds for each pair of initial
-- rows. Adding an earlier row preserves it by linearity.
set_option maxHeartbeats 12000000 in
private lemma recQ (k : ℕ) (p q : R) :
    Q (k+9) p q = 3*Q (k+8) p q - Q (k+7) p q - 5*Q (k+6) p q +
      5*Q (k+5) p q + Q (k+4) p q - 3*Q (k+3) p q + Q (k+2) p q := by
  induction k generalizing p q with
  | zero => revert p q; decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ p q = if ok p ∧ ok q then ∑ r ∈ moves p q, Q i q r else 0 := by rw [Q]
    simp only [Nat.succ_add,step]
    split
    · simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun r _ => ih q r
    simp

private lemma recT (k : ℕ) :
    T (k+9) = 3*T (k+8) - T (k+7) - 5*T (k+6) + 5*T (k+5) + T (k+4) - 3*T (k+3) + T (k+2) := by
  simp only [T,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => recQ k p q

set_option maxHeartbeats 12000000 in
private lemma vals : T 1=224 ∧ T 2=376 ∧ T 3=676 ∧ T 4=1102 ∧ T 5=1722 ∧ T 6=2544 ∧ T 7=3652 ∧ T 8=5054 := by
  decide +kernel

-- Six times the answer, with the two parity cases combined.
private def P (n : ℕ) : ℤ :=
  (n:ℤ)^4+24*(n:ℤ)^3+149*(n:ℤ)^2+495*(n:ℤ)+480-(3*(n:ℤ)+12)*(-1)^n
set_option maxHeartbeats 3000000 in
private lemma closed (n : ℕ) (h : 2 ≤ n) : 6 * T n = P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 8
    · interval_cases n <;> norm_num [vals,P]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    rw [recT]
    have r (i : ℕ) (hi : 2 ≤ i := by decide) (hi' : i ≤ 8 := by decide) :
        6*T (k+i)=P (k+i) := ih _ (by omega) (by omega)
    simp only [P,pow_add,Nat.cast_add] at r ⊢
    linear_combination 3*r 8-r 7-5*r 6+5*r 5+r 4-3*r 3+r 2

set_option maxRecDepth 6144 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202442.main := by
  have t (i : ℕ) (hi : i ≠ 0) : (a i:ℚ) = (T i:ℚ) := by rw [← total _ hi]; simp
  refine ⟨?_,?_,?_⟩
  · ring_nf
    ext n
    by_cases h : n ≤ 8
    · interval_cases n <;> simp [show a 0=0 by rfl,t,vals,
        ← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    simp (disch := omega) [t,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have r := congrArg (Int.cast (R:=ℚ)) (recT k)
    push_cast at r
    linear_combination r
  · intro n hn e
    have r := congrArg (Int.cast (R:=ℚ)) (closed n (by obtain ⟨k,h⟩ := e; omega))
    rw [P,e.neg_one_pow] at r
    rw [t n (by omega)]
    push_cast at r
    linear_combination r/6
  intro n hn e
  have r := congrArg (Int.cast (R:=ℚ)) (closed n hn)
  rw [P,e.neg_one_pow] at r
  rw [t n (by omega)]
  push_cast at r
  linear_combination r/6
