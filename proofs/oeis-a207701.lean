import OMAStatements.S_oeis_a207701

open OMA.S_oeis_a207701 Finset PowerSeries
private abbrev Full := Fin 6 → Fin 2
private abbrev Row := Fin 3 → Fin 2

-- The two forbidden horizontal patterns both have zeros at distance two.
-- Thus columns of opposite parity are independent.
private def splitRow : Full ≃ Row × Row where
  toFun f := (![f 0,f 2,f 4],![f 1,f 3,f 5])
  invFun p := ![p.1 0,p.2 0,p.1 1,p.2 1,p.1 2,p.2 2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl

private def cell (x : Full) (j : ℕ) := if h : j < 6 then (x ⟨j,h⟩).val else 0
private def legal (r : Row) := r 1 = 1 ∨ r 0 = 1 ∧ r 2 = 1
private def nextOK (p q r : Row) := ∀ j, p j = q j → q j = r j
private instance (p : Row) : Decidable (legal p) := by unfold legal; infer_instance
private instance (p q r : Row) : Decidable (nextOK p q r) := by unfold nextOK; infer_instance

private lemma horiz : ∀ x : Full, (∀ j < 4,
    (cell x j,cell x (j+1),cell x (j+2)) ≠ (0,0,0) ∧
    (cell x j,cell x (j+1),cell x (j+2)) ≠ (0,1,0)) ↔
    legal (splitRow x).1 ∧ legal (splitRow x).2 := by decide +kernel

private lemma vert (x y z : Full) : (∀ j < 6,
    (cell x j,cell y j,cell z j) ≠ (0,0,1) ∧ (cell x j,cell y j,cell z j) ≠ (1,1,0)) ↔
    nextOK (splitRow x).1 (splitRow y).1 (splitRow z).1 ∧
    nextOK (splitRow x).2 (splitRow y).2 (splitRow z).2 := by
  have b : ∀ i j l : Fin 2, ((i.val,j.val,l.val) ≠ (0,0,1) ∧
      (i.val,j.val,l.val) ≠ (1,1,0)) ↔ (i=j → j=l) := by decide
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_implies, forall_const,
    nextOK,Fin.forall_fin_succ]
  simp (disch := decide) only [cell,dif_pos,b]
  simp [splitRow]
  exact ⟨fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨⟨a,c,e⟩,b,d,f⟩,
    fun ⟨⟨a,c,e⟩,b,d,f⟩ => ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩⟩

private def valid {n : ℕ} (f : Fin n → Row) : Prop :=
  (∀ i, legal (f i)) ∧ ∀ i : Fin (n-2), nextOK (f ⟨i,by omega⟩)
    (f ⟨i.val+1,by omega⟩) (f ⟨i.val+2,by omega⟩)
private instance {n : ℕ} (f : Fin n → Row) : Decidable (valid f) := by unfold valid; infer_instance

private def stripes (n : ℕ) : (Fin n → Full) ≃ (Fin n → Row) × (Fin n → Row) where
  toFun x := (fun i => (splitRow (x i)).1,fun i => (splitRow (x i)).2)
  invFun p i := splitRow.symm (p.1 i,p.2 i)
  left_inv x := by funext i; simp
  right_inv p := by ext i <;> simp

private lemma valid_iff {n : ℕ} (x : Fin n → Full) :
    avoids x ↔ valid (stripes n x).1 ∧ valid (stripes n x).2 := by
  have all (l : ℕ) (P : ℕ → Prop) : (∀ i < l,P i) ↔ ∀ i : Fin l,P i :=
    ⟨fun h i => h i i.isLt,fun h i u => h ⟨i,u⟩⟩
  have g (i : ℕ) (hi : i < n) (j : ℕ) : get x i j = cell (x ⟨i,hi⟩) j := by simp [OMA.S_oeis_a207701.get,cell,hi]
  rw [avoids,decide_eq_true_eq,all n,all (n-2)]
  simp (disch := omega) only [g,show 6-2=4 by rfl,horiz,vert,valid,stripes,Equiv.coe_fn_mk]
  simp only [forall_and]
  tauto

private def H (n : ℕ) : ℤ :=
  ∑ f : Fin n → Row, if valid f then 1 else 0

private lemma square (n : ℕ) : a n = H n ^ 2 := by
  rw [a,card_filter,Nat.cast_sum,← (stripes n).symm.sum_comp,Fintype.sum_prod_type,H,sq,sum_mul]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp [valid_iff,← ite_and,and_comm]

private def pre {n : ℕ} (r : Row) (f : Fin n → Row) : Fin (n+1) → Row := Fin.cons r f

private lemma peel {n : ℕ} (p q r : Row) (f : Fin n → Row) :
    valid (pre p (pre q (pre r f))) ↔ legal p ∧ nextOK p q r ∧ valid (pre q (pre r f)) := by
  unfold valid
  have sp (P : Fin (n+1+1+1-2) → Prop) : (∀ i, P i) ↔ P ⟨0,by omega⟩ ∧ ∀ i : Fin n,P i.succ := Fin.forall_fin_succ
  rw [Fin.forall_fin_succ,sp]
  simp only [pre,Fin.cons_zero,Fin.cons_succ,Fin.val_succ]
  rw [and_and_and_comm,and_assoc]
  rfl

private def Q : ℕ → Row → Row → ℤ
  | 0,p,q => if legal p ∧ legal q then 1 else 0
  | n+1,p,q => ∑ r, if legal p ∧ nextOK p q r then Q n q r else 0

private lemma ways (n : ℕ) (p q : Row) : Q n p q =
    ∑ f : Fin n → Row, if valid (pre p (pre q f)) then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [Q,valid,Fin.forall_fin_succ,pre]
  | succ n ih =>
    rw [Q,← (Fin.consEquiv (fun _ => Row)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ f : Fin n → Row, if valid (pre p (pre q (pre r f))) then 1 else 0
    by_cases h : legal p ∧ nextOK p q r
    · simp only [if_true,ih,peel,h.1,h.2,true_and]
    · simp only [peel,← and_assoc,show (legal p ∧ nextOK p q r) = False from eq_false h,
        false_and,if_false,sum_const_zero]

private lemma total (n : ℕ) : H (n+2) = ∑ p, ∑ q, Q n p q := by
  rw [H,← (Fin.consEquiv (fun _ => Row)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ => Row)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [ways]
  rfl

-- There are only three bits that can still change. A column freezes
-- after two equal bits, and fourth differences of the counts vanish.
set_option maxHeartbeats 1800000 in
private lemma recQ (n : ℕ) : ∀ p q, Q (n+4) p q =
    4*Q (n+3) p q - 6*Q (n+2) p q + 4*Q (n+1) p q - Q n p q := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro p q
    have e (i : ℕ) := Q.eq_2 p q i
    rw [e (n+4),e (n+3),e (n+2),e (n+1),e n]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · exact ih _ _
    · simp

private def P (x : ℤ) := -3+x+15*x^2+2*x^3

set_option maxHeartbeats 1800000 in
private lemma cubic (m : ℕ) : 3*H (m+2) = P ((m:ℤ)+2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 4
    · interval_cases m <;> rw [total] <;> decide +kernel
    obtain ⟨n,rfl⟩ : ∃ n, m=n+4 := ⟨m-4,by omega⟩
    have t : H (n+4+2) =
        4*H (n+3+2)-6*H (n+2+2)+4*H (n+1+2)-H (n+2) := by
      simp only [total,mul_sum,← sum_add_distrib,← sum_sub_distrib,recQ]
    rw [t]
    have a := ih (n+3) (by omega)
    have b := ih (n+2) (by omega)
    have c := ih (n+1) (by omega)
    have d := ih n (by omega)
    unfold P at *
    push_cast at a b c ⊢
    linear_combination 4*a - 6*b + 4*c - d

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207701.main := by
  suffices h : ∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) = (-3+(n:ℚ)+15*(n:ℚ)^2+2*(n:ℚ)^3)^2/9 by
    refine ⟨?_,h⟩
    ring_nf
    ext n
    by_cases h' : n ≤ 7
    · interval_cases n <;>
        simp (disch := decide) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,h] <;> norm_num
    have step (p : ℚ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
      simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
    simp (disch := omega) [step,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
      if_neg,if_pos,h,Nat.cast_sub]
    ring
  intro n hn
  by_cases e : n=1
  · subst n
    norm_num [show a 1 = 25 by decide +kernel]
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  have t := congrArg (Int.cast (R := ℚ)) (cubic m)
  unfold P at t
  rw [square]
  push_cast at t ⊢
  rw [← t]
  ring
