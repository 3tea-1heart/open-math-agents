import OMAStatements.S_oeis_a205220

open OMA.S_oeis_a205220 PowerSeries Finset
private abbrev R := Fin 3 → Fin 2
private def B (p q : R) (i j : Fin 3) :=
  (if p i = q j then 1 else 0) + (if p j = q i then 1 else 0)
private abbrev ok (p q : R) := B p q 0 1 ≠ B p q 1 2
private abbrev fit (p q r : R) :=
  B p q 0 1 ≠ B q r 0 1 ∧ B p q 1 2 ≠ B q r 1 2

private abbrev valid (n : ℕ) (x : Fin (n+2) → R) :=
  (∀ i : Fin (n+1), ok (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin n, fit (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ)

private lemma spec (n : ℕ) (x : Fin (n+2) → R) : Cond x ↔ valid n x := by
  constructor
  · rintro ⟨h,v⟩
    refine ⟨fun i => ?_,fun i => ⟨?_,?_⟩⟩
    · exact h i.castSucc i.succ 0 1 2 rfl rfl rfl
    · exact v i.castSucc.castSucc i.castSucc.succ i.succ.succ 0 1 rfl rfl rfl
    exact v i.castSucc.castSucc i.castSucc.succ i.succ.succ 1 2 rfl rfl rfl
  rintro ⟨h,v⟩
  constructor
  · intro i j a b c e f g
    let k : Fin (n+1) := ⟨i,by omega⟩
    rw [show a=0 by omega,show b=1 by omega,show c=2 by omega,show j=k.succ from Fin.ext e]
    exact h k
  intro i j l a b e f g
  let k : Fin n := ⟨i,by omega⟩
  have l' : l = k.succ.succ := Fin.ext (by simp [k];omega)
  rw [show j=k.castSucc.succ from Fin.ext e,l']
  rcases show a=0 ∧ b=1 ∨ a=1 ∧ b=2 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (v k).1
  exact (v k).2

-- It suffices to remember two rows. Check the first pair
-- and its overlap with the next one, then drop the first row.
private abbrev pre {n : ℕ} (r : R) (x : Fin n → R) : Fin (n+1) → R := Fin.cons r x
private lemma peel {n : ℕ} (p q r : R) (x : Fin n → R) :
    valid (n+1) (pre p (pre q (pre r x))) ↔
      (ok p q ∧ fit p q r) ∧ valid n (pre q (pre r x)) := by
  unfold valid
  simp only [Fin.forall_fin_succ,Fin.castSucc_zero,Fin.castSucc_succ,pre,Fin.cons_zero,Fin.cons_succ]
  tauto

private abbrev moves (p q : R) := univ.filter fun r => ok p q ∧ fit p q r
private def t : ℕ → R → R → ℕ
  | 0,p,q => if ok p q then 1 else 0
  | n+1,p,q => ∑ r ∈ moves p q, t n q r

private lemma ways (n : ℕ) (p q : R) :
    t n p q = ∑ x : Fin n → R, if valid n (pre p (pre q x)) then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [t,valid,Fin.forall_fin_succ,pre]
  | succ n ih =>
    rw [t,moves,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R, if valid (n+1) (pre p (pre q (pre r x))) then 1 else 0
    by_cases h : ok p q ∧ fit p q r
    · simp only [ih,peel,eq_true h,true_and,if_true]
    simp only [peel,eq_false h,false_and,if_false,sum_const_zero]

private lemma first {n : ℕ} (x : Fin (n+2) → R) : RowMajorNew x ↔ x 0 0 = 0 := by
  have z : (0 : Fin (n+2)).val = 0 := rfl
  constructor
  · intro h
    by_contra e
    obtain ⟨i,j,w,_⟩ := h 0 0 0 (by omega)
    omega
  intro h i j u g
  have w : i ≠ 0 ∨ j ≠ 0 := by by_contra! a; obtain ⟨rfl,rfl⟩ := a;omega
  exact ⟨0,0,by omega,by omega⟩

private def T (n : ℕ) := ∑ p ∈ univ.filter (fun p : R => p 0 = 0), ∑ q, t n p q
private lemma total (n : ℕ) : a (n+1) = T n := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,ite_sum_zero]
  refine sum_congr rfl fun q _ => ?_
  rw [ways,ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  let y := pre p (pre q x)
  change (if Cond y ∧ RowMajorNew y then 1 else 0) = _
  have w : Cond y ∧ RowMajorNew y ↔ p 0 = 0 ∧ valid n y := by rw [spec,first,and_comm];rfl
  simp only [w,ite_and]
  rfl

-- The recurrence holds separately for every initial pair.
set_option maxHeartbeats 5000000 in
private lemma recT (n : ℕ) (p q : R) :
    t (n+2) p q = t (n+1) p q + 4*t n p q := by
  induction n generalizing p q with
  | zero => revert p q; decide +kernel
  | succ n ih =>
    have step (i : ℕ) : t i.succ p q = ∑ r ∈ moves p q, t i q r := by rw [t]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun r _ => ih q r

private lemma recN (n : ℕ) :
    T (n+2) = T (n+1) + 4*T n := by
  simp only [T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => recT n p q

private lemma a1 : a 1 = 20 := by rw [total 0]; decide +kernel
private lemma a2 : a 2 = 52 := by rw [total 1]; decide +kernel
private lemma recA (n : ℕ) : a (n+3) = a (n+2) + 4*a (n+1) := by
  rw [total (n+2),total (n+1), total n,recN]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205220.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 2
    · interval_cases n <;> simp [a1,a2,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow']
      norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n hn
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hp : 0 < Real.sqrt 17 := by positivity
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  norm_num
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · interval_cases n <;> norm_num [a1,a2] <;> field_simp <;> ring_nf
      simp only [show Real.sqrt 17 ^ 3 = Real.sqrt 17 * 17 by rw [pow_succ',hs]]
      ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    rw [recA,Nat.cast_add,Nat.cast_mul,ih (k+2) (by omega) (by omega),ih (k+1) (by omega) (by omega)]
    have t (x : ℝ) (h : x^2 = 2*x+16) : x^(k+3) = 2*x^(k+2)+16*x^(k+1) := by
      rw [pow_add x (k+1) 2,h,pow_succ x (k+1)]
      ring
    rw [t (1-Real.sqrt 17) (by linear_combination hs),t (1+Real.sqrt 17) (by linear_combination hs)]
    simp only [pow_add,Nat.cast_ofNat]
    field_simp
    ring
