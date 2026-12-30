import OMAStatements.S_oeis_a198447

open OMA.S_oeis_a198447 PowerSeries Finset
private abbrev R := Fin 2 → Fin 3
private abbrev pre {n : ℕ} (r : R) (x : Fin n → R) : Fin (n+1) → R := Fin.cons r x

-- A missing neighbor at either end contributes zero.
private def d (p : Option R) (r : R) (j : Fin 2) : ℕ :=
  match p with
  | none => 0
  | some q => if q j ≠ r j then 1 else 0
private abbrev fit (p : Option R) (r : R) (s : Option R) :=
  ∀ j, (if r 0 ≠ r 1 then 1 else 0) + d p r j + d s r j = 2

-- Give the first row a possible extra neighbor p. Removing that row
-- then leaves exactly the same problem on the shorter array.
private abbrev V {n : ℕ} (p : Option R) (x : Fin n → R) := ∀ i j,
  (if x i 0 ≠ x i 1 then 1 else 0) + (if i.val = 0 then d p (x i) j else 0) +
    ∑ k : Fin n, (if (k.val + 1 = i.val ∨ i.val + 1 = k.val) ∧ x k j ≠ x i j then 1 else 0) = 2

private lemma spec {n : ℕ} (x : Fin n → R) : Cond x ↔ V none x := by
  have h (r : R) (j : Fin 2) :
      (univ.filter (fun k : Fin 2 => (k.val+1=j.val ∨ j.val+1=k.val) ∧ r k ≠ r j)).card =
      if r 0 ≠ r 1 then 1 else 0 := by revert r j; decide +kernel
  simp only [Cond,neNbrs,V,h,card_filter,d,ite_self,add_zero]

private lemma peel {n : ℕ} (p : Option R) (r s : R) (x : Fin n → R) :
    V p (pre r (pre s x)) ↔ fit p r (some s) ∧ V (some r) (pre s x) := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.sum_univ_succ]
  simp [pre,fit,d,add_assoc,ite_and,eq_comm]

private def t : ℕ → Option R → R → ℕ
  | 0,p,r => if fit p r none then 1 else 0
  | n+1,p,r => ∑ s ∈ univ.filter (fun s => fit p r (some s)), t n (some r) s

private lemma ways (n : ℕ) (p : Option R) (r : R) :
    t n p r = ∑ x : Fin n → R, if V p (pre r x) then 1 else 0 := by
  induction n generalizing p r with
  | zero => simp [t,V,Fin.forall_fin_succ,pre,fit,d]
  | succ n ih =>
    rw [t,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change _ = ∑ x : Fin n → R, if V p (pre r (pre s x)) then 1 else 0
    by_cases h : fit p r (some s)
    · simp only [ih,peel,eq_true h,true_and,if_true]
    simp only [peel,eq_false h,false_and,if_false,sum_const_zero]

set_option maxHeartbeats 5000000 in
private lemma recT (n : ℕ) (p : Option R) (r : R) :
    t (n+6) p r + 25*t (n+2) p r = 10*t (n+4) p r + 16*t n p r := by
  induction n generalizing p r with
  | zero => revert p r; decide +kernel
  | succ n ih =>
    have step (i : ℕ) : t i.succ p r =
        ∑ s ∈ univ.filter (fun s => fit p r (some s)), t i (some r) s := by rw [t]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun s _ => ih _ s

-- At a corner both neighbors must differ. Thus the first row
-- already introduces 0 and 1, settling all subsequent initial labels.
private def start : R := ![0,1]
private lemma first {n : ℕ} (x : Fin (n+2) → R) (v : V none x) :
    RowMajorNew x ↔ x 0 = start := by
  have b : x 0 0 ≠ x 0 1 := by
    have t := v 0 0
    simp only [Fin.sum_univ_succ] at t
    simp [d] at t
    split_ifs at t <;> omega
  have lo : (0:Fin (n+2)).val = 0 := rfl
  constructor
  · intro z
    have a : x 0 0 = 0 := by
      by_contra e
      obtain ⟨i,j,w,_⟩ := z 0 0 0 (by omega)
      omega
    have h : x 0 1 = 1 := by
      by_contra e
      obtain ⟨i,j,w,t⟩ := z 0 1 1 (by omega)
      rw [show i=0 by omega,show j=0 by omega] at t
      omega
    funext j
    fin_cases j
    · exact a
    exact h
  intro z i j u h
  have a : x 0 0 = 0 := by rw [z];rfl
  have c : x 0 1 = 1 := by rw [z];rfl
  have y : i ≠ 0 ∨ j ≠ 0 := by by_contra! w;obtain ⟨rfl,rfl⟩ := w;omega
  by_cases e : u=0
  · exact ⟨0,0,by omega,by omega⟩
  refine ⟨0,1,?_,by omega⟩
  by_contra w
  rw [show i=0 by omega,show j=1 by omega] at h
  omega

private lemma total (n : ℕ) : a (n+1) = t (2*n+1) none start := by
  rw [a,Nat.mul_add,Nat.mul_one,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,sum_eq_single_of_mem start (mem_univ _),ways]
  · refine sum_congr rfl fun x _ => ?_
    let y := pre start x
    change (if Cond y ∧ RowMajorNew y then 1 else 0) = if V none y then 1 else 0
    by_cases h : V none y
    · simp only [spec,eq_true h,eq_true ((first y h).mpr rfl),and_self,if_true]
    simp only [spec,eq_false h,false_and,if_false]
  intro r _ hr
  refine sum_eq_zero fun x _ => ?_
  apply if_neg
  rintro ⟨v,w⟩
  exact hr ((first (pre r x) ((spec _).mp v)).mp w)

private lemma recA (n : ℕ) :
    a (n+4) + 25*a (n+2) = 10*a (n+3) + 16*a (n+1) := by
  rw [total (n+3),total (n+1),total (n+2),total n]
  simp only [Nat.mul_add]
  exact recT (2*n+1) _ _

private lemma a1 : a 1 = 3 := by rw [total 0]; decide +kernel
private lemma a2 : a 2 = 13 := by rw [total 1]; decide +kernel
private lemma a3 : a 3 = 71 := by rw [total 2]; decide +kernel

-- The constant part of the recurrence is fixed by the first three terms.
private lemma affine (n : ℕ) : (a (n+3):ℝ) = 9*a (n+2)-16*a (n+1)+2 := by
  induction n with
  | zero => norm_num [a1,a2,a3]
  | succ n ih =>
    have h := congrArg (Nat.cast (R:=ℝ)) (recA n)
    push_cast at h
    linear_combination h + ih

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a198447.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 3
    · interval_cases n <;> simp [a1,a2,a3,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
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
    rw [affine,ih (k+2) (by omega) (by omega),ih (k+1) (by omega) (by omega)]
    have t (x : ℝ) (h : x^2 = 18*x-64) : x^(k+3) = 18*x^(k+2)-64*x^(k+1) := by
      rw [pow_add x (k+1) 2,h,pow_succ x (k+1)]
      ring
    rw [t (9-Real.sqrt 17) (by linear_combination hs),t (9+Real.sqrt 17) (by linear_combination hs)]
    simp only [pow_add]
    field_simp
    ring
