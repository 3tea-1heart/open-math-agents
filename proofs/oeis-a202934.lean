import OMAStatements.S_oeis_a202934

open OMA.S_oeis_a202934 PowerSeries Finset

-- A first bit of one forces the next four bits to be ones.
-- This propagates all the way to the end of the line.
private theorem lead (a : Bool) (l : List Bool) :
    windowsOK (a::l) = true ↔ windowsOK l = true ∧
      (4 ≤ l.length → a = true → ∀ b ∈ l,b = true) := by
  have t : ∀ a b c d e, win a b c d ≤ win b c d e ↔
      (a=true → b=true ∧ c=true ∧ d=true ∧ e=true) := by decide
  induction l generalizing a with
  | nil => simp [windowsOK]
  | cons b l ih =>
    have h := ih b
    rcases l with _|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩
    · simp [windowsOK]
    · simp [windowsOK]
    · simp [windowsOK]
    rw [windowsOK,Bool.and_eq_true,decide_eq_true_eq,t]
    simp only [h]
    cases l <;> simp only [List.length_cons,List.length_nil,List.forall_mem_cons] <;> grind

private abbrev Col (k : ℕ) := Fin (k+4) → Bool
private abbrev ok {k : ℕ} (b : Col k) := windowsOK (List.ofFn b) = true
private abbrev le {k : ℕ} (x y : Col k) := ∀ i,x i = true → y i = true
private def S (k : ℕ) := univ.filter (@ok k)
private def lo {k : ℕ} (b : Col k) := #((S k).filter fun x => le x b)
private def hi {k : ℕ} (b : Col k) := #((S k).filter fun x => le b x)
private def F (k m : ℕ) := ∑ b ∈ S k, lo b * (hi b + m)^4

-- If b is the second column, the first may be any valid column
-- below it, and the last four are independently chosen above it.
private theorem array (k : ℕ) : a (k+1) = F k 0 := by
  let e : Col k × Col k × (Fin 4 → Col k) ≃ (Fin (k+4) → Fin 6 → Bool) :=
    { toFun := fun p i => Fin.cons (p.2.1 i) (Fin.cons (p.1 i) fun j => p.2.2 j i)
      invFun := fun x => (fun i => x i 1,fun i => x i 0,fun j i => x i j.succ.succ)
      left_inv := by intro p; simp
      right_inv := by intro x; funext i j; fin_cases j <;> rfl }
  have row : ∀ a b : Bool,∀ u : Fin 4 → Bool,
      windowsOK (List.ofFn (Fin.cons a (Fin.cons b u))) = true ↔
        (a=true → b=true) ∧ ∀ j,b=true → u j=true := by decide +kernel
  have spec (b x : Col k) (u : Fin 4 → Col k) :
      good (e (b,x,u)) = true ↔ ok b ∧ (ok x ∧ le x b) ∧ ∀ j,ok (u j) ∧ le b (u j) := by
    have cols : (∀ j,windowsOK (List.ofFn fun i => (e (b,x,u)) i j) = true) ↔
        ok x ∧ ok b ∧ ∀ j,ok (u j) := by
      rw [Fin.forall_fin_succ]
      apply and_congr Iff.rfl
      rw [Fin.forall_fin_succ]
      rfl
    rw [good,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,cols]
    change (∀ i,windowsOK (List.ofFn (Fin.cons (x i) (Fin.cons (b i) fun j => u j i))) = true) ∧ _ ↔ _
    simp only [row,forall_and,le]
    grind
  change #(univ.filter fun x : Fin (k+4) → Fin 6 → Bool => good x = true) = _
  rw [card_filter,← e.sum_comp,Fintype.sum_prod_type,F,S,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_prod_type,spec,add_zero]
  have w : (∑ u : Fin 4 → Col k, if ∀ j,ok (u j) ∧ le b (u j) then 1 else 0 : ℕ) = (hi b)^4 := by
    have c : #(Fintype.piFinset fun _ : Fin 4 => (S k).filter fun y => le b y) = (hi b)^4 := by
      simp [Fintype.card_piFinset,hi]
    rw [← card_filter,← c]
    congr 1
    ext f
    simp [Fintype.mem_piFinset,S]
  by_cases h : ok b
  · rw [if_pos h,lo,S,filter_filter,card_filter,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases r : ok x ∧ le x b
    · simp only [and_iff_right h,and_iff_right r,if_pos r,one_mul]; exact w
    · rw [if_neg r,zero_mul]
      exact sum_eq_zero fun _ _ => if_neg fun h => r h.2.1
  · rw [if_neg h]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun p => h p.1

private def ones (k : ℕ) : Col k := fun _ => true
private def pad {k : ℕ} (b : Bool) (x : Col k) : Col (k+1) := Fin.cons b x

private theorem put {k : ℕ} (b : Bool) (x : Col k) :
    ok (pad b x) ↔ ok x ∧ (b=true → x=ones k) := by
  unfold ok pad
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,lead,List.length_ofFn]
  refine and_congr Iff.rfl ⟨fun h hb => funext fun i => ?_,?_⟩
  · exact h (by omega) hb _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h _ hb a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    rw [h hb]; rfl

private theorem full (k : ℕ) : ok (ones k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : pad true (ones k) = ones (k+1) := by
      funext i
      cases i using Fin.cases <;> simp [pad,ones]
    rw [← e,put]
    exact ⟨ih,fun _ => rfl⟩

-- The ordered set of columns grows by adjoining just one new maximum.
private theorem extend (k : ℕ) (f : Col (k+1) → ℕ) :
    ∑ x ∈ S (k+1), f x = f (ones (k+1)) + ∑ x ∈ S k, f (pad false x) := by
  have e : pad true (ones k) = ones (k+1) := by
    funext i
    cases i using Fin.cases <;> simp [pad,ones]
  rw [S,sum_filter,← (Fin.consEquiv fun _ => Bool).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ x : Col k, if ok (pad true x) then f (pad true x) else 0) +
    (∑ x : Col k, if ok (pad false x) then f (pad false x) else 0) = _
  simp only [put,S,sum_filter,true_implies,Bool.false_eq_true,false_implies,and_true]
  congr 1
  rw [sum_eq_single (ones k)]
  · rw [if_pos ⟨full k,rfl⟩,e]
  · intro x _ h; simp [h]
  · simp

private theorem next (k m : ℕ) :
    F (k+1) m = (k+17)*(1+m)^4 + F k (m+1) := by
  have card (n : ℕ) : #(S n) = n+16 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      have := extend n (fun _ => 1)
      simp [ih] at this
      omega
  have cmp (x y : Col k) : le (pad false x) (pad false y) ↔ le x y := by
    unfold le
    rw [Fin.forall_fin_succ]
    simp [pad]
  have lower (x : Col k) : lo (pad false x) = lo x := by
    have h : ¬le (ones (k+1)) (pad false x) := fun h => Bool.false_ne_true (h 0 rfl)
    rw [lo,card_filter,extend,lo,card_filter]
    simp [h,cmp]
  have upper (x : Col k) : hi (pad false x) = 1 + hi x := by
    have h : le (pad false x) (ones (k+1)) := fun _ _ => rfl
    rw [hi,card_filter,extend,hi,card_filter,if_pos h]
    simp only [cmp]
  have hi1 : hi (ones (k+1)) = 1 := by
    have e (x : Col (k+1)) : le (ones (k+1)) x ↔ x=ones (k+1) := by
      simp [le,ones,funext_iff]
    rw [hi,card_filter]
    simp only [e]
    rw [sum_ite_eq']
    exact if_pos (mem_filter.mpr ⟨mem_univ _,full _⟩)
  have lo1 : lo (ones (k+1)) = k+17 := by
    have h (x : Col (k+1)) : le x (ones (k+1)) := fun _ _ => rfl
    rw [lo,filter_true_of_mem (fun x _ => h x),card]
  rw [F,extend,hi1,lo1,F]
  congr 1
  exact sum_congr rfl fun x _ => by rw [lower,upper,show 1+hi x+m=hi x+(m+1) by omega]

private theorem start (m : ℕ) :
    F 0 m = 81*m^4 + 1024*m^3 + 7776*m^2 + 40000*m + 104976 := by
  have h₀ : ∑ b ∈ S 0, lo b = 81 := by decide +kernel
  have h₁ : ∑ b ∈ S 0, lo b * hi b = 256 := by decide +kernel
  have h₂ : ∑ b ∈ S 0, lo b * hi b ^ 2 = 1296 := by decide +kernel
  have h₃ : ∑ b ∈ S 0, lo b * hi b ^ 3 = 10000 := by decide +kernel
  have h₄ : ∑ b ∈ S 0, lo b * hi b ^ 4 = 104976 := by decide +kernel
  have e (b : Col 0) : lo b * (hi b + m)^4 = m^4*lo b + 4*m^3*(lo b*hi b) +
      6*m^2*(lo b*hi b^2) + 4*m*(lo b*hi b^3) + lo b*hi b^4 := by ring
  simp only [F,e,sum_add_distrib,← mul_sum,h₀,h₁,h₂,h₃,h₄]
  ring

private def P (r : ℤ) :=
  2*r^6+204*r^5+5365*r^4+61780*r^3+466563*r^2+2399966*r+6298560

private theorem closed (k : ℕ) : 60*(a (k+1):ℤ) = P k := by
  have h (n m : ℕ) :
      60*(F n m:ℤ) = P (n+m) - (n+m+17:ℤ)*(12*m^5+30*m^4+20*m^3-2*m) +
        (10*m^6+30*m^5+25*m^4-5*m^2:ℤ) := by
    induction n generalizing m with
    | zero => rw [start]; push_cast; unfold P; ring
    | succ n ih =>
      rw [next]
      push_cast
      have e := ih (m+1)
      push_cast at e
      linear_combination (norm := (unfold P; ring)) e
  rw [array]
  simpa using h k 0

theorem OMA.solution : type_of% @OMA.S_oeis_a202934.main := by
  have recn (n : ℕ) (hn : 7 < n) :
      (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp only [Nat.reduceSubDiff]
    have e (i : ℕ) : 60*(a (k+i+1):ℤ) = P (k+i:ℤ) := by simpa using closed (k+i)
    unfold P at e
    apply mul_left_cancel₀ (show (60:ℤ) ≠ 0 by decide)
    linear_combination (norm := (push_cast; ring)) e 7 - 7*e 6 + 21*e 5 - 35*e 4 +
      35*e 3 - 21*e 2 + 7*e 1 - e 0
  refine ⟨?_,recn⟩
  rw [show ((1-X)^7 : ℤ⟦X⟧) = 1-7*X^1+21*X^2-35*X^3+35*X^4-21*X^5+7*X^6-X^7 by ring]
  have small (i : ℕ) (h : 0 < i) (hi : i < 8) : a i = [0, 104976, 153874, 225858, 330853, 481798, 695114, 991196][i]?.getD 0 := by
    have q := closed (i-1)
    rw [Nat.sub_add_cancel h] at q
    unfold P at q
    generalize a i = z at *
    interval_cases i <;> norm_num at q ⊢ <;> omega
  rw [show (X*(104976 - 580958*X + 1353236*X^2 - 1692959*X^3 + 1197415*X^4 -
        453495*X^5 + 71809*X^6) : ℤ⟦X⟧) = 104976*X^1 - 580958*X^2 + 1353236*X^3 -
      1692959*X^4 + 1197415*X^5 - 453495*X^6 + 71809*X^7 by ring]
  ext n
  simp only [mul_add,mul_sub,mul_one,← mul_assoc,map_add,map_sub,← map_ofNat (C : ℤ →+* _),
    coeff_mul_X_pow',coeff_mul_C,coeff_mk,coeff_C]
  by_cases hn : n < 8
  · interval_cases n <;> simp (disch := decide) [small]
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recn n (by omega)]
