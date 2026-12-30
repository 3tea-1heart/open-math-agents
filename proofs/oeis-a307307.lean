import OMAStatements.S_oeis_a307307

-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
open OMA.S_oeis_a307307 PowerSeries Finset

private abbrev W (n : ℕ) := Fin n → Bool
private def put {n} (b : Bool) (x : W n) : W (n+1) := Fin.cons b x
private abbrev adj (p q : Bool) := ¬ (p=true ∧ q=true)
private abbrev path {n} (x : W (n+1)) := ∀ i : Fin n, adj (x i.castSucc) (x i.succ)
private abbrev legal (l r : Bool) {n} (x : W (n+1)) :=
  adj l (x 0) ∧ path x ∧ adj (x (Fin.last n)) r

private lemma extend {n} (l r b : Bool) (x : W (n+1)) :
    legal l r (put b x) ↔ adj l b ∧ legal b r x := by
  simp only [legal,path,Fin.forall_fin_succ (n:=n),Fin.castSucc_zero,Fin.castSucc_succ,
    put,Fin.cons_zero,Fin.cons_succ,show Fin.last (n+1)=(Fin.last n).succ by rfl,and_assoc]

private lemma cycle {n} (b : Bool) (x : W (n+1)) :
    put b x ∈ V (n+2) ↔ legal b b x := by
  have e (y : W (n+2)) : y ∈ V (n+2) ↔ path y ∧ adj (y (Fin.last _)) (y 0) := by
    rw [V,mem_filter, and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨h,t⟩
      exact ⟨fun i => h _ _ rfl,fun g => t ⟨0,Fin.last _,rfl,rfl,g.2,g.1⟩⟩
    rintro ⟨h,t⟩
    constructor
    · intro i j hij
      let k : Fin (n+1) := ⟨i.val,by omega⟩
      rw [show i=k.castSucc by rfl,show j=k.succ from Fin.ext hij]
      exact h k
    rintro ⟨i,j,hi,hj,a,c⟩
    exact t ⟨by rwa [← show j=Fin.last _ from Fin.ext hj],by rwa [← show i=0 from Fin.ext hi]⟩
  rw [e]
  simp only [legal,path,Fin.forall_fin_succ (n:=n),Fin.castSucc_zero,Fin.castSucc_succ,
    put,Fin.cons_zero,Fin.cons_succ,show Fin.last (n+1)=(Fin.last n).succ by rfl,and_assoc]

private def near {n} (p : W n → Prop) [DecidablePred p] (x : W n) :=
  ∑ y, if p y ∧ hammingDist y x=1 then 1 else 0

-- At distance one either the first bit changed, or the suffix
-- changed at exactly one position.
private lemma peel {n} (p : W (n+1) → Prop) [DecidablePred p] (b : Bool) (x : W n) :
    near p (put b x) = near (fun y => p (put b y)) x + if p (put (!b) x) then 1 else 0 := by
  have hd (c : Bool) (y : W n) : hammingDist (put c y) (put b x) =
      (if c=b then 0 else 1) + hammingDist y x := by
    unfold hammingDist
    rw [card_filter,card_filter,Fin.sum_univ_succ]
    simp [put]
  have s (c : Bool) : (∑ y, if p (put c y) ∧ hammingDist (put c y) (put b x)=1 then 1 else 0) =
      if c=b then near (fun y => p (put b y)) x else if p (put c x) then 1 else 0 := by
    by_cases e : c=b
    · subst c; simp [near,hd]
    rw [if_neg e,sum_eq_single x]
    · simp [hd,e]
    · intro y _ h; simp [hd,e,hammingDist_eq_zero,h]
    simp
  rw [near,← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ y, if p (put true y) ∧ hammingDist (put true y) (put b x)=1 then 1 else 0) +
    (∑ y, if p (put false y) ∧ hammingDist (put false y) (put b x)=1 then 1 else 0) = _
  rw [s,s]
  cases b <;> simp [add_comm]

-- For a legal word a bit can be flipped precisely when both neighbors are zero.
private def bit (l r : Bool) := if l=false ∧ r=false then 1 else 0
private lemma flipOK : ∀ l b r : Bool, adj l b → adj b r →
    ((adj l (!b) ∧ adj (!b) r) ↔ (l=false ∧ r=false)) := by decide

private lemma first {n} (b : Bool) (x : W (n+1)) (h : legal b b x) :
    deg (n+2) (put b x) = near (legal b b) x + bit (x (Fin.last n)) (x 0) := by
  have d : deg (n+2) (put b x) = near (· ∈ V (n+2)) (put b x) := by
    rw [deg,card_filter]
    simp only [near,ite_and]
    conv_rhs => rw [← sum_filter]
    simp
  rw [d,peel]
  have f : legal (!b) (!b) x ↔ (x (Fin.last n)=false ∧ x 0=false) := by
    rw [← flipOK _ b _ h.2.2 h.1]
    unfold legal at h ⊢
    tauto
  simp only [near,cycle,f,bit]

private lemma mid {n} (l b r : Bool) (x : W (n+1)) (h : legal l r (put b x)) :
    near (legal l r) (put b x) = near (legal b r) x + bit l (x 0) := by
  rw [extend] at h
  rw [peel]
  have f : legal l r (put (!b) x) ↔ (l=false ∧ x 0=false) := by
    rw [← flipOK _ b _ h.1 h.2.1,extend]
    unfold legal at h ⊢
    tauto
  simp only [near,f,extend,eq_true h.1,true_and,bit]

-- Keep the first two bits and the two most recent bits, together with
-- the number of flippable positions already counted. Close the cycle at zero.
private def Q : ℕ → Bool → Bool → Bool → Bool → ℕ → ℤ
  | 0,u,v,l,b,m =>
    if adj l b ∧ adj b u then ((m+bit l u+bit b v : ℕ):ℤ)^3 else 0
  | n+1,u,v,l,b,m =>
    if adj l b then ∑ c, Q n u v b c (m+bit l c) else 0

private lemma ways (n : ℕ) (u v l b : Bool) (m : ℕ) :
    Q n u v l b m = ∑ t : W n, if legal l u (put b t) then
      ((m + near (legal l u) (put b t) + bit (put b t (Fin.last n)) v : ℕ):ℤ)^3 else 0 := by
  induction n generalizing l b m with
  | zero =>
    have f : ∀ (l b u : Bool) (t : W 0), legal l u (put b t) →
        near (legal l u) (put b t) = bit l u := by decide +kernel
    have e (t : W 0) : legal l u (put b t) ↔ adj l b ∧ adj b u := by
      simp [legal,path,put]
    rw [Q,Fintype.sum_unique]
    by_cases h : adj l b ∧ adj b u
    · have g (t : W 0) := f l b u t ((e t).mpr h)
      simp only [e,g,if_pos h]
      rfl
    simp only [e,if_neg h]
  | succ n ih =>
    rw [Q,← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type,ite_sum_zero]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,ite_sum_zero]
    refine sum_congr rfl fun t _ => ?_
    let x := put c t
    change _ = if legal l u (put b x) then
      ((m+near (legal l u) (put b x)+bit (put b x (Fin.last n).succ) v : ℕ):ℤ)^3 else 0
    by_cases h : legal l u (put b x)
    · have g := (extend _ _ _ _).mp h
      rw [if_pos h,if_pos g.1,if_pos g.2,mid _ _ _ _ h]
      simp [x,put,add_left_comm,add_comm,add_assoc]
    rw [if_neg h,← ite_and,if_neg (show ¬(adj l b ∧ legal b u (put c t)) from mt (extend _ _ _ _).mpr h)]

private lemma total (n : ℕ) : (a (n+2) : ℤ) = ∑ u, ∑ v, Q n u v u v 0 := by
  rw [a,V,sum_filter,Nat.cast_sum,← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [ways]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : legal u u (put v t)
  · rw [if_pos h]
    have g := (cycle _ _).mpr h
    rw [V,mem_filter] at g
    erw [if_pos g.2]
    change ((deg _ (put u (put v t)) ^ 3:ℕ):ℤ) = _
    simp [first _ _ h]
    rfl
  rw [if_neg h]
  have g := mt (cycle u (put v t)).mp h
  rw [V,mem_filter] at g
  erw [if_neg (mt (fun e => And.intro (mem_univ _) e) g),Nat.cast_zero]

-- Fourth differences in the running count vanish because the
-- terminal weight is cubic.
private lemma cubic (n : ℕ) (u v l b : Bool) (m : ℕ) :
    Q n u v l b (m+4) = 4*Q n u v l b (m+3) - 6*Q n u v l b (m+2) +
      4*Q n u v l b (m+1) - Q n u v l b m := by
  induction n generalizing l b m with
  | zero =>
    simp only [Q]
    split
    · push_cast
      ring
    · norm_num
  | succ n ih =>
    simp only [Q]
    split
    · simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [Nat.add_right_comm m 4,Nat.add_right_comm m 3,Nat.add_right_comm m 2,Nat.add_right_comm m 1]
      exact ih _ _ _
    ring

private def R (k : ℕ) (u v l b : Bool) (m : ℕ) : ℤ :=
  let f (i : ℕ) := Q (k+i) u v l b m
  f 10 - (4*f 9 - 2*f 8 - 8*f 7 + 5*f 6 + 8*f 5 - 2*f 4 - 4*f 3 - f 2)

set_option maxHeartbeats 10000000 in
private lemma small : ∀ u v l b, ∀ m < 4, R 0 u v l b m = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
private lemma recQ (k : ℕ) (u v l b : Bool) (m : ℕ) : R k u v l b m = 0 := by
  induction k generalizing l b m with
  | zero =>
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases h : m < 4
      · exact small _ _ _ _ _ h
      obtain ⟨i,rfl⟩ : ∃ i,m=i+4 := ⟨m-4,by omega⟩
      have g : R 0 u v l b (i+4) = 4*R 0 u v l b (i+3) - 6*R 0 u v l b (i+2) +
          4*R 0 u v l b (i+1) - R 0 u v l b i := by
        simp only [R,fun n => cubic n u v l b i]
        ring
      rw [g]
      simp (disch := omega) [ih]
  | succ k ih =>
    have e (j : ℕ) : Q j.succ u v l b m =
        if adj l b then ∑ c, Q j u v b c (m + bit l c) else 0 := by rw [Q]
    simp only [R,Nat.succ_add,e]
    split
    · simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_eq_zero fun c _ => ih b c _
    ring

private lemma recA (k : ℕ) : (a (k+12):ℤ) = 4*a (k+11)-2*a (k+10)-8*a (k+9)+
    5*a (k+8)+8*a (k+7)-2*a (k+6)-4*a (k+5)-a (k+4) := by
  rw [total (k+10),total (k+9),total (k+8),total (k+7),total (k+6),
    total (k+5),total (k+4),total (k+3),total (k+2)]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sub_eq_zero.mp (recQ k u v u v 0)

private lemma vals : a 0=0 ∧ a 1=0 ∧ a 2=10 ∧ a 3=30 ∧ a 4=112 ∧ a 5=300 ∧
    a 6=840 ∧ a 7=2044 ∧ a 8=4864 ∧ a 9=10944 ∧ a 10=23960 ∧ a 11=50908 := by
  have z : (a 0:ℤ)=0 ∧ (a 1:ℤ)=0 ∧ (a 2:ℤ)=10 ∧ (a 3:ℤ)=30 ∧ (a 4:ℤ)=112 ∧
      (a 5:ℤ)=300 ∧ (a 6:ℤ)=840 ∧ (a 7:ℤ)=2044 ∧ (a 8:ℤ)=4864 ∧ (a 9:ℤ)=10944 ∧
      (a 10:ℤ)=23960 ∧ (a 11:ℤ)=50908 := by
    rw [total 0,total 1,total 2,total 3,total 4,total 5,total 6,total 7,total 8,total 9]
    decide +kernel
  exact_mod_cast z

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307307.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n < 12
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+12 := ⟨n-12,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Int.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+12 := ⟨n-12,by omega⟩
  simpa [Nat.add_sub_assoc] using recA k
