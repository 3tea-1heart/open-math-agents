import OMAStatements.S_oeis_a212346

open OMA.S_oeis_a212346 Finset PowerSeries

private abbrev P (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Word (n : ℕ) := Fin n → Fin 4
private def invs {n} (p : P n) (j : Fin n) := univ.filter fun i => i < j ∧ p j < p i

-- In a 132-avoider, the larger predecessors of each entry form
-- an initial interval. Its length is the code for this entry.
private lemma prefixInv {n} (p : P n) (h : Avoids132 p) (i j : Fin n) (e : i < j) :
    p j < p i ↔ i.val < #(invs p j) := by
  have neq (k : Fin n) (g : k < j) := p.injective.ne g.ne
  constructor
  · intro t
    rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,← Fin.card_Iic]
    apply card_le_card
    intro k hk
    have c := mem_Iic.mp hk
    have a := lt_of_le_of_lt c e
    refine mem_filter.mpr ⟨mem_univ _,a,?_⟩
    rcases c.eq_or_lt with rfl|s
    · exact t
    exact lt_of_not_ge fun l => h k i j s e ⟨lt_of_le_of_ne l (neq k a),t⟩
  contrapose!
  intro t
  rw [← Fin.card_Iio]
  apply card_le_card
  intro k hk
  obtain ⟨_,a,b⟩ := mem_filter.mp hk
  apply mem_Iio.mpr
  by_contra! u
  rcases u.eq_or_lt with rfl|s
  · exact not_lt_of_ge t b
  exact h i k j s a ⟨lt_of_le_of_ne t (neq i e),b⟩

private abbrev valid {n} (x : Word n) := ∀ j, (x j).val ≤ j.val ∧
  ∀ i, i < j → (x j).val ≤ i.val → x j ≤ x i

private abbrev fits {n} (p : P n) (x : Word n) :=
  ∀ i j, i < j → (p j < p i ↔ i.val < (x j).val)

-- Rank the indices in the order specified by the code. The condition
-- on pairs of codes is exactly what rules out a cyclic comparison.
private lemma realize {n} (x : Word n) (h : valid x) : ∃ p : P n, fits p x := by
  let r (i j : Fin n) := i < j ∧ (x j).val ≤ i.val ∨ j < i ∧ j.val < (x i).val
  have cmp (i j : Fin n) : j ≤ i ∨ i.val < (x j).val ∨ x j ≤ x i := by
    by_cases e : i < j
    · exact Or.inr (or_iff_not_imp_left.mpr fun t => (h j).2 i e (le_of_not_gt t))
    exact Or.inl (le_of_not_gt e)
  have tr (i j k : Fin n) : r i j → r j k → r i k := by
    by_cases z : i=k
    · subst k; unfold r; omega
    have := cmp i j
    have a := cmp j i
    have b := cmp j k
    have c := cmp k j
    have d := cmp k i
    have e := cmp i k
    unfold r
    omega
  let s (i : Fin n) := univ.filter fun j => r j i
  have mem (i j : Fin n) : j ∈ s i ↔ r j i := by simp [s]
  have ir (i) : ¬ r i i := by simp [r]
  have lt (i : Fin n) : #(s i) < n := by
    have b : s i ⊂ univ := ⟨subset_univ _,fun e => ir i ((mem _ _).mp (e (mem_univ _)))⟩
    simpa using card_lt_card b
  let f (i : Fin n) : Fin n := ⟨#(s i),lt i⟩
  have inc {i j : Fin n} (e : r i j) : f i < f j := by
    refine card_lt_card ⟨fun k hk => (mem _ _).mpr (tr k i j ((mem _ _).mp hk) e),?_⟩
    exact fun t => ir i ((mem _ _).mp (t ((mem _ _).mpr e)))
  have inj : Function.Injective f := by
    intro i j e
    by_contra z
    have a : r i j ∨ r j i := by unfold r; omega
    exact a.elim (fun t => (inc t).ne e) fun t => (inc t).ne e.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j e
  change f j < f i ↔ _
  exact ⟨fun a => lt_of_not_ge fun t => (inc (Or.inl ⟨e,t⟩)).not_ge a.le,
    fun t => inc (Or.inr ⟨e,t⟩)⟩

private lemma uniq {n} (p q : P n) (x : Word n) (hp : fits p x) (hq : fits q x) : p=q := by
  have rank (f : P n) (i) : (f i).val = #(univ.filter fun j => f j < f i) := by
    rw [← Fin.card_Iio]
    exact card_bij' (fun j _ => f.symm j) (fun j _ => f j) (by simp) (by simp) (by simp) (by simp)
  ext i
  rw [rank,rank]
  congr 1
  refine filter_congr fun j _ => ?_
  rcases lt_trichotomy i j with e|rfl|e
  · rw [hp _ _ e,hq _ _ e]
  · simp
  rw [← not_le,←not_le,le_iff_lt_or_eq,le_iff_lt_or_eq (a:=q i),
    hp _ _ e,hq _ _ e,p.injective.eq_iff,q.injective.eq_iff]

private lemma words (n : ℕ) :
    A212346 n = #(univ.filter fun x : Word n => valid x) := by
  classical
  have hb (p : P n) : mmp0400 p = 0 ↔ ∀ j, #(invs p j) < 4 := by simp [mmp0400,invs]
  unfold A212346 Q132_0400
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,eq_comm (a := (0:ℕ))]
  rw [← sum_filter]
  simp only [filter_filter,sum_const,smul_eq_mul,mul_one,hb]
  let S := univ.filter fun p : P n => Avoids132 p ∧ ∀ j, #(invs p j) < 4
  let code (p : P n) (h : p ∈ S) : Word n := fun j => ⟨#(invs p j),(mem_filter.mp h).2.2 j⟩
  have fit (p : P n) (h : p ∈ S) : fits p (code p h) :=
    prefixInv p (mem_filter.mp h).2.1
  apply card_bij code
  · intro p h
    refine mem_filter.mpr ⟨mem_univ _,fun j => ⟨?_,?_⟩⟩
    · change #(invs p j) ≤ j.val
      rw [← Fin.card_Iio]
      exact card_le_card fun i hi => mem_Iio.mpr (mem_filter.mp hi).2.1
    intro i e u
    have a : p i < p j := lt_of_le_of_ne (not_lt.mp (mt (fit p h i j e).mp (not_lt.mpr u)))
      (p.injective.ne e.ne)
    by_contra! z
    let k : Fin n := ⟨(code p h i).val,by omega⟩
    have g : k < i := by change (code p h i).val < i.val;omega
    have b := (fit p h k j (g.trans e)).mpr (show k.val < _ from z)
    exact (lt_irrefl k.val) ((fit p h k i g).mp (a.trans b))
  · intro p hp q hq e
    exact uniq p q _ (fit p hp) (e.symm ▸ fit q hq)
  intro x hx
  have hv := (mem_filter.mp hx).2
  obtain ⟨p,hp⟩ := realize x hv
  have c (j) : #(invs p j) = (x j).val := by
    let k : Fin n := ⟨(x j).val,lt_of_le_of_lt (hv j).1 j.isLt⟩
    change _ = k.val
    rw [← Fin.card_Iio]
    congr 1
    ext i
    simp only [invs,mem_filter,mem_univ,true_and,mem_Iio]
    constructor
    · exact fun ⟨e,t⟩ => (hp _ _ e).mp t
    intro e
    have g : i < j := lt_of_lt_of_le e (show k ≤ j from (hv j).1)
    exact ⟨g,(hp _ _ g).mpr e⟩
  have w : p ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_,fun j => by rw [c];exact (x j).isLt⟩
    rintro i j k e f ⟨a,b⟩
    exact (hp i k (e.trans f)).mpr (lt_trans e ((hp j k f).mp b)) |>.not_ge a.le
  exact ⟨p,w,funext fun j => Fin.ext (c j)⟩

-- Process codes from left to right. The mask records which initial
-- segment lengths are still possible. Once three entries have been read,
-- no new length can enter the mask.
private abbrev M := Fin 4 → Bool
private def updateM (k : ℕ) (m : M) (u : Fin 4) : M :=
  fun v => decide (k < v.val ∨ m v ∧ v ≤ u)

private abbrev ok {n} (k : ℕ) (m : M) (x : Word n) := ∀ j,
  (x j).val ≤ k+j.val ∧ ((x j).val ≤ k → m (x j) = true) ∧
  ∀ i, i < j → (x j).val ≤ k+i.val → x j ≤ x i

private lemma lead {n} (k : ℕ) (m : M) (u : Fin 4) (x : Word n) :
    ok k m (Fin.cons u x) ↔ (u.val ≤ k ∧ m u) ∧ ok (min 3 (k+1)) (updateM k m u) x := by
  simp only [ok,Fin.forall_fin_succ (n:=n),Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,Fin.val_succ,Nat.add_zero,show ∀ j : Fin n, (0 : Fin (n+1)) < j.succ by intro j;exact Nat.zero_lt_succ _,
    Fin.succ_lt_succ_iff,
    Fin.not_lt_zero,IsEmpty.forall_iff,true_implies,updateM,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b,_⟩,g⟩
    refine ⟨⟨a,b a⟩,fun j => ?_⟩
    obtain ⟨d,e,f,l⟩ := g j
    refine ⟨by omega,fun _ => ?_,fun i t h => l i t (by omega)⟩
    by_cases z : k < (x j).val
    · exact Or.inl z
    exact Or.inr ⟨e (by omega),f (by omega)⟩
  rintro ⟨⟨a,b⟩,g⟩
  refine ⟨⟨a,fun _ => b,by simp⟩,fun j => ?_⟩
  obtain ⟨d,e,f⟩ := g j
  have r (l : (x j).val ≤ k) := (e (by omega)).resolve_left (not_lt.mpr l)
  exact ⟨by omega,fun l => (r l).1,fun l => (r l).2,fun i h t => f i h (by omega)⟩

private def Q : ℕ → ℕ → M → ℕ
  | 0,_,_ => 1
  | n+1,k,m => ∑ u : Fin 4, if u.val ≤ k ∧ m u then Q n (min 3 (k+1)) (updateM k m u) else 0

private lemma tally (n k : ℕ) (m : M) : Q n k m = ∑ x : Word n, if ok k m x then 1 else 0 := by
  induction n generalizing k m with
  | zero => simp [Q,ok]
  | succ n ih =>
    rw [Q,← (Fin.consEquiv (fun _ => Fin 4)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [ih,ite_sum_zero]
    refine sum_congr rfl fun x _ => ?_
    rw [← ite_and]
    exact if_congr (lead k m u x).symm rfl rfl

private lemma total (n : ℕ) : A212346 n = Q n 0 (fun _ => true) := by
  rw [words,card_filter,tally]
  refine sum_congr rfl fun x _ => ?_
  simp [valid,ok]

private def R (n k : ℕ) (m : M) : ℤ := (Q (n+4) k m : ℤ) -
  (4*Q (n+3) k m - 6*Q (n+2) k m + 4*Q (n+1) k m - Q n k m)

private lemma stepR (n k : ℕ) (h : ∀ m : M, m 0 = true → R n (min 3 (k+1)) m = 0) :
    ∀ m : M, m 0 = true → R (n+1) k m = 0 := by
  intro m hm
  have e (j : ℕ) : Q j.succ k m =
      ∑ u : Fin 4, if u.val ≤ k ∧ m u then Q j (min 3 (k+1)) (updateM k m u) else 0 := by rw [Q]
  simp only [R,Nat.succ_add,e,Nat.cast_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_eq_zero fun u _ => ?_
  split
  · exact h _ (by simp [updateM,hm])
  simp

private lemma recA (n : ℕ) : (A212346 (n+7) : ℤ) = 4*A212346 (n+6) - 6*A212346 (n+5) +
    4*A212346 (n+4) - A212346 (n+3) := by
  have t (i : ℕ) : ∀ m : M, m 0 = true → R i 3 m = 0 := by
    induction i with
    | zero => decide +kernel
    | succ j ih => exact stepR j 3 ih
  simp only [total]
  exact sub_eq_zero.mp (stepR (n+2) 0 (stepR (n+1) 1 (stepR n 2 (t n))) _ rfl)

private lemma vals : A212346 0=1 ∧ A212346 1=1 ∧ A212346 2=2 ∧ A212346 3=5 ∧
    A212346 4=14 ∧ A212346 5=28 ∧ A212346 6=48 := by
  simp only [total]
  decide +kernel

private lemma closed (n : ℕ) (hn : 3 ≤ n) :
    6*(A212346 n:ℤ) = (n+3)*((n:ℤ)^2-4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 6
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
    have g (j : ℕ) (e : 3 ≤ j) (l : j < 7) := ih (k+j) (by omega) (by omega)
    rw [recA]
    push_cast at g ⊢
    linear_combination 4*g 6 (by decide) (by decide) - 6*g 5 (by decide) (by decide) +
      4*g 4 (by decide) (by decide) - g 3 (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212346.main := by
  refine ⟨fun n h => ?_,fun n h => ?_,?_⟩
  · have e : 6*A212346 n = (n+3)*(n^2-4) := by
      have q : 4 ≤ n^2 := by nlinarith
      zify [q]
      exact closed n h
    omega
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
    simpa [Nat.add_sub_assoc] using recA k
  let A := gfA212346
  rw [show (X-1)^4*A = X^4*A-C 4*(X^3*A)+C 6*(X^2*A)-C 4*(X^1*A)+A by
    simp only [map_ofNat]; ring]
  ext n
  simp only [A,gfA212346,map_add,map_sub,← map_ofNat C,coeff_X_pow_mul',coeff_C_mul,
    coeff_X_pow,coeff_X,coeff_one,coeff_mk]
  by_cases h : n ≤ 6
  · interval_cases n <;> norm_num [vals]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  simp (disch := omega) [Nat.add_sub_assoc]
  linear_combination recA k
