import OMAStatements.S_oeis_a183909

open OMA.S_oeis_a183909 Finset PowerSeries

private abbrev R := Fin 7
private def cap (v : R) := if v = 0 then 3 else 2
private abbrev Pat := (v : R) → Fin (cap v+1)

-- Choose the other two positions in order. The second choice
-- excludes both the original position and the first choice.
private abbrev valid (f : R → ℕ) := ∀ v, 0 < f v → ∃ a : R,
  1 + (if a=v then 1 else 0) ≤ f a ∧
  1 + (if v-a=v then 1 else 0) + (if v-a=a then 1 else 0) ≤ f (v-a)

private noncomputable def cnt {N : ℕ} (s : Fin N → R) :=
  Multiset.toFinsupp (Multiset.map s univ.val)

private theorem model {N : ℕ} (s : Fin N → R) :
    Good s ↔ Monotone s ∧ valid (cnt s) := by
  let S (v : R) := univ.filter fun j => s j = v
  have num (v : R) : cnt s v = #(S v) := by
    rw [cnt,Multiset.toFinsupp_apply,Multiset.count_map,← filter_val,card_val]
    simp [S,eq_comm]
  have erase (U : Finset (Fin N)) (i : Fin N) :
      #U = #(U.erase i) + (if i ∈ U then 1 else 0) := by
    split_ifs with h
    · exact (card_erase_add_one h).symm
    · rw [erase_eq_of_notMem h,add_zero]
  have one (i : Fin N) (a : R) :
      1 + (if a=s i then 1 else 0) ≤ cnt s a ↔ ∃ j,j≠i ∧ s j=a := by
    rw [num,erase _ i]
    simp [S,eq_comm,nonempty_def]
  have two (i j : Fin N) (h : j ≠ i) (b : R) :
      1 + (if b=s i then 1 else 0) + (if b=s j then 1 else 0) ≤ cnt s b ↔
        ∃ k,k≠i ∧ j≠k ∧ s k=b := by
    rw [num,erase _ i,erase _ j]
    have q : 0 < #(((S b).erase i).erase j) ↔ ∃ k,k≠i ∧ j≠k ∧ s k=b := by
      simp [card_pos,nonempty_def,S,eq_comm,and_left_comm]
    rw [← q]
    simp only [show j ∈ (S b).erase i ↔ b=s j by simp [S,h]; exact eq_comm,
      show i ∈ S b ↔ b=s i by simp [S,eq_comm]]
    omega
  refine and_congr Iff.rfl ⟨fun H v hv => ?_,fun H i => ?_⟩
  · rw [num,card_pos] at hv
    obtain ⟨i,hi⟩ := hv
    obtain rfl : s i = v := (mem_filter.mp hi).2
    obtain ⟨j,k,u,w,t,e⟩ := H i
    have r : s i - s j = s k := sub_eq_of_eq_add' (Fin.ext e)
    refine ⟨s j,(one i _).mpr ⟨j,u,rfl⟩,?_⟩
    rw [two i j u]
    exact ⟨k,w,t,r.symm⟩
  · obtain ⟨a,b,d⟩ := H (s i) (by rw [num,card_pos]; exact ⟨i,by simp [S]⟩)
    obtain ⟨j,u,rfl⟩ := (one i a).mp b
    obtain ⟨l,w,t,e⟩ := (two i j u _).mp d
    refine ⟨j,l,u,w,t,?_⟩
    exact congrArg Fin.val (show s i = s j + s l by rw [e]; abel)

private def pack (f : R →₀ ℕ) : Pat := fun v =>
  ⟨min (f v) (cap v),by omega⟩

private abbrev accept (p : Pat) := valid (fun v => (p v).val)

private theorem capped (f : R →₀ ℕ) : accept (pack f) ↔ valid f := by
  unfold accept valid pack
  apply forall_congr'
  intro v
  have q : 0 < cap v := by unfold cap; split <;> decide
  simp only [lt_min_iff,q,and_true]
  apply imp_congr_right
  intro _
  apply exists_congr
  intro a
  have h : v-a=v → a=0 := sub_eq_self.mp
  have h₁ : 1 + (if a=v then 1 else 0) ≤ cap a := by unfold cap; split_ifs <;> omega
  have h₂ : 1 + (if v-a=v then 1 else 0) + (if v-a=a then 1 else 0) ≤ cap (v-a) := by
    unfold cap
    split_ifs <;> grind
  simp only [le_min_iff,h₁,h₂,and_true]

private noncomputable def part (v : R) (j : ℕ) : ℤ⟦X⟧ :=
  mk fun r => if min r (cap v) = j then 1 else 0

private noncomputable def G : ℤ⟦X⟧ :=
  ∑ p ∈ univ.filter accept, ∏ v : R, part v (p v).val

private theorem count (N : ℕ) : coeff N G =
    ((univ.filter fun s : Fin N → R => Good s).card : ℤ) := by
  let A := (univ : Finset R).finsuppAntidiag N
  have card : #(univ.filter fun s : Fin N → R => Good s) =
      #(A.filter fun f : R →₀ ℕ => valid f) := by
    apply card_bij (fun s _ => cnt s)
    · intro s hs
      have h := Multiset.toFinsupp_sum_eq (Multiset.map s univ.val)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      refine mem_filter.mpr ⟨mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩,
        ((model s).mp (mem_filter.mp hs).2).2⟩
      simpa [cnt] using h
    · intro s hs t ht e
      have h := Multiset.toFinsupp.injective e
      rw [Fin.univ_val_map,Fin.univ_val_map,Multiset.coe_eq_coe] at h
      exact List.ofFn_injective (h.eq_of_sortedLE
        ((model s).mp (mem_filter.mp hs).2).1.sortedLE_ofFn
        ((model t).mp (mem_filter.mp ht).2).1.sortedLE_ofFn)
    · intro f hf
      obtain ⟨h,u⟩ := mem_filter.mp hf
      let l := f.toMultiset.sort (· ≤ ·)
      have hl : l.length = N := by
        unfold l
        rw [Multiset.length_sort,Finsupp.card_toMultiset,
          Finsupp.sum_fintype _ _ (by simp)]
        exact (mem_finsuppAntidiag.mp h).1
      let s : Fin N → R := fun i => l.get (Fin.cast hl.symm i)
      have e : List.ofFn s = l := by rw [List.ofFn_congr hl.symm s]; exact List.ofFn_get l
      have g : cnt s = f := by
        rw [cnt,Fin.univ_val_map,e]
        simp [l]
      refine ⟨s,mem_filter.mpr ⟨mem_univ _,(model s).mpr ⟨?_,by rwa [g]⟩⟩,g⟩
      rw [← List.sortedLE_ofFn_iff,e,List.sortedLE_iff_pairwise]
      exact Multiset.pairwise_sort _ _
  rw [card,G,map_sum,card_filter,Nat.cast_sum]
  simp_rw [coeff_prod]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  have test (p : Pat) : (∏ v : R, coeff (f v) (part v (p v).val)) =
      if pack f = p then 1 else 0 := by
    simp only [part,coeff_mk,prod_boole,mem_univ,true_implies]
    congr 1
    exact propext ⟨fun h => funext fun i => Fin.ext (h i),fun h => by subst p; intro i; rfl⟩
  simp_rw [test]
  simp [capped]

private abbrev Pair := ℕ × ℕ
private def key (p : Pat) : Pair :=
  (∑ v, (p v).val, ∑ v, if (p v).val < cap v then 1 else 0)

private noncomputable def term (q : Pair) : ℤ⟦X⟧ := X^q.1*(1-X)^q.2

private theorem clear : G * (1-X)^7 = ∑ p ∈ univ.filter accept, term (key p) := by
  have prod : ((1-X)^7 : ℤ⟦X⟧) = ∏ _ : R, (1-X) := by simp [R]
  rw [G,prod,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  unfold term key
  simp only [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  have h : (p v).val ≤ cap v := Nat.lt_succ_iff.mp (p v).isLt
  generalize (p v).val = j at *
  rw [mul_sub,mul_one]
  by_cases hp : j < cap v
  · rw [if_pos hp,pow_one,mul_sub,mul_one,← pow_succ]
    ext n
    cases n <;> simp only [map_sub,coeff_zero_mul_X,coeff_succ_mul_X,part,coeff_mk,coeff_X_pow] <;>
      split_ifs <;> first | contradiction | omega
  rw [if_neg hp,pow_zero,mul_one]
  all_goals
    ext n
    cases n <;> simp only [map_sub,coeff_zero_mul_X,coeff_succ_mul_X,part,coeff_mk,coeff_X_pow] <;>
      split_ifs <;> omega

-- Enumerate the capped vectors by mixed-radix digits. Group terms
-- with the same exponents before doing arithmetic in the series ring.
private def vec (t : ℕ) : Pat := fun v =>
  ⟨t / (if v=0 then 1 else 4*3^(v.val-1)) % (cap v+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem bij : Function.Bijective (fun t : Fin 2916 => vec t) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by norm_num [Pat,R,Fintype.card_pi,Fin.prod_univ_succ,cap]⟩
  intro t u h
  have e (v : R) := congrArg Fin.val (congrFun h v)
  apply Fin.ext
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  have h3 := e 3
  have h4 := e 4
  have h5 := e 5
  have h6 := e 6
  norm_num [vec,cap,Fin.ext_iff] at h0 h1 h2 h3 h4 h5 h6
  omega

private abbrev Table := List (Pair × ℕ)
private def bump (p : Pair) : Table → Table
  | [] => [(p,1)]
  | (q,n)::l => if p=q then (q,n+1)::l else (q,n)::bump p l
private def hist : ℕ → Table
  | 0 => []
  | n+1 => if accept (vec n) then bump (key (vec n)) (hist n) else hist n

private noncomputable def valueOf (l : Table) : ℤ⟦X⟧ :=
  (l.map (fun t => (t.2:ℤ⟦X⟧) * term t.1)).sum

private theorem eval (m : ℕ) : valueOf (hist m) =
    ∑ j ∈ range m, if accept (vec j) then term (key (vec j)) else 0 := by
  have add (p : Pair) (l : Table) : valueOf (bump p l) = valueOf l + term p := by
    induction l with
    | nil => simp [valueOf,bump]
    | cons t l ih =>
      obtain ⟨q,k⟩ := t
      simp only [bump]
      split_ifs with h
      · subst q; simp [valueOf,add_mul]; ring
      · simp only [valueOf,List.map_cons,List.sum_cons] at *
        rw [ih,add_assoc]
  induction m with
  | zero => simp [hist,valueOf]
  | succ n ih => rw [hist,sum_range_succ]; split_ifs <;> simp [add,ih]

set_option maxRecDepth 20000 in
private theorem table : hist 2916 =
    [((0,7),1),((3,6),1),((5,5),9),((6,5),54),((7,4),63),
     ((7,5),150),((8,4),168),((9,3),65),((6,6),48),((7,6),54),
     ((8,5),159),((9,4),206),((10,3),120),((6,4),2),((8,3),15),
     ((11,2),27),((5,6),6),((5,7),6),((6,7),7),((7,7),7),
     ((8,6),42),((9,5),105),((10,4),140),((11,3),105),((12,2),42),
     ((10,2),6),((13,1),7),((8,7),1),((9,6),7),((10,5),21),
     ((11,4),35),((12,3),35),((13,2),21),((14,1),7),((12,1),1),
     ((15,0),1)] := by decide +kernel

set_option maxHeartbeats 600000 in
private theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 7 : PowerSeries ℤ) =
      X * (1 - 6 * X + 36 * X ^ 2 - 32 * X ^ 3 - 20 * X ^ 4 + 3 * X ^ 5 + 40 * X ^ 6
        - 16 * X ^ 7 - 9 * X ^ 8 + 4 * X ^ 9) := by
  have e : G = 1 + X^2 * PowerSeries.mk (fun n => (a n : ℤ)) := by
    ext n
    rw [count,map_add,coeff_X_pow_mul',coeff_one]
    rcases n with _|_|n
    · norm_num; decide
    · norm_num; decide
    · rw [if_neg (by omega),if_pos (by omega),coeff_mk,show n+1+1-2=n by omega,zero_add]
      rfl
  have h := clear
  rw [sum_filter,← Equiv.sum_comp (Equiv.ofBijective _ bij)] at h
  change G * (1-X)^7 = ∑ i : Fin 2916, if accept (vec i) then term (key (vec i)) else 0 at h
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if accept (vec j) then term (key (vec j)) else 0),← eval,table,e] at h
  simp only [valueOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term] at h
  push_cast at h
  apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a183909.main := by
  refine ⟨gf,fun n hn => ?_⟩
  have h := congrArg (coeff n) gf
  rw [show ((1-X)^7 : ℤ⟦X⟧) = 1-7*X^1+21*X^2-35*X^3+35*X^4-21*X^5+7*X^6-X^7 by ring] at h
  obtain ⟨r,rfl⟩ : ∃ r,n=r+1 := ⟨n-1,by omega⟩
  simp (disch := omega) only [mul_add,mul_sub,mul_one,← mul_assoc,← map_ofNat (C : ℤ →+* _),
    map_add,map_sub,coeff_mul_X_pow',coeff_mul_C,coeff_mk,coeff_X,coeff_succ_mul_X,if_pos,if_neg] at h
  linarith
