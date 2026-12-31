import OMAStatements.S_oeis_a232868

open OMA.S_oeis_a232868 PowerSeries Finset
private abbrev Z := GaussianInt

-- The distance is Manhattan distance plus the number of quarter
-- turns needed to face all the directions used by a shortest walk.
private def d (z : Z) : ℤ :=
  (if z.re < 0 then -z.re else z.re) + (if z.im < 0 then -z.im else z.im) +
    (if z.im < 0 then 3 else if z.re < 0 then 2 else if 0 < z.im then 1 else 0)

private def children (x : Z) := [x,x+1,iu*x]
private lemma reach (n : ℕ) (z : Z) : z ∈ Lst n ↔ d z ≤ n := by
  induction n generalizing z with
  | zero =>
    simp only [Lst,List.mem_singleton,Nat.cast_zero]
    constructor
    · rintro rfl
      simp [d]
    intro h
    unfold d at h
    have e : z.re = 0 ∧ z.im = 0 := by split_ifs at h <;> omega
    exact Zsqrtd.ext e.1 e.2
  | succ n ih =>
    rw [Lst,step,List.mem_eraseDups,List.mem_flatMap]
    simp only [ih,List.mem_cons,List.not_mem_nil,or_false,Nat.cast_succ]
    constructor
    · rintro ⟨x,h,rfl|rfl|rfl⟩
      · omega
      · simp [d] at h ⊢
        split_ifs at * <;> omega
      simp [d,iu] at h ⊢
      split_ifs at * <;> omega
    intro h
    by_cases a : d z ≤ n
    · exact ⟨z,a,.inl rfl⟩
    by_cases b : 0 < z.re
    · refine ⟨z-1,?_,.inr (.inl (by ring))⟩
      simp [d] at a h ⊢
      split_ifs at * <;> omega
    refine ⟨⟨z.im,-z.re⟩,?_,.inr (.inr (by ext <;> simp [iu]))⟩
    simp [d] at a h ⊢
    split_ifs at * <;> omega

private lemma nodup (l : List Z) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
    exact ⟨by simp,nodup _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma unique (n : ℕ) : (Lst n).Nodup := by
  cases n with
  | zero => simp [Lst]
  | succ n => exact nodup _
private lemma keepFour (v l : List Z) (x y a b c e : Z)
    (hx : x ∈ v) (hy : y ∈ v) (ha : a ∉ v) (hb : b ∉ v) (hc : c ∉ v) (he : e ∉ v)
    (d1 : b ≠ a) (d2 : c ≠ a) (d3 : e ≠ a) (d4 : c ≠ b) (d5 : e ≠ b) (d6 : e ≠ c) :
    ∃ u, ((x::a::b::y::c::e::l).removeAll v).eraseDups = a::b::c::e::u := by
  simp [List.removeAll,List.eraseDups_cons,
    hx,hy,ha,hb,hc,he,d1,d2,d3,d4,d5,d6]

-- Once the preceding part of the list has been expanded, the
-- children of its first two new vertices supply four new vertices.
private lemma advance (n : ℕ) (l : List Z)
    (h : Lst (n+2) = Lst (n+1) ++ ⟨n+2,0⟩ :: ⟨0,n+1⟩ :: l) :
    ∃ u, Lst (n+3) = Lst (n+2) ++ ⟨n+3,0⟩ :: ⟨0,n+2⟩ ::
      ⟨1,n+1⟩ :: ⟨-(n:ℤ)-1,0⟩ :: u := by
  let prev := (Lst (n+1)).flatMap children
  have m (x : Z) : x ∈ prev ↔ d x ≤ (n:ℤ)+2 := by
    rw [← List.mem_eraseDups]
    change x ∈ Lst (n+2) ↔ _
    rw [reach]
    push_cast
    rfl
  change ∃ u, ((Lst (n+2)).flatMap children).eraseDups = _
  simp only [h,List.flatMap_append,List.eraseDups_append]
  change ∃ u, prev.eraseDups ++ _ = _
  rw [show prev.eraseDups = Lst (n+1) ++ ⟨n+2,0⟩ :: ⟨0,n+1⟩ :: l from h]
  simp only [List.append_cancel_left_eq,List.flatMap_cons,children,List.cons_append,List.nil_append]
  change ∃ u, (( _ :: _ :: _ :: _ :: _ :: _ :: _).removeAll prev).eraseDups = _
  generalize hl : l.flatMap _ = tail
  have e (x y : Z) : x=y ↔ x.re=y.re ∧ x.im=y.im :=
    ⟨fun h => h ▸ ⟨rfl,rfl⟩,fun h => Zsqrtd.ext h.1 h.2⟩
  have a := keepFour prev tail (⟨n+2,0⟩ : Z) ⟨0,n+1⟩ ⟨n+3,0⟩ ⟨0,n+2⟩ ⟨1,n+1⟩ ⟨-(n:ℤ)-1,0⟩
  have z : ∀ x y : ℤ, ((⟨x,y⟩ : Z)+1) = ⟨x+1,y⟩ ∧ iu*⟨x,y⟩ = ⟨-y,x⟩ := by
    intro x y; simp [e,iu]
  simp only [(z _ _).1,(z _ _).2,neg_zero,zero_add,show (n:ℤ)+2+1=n+3 by ring,
    show -((n:ℤ)+1) = -(n:ℤ)-1 by ring]
  apply a <;> simp [m,e,d] <;> (try split_ifs) <;> omega

private lemma front (n : ℕ) :
    ∃ u, Lst (n+3) = Lst (n+2) ++ ⟨n+3,0⟩ :: ⟨0,n+2⟩ ::
      ⟨1,n+1⟩ :: ⟨-(n:ℤ)-1,0⟩ :: u := by
  induction n with
  | zero => exact advance 0 [] (by decide +kernel)
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    apply advance (n+1) (_ :: _ :: u)
    simpa [add_assoc] using h

-- Count the new layer. The upper half, the positive real vertex,
-- and the lower half occupy consecutive intervals of indices.
private def idx (t : ℤ) (z : Z) :=
  if z.im < 0 then z.re + 3*t-6
  else if z.re ≥ 0 ∧ z.im = 0 then 2*t-3 else z.re+t-2

private lemma layer (n : ℕ) (hn : 3 ≤ n) :
    ((Lst (n+1)).length : ℤ) = (Lst n).length + 4*(n:ℤ) - 5 := by
  let s := (Lst (n+1)).toFinset
  let b := (Lst n).toFinset
  have sub : b ⊆ s := by
    intro z
    simp only [b,s,List.mem_toFinset,reach]
    omega
  have mem (z) : z ∈ s \ b ↔ d z = (n:ℤ)+1 := by
    simp only [s,b,mem_sdiff,List.mem_toFinset,reach]
    omega
  have h : (s \ b).card = (Ico (0:ℤ) (4*n-5)).card := by
    refine card_bij (fun z _ => idx ((n:ℤ)+1) z) ?_ ?_ ?_
    · intro z hz
      rw [mem] at hz
      rw [mem_Ico]
      unfold idx
      unfold d at hz
      split_ifs at * <;> omega
    · intro x hx y hy e
      rw [mem] at hx hy
      unfold idx at e
      unfold d at hx hy
      have : x.re = y.re ∧ x.im = y.im := by split_ifs at * <;> omega
      exact Zsqrtd.ext this.1 this.2
    intro i hi
    rw [mem_Ico] at hi
    by_cases w : i < (n:ℤ)-1
    · refine ⟨⟨i-n+1,i⟩,?_,?_⟩
      · rw [mem]
        simp only [d]
        split_ifs <;> omega
      simp only [idx]
      split_ifs <;> omega
    by_cases a : i < 2*(n:ℤ)-1
    · refine ⟨⟨i-n+1,2*n-1-i⟩,?_,?_⟩
      · rw [mem]
        simp only [d]
        split_ifs <;> omega
      simp only [idx]
      split_ifs <;> omega
    by_cases c : i = 2*(n:ℤ)-1
    · refine ⟨⟨n+1,0⟩,?_,?_⟩
      · rw [mem]
        simp only [d]
        split_ifs <;> omega
      simp [idx]
      omega
    let x := i-3*(n:ℤ)+3
    refine ⟨⟨x,(if x<0 then -x else x)+2-n⟩,?_,?_⟩
    · rw [mem]
      simp only [d,x]
      split_ifs <;> omega
    simp only [idx,x]
    split_ifs <;> omega
  rw [card_sdiff_of_subset sub,Int.card_Ico] at h
  simp only [s,b,List.toFinset_card_of_nodup (unique _)] at h
  omega

-- Finding a vertex in any round fixes its position for good.
private lemma longer (n : ℕ) :
    Lst n <+: Lst (n+1) ∧ (Lst n).length < (Lst (n+1)).length := by
  match n with
  | 0 => exact ⟨⟨[1],by decide⟩,by decide⟩
  | 1 => exact ⟨⟨[2,iu],by decide⟩,by decide⟩
  | n+2 =>
    obtain ⟨u,e⟩ := front n
    rw [e]
    exact ⟨⟨_,rfl⟩,by simp⟩

private lemma enough (n : ℕ) : n < (Lst n).length := by
  induction n with
  | zero => decide
  | succ n ih => have := (longer n).2;omega

private lemma stable {n m i : ℕ} (h : n ≤ m) {z : Z}
    (w : (Lst n)[i]? = some z) : (Lst m)[i]? = some z := by
  induction m, h using Nat.le_induction with
  | base => exact w
  | succ m _ ih =>
    obtain ⟨l,e⟩ := (longer m).1
    rw [← e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).choose]
    exact ih

private lemma lookup (p : ℕ) : (Lst p)[p-1]? = some (elt p) := by
  have h := enough p
  simp [elt,show p-1 < (Lst p).length by omega]

private lemma found {n p : ℕ} {z : Z} (h : (Lst n)[p-1]? = some z) : elt p = z := by
  exact Option.some.inj ((stable (Nat.le_add_right p n) (lookup p)).symm.trans
    (stable (Nat.le_add_left n p) h))

private lemma inj {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (e : elt p = elt q) : p=q := by
  obtain ⟨u,f⟩ := List.getElem?_eq_some_iff.mp (stable (Nat.le_add_right p q) (lookup p))
  obtain ⟨v,g⟩ := List.getElem?_eq_some_iff.mp (stable (Nat.le_add_left q p) (lookup q))
  have h := congrArg (Lst (p+q)).idxOf (f.trans (e.trans g.symm))
  rw [(unique _).idxOf_getElem _ u,(unique _).idxOf_getElem _ v] at h
  omega

-- Past 0,1,2 each round adds exactly a positive and a negative
-- integer. These occur at offsets one and four.
private def e (i : ℕ) :=
  if i < 3 then i+1 else (Lst ((i+1)/2)).length + if i%2=0 then 4 else 1

private lemma pos (k : ℕ) : e (2*k+3) = (Lst (k+2)).length + 1 := by
  unfold e
  rw [if_neg (by omega),if_neg (by omega),show (2*k+3+1)/2=k+2 by omega]
private lemma neg (k : ℕ) : e (2*k+4) = (Lst (k+2)).length + 4 := by
  unfold e
  rw [if_neg (by omega),if_pos (by omega),show (2*k+4+1)/2=k+2 by omega]

private lemma point1 (k : ℕ) : elt (e (2*k+3)) = ⟨k+3,0⟩ := by
  obtain ⟨l,h⟩ := front k
  apply found (n:=k+3)
  rw [pos,h,List.getElem?_append_right (by omega)]
  simp
private lemma point2 (k : ℕ) : elt (e (2*k+4)) = ⟨-(k:ℤ)-1,0⟩ := by
  obtain ⟨l,h⟩ := front k
  apply found (n:=k+3)
  rw [neg,h,List.getElem?_append_right (by omega)]
  simp

private lemma pair (i : ℕ) (h : 3 ≤ i) : ∃ k, i=2*k+3 ∨ i=2*k+4 :=
  ⟨(i-3)/2,by omega⟩

private lemma formula (n : ℕ) : a n = e (n-1) := by
  let P (p : ℕ) := 1 ≤ p ∧ (elt p).im = 0
  have hs : StrictMono e := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases h : i < 3
    · interval_cases i <;> decide +kernel
    obtain ⟨k,rfl|rfl⟩ := pair i (by omega)
    · rw [pos,neg k];omega
    rw [neg,show 2*k+4+1 = 2*(k+1)+3 by omega,pos]
    obtain ⟨l,eq⟩ := front k
    rw [show k+1+2=k+3 by omega,eq,List.length_append]
    simp
  have positive (i : ℕ) : 1 ≤ e i := hs.monotone (Nat.zero_le i)
  have init : ∀ i : Fin 3, elt (e i.val) = ⟨i.val,0⟩ := by decide +kernel
  have hr : Set.ofPred P = Set.range e := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      suffices ∃ i, elt (e i) = elt p by
        obtain ⟨i,f⟩ := this
        exact ⟨i,inj (positive i) hp f⟩
      by_cases g : (elt p).re < 0
      · refine ⟨2*(-(elt p).re-1).toNat+4,?_⟩
        rw [point2]
        exact Zsqrtd.ext (by simp only;omega) h.symm
      by_cases l : (elt p).re < 3
      · let i : Fin 3 := ⟨(elt p).re.toNat,by omega⟩
        refine ⟨i,?_⟩
        rw [init]
        exact Zsqrtd.ext (by simp only [i];omega) h.symm
      refine ⟨2*((elt p).re-3).toNat+3,?_⟩
      rw [point1]
      exact Zsqrtd.ext (by simp only;omega) h.symm
    rintro ⟨i,rfl⟩
    refine ⟨positive i,?_⟩
    by_cases h : i < 3
    · rw [init ⟨i,h⟩]
    obtain ⟨k,rfl|rfl⟩ := pair i (by omega)
    · rw [point1]
    rw [point2]
  have hi : (Set.ofPred P).Infinite := by rw [hr];exact Set.infinite_range_of_injective hs.injective
  have h := ((Nat.nth_strictMono hi).range_inj hs).mp ((Nat.range_nth_of_infinite hi).trans hr)
  exact congrFun h (n-1)

-- Two positions later we are at the same offset in the next layer.
-- Its increase is linear, so the second difference with stride two
-- is constant. Taking the ordinary difference gives the recurrence.
private lemma delta (k : ℕ) : (a (k+8) : ℤ) =
    a (k+6) + 4*(((k+6)/2 : ℕ):ℤ) - 5 := by
  simp only [formula,e,show ¬k+8-1 < 3 by omega,show ¬k+6-1 < 3 by omega,
    if_false,show k+8-1+1=k+8 by omega,show k+6-1+1=k+6 by omega,
    show (k+8)/2=(k+6)/2+1 by omega,show (k+8-1)%2=(k+6-1)%2 by omega]
  have := layer ((k+6)/2) (by omega)
  omega
private lemma second (k : ℕ) :
    (a (k+10) : ℤ) - 2*a (k+8) + a (k+6) = 4 := by
  have d := delta k
  have h := delta (k+2)
  rw [show (k+2+6)/2=(k+6)/2+1 by omega] at h
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  omega
private lemma recurrence (k : ℕ) :
    (a (k+11) : ℤ) = a (k+10) + 2*a (k+9) - 2*a (k+8) - a (k+7) + a (k+6) := by
  have x := second k
  have h := second (k+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  omega

private lemma vals : a 1=1 ∧ a 2=2 ∧ a 3=3 ∧ a 4=5 ∧ a 5=8 ∧ a 6=9 ∧
    a 7=12 ∧ a 8=16 ∧ a 9=19 ∧ a 10=27 := by
  simp only [formula]
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a232868.main := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k,n=k+11 := ⟨n-11,by omega⟩
    simpa [Nat.add_sub_assoc] using recurrence k
  ring_nf
  ext n
  simp only [map_sub,map_add,map_neg,← map_ofNat (C (R:=ℤ)),coeff_mul_C,coeff_mk,coeff_X,coeff_X_pow,coeff_mul_X_pow']
  by_cases h : n ≤ 10
  · interval_cases n <;> simp [vals]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+11 := ⟨n-11,by omega⟩
  simp (disch := omega) [Nat.add_sub_assoc]
  linear_combination -(recurrence k)
