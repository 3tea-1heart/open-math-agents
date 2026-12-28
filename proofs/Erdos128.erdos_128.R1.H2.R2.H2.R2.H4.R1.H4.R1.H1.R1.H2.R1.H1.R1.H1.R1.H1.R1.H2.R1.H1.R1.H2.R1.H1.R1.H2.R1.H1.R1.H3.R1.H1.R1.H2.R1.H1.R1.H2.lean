import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-! Exact rational Farkas certificates for the branch where cycle cell 0 lies in `(5/64, 57/512]`. -/

open scoped BigOperators

namespace CellZeroUpperCert

-- Pattern matching forces a numeric value before its continuation reuses it.
private def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with | 0 => f 0 | .succ k => f (k+1)

@[simp] private lemma withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

private def withInt {α : Type} (n : Int) (f : Int → α) : α :=
  match n with
  | .ofNat a => withNat a fun k => f (.ofNat k)
  | .negSucc a => withNat a fun k => f (.negSucc k)

@[simp] private lemma withInt_eq {α : Type} (n : Int) (f : Int → α) : withInt n f = f n := by
  cases n <;> simp [withInt]

private def withRat {α : Type} (q : ℚ) (f : ℚ → α) : α :=
  withInt q.num fun n => withNat q.den fun d => f (mkRat n d)

@[simp] private lemma withRat_eq {α : Type} (q : ℚ) (f : ℚ → α) : withRat q f = f q := by
  simp [withRat, Rat.mkRat_self]

private def strictSum : List ℚ → ℚ
  | [] => 0
  | a::as => withRat (strictSum as) fun b => a+b

@[simp] private lemma strictSum_eq (xs : List ℚ) : strictSum xs = xs.sum := by
  induction xs <;> simp [strictSum, *]

private abbrev Id := Fin 31
private abbrev Point := Id → ℚ
private abbrev Lin := List (Id × ℚ)

private def ev (f : Lin) (x : Point) : ℚ := (f.map fun (i,c) => c*x i).sum

private def coef (f : Lin) (j : Id) : ℚ := (f.map fun (i,c) => if i=j then c else 0).sum

private def times (r : ℚ) (f : Lin) : Lin := f.map fun (i,c) => (i,r*c)

private def V (i : Id) : Lin := [(i,1)]

@[simp] private lemma ev_nil (x : Point) : ev [] x = 0 := rfl
@[simp] private lemma ev_cat (f g : Lin) (x : Point) : ev (f++g) x = ev f x+ev g x := by simp [ev]
@[simp] private lemma ev_times (r : ℚ) (f : Lin) (x : Point) : ev (times r f) x = r*ev f x := by
  induction f with
  | nil => simp [times]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    simp only [times, List.map_cons, ev, List.sum_cons] at ih ⊢
    rw [ih]
    ring

@[simp] private lemma ev_V (i : Id) (x : Point) : ev (V i) x = x i := by simp [ev,V]

private lemma ev_eq (f : Lin) (x : Point) : ev f x = ∑ j,coef f j*x j := by
  induction f with
  | nil => simp [coef]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    simp only [ev,List.map_cons,List.sum_cons]
    change c*x i+ev tl x = _
    rw [ih]
    simp only [coef,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    simp [ite_mul]

private structure Row where
  f : Lin
  c : ℚ

private def Holds (r : Row) (x : Point) : Prop := ev r.f x ≤ r.c

private def combine (rows : List (ℕ × Row)) : Row :=
  ⟨rows.flatMap fun (n,r) => times (n:ℚ) r.f, (rows.map fun (n,r) => (n:ℚ)*r.c).sum⟩

private lemma combine_sound (rows : List (ℕ × Row)) (x : Point)
    (h : ∀ pr ∈ rows,Holds pr.2 x) : Holds (combine rows) x := by
  induction rows with
  | nil => simp [combine,Holds]
  | cons hd tl ih =>
    rcases hd with ⟨n,r⟩
    have h₁ := mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..)) (Nat.cast_nonneg (α:=ℚ) n)
    have h₂ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    exact (by simpa only [combine,Holds,List.flatMap_cons,List.map_cons,List.sum_cons,ev_cat,ev_times]
      using add_le_add h₁ h₂)

private def coeffVec : Lin → Array ℚ
  | [] => Array.replicate 31 0
  | (i,c)::f => (coeffVec f).modify i.val (c+·)

private lemma coeffVec_get (f : Lin) (j : Id) : (coeffVec f)[j.val]? = some (coef f j) := by
  induction f with
  | nil => simp [coeffVec,coef,j.isLt]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    by_cases h : i=j
    · subst j
      simp [coeffVec,Array.getElem?_modify,ih,coef]
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [coeffVec,Array.getElem?_modify,ih,coef,h,h']

private def lower (f : Lin) (l u : Point) : ℚ :=
  let cs := coeffVec f
  (List.ofFn fun j : Id => let c := cs[j.val]?.getD 0; c * (if 0 ≤ c then l j else u j)).sum

private def upper (f : Lin) (l u : Point) : ℚ := -lower (times (-1) f) l u

private def InBox (l u x : Point) : Prop := ∀ i,l i ≤ x i ∧ x i ≤ u i

private lemma lower_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    lower f l u ≤ ev f x := by
  rw [ev_eq]
  unfold lower
  simp only [List.sum_ofFn,coeffVec_get,Option.getD_some]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left (h j).1 hc
  · exact mul_le_mul_of_nonpos_left (h j).2 (le_of_not_ge hc)

private lemma upper_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    ev f x ≤ upper f l u := by
  have h' := lower_sound h (times (-1) f)
  simp only [ev_times,neg_one_mul] at h'
  exact le_neg.mp h'

private def termLower (f : Lin) (l u : Point) : ℚ :=
  strictSum (f.map fun (i,c) => c * (if 0≤c then l i else u i))

private def termUpper (f : Lin) (l u : Point) : ℚ := -termLower (times (-1) f) l u

private lemma termLower_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    termLower f l u ≤ ev f x := by
  rw [termLower,strictSum_eq]
  induction f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    apply add_le_add _ ih
    change c * (if 0 ≤ c then l i else u i) ≤ c * x i
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (h i).1 hc
    · exact mul_le_mul_of_nonpos_left (h i).2 (le_of_not_ge hc)

private lemma termUpper_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    ev f x ≤ termUpper f l u := by
  have h' := termLower_sound h (times (-1) f)
  simp only [ev_times,neg_one_mul] at h'
  exact le_neg.mp h'

private lemma contradiction {l u x : Point} (hb : InBox l u x) (r : Row) (hr : Holds r x)
    (hc : r.c < lower r.f l u) : False :=
  (not_lt_of_ge ((lower_sound hb _).trans hr)) hc

private def mi (j : Fin 7) : Id := ⟨j.val,by omega⟩
private def ci (j : Fin 7) : Id := ⟨9+j.val,by omega⟩
private def li (j : Fin 7) : Id := ⟨16+2*j.val,by omega⟩
private def ri (j : Fin 7) : Id := ⟨17+2*j.val,by omega⟩

private def A : Lin := V 7
private def B : Lin := V 8
private def Z : Lin := V 30
private def S (j : Fin 7) : Lin := V (mi j)
private def C (j : Fin 7) : Lin := V (ci j)
private def L (j : Fin 7) : Lin := V (li j)
private def R (j : Fin 7) : Lin := V (ri j)
private def T (j : Fin 7) : Lin := S j ++ S (j+2) ++ S (j+4)
private def QN (j : Fin 7) : Lin := S (j+1) ++ S (j-1)
private def ST (e : Fin 7 → Lin) (j : Fin 7) : Lin := e j ++ e (j+2) ++ e (j+4)
private def K := T 0
private def EL := (List.ofFn L).flatten
private def ER := (List.ofFn R).flatten
private def EC := (List.ofFn C).flatten
private def JJ := EC ++ times (-1) (C 5)
private def SM := (List.ofFn S).flatten ++ A ++ B
private def TOT := EC ++ EL ++ ER ++ Z

private lemma ev_flatFn {k : ℕ} (f : Fin k → Lin) (x : Point) :
    ev (List.ofFn f).flatten x = ∑ j, ev (f j) x := by
  induction k with
  | zero => simp
  | succ k IH =>
    rw [List.ofFn_succ, List.flatten_cons, ev_cat, IH, Fin.sum_univ_succ]

private def geom : Nat → Row
  | 0 => ⟨SM,1⟩
  | 1 => ⟨times (-1) SM,-1⟩
  | 2 => ⟨K ++ times (-1) B,0⟩
  | 3 => ⟨K,9/25⟩
  | 4 => ⟨times (-1) (A++K),-15/31⟩
  | 5 => ⟨A++times (-1) B,0⟩
  | 6 => ⟨times (-1) (A++B),-1/2⟩
  | 13 => ⟨A++times (-1) K,0⟩
  | 14 => ⟨QN 0++B,1/2⟩
  | 15 => ⟨QN 2++B,1/2⟩
  | 16 => ⟨QN 4++B,1/2⟩
  | 17 => ⟨S 1++K++A++B,1⟩
  | 18 => ⟨S 3++K++A++B,1⟩
  | 19 => ⟨S 5++K++A++B,1⟩
  | 20 => ⟨S 6++K++A++B,1⟩
  | 21 => ⟨S 5++times (-1) (S 4),0⟩
  | 22 => ⟨S 6++times (-1) (S 0),0⟩
  | 23 => ⟨QN 1++B,1/2⟩
  | 24 => ⟨QN 3++B,1/2⟩
  | 25 => ⟨QN 5++B,1/2⟩
  | 26 => ⟨QN 6++B,1/2⟩
  | j => ⟨T (Fin.ofNat 7 (j-6))++times (-1) K,0⟩

-- The bound on y is taken from the opposite end of its interval to the bound on x.
private def prodRow (l u : Point) (x y e : Lin) (c : ℚ) (side : Bool) : Row :=
  let p := if side then termUpper x l u else termLower x l u
  let q := if side then termLower y l u else termUpper y l u
  ⟨e++times (-p) y++times (-c-q) x,-p*q⟩

private lemma prod_sound {l u v : Point} (h : InBox l u v) (x y e : Lin) (c : ℚ) (side : Bool)
    (hr : ev e v ≤ ev x v*(c+ev y v)) : Holds (prodRow l u x y e c side) v := by
  cases side
  · have hh := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (termLower_sound h x)) (sub_nonpos.mpr (termUpper_sound h y))
    simp only [prodRow,Holds,Bool.false_eq_true, ↓reduceIte,ev_cat,ev_times]
    nlinarith only [hh,hr]
  · have hh := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (termUpper_sound h x)) (sub_nonneg.mpr (termLower_sound h y))
    simp only [prodRow,Holds, ↓reduceIte, ev_cat,ev_times]
    nlinarith only [hh,hr]

private lemma secant {l u v : ℚ} (hl : l ≤ v) (hu : v ≤ u) :
    let p := if 1/2 ≤ l then 0 else if u ≤ 1/2 then 1 else (1/2-l)/(u-l)
    max 0 (1/2-v) ≤ max 0 (1/2-l)+p*l-p*v := by
  dsimp only
  split_ifs with hh hh'
  · rw [max_eq_left (by linarith : (1/2:ℚ)-v ≤ 0),max_eq_left (by linarith : (1/2:ℚ)-l ≤ 0)]
    simp
  · rw [max_eq_right (by linarith : 0 ≤ (1/2:ℚ)-v),max_eq_right (by linarith : 0 ≤ (1/2:ℚ)-l)]
    linarith
  · have hp : 0 < u-l := by linarith
    have heq : max 0 (1/2-l)+(1/2-l)/(u-l)*l-(1/2-l)/(u-l)*v =
        ((1/2-l)*(u-v))/(u-l) := by
      rw [max_eq_right (by linarith : 0 ≤ (1/2:ℚ)-l)]
      field_simp
      <;> ring
    rw [heq]
    apply max_le
    · exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hu)) hp.le
    · apply (le_div_iff₀ hp).2
      nlinarith only [mul_nonneg (show 0 ≤ u-(1/2:ℚ) by linarith) (show 0 ≤ v-l by linarith)]


-- The normalized constraints needed by the certificate.
private abbrev primary (_j : Fin 7) : Prop := True

private structure Model (v : Point) : Prop where
  geo : ∀ i : Nat, Holds (geom i) v
  cyc : ∀ j, v (ci j) = v (mi j)*v (mi (j+1))
  capL : ∀ j, ev (L j) v ≤ ev (S j) v*max 0 (1/2+ev (times (-1) (QN j++B)) v)
  capR : ∀ j, ev (R j) v ≤ ev (S j) v*max 0 (1/2+ev (times (-1) (QN j++A)) v)
  linL : ∀ j, primary j → ev (L j) v ≤ ev (S j) v*(1/2+ev (times (-1) (QN j++B)) v)
  linR : ∀ j, primary j → ev (R j) v ≤ ev (S j) v*(1/2+ev (times (-1) (QN j++A)) v)
  capPair : ∀ j k, k=j+1 ∨ k=j+3 →
    ev (L k++R k) v ≤ ev (S k) v*(1/2+ev (times (-1) (T j)) v)
  rootCap : ∀ s : Bool, ev (Z++if s then ER else EL) v ≤ ev A v*(0+ev B v)
  deg : ∀ j, ev (C j++C (j-1)++L j++R j) v ≤ (69/200)*ev (S j) v
  rootDeg : ∀ b : Bool, ev (Z++if b then ER else EL) v ≤
    (69/200)*ev (if b then B else A) v
  cycleWeak : 3/500 ≤ ev EC v
  cycleHi : ev EC v ≤ 11/250
  totalLo : 197/2000 ≤ ev TOT v
  totalHi : ev TOT v ≤ 1/9
  rootA : (1/50)*ev A v ≤ (1/2-ev B v)*ev Z v
  rootB : (1/50)*ev B v ≤ (1/2-ev A v)*ev Z v
  peakA : ev (ST L 0++JJ) v ≤ ev K v*(1/2+ev (times (-1) B) v)
  peakB : ev (ST R 0++JJ) v ≤ ev K v*(1/2+ev (times (-1) A) v)
  triA : ∀ j, j=0 ∨ 1/2 ≤ ev (A++T j) v →
    (1/50)*ev A v ≤ (1/2-ev (T j) v)*ev (ST L j) v
  triB : ∀ j, j=0 ∨ 1/2 ≤ ev (B++T j) v →
    (1/50)*ev B v ≤ (1/2-ev (T j) v)*ev (ST R j) v
  nonneg : ∀ i, 0 ≤ v i
  capZ : v 30 ≤ v 7*v 8
  capLA : ∀ j, v (li j) ≤ v 7*v (mi j)
  capRB : ∀ j, v (ri j) ≤ v 8*v (mi j)
  peakK : (1/50)*ev K v ≤ (1/2-ev B v)*ev (ST R 0) v
  peakOrder : ev (ST L 0) v ≤ ev (ST R 0) v
  adjacent : ∀ (j : Fin 7) (root : Bool),
    let f := if root then R else L
    ev (S (j+1)) v * ev (f j) v + ev (S j) v * ev (f (j+1)) v ≤
      ev (if root then B else A) v * ev (S j) v * ev (S (j+1)) v
  wcut : ∀ (a b : ℚ) (w : Fin 7 → ℚ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 ≤ (∑ j,w j*w (j+1)*v (ci j))+(∑ j,a*w j*v (li j))+
      (∑ j,b*w j*v (ri j))+a*b*v 30
      +(69/200)*max 0 (1/2-((∑ j,w j*v (mi j))+a*v 7+b*v 8))

private def cutScale (c : ℚ) (f : Lin) : Lin :=
  if c = 0 then [] else times c f

private lemma ev_cutScale (c : ℚ) (f : Lin) (v : Point) :
    ev (cutScale c f) v = c * ev f v := by
  by_cases h : c = 0 <;> simp [cutScale, h]

private def cutMass (w : Fin 9 → ℚ) : Lin :=
  (List.ofFn fun j : Fin 7 => cutScale (w (Fin.castLE (by decide : 7≤9) j)) (S j)).flatten ++
    cutScale (w 7) A ++ cutScale (w 8) B

private def cutEdges (w : Fin 9 → ℚ) : Lin :=
  let s (j : Fin 7) := w (Fin.castLE (by decide : 7≤9) j)
  (List.ofFn (fun j => cutScale (s j*s (j+1)) (C j))).flatten ++
  (List.ofFn (fun j => cutScale (w 7*s j) (L j))).flatten ++
  (List.ofFn (fun j => cutScale (w 8*s j) (R j))).flatten ++ cutScale (w 7*w 8) Z

private lemma complement (w : Fin 9 → ℚ) (v : Point) :
    ev (cutMass w) v + ev (cutMass fun j => 1-w j) v = ev SM v := by
  simp only [cutMass,SM,ev_cat,ev_flatFn,ev_times,ev_cutScale]
  have heq : (∑ j : Fin 7,w (Fin.castLE (by decide : 7≤9) j)*ev (S j) v) +
      (∑ j : Fin 7,(1-w (Fin.castLE (by decide : 7≤9) j))*ev (S j) v) =
      ∑ j : Fin 7,ev (S j) v := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith only [heq]

private def cutLo (l u : Point) (w : Fin 9 → ℚ) : ℚ :=
  max (termLower (cutMass w) l u) (1-termUpper (cutMass fun j => 1-w j) l u)

private def cutHi (l u : Point) (w : Fin 9 → ℚ) : ℚ :=
  min (termUpper (cutMass w) l u) (1-termLower (cutMass fun j => 1-w j) l u)

private def weightedRow (l u : Point) (w : Fin 9 → ℚ) : Row :=
  let q := cutLo l u w
  let r := cutHi l u w
  let p := if 1/2 ≤ q then 0 else if r ≤ 1/2 then 1 else (1/2-q)/(r-q)
  ⟨cutScale ((69/200)*p) (cutMass w)++times (-1) (cutEdges w),
    -(1/50)+(69/200)*(max 0 (1/2-q)+p*q)⟩

private lemma weighted_sound {l u v : Point} (hb : InBox l u v) (hm : Model v)
    (w : Fin 9 → ℚ) (hw : ∀ i,0≤w i ∧ w i≤1) : Holds (weightedRow l u w) v := by
  have h1 : ev SM v ≤ 1 := by simpa only [geom,Holds] using hm.geo 0
  have h2 : 1 ≤ ev SM v := by
    have h := hm.geo 1
    simpa only [geom,Holds,ev_times,neg_one_mul,neg_le_neg_iff] using h
  have hsum := (complement w v).trans (le_antisymm h1 h2)
  have hL : cutLo l u w ≤ ev (cutMass w) v := by
    apply max_le (termLower_sound hb _)
    linarith only [hsum,termUpper_sound hb (cutMass fun j => 1-w j)]
  have hU : ev (cutMass w) v ≤ cutHi l u w := by
    apply le_min (termUpper_sound hb _)
    linarith only [hsum,termLower_sound hb (cutMass fun j => 1-w j)]
  have hsec := secant hL hU
  let s (j : Fin 7) := w (Fin.castLE (by decide : 7≤9) j)
  have hc : 1/50 ≤ ev (cutEdges w) v+(69/200)*max 0 (1/2-ev (cutMass w) v) := by
    simpa only [cutMass,cutEdges,ev_cat,ev_flatFn,ev_times,ev_cutScale,S,C,L,R,A,B,Z,ev_V] using
      hm.wcut (w 7) (w 8) s (hw 7).1 (hw 7).2 (hw 8).1 (hw 8).2 (fun j => hw _)
  have hbound := mul_le_mul_of_nonneg_left hsec (show (0:ℚ)≤69/200 by norm_num)
  simp only [weightedRow,Holds,ev_cat,ev_times,ev_cutScale]
  nlinarith only [hc,hbound]

private def weakerLower (l u : Point) (x y e : Lin) : Row :=
  let p := termLower x l u
  let q := termLower y l u
  ⟨times q x ++ times p y ++ times (-1) e,p*q⟩

private def higherLower (l u : Point) (x y e : Lin) : Row :=
  let p := termUpper x l u
  let q := termUpper y l u
  ⟨times q x ++ times p y ++ times (-1) e,p*q⟩

private lemma lower_prod_sound {l u v : Point} (hb : InBox l u v) (x y e : Lin)
    (h : ev e v = ev x v * ev y v) :
    Holds (weakerLower l u x y e) v ∧ Holds (higherLower l u x y e) v := by
  have lo := mul_nonneg (sub_nonneg.mpr (termLower_sound hb x)) (sub_nonneg.mpr (termLower_sound hb y))
  have hi := mul_nonneg (sub_nonneg.mpr (termUpper_sound hb x)) (sub_nonneg.mpr (termUpper_sound hb y))
  constructor
  · simp only [weakerLower,Holds,ev_times,ev_cat]; nlinarith only [h,lo]
  · simp only [higherLower,Holds,ev_times,ev_cat]; nlinarith only [h,hi]

private def rootCutRow (l u : Point) (m root e : Lin) : Row :=
  ⟨times (1/50) m++times (termLower root l u - 1/2) e,0⟩

private lemma rootCut_sound {l u v : Point} (hb : InBox l u v) (m root e : Lin)
    (he : 0 ≤ ev e v) (h : (1/50)*ev m v ≤ (1/2-ev root v)*ev e v) :
    Holds (rootCutRow l u m root e) v := by
  have ht := mul_le_mul_of_nonneg_right (termLower_sound hb root) he
  simp only [rootCutRow,Holds,ev_cat,ev_times]
  nlinarith only [h,ht]

private inductive Tag where
  | g (i : Nat)
  | cyc (j : Fin 7) (side : Bool)
  | cycLo (j : Fin 7) (side : Bool)
  | cap (j : Fin 7) (root side : Bool)
  | pair (j : Fin 7) (offset side : Bool)
  | rootCap (root side : Bool)
  | simpleCap (j : Fin 7) (root side : Bool)
  | maxCap (j : Fin 7) (root : Bool)
  | deg (j : Fin 7)
  | rootDeg (root : Bool)
  | peakLower | ehi | tlo | thi | weakElo
  | root (root : Bool)
  | peakCompare
  | peakCap (root side : Bool)
  | tri (j : Fin 7) (root : Bool)
  | adj (j : Fin 7) (root : Bool)
  | cut (weights : List Nat)

private def weight (w : List Nat) (i : Fin 9) : ℚ := ((w[i.val]?.getD 0 : ℕ) : ℚ)/4096

private def tagsRow (l u : Point) : Tag → Row
  | .g i => geom i
  | .cyc j side => prodRow l u (S j) (S (j+1)) (C j) 0 side
  | .cycLo j side => if side then higherLower l u (S j) (S (j+1)) (C j)
    else weakerLower l u (S j) (S (j+1)) (C j)
  | .cap j root side =>
    prodRow l u (S j) (times (-1) (QN j++if root then A else B)) (if root then R j else L j) (1/2) side
  | .pair j offset side =>
    let d : Fin 7 := if offset then 3 else 1
    prodRow l u (S j) (times (-1) (T (j-d))) (L j++R j) (1/2) side
  | .rootCap root side => prodRow l u A B (Z++if root then ER else EL) 0 side
  | .simpleCap j root side =>
    prodRow l u (S j) (if root then B else A) (if root then R j else L j) 0 side
  | .maxCap j root =>
    let q := termLower (QN j++if root then A else B) l u
    ⟨(if root then R j else L j)++times (-max 0 (1/2-q)) (S j),0⟩
  | .deg j => ⟨C j++C (j-1)++L j++R j++times (-69/200) (S j),0⟩
  | .rootDeg b => ⟨Z++(if b then ER else EL)++times (-69/200) (if b then B else A),0⟩
  | .peakLower => rootCutRow l u K B (ST R 0)
  | .weakElo => ⟨times (-1) EC,-3/500⟩
  | .ehi => ⟨EC,11/250⟩
  | .tlo => ⟨times (-1) TOT,-197/2000⟩
  | .thi => ⟨TOT,1/9⟩
  | .root root => if root then rootCutRow l u B A Z else rootCutRow l u A B Z
  | .peakCap root side => if root then prodRow l u K (times (-1) A) (ST R 0++JJ) (1/2) side
    else prodRow l u K (times (-1) B) (ST L 0++JJ) (1/2) side
  | .peakCompare => ⟨ST L 0 ++ times (-1) (ST R 0),0⟩
  | .adj j root =>
    let f := if root then R else L
    let m := if root then B else A
    let x := u (mi j)
    let y := u (mi (j+1))
    ⟨times y (f j) ++ times x (f (j+1)) ++ times (-(x*y)) m,0⟩
  | .tri j root => if root then rootCutRow l u B (T j) (ST R j) else rootCutRow l u A (T j) (ST L j)
  | .cut w => weightedRow l u (weight w)

private def valid (l u : Point) : Tag → Bool
  | .cap j root _ => decide (primary j ∨ termUpper (QN j++if root then A else B) l u ≤ 1/2)
  | .tri j root => j == 0 || decide ((1/2:ℚ) ≤ termLower ((if root then B else A)++T j) l u)
  | .cut w => w.all (· ≤ 4096)
  | _ => true

private lemma tags_sound {l u v : Point} (hb : InBox l u v) (h : Model v) (t : Tag)
    (ht : valid l u t = true) : Holds (tagsRow l u t) v := by
  have hn (j : Fin 7) : 0 ≤ ev (ST L j) v ∧ 0 ≤ ev (ST R j) v := by
    simp only [ST,ev_cat,L,R,ev_V]
    constructor <;> exact add_nonneg (add_nonneg (h.nonneg _) (h.nonneg _)) (h.nonneg _)
  have hz : 0 ≤ ev Z v := by simpa only [Z,ev_V] using h.nonneg 30
  cases t with
  | g i => exact h.geo i
  | cyc j side =>
    apply prod_sound hb
    simpa only [C,S,ev_V,zero_add] using (h.cyc j).le
  | cycLo j side =>
    have hc : ev (C j) v = ev (S j) v*ev (S (j+1)) v := by simpa only [C,S,ev_V] using h.cyc j
    cases side
    · exact (lower_prod_sound hb _ _ _ hc).1
    · exact (lower_prod_sound hb _ _ _ hc).2
  | cap j root side =>
    simp only [valid, decide_eq_true_eq] at ht
    cases root
    · apply prod_sound hb
      rcases ht with hprim | hbnd
      · exact h.linL j hprim
      · have hpos := (termUpper_sound hb (QN j++B)).trans hbnd
        have hc := h.capL j
        rw [ev_times,neg_one_mul,max_eq_right (by linarith only [hpos])] at hc
        simpa only [ev_times,neg_one_mul,Bool.false_eq_true,if_false,↓reduceIte] using hc
    · apply prod_sound hb
      rcases ht with hprim | hbnd
      · exact h.linR j hprim
      · have hpos := (termUpper_sound hb (QN j++A)).trans hbnd
        have hc := h.capR j
        rw [ev_times,neg_one_mul,max_eq_right (by linarith only [hpos])] at hc
        simpa only [ev_times,neg_one_mul,Bool.false_eq_true,if_false,↓reduceIte] using hc
  | pair j offset side =>
    cases offset
    · exact prod_sound hb _ _ _ _ _ (h.capPair (j-1) j (Or.inl (sub_add_cancel _ _).symm))
    · exact prod_sound hb _ _ _ _ _ (h.capPair (j-3) j (Or.inr (sub_add_cancel _ _).symm))
  | rootCap root side => exact prod_sound hb _ _ _ _ _ (h.rootCap root)
  | simpleCap j root side =>
    cases root
    · change Holds (prodRow l u (S j) A (L j) 0 side) v
      apply prod_sound hb
      simpa only [S,L,A,ev_V,zero_add,mul_comm] using h.capLA j
    · change Holds (prodRow l u (S j) B (R j) 0 side) v
      apply prod_sound hb
      simpa only [S,R,B,ev_V,zero_add,mul_comm] using h.capRB j
  | maxCap j root =>
    have hs : 0 ≤ ev (S j) v := by simpa only [S,ev_V] using h.nonneg (mi j)
    cases root
    · have hbnd := termLower_sound hb (QN j++B)
      have hle := max_le_max_left 0 (show 1/2+ev (times (-1) (QN j++B)) v ≤
          1/2-termLower (QN j++B) l u by simp only [ev_times,neg_one_mul]; linarith only [hbnd])
      have hc := (h.capL j).trans (mul_le_mul_of_nonneg_left hle hs)
      simp only [tagsRow,Holds,Bool.false_eq_true,if_false,ev_cat,ev_times]
      nlinarith only [hc]
    · have hbnd := termLower_sound hb (QN j++A)
      have hle := max_le_max_left 0 (show 1/2+ev (times (-1) (QN j++A)) v ≤
          1/2-termLower (QN j++A) l u by simp only [ev_times,neg_one_mul]; linarith only [hbnd])
      have hc := (h.capR j).trans (mul_le_mul_of_nonneg_left hle hs)
      simp only [tagsRow,Holds,↓reduceIte,ev_cat,ev_times]
      nlinarith only [hc]
  | deg j =>
    have hd := h.deg j
    simp only [tagsRow,Holds,ev_cat,ev_times] at hd ⊢
    linarith only [hd]
  | rootDeg b =>
    have hd := h.rootDeg b
    simp only [tagsRow,Holds,ev_cat,ev_times] at hd ⊢
    linarith only [hd]
  | peakLower => exact rootCut_sound hb _ _ _ (hn 0).2 h.peakK
  | weakElo =>
    simp only [tagsRow,Holds,ev_times]
    linarith only [h.cycleWeak]
  | ehi => exact h.cycleHi
  | tlo =>
    simp only [tagsRow,Holds,ev_times]
    linarith only [h.totalLo]
  | thi => exact h.totalHi
  | root root =>
    cases root
    · exact rootCut_sound hb _ _ _ hz h.rootA
    · exact rootCut_sound hb _ _ _ hz h.rootB
  | peakCap root side =>
    cases root
    · exact prod_sound hb _ _ _ _ _ h.peakA
    · exact prod_sound hb _ _ _ _ _ h.peakB
  | peakCompare =>
    simp only [tagsRow,Holds,ev_cat,ev_times]
    linarith only [h.peakOrder]
  | adj j root =>
    let f := if root then R else L
    let m := if root then B else A
    let x := u (mi j)
    let y := u (mi (j+1))
    let X := ev (S j) v
    let Y := ev (S (j+1)) v
    let M := ev m v
    let F := ev (f j) v
    let G := ev (f (j+1)) v
    have hx : X ≤ x := by simpa only [X,x,S,ev_V] using (hb (mi j)).2
    have hy : Y ≤ y := by simpa only [Y,y,S,ev_V] using (hb (mi (j+1))).2
    have hm : 0 ≤ M := by
      cases root
      · simpa only [M,m,Bool.false_eq_true,if_false,A,ev_V] using h.nonneg 7
      · simpa only [M,m,↓reduceIte,B,ev_V] using h.nonneg 8
    have hf : F ≤ M*X := by
      cases root
      · simpa only [F,M,X,f,m,Bool.false_eq_true,if_false,L,A,S,ev_V] using h.capLA j
      · simpa only [F,M,X,f,m,↓reduceIte,R,B,S,ev_V] using h.capRB j
    have hg : G ≤ M*Y := by
      cases root
      · simpa only [G,M,Y,f,m,Bool.false_eq_true,if_false,L,A,S,ev_V] using h.capLA (j+1)
      · simpa only [G,M,Y,f,m,↓reduceIte,R,B,S,ev_V] using h.capRB (j+1)
    have ha : Y*F+X*G ≤ M*X*Y := h.adjacent j root
    have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hg)
    have h2 := mul_nonneg (sub_nonneg.mpr hy)
      (sub_nonneg.mpr (hf.trans (mul_le_mul_of_nonneg_left hx hm)))
    simp only [tagsRow,Holds,ev_cat,ev_times]
    change y*F+x*G+(-(x*y))*M ≤ 0
    nlinarith only [ha,h1,h2]
  | tri j root =>
    simp only [valid,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    cases root
    · apply rootCut_sound hb _ _ _ (hn j).1
      apply h.triA
      exact ht.imp_right (fun hr => hr.trans (termLower_sound hb _))
    · apply rootCut_sound hb _ _ _ (hn j).2
      apply h.triB
      exact ht.imp_right (fun hr => hr.trans (termLower_sound hb _))
  | cut w =>
    apply weighted_sound hb h
    intro i
    have hw : w.all (· ≤ 4096) = true := ht
    have hi : w[i.val]?.getD 0 ≤ 4096 := by
      rcases hs : w[i.val]? with _|a
      · simp
      · exact of_decide_eq_true ((List.all_eq_true.mp hw) a (List.mem_of_getElem? hs))
    constructor
    · simp only [weight]; positivity
    · simp only [weight,div_le_one₀ (by norm_num : (0:ℚ)<4096)]
      exact_mod_cast hi


private abbrev MId := Fin 9
private abbrev Ends := MId → Nat
private def denom : Nat := 31 * 200 * 2^16

private structure Box where
  l : Ends
  u : Ends

private def extend (endpt : Ends) (isUpper : Bool) (i : Id) : ℚ :=
  let m (j : Nat) : ℚ := (endpt (Fin.ofNat 9 j) : ℚ)/denom
  if i.val<9 then m i.val
  else if i.val<16 then m (i.val-9)*m ((i.val-8)%7)
  else if !isUpper then 0
  else if i.val<30 then m ((i.val-16)/2)*m (7+(i.val-16)%2)
  else m 7*m 8

private def InMass (b : Box) (v : Point) : Prop :=
  ∀ i : MId, (b.l i : ℚ)/denom ≤ v (Fin.castLE (by decide : 9≤31) i) ∧
    v (Fin.castLE (by decide : 9≤31) i) ≤ (b.u i : ℚ)/denom

private lemma extend_sound {b : Box} {v : Point} (hv : Model v) (hm : InMass b v) :
    InBox (extend b.l false) (extend b.u true) v := by
  have cycLo (j : Fin 7) :
      (b.l (Fin.castLE (by decide : 7≤9) j) : ℚ)/denom *
        ((b.l (Fin.castLE (by decide : 7≤9) (j+1)) : ℚ)/denom) ≤ v (ci j) := by
    rw [hv.cyc]
    exact mul_le_mul (hm (Fin.castLE (by decide : 7≤9) j)).1
      (hm (Fin.castLE (by decide : 7≤9) (j+1))).1 (by positivity) (hv.nonneg _)
  have edgeHi (i j k : Id) (i' j' : MId) (hi : i.val=i'.val) (hj : j.val=j'.val)
      (he : v k ≤ v i*v j) :
      v k ≤ (b.u i':ℚ)/denom*((b.u j':ℚ)/denom) := by
    have h₁ : i=Fin.castLE (by decide : 9≤31) i' := Fin.ext hi
    have h₂ : j=Fin.castLE (by decide : 9≤31) j' := Fin.ext hj
    apply he.trans
    exact mul_le_mul (by rw [h₁]; exact (hm i').2) (by rw [h₂]; exact (hm j').2) (hv.nonneg _) (by positivity)
  intro i
  fin_cases i
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3
  · exact hm 4
  · exact hm 5
  · exact hm 6
  · exact hm 7
  · exact hm 8
  · exact ⟨cycLo 0, edgeHi (mi 0) (mi 1) (ci 0) 0 1 rfl rfl (hv.cyc 0).le⟩
  · exact ⟨cycLo 1, edgeHi (mi 1) (mi 2) (ci 1) 1 2 rfl rfl (hv.cyc 1).le⟩
  · exact ⟨cycLo 2, edgeHi (mi 2) (mi 3) (ci 2) 2 3 rfl rfl (hv.cyc 2).le⟩
  · exact ⟨cycLo 3, edgeHi (mi 3) (mi 4) (ci 3) 3 4 rfl rfl (hv.cyc 3).le⟩
  · exact ⟨cycLo 4, edgeHi (mi 4) (mi 5) (ci 4) 4 5 rfl rfl (hv.cyc 4).le⟩
  · exact ⟨cycLo 5, edgeHi (mi 5) (mi 6) (ci 5) 5 6 rfl rfl (hv.cyc 5).le⟩
  · exact ⟨cycLo 6, edgeHi (mi 6) (mi 0) (ci 6) 6 0 rfl rfl (hv.cyc 6).le⟩
  · exact ⟨hv.nonneg _, by change v (li 0) ≤ (b.u 0:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 0) (li 0) 7 0 rfl rfl (hv.capLA 0)⟩
  · exact ⟨hv.nonneg _, by change v (ri 0) ≤ (b.u 0:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 0) (ri 0) 8 0 rfl rfl (hv.capRB 0)⟩
  · exact ⟨hv.nonneg _, by change v (li 1) ≤ (b.u 1:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 1) (li 1) 7 1 rfl rfl (hv.capLA 1)⟩
  · exact ⟨hv.nonneg _, by change v (ri 1) ≤ (b.u 1:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 1) (ri 1) 8 1 rfl rfl (hv.capRB 1)⟩
  · exact ⟨hv.nonneg _, by change v (li 2) ≤ (b.u 2:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 2) (li 2) 7 2 rfl rfl (hv.capLA 2)⟩
  · exact ⟨hv.nonneg _, by change v (ri 2) ≤ (b.u 2:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 2) (ri 2) 8 2 rfl rfl (hv.capRB 2)⟩
  · exact ⟨hv.nonneg _, by change v (li 3) ≤ (b.u 3:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 3) (li 3) 7 3 rfl rfl (hv.capLA 3)⟩
  · exact ⟨hv.nonneg _, by change v (ri 3) ≤ (b.u 3:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 3) (ri 3) 8 3 rfl rfl (hv.capRB 3)⟩
  · exact ⟨hv.nonneg _, by change v (li 4) ≤ (b.u 4:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 4) (li 4) 7 4 rfl rfl (hv.capLA 4)⟩
  · exact ⟨hv.nonneg _, by change v (ri 4) ≤ (b.u 4:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 4) (ri 4) 8 4 rfl rfl (hv.capRB 4)⟩
  · exact ⟨hv.nonneg _, by change v (li 5) ≤ (b.u 5:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 5) (li 5) 7 5 rfl rfl (hv.capLA 5)⟩
  · exact ⟨hv.nonneg _, by change v (ri 5) ≤ (b.u 5:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 5) (ri 5) 8 5 rfl rfl (hv.capRB 5)⟩
  · exact ⟨hv.nonneg _, by change v (li 6) ≤ (b.u 6:ℚ)/denom*((b.u 7:ℚ)/denom); rw [mul_comm]; exact edgeHi 7 (mi 6) (li 6) 7 6 rfl rfl (hv.capLA 6)⟩
  · exact ⟨hv.nonneg _, by change v (ri 6) ≤ (b.u 6:ℚ)/denom*((b.u 8:ℚ)/denom); rw [mul_comm]; exact edgeHi 8 (mi 6) (ri 6) 8 6 rfl rfl (hv.capRB 6)⟩
  · exact ⟨hv.nonneg _,edgeHi 7 8 30 7 8 rfl rfl hv.capZ⟩

private def splitAt (b : Box) (i : MId) : Nat := (b.l i+b.u i)/2

private def boxLeftOn (b : Box) (i : MId) (pivot : Nat) : Box := ⟨b.l,fun j => if i=j then pivot else b.u j⟩

private def boxRightOn (b : Box) (i : MId) (pivot : Nat) : Box := ⟨fun j => if i=j then pivot else b.l j,b.u⟩

private lemma box_cases_on {b : Box} {v : Point} (i : MId) (pivot : Nat) (h : InMass b v) :
    InMass (boxLeftOn b i pivot) v ∨ InMass (boxRightOn b i pivot) v := by
  rcases le_total (v (Fin.castLE (by decide : 9≤31) i)) ((pivot:ℚ)/denom) with hi | hi
  · left
    intro j
    by_cases hj : i=j
    · subst j
      exact ⟨(h i).1,by simpa only [boxLeftOn,if_pos rfl,if_true] using hi⟩
    · simpa only [boxLeftOn,if_neg hj] using h j
  · right
    intro j
    by_cases hj : i=j
    · subst j
      exact ⟨by simpa only [boxRightOn,if_pos rfl,if_true] using hi,(h i).2⟩
    · simpa only [boxRightOn,if_neg hj] using h j

private def boxLeft (b : Box) (i : MId) : Box := boxLeftOn b i (splitAt b i)
private def boxRight (b : Box) (i : MId) : Box := boxRightOn b i (splitAt b i)

private lemma box_cases {b : Box} {v : Point} (i : MId) (h : InMass b v) :
    InMass (boxLeft b i) v ∨ InMass (boxRight b i) v :=
  box_cases_on i (splitAt b i) h

-- Check interval tightening directly against a mass inequality and the old box.
private structure BoundStep where
  row : Nat
  coord : MId
  upper : Bool
  endpoint : Nat

private def boundId (s : BoundStep) : Id := Fin.castLE (by decide : 9 ≤ 31) s.coord

private def newBox (b : Box) (s : BoundStep) : Box :=
  if s.upper then ⟨b.l, fun j => if j=s.coord then s.endpoint else b.u j⟩
  else ⟨fun j => if j=s.coord then s.endpoint else b.l j, b.u⟩

private def removeCoord (f : Lin) (j : Id) : Lin := f.filter (fun p => p.1 != j)

private lemma ev_removeCoord (f : Lin) (j : Id) (v : Point) :
    ev f v = coef f j * v j + ev (removeCoord f j) v := by
  induction f with
  | nil => simp [ev,coef,removeCoord]
  | cons p ps ih =>
    rcases p with ⟨i,c⟩
    by_cases h : i=j
    · subst i
      simp [ev,coef,removeCoord] at ih ⊢
      rw [ih]
      ring
    · simp [ev,coef,removeCoord,h] at ih ⊢
      linarith only [ih]

private def geomLower (row : Nat) (f : Lin) (l u : Point) : ℚ :=
  if 7 ≤ row ∧ row < 13 then lower f l u else termLower f l u

private lemma geomLower_sound {l u v : Point} (hb : InBox l u v) (row : Nat) (f : Lin) :
    geomLower row f l u ≤ ev f v := by
  unfold geomLower
  split_ifs
  · exact lower_sound hb f
  · exact termLower_sound hb f

private def boundOK (b : Box) (s : BoundStep) : Bool :=
  let r := geom s.row
  let j := boundId s
  let d : ℚ := (s.endpoint:ℚ)/denom
  if s.upper then
    decide (coef r.f j = 1 ∧ r.c - geomLower s.row (removeCoord r.f j) (extend b.l false) (extend b.u true) ≤ d)
  else
    decide (coef r.f j = -1 ∧ r.c - geomLower s.row (removeCoord r.f j) (extend b.l false) (extend b.u true) ≤ -d)

private lemma bound_sound {v : Point} {b : Box} (hm : Model v) (hb : InMass b v)
    {s : BoundStep} (h : boundOK b s = true) : InMass (newBox b s) v := by
  have hg := hm.geo s.row
  change ev (geom s.row).f v ≤ _ at hg
  rw [ev_removeCoord _ (boundId s)] at hg
  have hl := geomLower_sound (extend_sound hm hb) s.row (removeCoord (geom s.row).f (boundId s))
  intro i
  cases hs : s.upper
  · by_cases hi : i = s.coord
    · subst i
      simp only [boundOK,hs,Bool.false_eq_true,if_false,decide_eq_true_eq] at h
      rw [h.1] at hg
      simp only [newBox,hs,Bool.false_eq_true,if_false,if_pos rfl]
      refine ⟨?_,(hb s.coord).2⟩
      change (s.endpoint:ℚ)/denom ≤ v (boundId s)
      linarith only [hg,hl,h.2]
    · simpa only [newBox,hs,Bool.false_eq_true,if_false,hi] using hb i
  · by_cases hi : i = s.coord
    · subst i
      simp only [boundOK,hs,if_true,decide_eq_true_eq] at h
      rw [h.1] at hg
      simp only [newBox,hs,if_true,if_pos rfl]
      refine ⟨(hb s.coord).1,?_⟩
      change v (boundId s) ≤ (s.endpoint:ℚ)/denom
      linarith only [hg,hl,h.2]
    · simpa only [newBox,hs,if_true,if_neg hi] using hb i

private def boundsOK (b : Box) : List BoundStep → Bool
  | [] => true
  | s::ss => boundOK b s && boundsOK (newBox b s) ss

private def narrowBox (b : Box) (steps : List BoundStep) : Box := steps.foldl newBox b

private lemma bounds_sound {v : Point} (hm : Model v) (ss : List BoundStep)
    {b : Box} (hb : InMass b v) (h : boundsOK b ss = true) :
    InMass (narrowBox b ss) v := by
  induction ss generalizing b with
  | nil => exact hb
  | cons s ss ih =>
    simp only [boundsOK,Bool.and_eq_true] at h
    exact ih (bound_sound hm hb h.1) h.2

private inductive Tree
  | leaf (c : List (Nat × Tag))
  | narrow (steps : List BoundStep) (sub : Tree)
  | split (i : MId) (left right : Tree)
  | splitOn (i : MId) (pivot : Nat) (left right : Tree)

-- Round outwards before combining rows. This keeps all combined coefficients integral.
private def precision : ℚ := 1000000000000

private def roundLin (f : Lin) : Lin :=
  f.map fun (i,c) => (i,(⌊precision*c⌋ : ℤ))

private def roundRow (r : Row) : Row :=
  ⟨roundLin r.f,(⌈precision*r.c⌉ : ℤ)⟩

private lemma roundLin_le {v : Point} (hv : Model v) (f : Lin) :
    ev (roundLin f) v ≤ precision*ev f v := by
  induction f with
  | nil => simp [roundLin]
  | cons p f ih =>
    rcases p with ⟨i,c⟩
    have h := mul_le_mul_of_nonneg_right (Int.floor_le (precision*c)) (hv.nonneg i)
    change (⌊precision*c⌋ : ℚ)*v i+ev (roundLin f) v ≤ precision*(c*v i+ev f v)
    linarith only [h,ih]

private lemma roundRow_sound {v : Point} (hv : Model v) (r : Row) (h : Holds r v) :
    Holds (roundRow r) v :=
  (roundLin_le hv r.f).trans ((mul_le_mul_of_nonneg_left h (by norm_num [precision])).trans (Int.le_ceil _))

-- The row coefficients are integers after rounding. Accumulate and compare them as integers.
private abbrev ILin := List (Id × ℤ)

private def fromIntLin (f : ILin) : Lin := f.map fun (i,c) => (i,(c:ℚ))

private def iRound (r : Row) : ILin × ℤ :=
  (r.f.map fun (i,c) => (i,⌊precision*c⌋), ⌈precision*r.c⌉)

private def iCombine (rows : List (ℕ × (ILin × ℤ))) : ILin × ℤ :=
  (rows.flatMap fun (n,r) => r.1.map fun (i,c) => (i,(n:ℤ)*c),
    (rows.map fun (n,r) => (n:ℤ)*r.2).sum)

private lemma iCombine_sound (rows : List (ℕ × (ILin × ℤ))) (v : Point)
    (h : ∀ p ∈ rows, ev (fromIntLin p.2.1) v ≤ (p.2.2:ℚ)) :
    ev (fromIntLin (iCombine rows).1) v ≤ ((iCombine rows).2:ℚ) := by
  induction rows with
  | nil => simp [iCombine,fromIntLin]
  | cons hd tl ih =>
    rcases hd with ⟨n,g,c⟩
    have h₁ := mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..)) (Nat.cast_nonneg (α:=ℚ) n)
    have h₂ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simpa only [iCombine,fromIntLin,List.flatMap_cons,List.map_cons,List.map_append,List.map_map,
      List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast,ev_cat,← ev_times,times,
      Function.comp_def] using add_le_add h₁ h₂

private def iCoefVec : ILin → Array ℤ
  | [] => Array.replicate 31 0
  | (i,c)::f => (iCoefVec f).modify i.val (c+·)

private lemma iCoefVec_get (f : ILin) (j : Id) :
    (((iCoefVec f)[j.val]?.getD 0 : ℤ):ℚ) = coef (fromIntLin f) j := by
  have hs : ∀ f' : ILin, (iCoefVec f').size = 31 := by
    intro f'
    induction f' with
    | nil => simp [iCoefVec]
    | cons hd tl ih =>
      rcases hd with ⟨i,c⟩
      simp [iCoefVec,ih]
  induction f with
  | nil => simp [iCoefVec,fromIntLin,coef,j.isLt]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    by_cases h : i=j
    · subst j
      have hlt : i.val < (iCoefVec tl).size := by rw [hs]; exact i.isLt
      have hcoef : coef (fromIntLin ((i,c)::tl)) i = (c:ℚ) + coef (fromIntLin tl) i := by
        simp only [fromIntLin,List.map_cons,coef,List.sum_cons,if_true]
      rw [hcoef]
      rw [← ih]
      simp only [iCoefVec,Array.getElem?_modify]
      simp [hlt]
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [iCoefVec,Array.getElem?_modify,fromIntLin,coef,h,h',ih]

private def scale : ℤ := (denom:ℤ)^2

private def extendScaled (e : Ends) (isUpper : Bool) (i : Id) : Nat :=
  let m (j : Nat) := e (Fin.ofNat 9 j)
  if i.val < 9 then denom * m i.val
  else if i.val < 16 then m (i.val-9)*m ((i.val-8)%7)
  else if !isUpper then 0
  else if i.val < 30 then m ((i.val-16)/2)*m (7+(i.val-16)%2)
  else m 7*m 8

private lemma extendScaled_eq (e : Ends) (side : Bool) (i : Id) :
    (extendScaled e side i : ℚ) = (scale:ℚ) * extend e side i := by
  unfold extendScaled extend scale
  have hd : (denom:ℚ) ≠ 0 := by norm_num [denom]
  split_ifs <;> push_cast <;> field_simp <;> ring

private def loInt (b : Box) (i : Id) : ℤ := extendScaled b.l false i
private def hiInt (b : Box) (i : Id) : ℤ := extendScaled b.u true i

-- Materialize each coefficient once before the array reuses the list.
private def withCoeffs {α : Type} (f : ILin) (k : ILin → α) : α :=
  match f with
  | [] => k []
  | (i,c)::fs =>
    withNat i.val fun j =>
    withInt c fun n =>
    withCoeffs fs fun t =>
    k ((Fin.ofNat 31 j,n)::t)

@[simp] private lemma withCoeffs_eq {α : Type} (f : ILin) (k : ILin → α) :
    withCoeffs f k = k f := by
  induction f generalizing k with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨i,c⟩ := p
    simp only [withCoeffs,withNat_eq,withInt_eq,ih]
    rw [show Fin.ofNat 31 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

private def lowerInt (b : Box) (f : ILin) : ℤ :=
  withCoeffs f fun f =>
  let cs := iCoefVec f
  (List.ofFn fun j : Id => let c := cs[j.val]?.getD 0; if c = 0 then 0 else c * (if 0 ≤ c then loInt b j else hiInt b j)).sum

private lemma lowerInt_sound {b : Box} {v : Point}
    (hb : InBox (extend b.l false) (extend b.u true) v) (f : ILin) :
    (lowerInt b f : ℚ) ≤ (scale:ℚ) * ev (fromIntLin f) v := by
  have hp : 0 ≤ (scale:ℚ) := by
    unfold scale
    positivity
  rw [ev_eq,Finset.mul_sum]
  simp only [lowerInt,withCoeffs_eq,List.sum_ofFn,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_le_sum
  intro j _
  let c : ℤ := (iCoefVec f)[j.val]?.getD 0
  rw [← iCoefVec_get]
  change ((if c = 0 then 0 else c * (if 0 ≤ c then loInt b j else hiInt b j) : ℤ) : ℚ) ≤
    (scale:ℚ) * ((c:ℚ)*v j)
  by_cases hz : c = 0
  · simp [hz]
  rw [if_neg hz, Int.cast_mul, mul_left_comm]
  split_ifs with hc
  · rw [loInt, Int.cast_natCast, extendScaled_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb j).1 hp) (by exact_mod_cast hc)
  · rw [hiInt, Int.cast_natCast, extendScaled_eq]
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (hb j).2 hp) (by exact_mod_cast (le_of_not_ge hc))

private def leafOK (b : Box) (c : List (Nat × Tag)) : Bool :=
  let l := extend b.l false
  let u := extend b.u true
  let r := iCombine (c.map fun (n,t) => (n,iRound (tagsRow l u t)))
  c.all (fun p => valid l u p.2) && decide (scale*r.2 < lowerInt b r.1)

private def check (b : Box) : Tree → Bool
  | .leaf c => leafOK b c
  | .narrow ss sub => boundsOK b ss && check (narrowBox b ss) sub
  | .split i left right => check (boxLeft b i) left && check (boxRight b i) right
  | .splitOn i pivot left right => check (boxLeftOn b i pivot) left && check (boxRightOn b i pivot) right

set_option maxHeartbeats 2000000 in
private lemma check_sound {v : Point} (hv : Model v) (b : Box) (t : Tree)
    (hb : InMass b v) (hc : check b t = true) : False := by
  induction t generalizing b with
  | leaf c =>
    let l := extend b.l false
    let u := extend b.u true
    let rs := c.map fun (n,t) => (n,iRound (tagsRow l u t))
    let r := iCombine rs
    change ((c.all fun p => valid l u p.2) && decide (scale*r.2 < lowerInt b r.1)) = true at hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hbox := extend_sound hv hb
    have hrows (p : ℕ × (ILin × ℤ)) (hp : p ∈ rs) : ev (fromIntLin p.2.1) v ≤ (p.2.2:ℚ) := by
      dsimp only [rs] at hp
      obtain ⟨⟨n,t⟩,hm,rfl⟩ := List.mem_map.mp hp
      simpa only [iRound,fromIntLin,List.map_map,Function.comp_def,roundRow,roundLin,Holds] using
        roundRow_sound hv _ (tags_sound hbox hv t (List.all_eq_true.mp hc.1 _ hm))
    have hs := iCombine_sound rs v hrows
    have hlo := lowerInt_sound hbox r.1
    have hr : (scale:ℚ) * (r.2:ℚ) < (lowerInt b r.1:ℚ) := by
      exact_mod_cast hc.2
    have hp : 0 ≤ (scale:ℚ) := by unfold scale; positivity
    exact (not_lt_of_ge (hlo.trans (mul_le_mul_of_nonneg_left hs hp))) hr
  | narrow ss sub IH =>
    simp only [check,Bool.and_eq_true] at hc
    exact IH _ (bounds_sound hv _ hb hc.1) hc.2
  | split i left right IHl IHr =>
    simp only [check,Bool.and_eq_true] at hc
    rcases box_cases i hb with h|h
    · exact IHl _ h hc.1
    · exact IHr _ h hc.2
  | splitOn i pivot left right IHl IHr =>
    simp only [check,Bool.and_eq_true] at hc
    rcases box_cases_on i pivot hb with h|h
    · exact IHl _ h hc.1
    · exact IHr _ h hc.2

private def initial : Box := ⟨![31744000,0,0,0,0,0,0,101580800,130785280],![45235200,72376320,72376320,72376320,72376320,72376320,45235200,105644032,131420160]⟩


set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi s0 s0Lo hsum ak kb cover top sp qb rLo rHi
    totalLo totalHi zn za zb nn hlin hd hp adj haZ hbZ pk po pa pb tA tB cut
  have abLo : (1/2:ℚ) ≤ a+b := by linarith only [aLo,bLo]
  have ab : a ≤ b := by linarith only [aHi,bLo]
  have hA : 0 ≤ a := by linarith only [aLo]
  have hB : 0 ≤ b := by linarith only [bLo]
  have top5 : s 5 ≤ s 4 := by
    have hf : s 5+s 0+s 2 ≤ s 0+s 2+s 4 := top 5
    linarith only [hf]
  have top6 : s 6 ≤ s 0 := by
    have hf : s 2+s 4+s 6 ≤ s 0+s 2+s 4 := top 2
    linarith only [hf]
  have rem : a+b+(s 0+s 1+s 2+s 3+s 4+s 5+s 6)=1 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hsum
    change a+b+(s 0+(s 1+(s 2+(s 3+(s 4+(s 5+s 6))))))=1 at hsum
    linarith only [hsum]
  have qBound (j : Fin 7) : s (j+1)+s (j-1)+b ≤ 1/2 := by
    linarith only [qb j]
  have cellHi (j : Fin 7) : s j ≤ 57/320 := by
    have h := qb (j+1)
    have e : j+1-1 = j := by abel
    rw [e] at h
    linarith only [h,bLo,(sp (j+1+1)).le]
  let v : Point := ![
    s 0,s 1,s 2,s 3,s 4,s 5,s 6,a,b,
    s 0*s 1,s 1*s 2,s 2*s 3,s 3*s 4,s 4*s 5,s 5*s 6,s 6*s 0,
    L 0,R 0,L 1,R 1,L 2,R 2,L 3,R 3,L 4,R 4,L 5,R 5,L 6,R 6,z]
  have va : v 7 = a := rfl
  have vb : v 8 = b := rfl
  have vz : v 30 = z := rfl
  have vs (j : Fin 7) : v (mi j) = s j := by fin_cases j <;> rfl
  have vl (j : Fin 7) : v (li j) = L j := by fin_cases j <;> rfl
  have vr (j : Fin 7) : v (ri j) = R j := by fin_cases j <;> rfl
  have vc (j : Fin 7) : v (ci j) = s j*s (j+1) := by fin_cases j <;> rfl
  have ea : ev A v = a := by simpa only [A,ev_V] using va
  have eb : ev B v = b := by simpa only [B,ev_V] using vb
  have ez : ev Z v = z := by simpa only [Z,ev_V] using vz
  have es (j : Fin 7) : ev (S j) v = s j := by simpa only [S,ev_V] using vs j
  have el (j : Fin 7) : ev (CellZeroUpperCert.L j) v = L j := by simpa only [CellZeroUpperCert.L,ev_V] using vl j
  have er (j : Fin 7) : ev (CellZeroUpperCert.R j) v = R j := by simpa only [CellZeroUpperCert.R,ev_V] using vr j
  have ec (j : Fin 7) : ev (C j) v = s j*s (j+1) := by simpa only [C,ev_V] using vc j
  have et (j : Fin 7) : ev (T j) v = s j+s (j+2)+s (j+4) := by simp only [T,ev_cat,es]
  have ek : ev K v = s 0+s (0+2)+s (0+4) := et 0
  have em : ev SM v = 1 := by
    simp only [SM,ev_cat,ev_flatFn,es,ea,eb]
    linarith only [hsum]
  have eL : ev EL v = ∑ j,L j := by simp only [EL,ev_flatFn,el]
  have eR : ev ER v = ∑ j,R j := by simp only [ER,ev_flatFn,er]
  have eC : ev EC v = ∑ j,s j*s (j+1) := by simp only [EC,ev_flatFn,ec]
  have eT : ev TOT v = z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
    simp only [TOT,ev_cat,eC,eL,eR,ez]
    ring
  have ePL (j : Fin 7) : ev (ST CellZeroUpperCert.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST CellZeroUpperCert.R j) v = R j+R (j+2)+R (j+4) := by
    simp only [ST,ev_cat,er]
  have eqN (j : Fin 7) : ev (QN j) v = s (j+1)+s (j-1) := by simp only [QN,ev_cat,es]
  have hgeo (i : Nat) : Holds (geom i) v := by
    by_cases hi : i<27
    · interval_cases i
      · simp only [geom,Holds,em]; norm_num
      · simp only [geom,Holds,ev_times,em]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,eb,ek]; linarith only [kb]
      · simp only [geom,Holds,ek]; exact kb.trans (by linarith only [bHi])
      · simp only [geom,Holds,ev_cat,ev_times,ea,ek]; linarith only [cover]
      · simp only [geom,Holds,ev_cat,ev_times,ea,eb]; linarith only [ab]
      · simp only [geom,Holds,ev_cat,ev_times,ea,eb]; linarith only [abLo]
      · have ht := top (Fin.ofNat 7 (7-6))
        simp only [geom,Holds,ev_cat,ev_times,ek,et]
        linarith only [ht]
      · have ht := top (Fin.ofNat 7 (8-6))
        simp only [geom,Holds,ev_cat,ev_times,ek,et]
        linarith only [ht]
      · have ht := top (Fin.ofNat 7 (9-6))
        simp only [geom,Holds,ev_cat,ev_times,ek,et]
        linarith only [ht]
      · have ht := top (Fin.ofNat 7 (10-6))
        simp only [geom,Holds,ev_cat,ev_times,ek,et]
        linarith only [ht]
      · have ht := top (Fin.ofNat 7 (11-6))
        simp only [geom,Holds,ev_cat,ev_times,ek,et]
        linarith only [ht]
      · have ht := top (Fin.ofNat 7 (12-6))
        simp only [geom,Holds,ev_cat,ev_times,ek,et]
        linarith only [ht]
      · simp only [geom,Holds,ev_cat,ev_times,ea,ek]; linarith only [ak]
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 0
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 2
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 4
      · simp only [geom,Holds,ev_cat,es,ek,ea,eb]
        change s 1+(s 0+s 2+s 4)+a+b ≤ 1
        linarith only [rem,(sp 3).le,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,es,ek,ea,eb]
        change s 3+(s 0+s 2+s 4)+a+b ≤ 1
        linarith only [rem,(sp 1).le,(sp 5).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,es,ek,ea,eb]
        change s 5+(s 0+s 2+s 4)+a+b ≤ 1
        linarith only [rem,(sp 1).le,(sp 3).le,(sp 6).le]
      · simp only [geom,Holds,ev_cat,es,ek,ea,eb]
        change s 6+(s 0+s 2+s 4)+a+b ≤ 1
        linarith only [rem,(sp 1).le,(sp 3).le,(sp 5).le]
      · simp only [geom,Holds,ev_cat,ev_times,es]; linarith only [top5]
      · simp only [geom,Holds,ev_cat,ev_times,es]; linarith only [top6]
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 1
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 3
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 5
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 6
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ,i=j+27 := ⟨i-27,by omega⟩
      have hG : geom (j+27) = ⟨T (Fin.ofNat 7 (j+27-6))++times (-1) K,0⟩ := by rfl
      simp only [hG,Holds,ev_cat,ev_times,et,ek]
      linarith only [top (Fin.ofNat 7 (j+27-6))]
  have hall (i : Id) : 0 ≤ v i := by
    have sa : 0 ≤ a := by linarith only [aLo]
    have sb : 0 ≤ b := hB
    fin_cases i
    · exact (sp 0).le
    · exact (sp 1).le
    · exact (sp 2).le
    · exact (sp 3).le
    · exact (sp 4).le
    · exact (sp 5).le
    · exact (sp 6).le
    · exact sa
    · exact sb
    · exact mul_nonneg (sp 0).le (sp 1).le
    · exact mul_nonneg (sp 1).le (sp 2).le
    · exact mul_nonneg (sp 2).le (sp 3).le
    · exact mul_nonneg (sp 3).le (sp 4).le
    · exact mul_nonneg (sp 4).le (sp 5).le
    · exact mul_nonneg (sp 5).le (sp 6).le
    · exact mul_nonneg (sp 6).le (sp 0).le
    · exact (nn 0).1
    · exact (nn 0).2
    · exact (nn 1).1
    · exact (nn 1).2
    · exact (nn 2).1
    · exact (nn 2).2
    · exact (nn 3).1
    · exact (nn 3).2
    · exact (nn 4).1
    · exact (nn 4).2
    · exact (nn 5).1
    · exact (nn 5).2
    · exact (nn 6).1
    · exact (nn 6).2
    · exact zn
  have hv : Model v := by
    refine {
      geo := hgeo
      nonneg := hall
      cyc := ?_, capL := ?_, capR := ?_, linL := ?_, linR := ?_, capPair := ?_
      rootCap := ?_, deg := ?_, rootDeg := ?_, cycleWeak := ?_, cycleHi := ?_
      totalLo := ?_, totalHi := ?_, rootA := ?_, rootB := ?_
      peakA := ?_, peakB := ?_, triA := ?_, triB := ?_, capZ := ?_, capLA := ?_, capRB := ?_, peakK := ?_, peakOrder := ?_, adjacent := ?_, wcut := ?_ }
    · intro j; simp only [vc,vs]
    · intro j
      simp only [el,es,ev_times,ev_cat,eqN,eb,neg_one_mul]
      rw [show 1/2 + -(s (j+1)+s (j-1)+b) = 1/2-b-(s (j+1)+s (j-1)) by ring]
      exact (hlin j).1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sp j).le)
    · intro j
      simp only [er,es,ev_times,ev_cat,eqN,ea,neg_one_mul]
      rw [show 1/2 + -(s (j+1)+s (j-1)+a) = 1/2-a-(s (j+1)+s (j-1)) by ring]
      exact (hlin j).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sp j).le)
    · intro j hj; simp only [el,es,ev_times,ev_cat,eqN,eb]; nlinarith only [(hlin j).1]
    · intro j hj; simp only [er,es,ev_times,ev_cat,eqN,ea]; nlinarith only [(hlin j).2]
    · intro j k h
      simp only [ev_cat,el,er,es,ev_times,et]
      rcases h with rfl|rfl <;> first | nlinarith only [(hp j).1] | nlinarith only [(hp j).2]
    · intro side
      cases side
      · simpa only [Bool.false_eq_true,if_false,ev_cat,eL,ez,ea,eb,zero_add] using za
      · simpa only [↓reduceIte,ev_cat,eR,ez,ea,eb,zero_add] using zb
    · intro j
      simp only [ev_cat,ec,el,er,es,sub_add_cancel]
      nlinarith only [hd j]
    · intro side
      cases side
      · simp only [Bool.false_eq_true,if_false,ev_cat,eL,ez,ea]
        nlinarith only [za,mul_nonneg hA (show 0 ≤ 69/200-b by linarith only [bHi])]
      · simp only [↓reduceIte,ev_cat,eR,ez,eb]
        nlinarith only [zb,mul_nonneg hB (show 0 ≤ 69/200-a by linarith only [aHi])]
    · simp only [eC]; linarith only [rLo,aHi,bHi]
    · simpa only [eC] using rHi.le
    · simpa only [eT] using totalLo.le
    · simpa only [eT] using totalHi
    · simp only [ea,eb,ez]
      nlinarith only [haZ]
    · simp only [ea,eb,ez]
      nlinarith only [hbZ]
    · simp only [JJ,ev_cat,ev_times,eC,ec,ePL,ek,eb,neg_one_mul]
      simpa only [show (5 : Fin 7)+1 = 6 by decide, ← sub_eq_add_neg] using pa
    · simp only [JJ,ev_cat,ev_times,eC,ec,ePR,ek,ea,neg_one_mul]
      simpa only [show (5 : Fin 7)+1 = 6 by decide, ← sub_eq_add_neg] using pb
    · intro j h
      simp only [ev_cat,ea,et] at h
      simp only [ea,et,ePL]
      nlinarith only [tA j h]
    · intro j h
      simp only [ev_cat,eb,et] at h
      simp only [eb,et,ePR]
      nlinarith only [tB j h]
    · rw [vz,va,vb]
      have h := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => (nn j).1)
      linarith only [za,h]
    · intro j; simpa only [vl,va,vs] using (show L j ≤ a*s j by
      nlinarith only [(hlin j).1, mul_nonneg (sp j).le (show 0 ≤ a+b-(1/2:ℚ)+s (j+1)+s (j-1) by
        linarith only [abLo, (sp (j+1)).le, (sp (j-1)).le])])
    · intro j; simpa only [vr,vb,vs] using (show R j ≤ b*s j by
      nlinarith only [(hlin j).2, mul_nonneg (sp j).le (show 0 ≤ a+b-(1/2:ℚ)+s (j+1)+s (j-1) by
        linarith only [abLo, (sp (j+1)).le, (sp (j-1)).le])])
    · simp only [ek,eb,ePR]
      nlinarith only [pk]
    · simpa only [ePL,ePR] using po
    · intro j root
      cases root
      · simpa only [Bool.false_eq_true,if_false,es,el,ea] using (adj j).1
      · simpa only [↓reduceIte,es,er,eb] using (adj j).2
    · intro u z' w hu0 hu1 hz0 hz1 hw
      simp only [vc,vl,vr,vs,vz,va,vb]
      have eLw : (∑ j,u*w j*L j) = (∑ j,L j*w j)*u := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      have eRw : (∑ j,z'*w j*R j) = (∑ j,R j*w j)*z' := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      have eCw : (∑ j,w j*w (j+1)*(s j*s (j+1))) = ∑ j,s j*s (j+1)*w j*w (j+1) := by
        apply Finset.sum_congr rfl; intro j _; ring
      have ew : (∑ j,w j*s j)+u*a+z'*b = a*u+b*z'+∑ j,s j*w j := by
        simp only [mul_comm (w _) (s _)]
        ring
      rw [eLw,eRw,eCw,ew]
      linarith only [cut u z' w hu0 hu1 hz0 hz1 hw]
  apply closeModel hv
  intro i
  fin_cases i
  · change (initial.l 0:ℚ)/denom ≤ s 0 ∧ s 0 ≤ (initial.u 0:ℚ)/denom
    rw [show (initial.l 0:ℚ)/denom = 5/64 by decide +kernel, show (initial.u 0:ℚ)/denom = 57/512 by decide +kernel]
    exact ⟨s0Lo.le,s0⟩
  · change (initial.l 1:ℚ)/denom ≤ s 1 ∧ s 1 ≤ (initial.u 1:ℚ)/denom
    rw [show (initial.l 1:ℚ)/denom = 0 by decide +kernel, show (initial.u 1:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨(sp 1).le,cellHi 1⟩
  · change (initial.l 2:ℚ)/denom ≤ s 2 ∧ s 2 ≤ (initial.u 2:ℚ)/denom
    rw [show (initial.l 2:ℚ)/denom = 0 by decide +kernel, show (initial.u 2:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨(sp 2).le,cellHi 2⟩
  · change (initial.l 3:ℚ)/denom ≤ s 3 ∧ s 3 ≤ (initial.u 3:ℚ)/denom
    rw [show (initial.l 3:ℚ)/denom = 0 by decide +kernel, show (initial.u 3:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨(sp 3).le,cellHi 3⟩
  · change (initial.l 4:ℚ)/denom ≤ s 4 ∧ s 4 ≤ (initial.u 4:ℚ)/denom
    rw [show (initial.l 4:ℚ)/denom = 0 by decide +kernel, show (initial.u 4:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨(sp 4).le,cellHi 4⟩
  · change (initial.l 5:ℚ)/denom ≤ s 5 ∧ s 5 ≤ (initial.u 5:ℚ)/denom
    rw [show (initial.l 5:ℚ)/denom = 0 by decide +kernel, show (initial.u 5:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨(sp 5).le,cellHi 5⟩
  · change (initial.l 6:ℚ)/denom ≤ s 6 ∧ s 6 ≤ (initial.u 6:ℚ)/denom
    rw [show (initial.l 6:ℚ)/denom = 0 by decide +kernel, show (initial.u 6:ℚ)/denom = 57/512 by decide +kernel]
    exact ⟨(sp 6).le,top6.trans s0⟩
  · change (initial.l 7:ℚ)/denom ≤ a ∧ a ≤ (initial.u 7:ℚ)/denom
    rw [show (initial.l 7:ℚ)/denom = 1/4 by decide +kernel, show (initial.u 7:ℚ)/denom = 13/50 by decide +kernel]
    exact ⟨aLo.le,aHi⟩
  · change (initial.l 8:ℚ)/denom ≤ b ∧ b ≤ (initial.u 8:ℚ)/denom
    rw [show (initial.l 8:ℚ)/denom = 103/320 by decide +kernel, show (initial.u 8:ℚ)/denom = 207/640 by decide +kernel]
    exact ⟨bLo.le,bHi⟩


-- Encode the row and its nonnegative multiplier in each leaf entry.
private def unpackTag (n : Nat) : Tag :=
  if n ≥ 1024 then
    let k := n - 1024
    .cut (List.ofFn fun i : Fin 9 =>
      if i.val = k / 512 % 10 then k / 5120 else if k.testBit i.val then 4096 else 0)
  else
    let a := n / 32
    let bit (x : Nat) := x % 2 == 1
    let j (x : Nat) := Fin.ofNat 7 x
    match n % 32 with
    | 0 => .g a
    | 1 => .cyc (j (a / 2)) (bit a)
    | 2 => .cycLo (j (a / 2)) (bit a)
    | 3 => .cap (j (a / 4)) (bit (a / 2)) (bit a)
    | 4 => .simpleCap (j (a / 4)) (bit (a / 2)) (bit a)
    | 5 => .pair (j (a / 4)) (bit (a / 2)) (bit a)
    | 6 => .rootCap (bit (a / 2)) (bit a)
    | 7 => if a < 7 then .deg (j a) else .rootDeg (a == 8)
    | 8 => .ehi
    | 9 => .peakLower
    | 10 => .thi
    | 11 => .tlo
    | 12 => .root (bit a)
    | 13 => .peakCompare
    | 14 => .maxCap (j (a / 2)) (bit a)
    | 15 => .peakCap (bit (a / 2)) (bit a)
    | 17 => .weakElo
    | 18 => .adj (j (a / 2)) (bit a)
    | _ => .tri (j (a / 2)) (bit a)

private def unpackEntry (n : Nat) : Nat × Tag :=
  let scale := if n % 2 == 0 then 1024 else 33554432
  let w := n / 2
  (w / scale, unpackTag (w % scale))

private def unpackWord : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => if n ≤ 1 then [] else (n%256)::unpackWord k (n/256)

private def takeNum : Nat → List Nat → Nat × List Nat
  | 0, xs => (0,xs)
  | _+1, [] => (0,[])
  | k+1, a::xs =>
    if a < 128 then (a,xs)
    else let (x,ys) := takeNum k xs
         (a%128+128*x,ys)

private def takeItems {α : Type} (read : List Nat → α × List Nat) :
    Nat → List Nat → List α × List Nat
  | 0, xs => ([],xs)
  | k+1, xs =>
    let (x,xs) := read xs
    let (ys,xs) := takeItems read k xs
    (x::ys,xs)

private def readStep (xs : List Nat) : BoundStep × List Nat :=
  let (key,xs) := takeNum 8 xs
  let (value,xs) := takeNum 8 xs
  (⟨key/18, Fin.ofNat 9 (key/2), key%2==1,value⟩,xs)

private def readEntry (xs : List Nat) : (Nat × Tag) × List Nat :=
  let (x,xs) := takeNum 8 xs
  (unpackEntry x,xs)

private def readTree : Nat → List Nat → Tree × List Nat
  | 0, xs => (.leaf [],xs)
  | _+1, [] => (.leaf [],[])
  | k+1, tag::xs =>
    if tag < 9 then
      let (l,xs) := readTree k xs
      let (r,xs) := readTree k xs
      (.split (Fin.ofNat 9 tag) l r,xs)
    else if tag < 18 then
      let (pivot,xs) := takeNum 8 xs
      let (l,xs) := readTree k xs
      let (r,xs) := readTree k xs
      (.splitOn (Fin.ofNat 9 (tag-9)) pivot l r,xs)
    else if tag < 64 then
      let (c,xs) := takeItems readEntry (tag-18) xs
      (.leaf c,xs)
    else
      let (steps,xs) := takeItems readStep (tag-64) xs
      let (data,xs) := readTree k xs
      (.narrow steps data,xs)

private def packed (words : List Nat) : Tree :=
  (readTree 64 (words.flatMap (unpackWord 32))).1

private def endpoints (b : Box) : List Nat × List Nat :=
  (List.ofFn b.l, List.ofFn b.u)

private lemma rebox {b c : Box} {v : Point} (h : InMass b v)
    (he : endpoints b = endpoints c) : InMass c v := by
  have hl : b.l = c.l := List.ofFn_injective (congrArg Prod.fst he)
  have hu : b.u = c.u := List.ofFn_injective (congrArg Prod.snd he)
  intro i
  simpa only [InMass, hl, hu] using h i

-- Each batch covers its starting box by certified bound changes and binary splits.
section
private def b0 : Box := ⟨![31744000,0,12300800,0,15713280,0,0,101580800,130785280],![45235200,36188160,26466560,36188160,44044800,20316160,22617600,105644032,131420160]⟩
private def d0 : Tree := packed [0x103b0c4708476c060c02803010e9fd68001f20997d6805042,0x19406c6c425c206c4c402b6c60493c40492c402b2c60491c4,0x1a5a1f3ad01c6da93d510e3babdd513cea0fc8130c09208d0,0x1c0290601909582d703e9dbc2d708a5f5a2db04e8fca3b508,0x1c416c605c38401a4c604a2c401b2c60391c404b0c466c060,0x1ed11c3babdd514aea0fc8131909208e09407a6c465c205e4,0x10480e3e2db04cdf9baab04ada2a3ad05d0caebad01c5adab,0x1a2c1c4039ef0c45a96c04990c029050684cad2d72394cbab,0x101bf96c60285c3c401cce3847cb4c602d5f2c401f2c2c602,0x1bdd50fadcea0fc812689f09206e490940591b6c40591b4c4,0x1e3a3ad38c4bda3b502c687d383b50181c6da93d50d9d83ba,0x101ea420279f09582d702eba9dbc2d706bde5f5a2db07a4a8,0x1c651c404818404d0c476c050c02a11cffd8001f21298d180,0x1809406e6c40295c2758206e4c40286c604e38404e2c40292,0x1e3b508c5d083d50bc28f9dd50ecea0fc8127a0921090a007,0x1d0c02b038ee1d2d701c6c0a2d74da2a3ad65eb83b503adce,0x18403e9b2c40f9284028cd2c60396c1840396c0c456a6c040,0x105a3a6c401b2d5c240d58205a3a4c455f6c654e68603f8c3,0x109d5a3babdd50b9ccea0fc8120c0e0920ac8a0a005e59094,0x1d7018eeda2a3ad52e8fca3b502b7f0caebad05dba6da93d5,0x101c0c403b08476c060c02906030289f09582d7028fc9dbc2,0x106d6c406d4c402b6c604a3c401c4c602f2c401f2c603b1c4,0x194dbad01a6da93d51183babdd513eea0fc8130d09208d094,0x1a2d705a4cad2d706c8ffd2db038394dbab03e5a1f3ad06ad,0x186018bc1c40390a184049bd0845cc6c03e90c0290501c7cf,0x1e6c40183f5820580d4c401c4c6c602e9a3c402e9a2c41292,0x1c3ad0dde83babdd50ff9aea0fc8126c7809206ef809404ad,0x193db02e2c5daaaeb02988dc6a2ab06ac84bda3b501bda0e3,0x1f21298d18001ea420204b9d199badb65ae9192db0287e3ee,0x1d2c40382840292c604e1c404e08476c050c02911cffd8001,0x110a0a007809406e6c40295c2758206e4c40296c604d3c401,0x1b5038dcee3b508c5d083d50bc28f9dd50ecea0fc81279092,0x103f8b08453e6c04080c02a03aee1d2d766c0a2d701a5eb83,0x1c401fad6c6039bf3c41a82c40381f284019e928603f8b1c4,0x1da80a005e6e09404cb96c44bb6843985c201b0c58205b7d4,0x1b505bea6da93d509e2a3babdd50babeea0fc8120ca80920a,0x12702eff199badb0185ce9192db02e688fca3b501d1cfaa93,0x18ef38450b2c404beb284058ef184058ef0844cf6c03de0c0,0x1c6c407a68401d9b5c201a59582058ef4c430b78619f68605,0x1ead8dc9107e8eea0fc811cdca092108ae0a0058ef0940587,0x108fe86da93d5079cc3babdd560]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![31744000,0,26466560,0,15713280,0,0,101580800,130785280],![45235200,36188160,40632320,36188160,29879040,20316160,22617600,105644032,131420160]⟩
private def d1 : Tree := packed [0x1c40582c402f2c603d1c430c603a0c42bc076c070c0270301,0x1bdd513cea0fc8130a09208d0940696c406c4c401c6c60583,0x1d707b3b7e2d3038f9dc3b50a85a1f3ad01a6da93d510e3ba,0x192c601e1c402b1840490c43bc00186c070c0280605eea8f2,0x112cea0fc8130c09208d0940696c40694c40693c406928402,0x1edf9baab038da2a3ad04f0caebad03e6da93d51083babdd5,0x1c00186c060c0290503e4fba2d702e6e092d7038394cbab05,0x106b4c401b6c60593c422c404e28403d2c602e1c402e0c41b,0x101e6da93d51183babdd513cea0fc8131809208e09406b6c4,0x1c2edaaeb0193b7e2d303cadec3b506a8e3a3ad038bfaa3b5,0x1c050c02b0aefaf8001f21298d18001ea420207aac3e2d704,0x104c3c402e2c401e28402f28603f18403a0c450843bc00196,0x1a0fc8128b0920de0a007a09406e6c402d5c206e4c402a6c6,0x1a3ad018c8cf3b504d0caebad07a5d083d50ca28f9dd50fce,0x1c6998001f212c1e780039f420488c492d701e9ca82d74da2,0x18403b28611c403c18401e0c401f0844bc001a6c040c02a0a,0x1920ce0a007a0940786c402a5c20784c403b6c603d3c403d2,0x1f3b5068de6c3b506a5dd93d50ce29fbdd50feea0fc8128f0,0x1bca08417dbc074e6c03cf0c02c068ac3e2d76ea8f2d76eb8,0x1c603bca3c403bca28434b386029be28602ebc1c450e18403,0x1e0a005caf09420bcc6059bd6c40283f5c205bc84c401ffe6,0x1d5099083babdd568ead8dc8509fdcea0fc811fadc0920af4,0x1c3e2d729eea8f2d77caf9dc3b5038390faa3b5068dc6da93,0x103958a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![31744000,0,26466560,0,29879040,0,0,101580800,130785280],![45235200,18094080,40632320,18094080,44044800,20316160,22617600,105644032,131420160]⟩
private def d2 : Tree := packed [0x1e3c40284c605e2c405e1c407e0c42c802bc001d0c0240506,0x1d50ca691cdd50cadf59c812bf09207f09407e6c407e4c407,0x101b0c027020480e3e2db0d91aba8ab0480e3c3ad07e8eeb3,0x107d4c407d3c405c2c401b28422c606d1c407a0c41bc026c0,0x109e7e4a3d50ca4e6add50dadf59c812ce09208809407d6c4,0x14447e5f2d702a0e3e2db0cb1d4f2a302e5a1f3ad438ef3f5,0x101b0c0294cc480184cc4801412c1e78003b912c1e780039f,0x1c426c607a3c404a2c403828452c606f1c40780c41bc026c0,0x18bc3d50bc3f8add50dcdf59c812bd09207f09407c6c407c4,0x1b3a1c8ab01b2a382d34eb8f3b501e2ead3ad24a2f3b50b87,0x1c401d1840380c404c08426c001a0c028020501a9e7b2d70d,0x19c812da09208809407c6c407c4c476c606d3c40692c405b1,0x1a301e7cdf3b50280e3c3ad08e7e4a3d50ce4e6add50e8df5,0x112c1e780039f444cf7b2d70385f5a2db6bc1d2db0b92acb2,0x1d0c42c8026c001b0c02906a6801806a6801412c1e78003b9,0x19407d6c407d4c426c607a3c40782c412c604c1c402e18407,0x1b1dac3a50bc78bc3d50bc3f8add50dadf59c812bf09207e0,0x12fd182d701e482e2db03b2c9a28b0ab2d1a2a3499af3b501,0x186c604c3c404c2c402d2c603f1c403e0c476c060c02b0402,0x1d5a14afcacc113aea0fc8130809208e09406c6c406d4c402,0x18d94dbad01a6da93d51083babdd54792fd952f82a5892eb9,0x1abcaa2d707e39bd2db528884d503cc8cf3b508e5a1f3ad01,0x103d3b2c42fe2c603d8e1c402e9d0c417c6c05de0c0310105,0x1b094049596c401dce5c404a084c430a6c65aa3c40385f384,0x1b2858901d4cafcacc17dead1ed811ed8c09213cda09805e3,0x18da4e6add50195c8adacd501d4c882ed950ac9e1fd8523cc,0x1d37fec8cf3b503b089a2b3a9048185a1f3ad39c6db85a508,0x1cdf4d70493ecf7b2d70487a1e7d2db0fb381b2a343e780c4,0x1c602f3c402f2c432c622860581c405808401a0c02b030bc1,0x1cdf59c812ad09212a09807d09405e6c40295c405e4c402d6,0x19a8dd502a7bdbcd5028792fd95028afcacc102aad1ed8103,0x1f7b2d709c5f5a2db5381b2a305ec8cf3b505a1a283ad0b84,0x103dba28402a2860582d1c40582d08407e6c06ff0c02e01cc,0x187b6c47da68447b5820587f4c402a6860582d38401a7b2c4,0x1c103b1aad1ed811cbbb09212e1e0a002ebf0980589809404,0x1d3d5048484e6add505c8d98cd503abead8dc9503abeafcac,0x185f5a2db0acc8cf3b508e5a1f3ad0699e7e4a3d501838691,0x156c070c02e12c1e78003b912c1e780039f4205ceb28adb07,0x1c40296c60393c473840492c40292c60491c402c0c401e084,0x101cad1ed81108ea0fc8130c09208d09406b6c401c5c406b4,0x1d50e83f8add501c89cbcd567e49d956792fd9501eafcacc1,0x1d703cfd182d708a482e2db04ceb8f3b508a2ead3ad278bc3,0x1018ef7c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![31744000,0,26466560,18094080,29879040,0,0,101580800,130785280],![45235200,18094080,40632320,36188160,44044800,20316160,22617600,105644032,131420160]⟩
private def d3 : Tree := packed [0x107d2840282c602e1c402f18405d0c436c00190c02a020506,0x1cdf59c812cc09201c09807f09407d6c407d4c443c407a384,0x1ab278c82ab68e3a3ad4afc8bad0be7e4a3d50ba4e6add50b,0x1b912c1e780039f424a9ea2d767e5f2d70dc4b7daab47f2ba,0x18401b2c603b1c402f18406a0c426c001a0c02912c1e78003,0x10dadf59c812cc09207f09407d6c407d4c443c407938407d2,0x1ab01c78c82ab26f5e3ad48e6c3b50ca78bc3d50bc3f8add5,0x146c070c029040269af82d70be4b7daab229c8aab01c7f2ba,0x1c4c4168606b38406b28401f2c60291c402c18404d0c41bc0,0x1d50ca3babdd50e8ea0fc8129b09210a0a007b09406c6c406,0x10285bac2d702cda2a3ad01b0caebad01a5adabed07e6da93,0x104b0b18401e1a0c402cf908408a6c056d0c02801e681d2d7,0x1d8c6c404d8c4c428a68604b0b38404b0b28404c2c623e286,0x1d506d0e4e6add51abfd09210bcb0a00e93b09804dc909404,0x18a9ea2d712c7e5f2d70c8c8cf3b544d0a8b3b5079ca7e4a3,0x1e0843bc036c00180c02912c1e78003b912c1e780039f423e,0x106e09406c6c406c4c406c38406c284328606918402c0c403,0x18bc3d509e3f8add507cea0fc8103cdf59c8125f0921790a0,0x1020549af82d749e7b2d74c93e3ad2d85dbad21e89bed0ac7,0x1e28411f28604d6b18401c0b0c40396808415b6c05bc0c028,0x1b09804efe09404e8a6c404e9a4c404e8a38402dac2c4028d,0x1a3d506d8e4e6add501dacea0fc811bade09210c180a00aef,0x10fd0fce2d714acf7b2d722a8e3a3ad03cafc8bad07ecc7e4,0x106d0841bc016c00180c02312c1e78003b912c1e780039f42,0x118f0a006d09406d6c406d4c406d38401d2c405828406d184,0x1020bc78bc3d509a3f8add503cea0fc81078df59c81259092,0x102b8f28401c6d28603e2a18403e2a0843796c03e90c02904,0x105a986c40290f5c205a9848401c5e68603e3938401aaa2c4,0x108f3e3babdd50aabaea0fc811f8380920da780a005c3b094,0x1a2d757ac8cf3b50ad0caebad02abf0a8b3b506b4c6da93d5,0x1f3b28404f3b18404f3b0846bc0c02d02b2ace0e2d75babca,0x1b09404f4f6c460b5c204feb4844bf7862ac68604f3b38404,0x1cafcacc1029eaad1ed811bffe09212b8c0a003c4e09804fe,0x1d50fe0db9dd502f0ead8dc9571a8bbdd9145aad8dc91038f,0x18cf3b513c0cd83dd06a1e7e4a3d564e4e1b3d5048de4e6ad,0x1c1e78003b912c1e780039f420390fce2d706b098d3d5168c,0x101c2c401e28402c28603a18403a0842bc026c00180c02b12,0x1a019b09806a09405e6c40195c2758205e4c402c68603a384,0x18de6c3b506878bc3d505c3f8add504e0db9dd522e0920ca0,0x104aef7c2d7018fd182d7018eb8f3b504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![31744000,18094080,26466560,0,29879040,0,0,101580800,130785280],![45235200,36188160,40632320,18094080,44044800,20316160,22617600,105644032,131420160]⟩
private def d4 : Tree := packed [0x10683c402d2c403b28407f18407f08436c00190c026020506,0x184e6add50c8df59c812cc09207f09407f6c407f4c401e6c6,0x1d728ffd2db0ee4b7eaab478c82ab2aa1b3b50ce7e4a3d50b,0x1d08426c001a0c02712c1e78003b912c1e780039f4227e5f2,0x1f09407d6c407d4c40196c606b3c40392c403b28407d18407,0x1ab68e6c3b50ca78bc3d50bc3f8add50dadf59c812cc09207,0x1280249af82d7629bfaab0ac4b7eaab01e7f2baab02878c82,0x1d8a28403aaa1c401b0c18431b0c404a9b08412a6c05fb0c0,0x104dbf09404db86c404dae4c402c68602e0a3c401f8938404,0x107eee7e4a3d506b0a4e6add51abe809210c7e0a00dcde098,0x1e780039f426af9badb04e8ffd2db02ec8cf3b50290a8b3b5,0x1b28406d18406d0841c8016c00180c02412c1e78003b912c1,0x125909218f0a006d09406d6c406d4c433c406a38401a2c405,0x1280402050bc78bc3d509a3f8add503eea0fc8106edf59c81,0x101b6c605b3c405b2c4328601d1c404d18406b08446c070c0,0x183babdd50ceea0fc8127f09212f0a007909406d6c406d4c4,0x1e49bdb01ad80e2db01c7cdf3b501aaa1b3b509a6da93d50b,0x18404ada18404ada0841f8c8056c07bd0c02801cda49adb20,0x1f09404ada6c404c8d4c43ed68601e593c40289d38403eee2,0x1e6a7c3d507d984e6add51ada80920ec5b0a010b6a09804e0,0x1badb338e9192db3fe3ee93db67a7cdf3b54ccaa1b3b505e1,0x13c8036c00180c02912c1e78003b912c1e780039f424ab199,0x1d6c406d4c4368602f3c403b38406a284128606c18406c084,0x1c3f8add507eea0fc81038df59c8125c09217c0a006e09406,0x104024ea88adb2dabf2db299af3b528e6c3b50ae78bc3d509,0x186c603f3c432c403c28402c28604b1c404b08476c050c02a,0x1fc8129c0920de0a007b09405c6c401b68402a5c206f4c403,0x1db01ec8cf3b504b0a8b3b506e6da93d50cc3babdd50ecea0,0x1e08456c060c02a00030101cce0e2d701ebcaa2d702cda49a,0x1758206c4c40396c603a3c40392c401e28601e1c403918404,0x1cdd502a2bafdd512eea0fc812fb09202f0a008c09406c684,0x1db018e9192cb07aadbb3b504b1d883a502e6e183d50de3c2,0x102838672860691840690840190c02d04b0a1badb06aa82f2,0x1a007b09806d0940686840185820684c4568604d3c404d284,0x148d98cc506aad8dc8502aafcacc1038ad1ed8125909212c0,0x101b0a8b3b503c7e4a3d503a691d3d507a4e6add562bafdd5,0x1a18404e8a0847af0c02e02ea82f2db53c282db01cc8cf3b5,0x1c1848401cfb78635d68604c6938404c6928401a9a38604e8,0x19804e8a0945bc6c403ebb68424dac601c4d5c4038594c401,0x1a0dcc13f8c83fd8173ead1ed811b83c092118ea0a003bff0,0x1e4e1b3d504d1a6f4fcd505fae6d7cd954caa9fed9103a8ac,0x1e08401d0c02b44b3c282db58efb1e3d502d9a7e4a3d502d2,0x19ac601a5c404a4c404a38402828405838604f1c401f18406,0x1a0dcc101cea0fc812780920ff0a003c09807809405868401,0x193d501c080ddd50a86f4fcc50cc6d7cd8503cea0fc9102ac,0x112c1e780039f425199badb01ae9192db03e3ee93db068d94,0x18a828602d0e18402d0e0840ac6c059d0c02d12c1e78003b9,0x101a4c58204cc94c401fbb68602d0e38402d0e2841bb38602,0x1aad1ed811bcf909209f390a012aba09804f5e09404cfc684,0x1d504eca3f8add502f9c0db9dd539a89cbcd536ead8dc8539,0x1d182d769eeb8f3b50db0e6f3d5038d8de6c3b504c1e78bc3,0x103938ef7c2d76acf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![31744000,18094080,26466560,18094080,29879040,0,0,101580800,130785280],![45235200,36188160,40632320,36188160,44044800,20316160,22617600,105644032,131420160]⟩
private def d5 : Tree := packed [0x143c405f38406b284138606b18406b08426c070c024020506,0x18504eea0fc8123f09216c0a008c09806b09406b6c406b4c4,0x1e78003b912c1e780039f420ae7e4a3d508c4e6add52ad8dc,0x105f38406d2841386128606d18406d08416c00180c02512c1,0x1fc81068df59c8125809218e0a006d09406d6c406d4c453c4,0x112b6c06a90c02d0bc78bc3d509a3f8add52ad8dc8504aea0,0x1848404c5a38404c5a28415a3860bb28604c5a18404c5a084,0x1b5c09804fb809402ddb6c401e7e68403d7e5c40480a4c445,0x1cad8dc854fcafcacc103fc8ea0fc811bece0921084a0a006,0x1f5059b88b9f2d5078ce590ecd546a7918d9512ca80d2952a,0x1d0842296c05bb0c02b01aa8cd5b3d551c7fcb3dd4ba6faa3,0x1a8d4840da78601af83c403bee38404e6d28404e6d18404e6,0x104f0f0940385f6c401e0e684049df5c439f58402be94c402,0x1e51acad8dc9104eaeea0fcc11bb3f09210fab0a003f3d098,0x1afa3d70fe7e1a3dd07e1e8a3b39506c6e4f48d9514a691ab,0x10ea6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![31744000,0,12300800,0,29879040,20316160,0,101580800,130785280],![45235200,18094080,26466560,36188160,44044800,40632320,22617600,105644032,131420160]⟩
private def d6 : Tree := packed [0x1c41182c603f781c403f780c425cd805286c058e0c02a0603,0x18cc603c986c401f7b582048884c408b6c603ffd3c403ffd2,0x1a6e3babdd50e8fcea0fc8125abd09202d3809806d3b0943f,0x10694c2c0bbab03ce86fabbbd01eaefeebbad31d3fdfbb50d,0x18001f21298d18001ea42020505b8e4cad2d701d9c0e3e2db,0x10483c40482c402f2c603f1c403f0c40186c050c02a11cffd,0x1920dd0a007b09406e6c402b5c2258201c4c405a48402f6c6,0x1f3ad04e1e193bd07c5d083d50cc28f9dd50feea0fc812990,0x198d18001ea410402eee1d2d703a6c0a2d7018aaa83b529e0,0x1a6c603e3c403e2c40492c60381c40380c40186c040c02a12,0x12a90920ac0a007c0946cc606b6c402c5c201d4c405c48403,0x1e9e0f3ad0581e193bd0785d083d50d828f9dd510cea0fc81,0x18455e6c03c80c02b04cae882d70287dfd2d701edbad3b501,0x1c401d3a38402f4c2c402b982c602f4c1c401c990c401abb0,0x1b6c401d585c206b58201e2a4c403cb948402b986c601a1a3,0x183babdd50bd68ea0fc812188f0920aa390a005f2809405ad,0x1c9dbc2d7018ccdbad3b503e5c1e193bd059486da93d50a87,0x18001ee13fdc08003d50ec4808001ce4402d7d09582d7029a,0x1c402c0c0c407dd806ff6c032f0c02a0feb8e8001f207ba9c,0x18402e9e6c601b9c3c40187838402c0c2c402e9e2c602c0c1,0x1b09208a6a0a00688f0940ffc86059ab6c401e8858205aaa4,0x1e59493bd05a0869993d50ac1e2e9edd50cd5eea0fc812289,0x1d0c02a050602ae909582d70385e9dbc2d736f1e583b5059c,0x1b4c2c442c28466d2c60390c1c40390c0c4149d8051b6c046,0x194068de6c47bc5c2018e958203f784c45cb3c4039ad38403,0x1b50c9bc3babdd50e97aea0fc8122a4c09209eb90a0068de0,0x1a2d772c4cad2d701ebc2ce9bbd029885adabed01dcd3fdab,0x1f207ba9c8001ee13fdc08003d50ec4808001ce44058887cf,0x1f1843ee0c403a0c08423ed804bb6c04490c02b0feb8e8001,0x18203f0d48411b68603df938403b282c42d92840392b1c44c,0x1f58ea0fc8120eed0920cb4c0a005eda09405eda6c402a4a5,0x10e92bce3d50ac682e9edd50194c4d8ccd10194cce99d810c,0x18001ea420205049ca7cfa2d702cec6bad3dd03a3b2abfbb5,0x1c671c4518403f0c4708476c040c02a11cffd8001f21298d1,0x1a09406f6c40385c2258206f48402968604e38404e2c40292,0x193bd0985d083d50c828f9dd50f8ea0fc8128d09210c0a007,0x198d18001ea4104028ee1d2d702a6c0a2d76aaa83b503c1e1,0x104e2c401f2c671c401818420c404c0841d8076c040c02912,0x128c09210e0a007a0940786c40395c206e48401f68604e384,0x1e7dfd2d703e1e193bd08c5d083d50c828f9dd50f8ea0fc81,0x1bbc1c402a1d18404dda08425c6c051d0c02b028ae882d702,0x18401aed5c4059bc4843ea68604dda3840ad2c404d2c28402,0x1a3909210d980a044d098059bc09401c9ccc604c5d6c417d6,0x1059fc6d8ecd502f4a6d8ecd10893ec83fd813beea0fc811d,0x1d50ec4808001ce4474f3bae3d57cc1e193bd06e586da93d5,0x12d8066c060c02b0feb8e8001f207ba9c8001ee13fdc08003,0x102b58405948405938404b2c4628404a1c4718470c404a084,0x18c83fd8103aea0fc812990921180a007b094028c8605f6c4,0x1b593d504a6e4a3dd0492bce3d505ec83fd850ee4d8ccd109,0x101c9dbc2d701d3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![31744000,18094080,12300800,0,29879040,20316160,0,101580800,130785280],![45235200,36188160,26466560,36188160,44044800,40632320,22617600,105644032,131420160]⟩
private def d7 : Tree := packed [0x1d2c601ded1c401d4818403b2d0c45f96c045a0c02a050603,0x153e5c27cf582059fa4c4028ba6c60393f3c40393f2c401ec,0x1bdd50bea8ea0fc8120efb09209f5f0a005edc09405def6c4,0x1d2db02cce1e193bd01e882ce9bbd04c5e6da93d50a9883ba,0x103d50ec4808001ce4401aa87cfa2d703aea4cad2d73dc8ff,0x1841d8076c040c0290feb8e8001f207ba9c8001ee13fdc080,0x1820594c4768604a38402f2c401c284728603d1c4618404a0,0x10fa2e9edd512aea0fc812ae0920ea0a007d09407d6c403a5,0x1ea42020506e7cfa2d701e5a8bbbd02a6bad3dd0492abfbb5,0x1828604d1c404d08476c040c02b11cffd8001f21298d18001,0x1c68425c203858206d4c40286c673c403f38462c403f28402,0x1d50bc28f9dd50ecea0fc8127b09210b0a007809405a6c401,0x104028ee1d2d70286c0a2d76aaa83b503a1e193bd08e5d083,0x1d28602a1c401f1840490840186c040c02a1298d18001ea41,0x106e6c402f5c206e4c402d6c601a3c403838403d2c4528402,0x10885d083d50ca28f9dd50faea0fc8128b0920ed0a007a094,0x1c057f0c02d038ae882d702a7dfd2d76dbad3b504c1e193bd,0x10492c404e5f28405f28603dcf1c4018d918404ea80842786,0x105a0c09401ae86c403f2c68402adf5c4059084c404ea8384,0x18cc102c3cc83fd8137ead1ed811dbfb092118680a01fb098,0x1da93d502fba6d8ecc505cda8bbdd8558cea0fc9105cdaaa1,0x1c4808001ce4429909582d74489dbc2d74c8080dbbd05e5a6,0x166c050c02c0feb8e8001f207ba9c8001ee13fdc08003d50e,0x18405d48404c38432c404928401928603c1c401818404c084,0x1fd8103cea0fc812a90920ef0a007c09402fc8605b68402d5,0x1bbbd6080dbbd03f2abfbb50f84d8ccc502ac83fd910cec83,0x18076c040c02a01f09582d703d3b593d502a6e4a3dd01c5a8,0x1a58405a48405a38405a2842386128621c405818405a0841d,0x1a0fd810ecea0fc812b909210b0a007d09401e6c403b68401,0x1bae3d50587fcb3dd0393fec3d50fa390ccd54ad8dc8503ae,0x10593]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![31744000,0,26466560,0,20316160,20316160,0,101580800,130785280],![45235200,18094080,40632320,18094080,32180480,40632320,22617600,105644032,131420160]⟩
private def d8 : Tree := packed [0x1d9f0c408cd8045f6c017b5c04e80c02b060fac928001d141,0x1e1e4c401b1a6c603b0c3c403b0c2c401fcb2c602b381c402,0x18125b680920394909806d5a0940ebcc604d3b6c45c858204,0x1ad049ae2c1b3bd01f9aee3dbad0daac3f28dd50dbfaea0fc,0x102069387d9b2d70393ef80a2d302b792c1c3a902b0eac1e3,0x1c072f6c004b5c036a0c02c0aefaf8001f2118c958001ea42,0x1c6c602ecd3c402ecd2c403bea2c601efe1c401efe0c413bb,0x195c0940bdcc6039086c40292b68401b9b5c205ae84c402c1,0x1fd83d50b8da2c6edd50dccaea0fc8122d0c09206b990a006,0x1aaa9d2d718f1ac93b501f9eac1e3ad04eaa2c1b3bd0490e5,0x1d0c02b0ac6998001f212c1e780039f4203d4a9f3e2d70391,0x192c403dce2c601d9c1c401a080c439c084189bc07db6c032,0x1c6c401b9e684019e85c205b6a4c403a296c6029493c40294,0x1e2d78dd50df5eea0fc812395c09205fbc0a006a1f09403fc,0x1a4aeddb2d775a8f993ad05a1f3d283b503c6868a93d50bb9,0x10595cbd4e2d701a2e0c3e3b702]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![31744000,0,26466560,0,32180480,20316160,0,101580800,130785280],![45235200,18094080,40195840,18094080,44044800,40632320,11308800,105644032,131420160]⟩
private def d9 : Tree := packed [0x176e2c601fbe1c40382a0c404ed8007bbc05c90c02f010205,0x1940bccc60498f6c402cde5c40491f4c4049ce384049ce2c4,0x1ecc536cbf9ad850585cbe5cda914bbd09219e7c0980695b0,0x1dff3d5059c84e0ddd536c6b28cd501d2aa9a9d9501d2a891,0x1cde0e3a901b389e0f3ad01dce2ce9bbd02a78ebe9bad0187,0x1a0c02e0305cf87d9b2d702e2efccc2d30585c080dcd304df,0x101c6c604a3c404a2c401f3c603e2c602f1c402f0c416c001,0x1f59c8127f09213909807909401ecc604d6c402d5c405d4c4,0x1c29cd502e9aaad9502e6b28cc5018a9a9d8502ece99d812d,0x1e2db02f0bfb3b508c5e183ad01a382b3f507e4b6edd503e5,0x1c40382c603d1c403c0c466c060c02a0003e7d9b2d705e0e3,0x18130a09208d09406d6c40384c403d48402a68604b38404b2,0x1abad44d4a3b566dcd3d50c83bdcdd504e2d78dd513eea0fc,0x1d704a0e3e2db0391aed3a903e7faf3ad05b0f7ebad018a87,0x1840188c28603c2f18403c2f0841afbc07ed0c02d0987d9b2,0x196c401aea58204c5f4c464f68603e6c38401a482c402c2d2,0x10183ece99d811ba6b0920dc080a00ddcc09804eeb09404d9,0x105a5a4e0ddd501ddc2d78dd50183ead8dc950183e981dcc1,0x1d9b2d747a9e0f3ad5981e193bd7582ce9bbd05a7a6a893d5,0x1c02912cf908003b912cf9080039f420181ca9692d701ab87,0x105c38404a2c401a2840182c604a1c4518404e0c416c00180,0x1add522909212b0a014f09806909405f6c405a4c454843686,0x1b2d70189d292d701a891b3ad71c5fbad08a78bc3d509a3f8,0x18d8013d6c01c95c05fe0c02d010213fdc08003d5410189ae,0x1844d96c603a483c403a482c41dc2c603b2f1c403b5c0c406,0x198a09805e2c0940181ecc603c1c6c45995c431c4c403bfd4,0x1d501ace6a2bcd50280c4b7bcd503adace99d8120b1f09213,0x1d304feb28ea3a90395c5a8bbbd01c9ee9cbbad0897e4908d,0x1bd801286c00fa5c061e0c02d0304da87d9b2d702a98fccc2,0x101aa96c602c6c3c402c6c2c455e2c6039af1c40381a08404,0x19cb09805dfc09462acc603eab6c46595c402c4c403ee9484,0x18dd507a6a2bcd5038883c7ccd5038fcce99d8120a0f09214,0x1e3e2db049db28ea3a90499c5a8bbbd6fe9e2bbad08afc490,0x18404cbe08409d6c01de5c055e0c02705bcc7d9b2d70298c0,0x152e4c403f8f48404cbe38436e2c40494f2845c91c403efc1,0x119e3b09210c5c0a00d96909804cbe09404cbe6c401fbc5c4,0x14305a0c79ef3d502baa88ee2d506a4c4d8ccd515cea0fc81,0x1b5c058d0c02c12cf908001d112cf908003b912cf9080039f,0x1a9838403a982840184b2860296f1c40192918403a980841d,0x1f09804f8c09404f8c6c470c58204adc48474b6c610868603,0x1cdd501d1c68a8cd501d1cce99d811bdec0920cdee0a00fd6,0x1a1abbd049ba78bc3d532a6a1f3d50488a3f8add502c8c2cf,0x101d2c9aeb2d701cca9d292d702bca3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![31744000,0,26466560,0,32180480,20316160,11308800,101580800,130785280],![45235200,18094080,40195840,18094080,44044800,30474240,22617600,105644032,131420160]⟩
private def d10 : Tree := packed [0x103bdf2c4029cf2c602a591c402a590c4018190c02b030102,0x103f586c402d3e5c401a9f4c40399c484018496c603bdf3c4,0x181dcc101deaad1ed8120b6b0920ef7809805e3a0945fdcc6,0x1e193bd069f84e0ddd501dea7a1fcd503c9a8f28d9503c9a9,0x1a08ceaf2d704caa1e7d2db028ad0bfb3b506fbe5e183ad41,0x1ad82c401e4f2c6039081c402eea0c44196c050f0c02c0003,0x1e09404f4f6c46ac5c404fd94846bf6c65c868603ad838403,0x101bbc792fd95029d8981dcc10daceea0fc812698a09206e6,0x1f3ad02a3d2ab93b56cc6dcd3d50b8c83bdcdd561a99fdd95,0x1eaf2d704e8a1e7d2db7ceff0d3b501b7ecd4e3a905a2a7fa,0x1c4029ec2c601eef1c401f9f0c40dd6c06180c02c040581cc,0x1c6c402ebf68413a5c20497a48401afd68602e8e38402e8e2,0x19578c981dcc11eeb909201f1a0a01781d09805bf909401ac,0x193bd01e2c5fbe3d504dbe3d0fdd504e6c29fbdd578c9b3dd,0x1dbe2d702f692e9d2d310b0bfb3b504d3e9e0f3ad02cce1e1,0x1c384039ec2846aa2860390d1840390d08461b0c02c04bd8b,0x105a9b09427ecc604e686842fb5c404e2b48401c48686039e,0x103e988bcfcd103e98c83fd811df1c0920cdab0a00bc78098,0x102a5e1e193bd01d9c7dff3d50295a5fbe3d505c384e0ddd5,0x1faa2d701ddcceaf2d762b0bfb3b51bc9e0f3ad4284b2d3dd,0x101a2e2c603d5a1c403d5a08448c6c051f0c02f000301cdd0,0x1a6c444a5c404ad94c446f48401eed6c602edc3c40389b2c4,0x1fd95019fcad1ed810ea4eea0fc8125acd09206f0f0940587,0x19dc6dcd3d50bbbc3bdcdd55e87e1dcd541e5c29cd5178792,0x1d3b52c89c684c90682e3a1d3ad34adeedbad3ac0f4edb501,0x1c02c0402e3eceaf2d707aac5f5a2db25c7dd84c303aeaff0,0x10393840392c40182c601a28602b1c4518403808416c00180,0x18981dcc12880921ef09807909466c404b68405a4840296c6,0x1e193bd01c5fbe3d506a3d0fdd506c29fbdd50189b3dd9501,0x1c02e04cbdbe2d70683dcd2db02b0bfb3b506a5e183ad0281,0x1e6c2c401a8928401c8b28602c0b1c44ea184038ed0846bd0,0x19805a9f09404fda68444a5c404d4f4845cb686038ed38401,0x1ed85428981dcc103ae8c83fd811df4a0920cd2a0a00bf7d0,0x1dff3d502ebc5fbe3d505d4c4e0ddd503ae88bcfcc5428a9f,0x101f7cceaf2d74a90bfb3b502c2c1e193bd31c4bdc3dd59e7,0x1a4e1c40285818404a9e0841dc6c058d0c02f01e5d0faa2d7,0x104f1b684039c85c40495f48404949384049492842ab38602,0x1dcc109adec83fd811f88f0920efd90a0018cc09805c4b094,0x1d5c2d509ad86d8ecd50186a8bbdd9554ea9fed850186a981,0x102b78382b3f522a08a93dd04a2ce9bbd5de7fcb3dd01b0e9,0x1039f42018fb0faa2d761c080dbd72ba080dadb37e7e1a3dd,0x1b0c40292d08414f6c05fb0c02d0112cf908003b912cf9080,0x191c48401fe86c60295d3840295d2c401f8c2c60293f1c408,0x1cad1ed811fcb909217d1d09805d090940494a6c41be5c404,0x1c3d509f2c38fadd50ac89cbcd57be9dabd957be981dcc10a,0x1bed2d301add3ba93b503fd8891b3ad02f8d1c5fbad76a6d4,0x191c401ee908465d0c02c048efeb2d703eeafb7b2d704b6b3,0x1b7d48402cbe68601ee938401c9f2c424a28402cbe28601ee,0x1a015deb098058af09404b9f68405a5c2019ed58202a4c404,0x1f3e5a3d3d505dfa3f8add503ae81afcdd51cc5e0920791d0,0x101a6d3ba93b503f192f383b510f2e7e3d501cba78bc3d501,0x103c5eefeb2d701d1efb7b2d7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![31744000,0,26466560,0,32180480,30474240,11308800,101580800,130785280],![45235200,18094080,40195840,18094080,44044800,40632320,22617600,105644032,131420160]⟩
private def d11 : Tree := packed [0x1a6c055d0c02c12969b8001d1410403010213fdc08003d541,0x1c1c6c60493f3840493f2c401da82c603eb81c403a5b0c439,0x10697a09402beccc6158c860381e6c40493c5840596f48401,0x1add509f78a9c8d9509f788a0ecc103dbadf59c8122d9f092,0x1cbb3a902c088a2f3ad0298c98c9bad75e6aba3d50292a380,0x1c02c0001dccbdbe2d704a7b2e9d2d30385d3ee83b503cfac,0x106e48404b6c602c38402c2c403f2c60381c40380c436c070,0x1a0ecc129909211b09807b094028cc601bc8603d68402b5c4,0x1b3bd03c6bc93d506c394fdd502eaedfd9504a8f28d950788,0x14105a1abc3b7018ceaf2d70681e7d2db058882b3ad0381bf,0x1738406a2c405a2c602b1c40480c40180c03110fa808003df,0x11c80920b9098099094059c8604868405a58405848401e6c6,0x1fd954c95bc9551acf5a14d85ac9105e8a0ecc1078df59c81,0x183bd4db2d5a507a7fbd5b503879ef3d503c697f3d507eaed,0x1c307f2d1e3b503a8b1a4c907c78683ad01a5b3b3dd01c1a7,0x1d0c405fd8029a6c00fa5c04de0c02c08848e82cb06e3ec94,0x1b2c5840489d48420e68603e8f38403e8f2c403a3d1c403a3,0x120c8e0920be890a002b9c09805e6c094728c8604e6868403,0x1018aae9cbbad06d786bcdcd504f6a6bcdcd10bcd8c83fd81,0x1d735aceaf2d701eee2c7f3d701dbe1d5f3f501dfa5a8bbbd,0x18603fbb18403fbb08431c6c007d5c047a0c02c02cfd0faa2,0x18de68403e1f58404a5948402fc938403de82c41db28429e2,0x18ea0fc812287809208a6f0a019d0980688b09401ef9c8604,0x1a1d5f3f5049a85a8bbbd0c90e6bcdcc50c90ec83fd810197,0x14377e18cbbb724eceaf2d702f8c2c7f3d703a8e882d2cb3f,0x1b0c02c07030112cf908001d112cf908003b912cf9080039f,0x1c403ea92c40182b2c604adc1c403b2e0c4019c801db5c077,0x18603c9c684048cf5c401fe858404d3b48401cbb6c603ea93,0x1fdad950c9688a0ecc12295809201d5b098068b809401ec8c,0x1c3a3a902a587f293ad0187e3a183bd0a838b94dd950292e8,0x1e0c031064ae3deb3b703dc8fb7b2d703b7b3bed2d305afac,0x1c603cea3c403c9e2c404dc91c402afb0c40cabc01585c072,0x19206fc9094019d8c8604fa968406d0e58404edf48401aca6,0x1f58c8503d6f1ab85a109ebebe5fd8106a9ade3dc811ce790,0x13be7f2bbad07fda792fcd501eee5b3ecd535e9ac9d952e8c,0x1c3a3a96ea7f293ad35e5b3b4c902eec3a1abbd27a1db9bbd,0x18cc4e2d704a0b0d6d2d32e83edb4d303a8b3aac4d505f2cc,0x1c48401b38404c2c452c604c1c402a0822bc001c0c02d05d4,0x105edfdac810ca09209e0940bed86038c8609a68409e58405,0x1a8a28d95038990dd850f8df9a5a102a88c9cc117ead9fd81,0x1bf92cb01eae1d3a90385b3b4c902e080dbbd06f2c5b3b501,0x18404a08426c015c00180c02c0ea29594d709cfb7b2d70982,0x18c8605c68403c58404f484038786468605f38405f28404a1,0x1950de6bcdcd107ec83fd8126d0921090a004b09806f09401,0x1d763eca3d701e080dbd7028080dbdd03acc3cbad068a9fed,0x1938601a28605818405808436c070c02c2efeb2d702cfb7b2,0x107b09402cc8605868404c58405c48403a38405828423c601,0x103a6bcdcc502ea9fed850c8c83fd8129b0920af0a003e098,0x1a3e0b2cb01e3ec83f50283a1abbd02e080dbdd0bc6bcdcd5,0x104c3ecabb704]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![31744000,0,26466560,18094080,20316160,20316160,0,101580800,130785280],![45235200,18094080,40632320,36188160,32180480,40632320,22617600,105644032,131420160]⟩
private def d12 : Tree := packed [0x1c02a0aefaf8001f2118c958001ea4202060fac928001d141,0x1c604d3c404d284528604b18450c403d0842bc056c035c050,0x112aea0fc812a80920ef0a007c09407c6c403b5820584c436,0x101c3c4abbd02a3c4a3dd65adabed03c499e3f50f82c6edd5,0x1c015c050c02b0ac6998001f212c1e780039f4206a394d2d7,0x1868604a3c404a28402b28603e18401c0c402a0844bc00186,0x110cea0fc8129e0920db0a007b09407b6c402a58206a4c402,0x1d761e89bed04f3d283b563e6c3f504a68a93d50dc2d78dd5,0x1290aefaf8001f2118c958001ea420205868ca2d702a7d9b2,0x101e9f2860383c18403a7a0843afbc07ab6c00c85c038e0c0,0x1c40286c5c2059194c401d686c613f68603a7a3c403a7a284,0x1c6edd50be0eea0fc811fed90920bb0e0a005d6a09405b8f6,0x1f3e2d7028c8aa9d2d703d3e2c1b3bd05ecc5fd83d509cd82,0x1018fd6c02ff0c02b0ac6998001f212c1e780039f420297a9,0x18602d193c402d1928402d7a28602d1918402cda084458bc0,0x1a005f0f09405aac6c401dae5c205a9c4c401abc6c601acf6,0x1d50786d8ecd1078c83fd810cb2eea0fc812182c092099fd0,0x1b701c1eeddb2d704a493d283b504fea68a93d50a9982d78d,0x103f0ebd4e2d7018ce0c3e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![31744000,0,26466560,18094080,32180480,20316160,0,101580800,130785280],![45235200,18094080,40632320,36188160,44044800,40632320,22617600,105644032,131420160]⟩
private def d13 : Tree := packed [0x103a1c403a0c466c060c02a0003010205061395ae8003b541,0x1d0947cc60696c4588606b48402e68603c3840492c403b2c6,0x101a6dcd3d50a83bdcdd506e2d78dd513eea0fc8130a09208,0x18fccc2d30491aed3a902acd4e3ad07b1fabbad01afffabad,0x18403cf80c4098d8013dbc046c00184f0c02e09a7d9b2d703,0x159d5c204dfd48404eee38404eee2843f92c603a5e1c429a1,0x1811dafe0920deeb0a007e2e098059de0943becc604c6a6c4,0x1d505f9c4e0ddd502e9ead8dc9102e9e981dcc102e9ece99d,0x1d9b2d701feade0e3ad2882ce9bbd42e0bcabed05ad86a893,0x18402d0f18402d0f0c421c6c07df0c02a66ea9692d70187e7,0x1c602d0f6c401cb95c4048ce4840388c78605bba38405bba2,0x1ece99d810785aea0fc8121e1d09209bde0a00681e09409bc,0x12aeea0fc850af8c4f4dcd1079c88f4cc91018b8981dcc14c,0x12b02eef1e1a3ad0583b0e5c3d50aa2ce9bbd03e8e5adabed,0x18484049aa384049aa28422a1c403f88184049aa0847be0c0,0x190920f93a0a00a99b0980588b094049aa6c401ecf5c4049b,0x1a4f4dcd502c9e8f4cc9502c9e981dcc102abaea0fc811cb8,0x17a8080dbdd01c4848cd3f501aaa7dff3d57488a4d2d506d5,0x1039f42468080dbd701d0aeb8a3d50282ce9bbd38a7fcb3dd,0x1e2860381840380842bc001a0c02d12cf908003b912cf9080,0x105e6c40185c201858205e484178602e68603838403828402,0x1f8add503a0f7fdd52ad8dc9122f0920bb0a01ac09806a094,0x1ba93b572a183d505b2f383b501a78bc3d503a4f7a3d50883,0x195c05ce0c02a13fdc08003d54103a9aeb2d702a9d292d733,0x1840498c384048cc284048cc184019c90c402f0b0844bc022,0x1e09804d2d09401fe96c4028eb68403a6f5841ea9860498c4,0x18ee2d107a7a4d8ccd13cc7f5dca11a8ab0920ee1f0a00f96,0x1018ca080dbd76286bad3dd14c080dbdd54e594a3f504f2c8,0x1c403919284038881c4038880c422a6c070f0c02e03010205,0x1c40189a68404b1b5c404b2b48401d8c786058e838401fcf2,0x1bccc83fd811faae0920b84b0a001b5f09805cab09403b9c6,0x1a7cc83fd8502c3e9d5c2d109f8a6d8ecd103b188bbdd9102,0x1d502d4ede0e3ad1ec382b3f501b7a0a4b3ed36c08a93dd05,0x1e08446c00180c02b01e8c5daa2d7018d8ceaf2d725efcef3,0x1909405b6c404d58406948403878605f38407928403e18404,0x1d2d10584f4dcd10686d7cd91038ea0fc8125e09210f0a007,0x1ed01e4ec83ad06a4f4dcd507cc83fd850184ec83a90588a4,0x18436c060c029038080dbd701c080dad76fda94d10284a4a3,0x18403c5c406c48403d38406c28401b38601828606a18406a0,0x18508ac83fd81018ea0fc8124c09216d0a006c09476c405e6,0x1d743bb93ad06a6c6e3d50488a4d2d509a4f4dcd502ea9fed,0x18401c08401a0c02d12cf908003b912cf9080039f424080da,0x1c401968401c5c405f48404978601e68605f38405f28405f1,0x1bbdd910beea0fc811a909216e0a001809807f0942cc604f6,0x18bc3d503d19fa58903d1ab85a124cbc3d108c6d8ecd108a8,0x1d54103e080dbd706c080dcd703a080dbdd03e3deb3f501e7,0x18403c2918404f9b0841a86c01185c05290c02a13fdc08003,0x1afc68402dfa58404f9b48476e7862896860583c3840583c2,0x18c83fd811c9cb09211ea80a00583c09441fd8603d486c401,0x1a6b1c3d103d3a88ee2d10795c4d8ccd101edc8bbdd9107e9,0x114a080dad714a080dbed04b4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![31744000,18094080,26466560,0,20316160,20316160,0,101580800,130785280],![45235200,36188160,40632320,36188160,44044800,40632320,22617600,105644032,131420160]⟩
private def d14 : Tree := packed [0x10aefaf8001f2118c958001ea4202060fac928001d1410403,0x102928432c602c28604818430c403d0842bc00196c050c02b,0x10df0a007a09406f6c402c5c206f4c402f6c60483c401f2c4,0x1bd0183c4abbd0785fd83d50cc2c6edd50faea0fc8128d092,0x18001f212c1e780039f42038394d2d702e3a6a2d70582c1b3,0x1b28601f1c401e18403d0842bc00186c015c040c02b0ac699,0x107b0940786c40295820784c402c6c6768603d3c403d28403,0x1d283b506a68a93d50ce2d78dd50fcea0fc8129b0920ce0a0,0x1118c958001ea420205868ca2d760c3e3b701e7d9b2d70693,0x1e7d286039981c40399808464c6c028d0c02c0aefaf8001f2,0x101a6c601f6968601dcb3c401bcd3840399828401d2838602,0x10affe0a005c280940590b6840182d5c2018a95820590b4c4,0x183d5099fa2c6edd503a48ad8dc8508edeea0fc811efbf092,0x1f3e2d701c0caa9d2d732b1ac93b503bcc2c1b3bd05fec5fd,0x104908476c040c02c0ac6998001f212c1e780039f4202aea9,0x106e4c402868601b3c402e38404928401e38603b2860491c4,0x1bbdd850caea0fc8129a0920ea0a007b09406f68415c23582,0x1b2d704b3d283b506e68a93d50982d78dd503c6d8ecc503c8,0x1010205061395ae8003b541048bd4e2d70180c3e3b701eedd,0x1a3865cd28674f1c402d9f18403cee0841af6c062b0c02e03,0x1cee6c47fb58203d0f4c401f8b6c601dba3c401dba2c401a9,0x114ebf9ad911f9f809233c0a015bcf09805c8b09404fcc603,0x1bd04a8c4e0ddd506d3c2d78dd514e6d8ecc502d2cad8dc85,0x182db039df0bfb3b5039a85e183ad02888382b3f559a2ce9b,0x18601beb1c403bfe18404fdc08420a6c06680c02d078184f2,0x1a09404cdb6c40283b5c404cdb4c404cdb38404cdb2845ca3,0x1dc85019ea981dcc10792eea0fc811e87b09210cbe0a005ad,0x1a4d2d507c8a4f4dcd501a288f4cc9503e4d2fcc501b4ead8,0x15bc382b3f549e1a0e3dd64a48cd3f5038d87dff3d501d188,0x1a2b18405c6e08426c6c076f0c02b61d3e0f3d95bf0e5c3d5,0x10399e4c471848403b0838403b08284038be38601a4b1c404,0x11f9680920c94c0a005c6e0940183c6c402acc68402c395c4,0x101cd88a4d2c50697c8f4cc8504ebaea0fd8101f6aea0fc81,0x19b02e0c3ee93db03a6eecad3d57ea8a4d2d50a84a4f4dcd5,0x1d08401a0c02c12cf908003b912cf9080039f4201cd91d9b3,0x18205d4c4548402d68603d38403d28402d28631c403a18403,0x19d8107eea0fc8126b0920df0a00cb09806f09406a6c401e5,0x1f383b501d1caa3d504c4f7a3d50ca3f8add5268a8cd52ce9,0x113fdc08003d54102e9aeb2d702c9d292d701b3ba93b50492,0x1d38404a1d28404a5e18404a5e08402a6c01da5c05880c028,0x1b09804caa09404a1d68403e1e58401d8b4c402c9a48404a1,0x1c3d505f9888ee2d506dfe4d8ccc519daf0920fae90a00ec0,0x10534869cc3d70ae4d9bbdb36a6e4a3dd41e080dbf51aabd0,0x18417c38601b5f1c402dcf1840492e08421d6c058c0c02d02,0x1809404f7f684029985c47b95840492e4c40492e3840492e2,0x1caa18cd10983ec83fd811f9d80920ef8a0a001b6e09805c8,0x12be080dbf56be9d5c2d508fec6d8ecd5028ca8bbdd8501dd,0x1a2d7018dc2c7f3d73087e1a3dd51c080dbdd02acc48cd3f5,0x18416c00190c02d12cf908003b912cf9080039f4201cab0fa,0x19406868403a5c404f4c405b38406b28402e3860681840680,0x1912ea0fc916981dcc16ea0fc8125909212d0a003c09806d0,0x1f501a78bc3d50688bbdd9544cbc3c50c86d8ecc506cc83fd,0x14101a3eca3d702aa88c2cb4080dbdd0190ace3c502a080db,0x184038284328606d18406d08436c00180c02d13fdc08003d5,0x18125d09210e0a00780940696840695840194c405f48406b3,0x1a501e6b1c3c507a88ee2c509e4d8ccc528bbdd850ccc83fd,0x182d2cb0193f583a347d7b4d349dd94d94080dbbd02a68fe3,0x104fc90841cbd804686c045e0c02664c383b702c080dadb28,0x1c403d8948404fc938404fc928401aaf3865bb28604fc9184,0x1811bf380921099e0a004fc909404fc96840390a58401a484,0x108eec6f392d506f18390ccd502d5ead8dd8506938ea0fc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![31744000,0,12300800,0,29879040,0,22617600,101580800,130785280],![45235200,18094080,26466560,36188160,44044800,20316160,42497280,105644032,131420160]⟩
private def d15 : Tree := packed [0x1c41e82c603d881c403d880c420ecc050a6c053a0c0280503,0x1a09403f686c401d5f5c20696a4c415d6c603e0a3c403e0a2,0x1c3ad0cacc3babdd50eab8ea0fc8122d4c09208cd90a00696,0x1fcb2df6fb3b6e2d701f3cfbeb2db04ec84bda3b50284a0e3,0x18476c040c02911cffd8001f21298d18001ea42020602f8c6,0x1f5c206b4c40396c603f3c403f2c40392c603f1c40380c470,0x1a28f9dd50faea0fc8128d0920dc0a007a0940786845ac602,0x19bc2df028b81e2d701c5eb83b503cdcee3b50885d083d50c,0x10381c40290c470840186c040c0291298d18001ea410404a2,0x1941c8606e68402a5c206f4c403a6c603e3c403e2c403f2c6,0x1ad06a5d083d50dc28f9dd5118ea0fc812ad0920ac0a007d0,0x1c03a80c02a05d2a9f2d7028d8fe2d703e8fca3b504ad94db,0x183c402d482c402b6b2c602f6d1c4018280c401f4d0845ce6,0x1b094029ee6c4038ea68401cbc58205ad84c402d986c602d4,0x193d50aade3babdd50c83aea0fc8121c9809209b0b0a005fd,0x19dd2d745aab6e2db02e6c8fca3b502cbcfaa93b504e3e6da,0x18001ea12fead8003cb0fc39380019044048fc29bc2df5dae,0x1c402dfb08403ecc065c6c035b0c02b07f0db8001ee10eaa1,0x1c205b184c402bf86c602e1c3c402e1c2c402c192c602dfb1,0x1e1aea0fc8121ecb0920997b0a00683e09405a0c68401b0c5,0x1b50595e687d3d509cca2d3fdd572e6c0bd9572eca0dcc10b,0x1a8b2df19e4fe82df03aca8fca3b50cad94dbad01eaefaa93,0x1d2c602e7f1c402e7f0c47cc05f86c03fc0c02a060504ef85,0x1f4d58205feb4c401ab86c60387c3c40296d2c470f28401ca,0x1d50ea3cea0fc8122c2a09208eba0a00693809404b2c6c401,0x1e3a3ad108afc8bad29a5adabed0683a7d383b50ca683babd,0x18003cb0fc3938001904403dcc2ff82df02f8f3bae3d519e8,0x18404908476c040c02907f0db8001ee10eaa18001ea12fead,0x195c207d4c416c60186860493840492c401928601c1c402d1,0x1d3fdd512cea0fc812af0920de0a007d09402d6c402d68403,0x102060384fe82df0491cbb3d501a5f1f3dd0787d383b50fa2,0x104918404e08476c050c02a11cffd8001f21298d18001ea42,0x1d6c40395c206e4c401f68604e38404e2c401c2c6428651c4,0x1e5d083d50bc28f9dd50ecea0fc8127a09210d0a007809406,0x102e29bc2df6080dadf4b81e2d702a5eb83b501edcee3b508,0x1c284018ff1c403a0c1840df0c404a2c0843486c049c0c02a,0x12c9ac602e3d58415e4c405b2e48404b0b38402bdf2c401f2,0x1dcc1018acea0fc811fa0a0920ec880a005c8c09404b0b6c4,0x1a3dd02b0afaa93b502e6a6da93d50a99869edd950a998ca0,0x101ea12fead8003cb0fc39380019044029cd3bae3d54787e1,0x1c421c403818404b08466c050c02b07f0db8001ee10eaa180,0x1a007c09405e684049a8602858404e4c401b68604b38404b2,0x14ea0fc850f84a48d910f8ca0dcc1038ea0fc812ab0920ee0,0x101c080dadf0391cbb3d50385f1f3dd6faa93b505b3fbbbb5,0x101a5a8b2df]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![31744000,18094080,12300800,0,29879040,0,22617600,101580800,130785280],![45235200,36188160,26466560,36188160,44044800,20316160,42497280,105644032,131420160]⟩
private def d16 : Tree := packed [0x103a5c1c452a18403f7f08414ccc050d6c045a0c02a060503,0x19684029085c2068b94c461a6c60396c3c402fbc2c41b9284,0x1d50e918ea0fc812295f09209fe90a0068b909403e8e6c40f,0x1bbdb01fff3bae3d53be4bda3b505adc7d383b50c96a3babd,0x1ea12fead8003cb0fc3938001904401e4e2ff82df01fea4d9,0x1c4218404e0843cc066c060c02b07f0db8001ee10eaa18001,0x105868402d5c207c4c402a3c402d38404c2c42284228604c1,0x102a4a48d8502acf7ccc1108ea0fc812a80921080a007c094,0x144fe82df04d1cbb3d502e5f1f3dd05c7d383b50ce2d3fdd5,0x1c0841cc076c050c02c11cffd8001f21298d18001ea420206,0x102b5c215820794c401d6c604a3c40492c401d28604a1c405,0x18f9dd52ca0dcc10ecea0fc812790921090a007b094078684,0x183b503adcee3b501abc0e5d5018ea5959508c5d083d50a82,0x1840c8cc03bc6c050d0c02c03a29bc2df01e893e2c301e5eb,0x1e3c402eac38401be92c40382a28424e28604c0b1c404c0b0,0x190a005bce09404e5968401dedac601c195c404c0d4c401d5,0x101ec869edd8509d5eca0dcc10183cea0fc811edea0920efd,0x101a2c7e1a3dd01f993fbbbb503e9a6da93d507e9c69edd95,0x1ea12fead8003cb0fc3938001904456c2ff82df66b3bae3d5,0x104f1c404f0841cc066c060c02c07f0db8001ee10eaa18001,0x19684029a8602d5840684c402e3c402938404b2c452842286,0x1a4a48d850eeca0dcc103cea0fc8129a09210c0a007b09405,0x1cbb3d502e5f1f3dd028faa93b502f3fbbbb50cc4a48d9502,0x104b284138605a1840590841cc076c040c02a45a8b2df0491,0x1a0a007e09405968401858402e4c402b484178605a38462c4,0x1d50fc2d78d9527918c9502eea0fcc10feea0fc812ba09210,0x105b3bae3d50587fcb3dd0393fec3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![31744000,0,26466560,0,15713280,0,22617600,101580800,130785280],![45235200,18094080,40632320,36188160,29879040,20316160,45235200,105644032,131420160]⟩
private def d17 : Tree := packed [0x1c3c404d2c402c2c60481c404808466c0148060c028050603,0x1babdd513cea0fc8130d09208d09406b6c406b4c401e6c604,0x182db04d2f582cb088adec3b504e0e3c3ad01c6da93d510e3,0x1af8001f21298d18001ea420201f08ca2d7068b9ddadb66e7,0x1c3c403c2c40592c60291c420c401e0840196c040c02a0aef,0x12c809207a0a007f0946c8606b6840285c20794c403e6c603,0x185a1f3ad058d94dbad05c5d083d50e828f9dd511eea0fc81,0x1f212c1e780039f4207afa3a2d701d193b2d704ac8cf3b501,0x1f2c404f2c60291c430c401e0840196c040c02b0ac6998001,0x1809207b0a008809407868401b5c20784c40496c602f3c402,0x104c5dd93d50ea29fbdd5468bad954afcacc1128ea0fc812d,0x1f08ca2d70281b1e2f702ceb8f3b501c2ead3ad05ede6c3b5,0x1c0c0280508c4a28001f212aae68003a31096da8001904307,0x1c402dba2c402b0c2c6028b81c4028b808458e6c00ab48038,0x1a0a006c8909404bbc6843fc5c206c894c401e0a6c602dba3,0x1ad70ebc093b50d90a385fdd50fcfaea0fc8124ece09204ee,0x10105e081bfe2df0197c9bfc2db06c7c9e3b3b502d9c1f7eb,0x1c2c401f2c604d1c404d0c401cbc001a6c0348001b0c02c03,0x1fc812ba09207e09406a684048ac606a5c403e4c40593c406,0x1d505a99d9cd509a6f1ed9509aca0dcc105a7c9fd8101eea0,0x101869bf2f709aeafe2cb03eea2b3b503e1a283ad02e6afd3,0x180c403e89084339bc058d6c009d48058d0c02b02a2a1e2df,0x1f3bac6058f958403a2f4c4048ee3c4048ee2c403f091c408,0x1dfa5e5ed910cdfaca0dcc123e3909206afd094048ee68402,0x101c6eea2b3b546c5a4b3f504ffa5a1f3ad01e08ea0fc850c,0x12d02a5c5a4e2f704b2e5bfd2db03adc0daaaeb12d2bfd3d5,0x18668f28603be81c403be80840dabc041a6c00fd4804b80c0,0x1f684018dea8603a0d5840584b4c403be83c403be82c40da3,0x1cea0fc910ab4eca0dcc12187c0920bab80a005f1e094049f,0x18cf0e4b3b51acabcccc50be3c5e5ed8501948ca0dcd101d2,0x101a5e2a1e2df0390d2c082d701bb85a4b3f57582a1e3dd03,0x1018cb1c401ddb18402e9f0841dcbc06cd6c031c0c0290506,0x101e2c5c20690a4c401cdf6c602e9f3c402e9f28401cdf286,0x18ea0fc8122b3809208f1d0a00690a09402c786c401f0e684,0x1bcd3bae3d508c1bfb3dd06cd8bfaa3b50ca0c3babdd50e9d,0x140c02b0aefaf8001f21298d18001ea4202039bf08ca2d703,0x1c402b6c604b3c404b28402b28603818404b0844bc001a6c0,0x1eea0fc8128f0920fb0a007a0940196c405d68401f5c20784,0x1a8b3b507e5d083d50ae28f9dd501e5fb8d9501eafcacc10d,0x1f212c1e780039f42048fa3a2d77193b2d701ec8cf3b503d0,0x102abb18402abb08433cbc00187d6c02ce0c02c0ac6998001,0x1c205b5d4c4029886c670a68602abb3c402abb2840388a286,0x1fc8121bbb092089af0a005fb80942c86c40587d68401c7e5,0x185dd93d50abfc29fbdd510868bad95108afcacc10d8daea0,0x1f08ca2d7018ae080daf701c5ceb8f3b504ceede6c3b504c6,0x190c02a08c4a28001f212aae68003a31096da800190430585,0x102a1b2c45ef28402f1e18402f1e08416ebc074b6c024803b,0x106a3809405c0c68402ccc58402f1e4c402c0a6c60380a3c4,0x1c7cba3910bb9a481dd910cebeea0fc81239c809209ba90a0,0x11d90ffc8ef05e785a4e2f70192bfd3d505e7e2a1e3dd02f3,0x15de2a1e2df]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![31744000,18094080,26466560,0,15713280,0,22617600,101580800,130785280],![45235200,36188160,40632320,36188160,29879040,20316160,45235200,105644032,131420160]⟩
private def d18 : Tree := packed [0x1928402ceb28602d7d1c402d7d08469f6c031c0c029050603,0x18684018985c20689c4c402dfb6c602c6d3c40198c2c401ae,0x183babdd50cf1eea0fc81229880920882f0a0068bc09405a6,0x1b2f582db02fa8adec3b5048bebfaa3b5039c86da93d50b8d,0x18001f21298d18001ea420204b3b08ca2d70187afcefadb04,0x101d28401838604a28603b1c403b0840196c030c02b0aefaf,0x1a007a0946c8606b68402d5c20794c403e6c603b3c401e2c4,0x1a5d083d50cc28f9dd5028ad8dc850eaea0fc8128e0920be0,0x180039f4205cfa3a2d75193b2d7038c8cf3b504d0a8b3b507,0x10482860381c40380840196c040c02a0ac6998001f212c1e7,0x1a007e09407868401e5c20784c40486c60383c432c402c284,0x1d50dc29fbdd5468bad954afcacc110eea0fc812bb0920ab0,0x106d08ca2d701c1b1e2f702aeb8f3b5068de6c3b505e5dd93,0x1803380c02808c4a28001f212aae68003a31096da80019043,0x1bf928402eaa38601c1d286048ce1c4048ce0846886c00df4,0x1abc0a005e7e09403bdc68401959584048ce4c4048ce3c401,0x18505d4cad8dc8503a2cea0fc9105c3aea0fc8120cfd0920d,0x12b02eaf2bfd3d50384c5a4b3f503b682a1e3dd0bcfc481dd,0x1c401e38405828402d38601a2860581840580840196c030c0,0x18129c0920fd0a007b09405868435840584c47786368603a3,0x101a2d78dd50de2d78d9501e7918c9503cad8dc850ecea0fc,0x10593bae3d503a2a1e3dd04c6faa3f5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![31744000,0,26466560,0,29879040,0,22617600,101580800,130785280],![45235200,18094080,40632320,18094080,44044800,10158080,42497280,105644032,131420160]⟩
private def d19 : Tree := packed [0x1c3c404d2c401f2c604d1c440c404808466c060c02b040206,0x1aee5a113cea0fc812fb09208e09406c6c406c4c401f6c604,0x107c7cdf3b505c0e3c3ad10c3babdd529cfecd548d4c58947,0x1a4e3a2d703b1c5eadb0288cbe2db0389e0d2db03f2b1c2cb,0x1048392c469b2c603c7c1c4039690c41896c06cc0c02f0102,0x186c401e58ac601bb95c403a3f4c42de6c603b6d3c40fc384,0x1e2d385a103fa8cf7ccc11ea9909210ffc09805ebb09404a0,0x1ad06ab84e6add541eaa7fcd503fa85fcad9566a792e5894b,0x1d703d0c8c6a2db03beaec582cb028087cdf3b504c88080db,0x11cc02c8001b0c02b0302ea91b9c2d76f82d583d770a2b2ec,0x1cac601d5c404e4c446c603e3c404a2c4228604f1c404f084,0x1d505a58cbd9505acf7ccc129909216d09807b0940596c401,0x102ae8dc2db06aec582cb06a7cdf3b5038fd3b3a509c48eed,0x1b8f0840cfcc038e6c053a0c02c0002c2ff82df01aab6e2db,0x102e7e6c66383c401ddc38402c0b2c401efa28603b8f1c403,0x19209b5d0a005f390945be6c404ccb68401c9c5c205a894c4,0x1e183d506cae3c2cdd503e5a2af8dd50ca78ea0fc81218fa0,0x1ff82df01f18ab6e2db0380c5b7e3b502cf869eb3b5049be6,0x184238662860681840680840180c02e01dbe29bc2df02b0a2,0x1d09806b09406b6845ac665c235820694c456860683840682,0x1d8dc954cbcec8503ecf7ccc103e8cbad8123d09217f0a004,0x1e7b3dd2aa1b3b508a7e4a3d5018688f3d505c4e6add503ea,0x1c02812c1e78003b912c1e780039f42429bc2df51b9c2d724,0x1c401c8a286038ec1c453a18403e1f08433f6c006c48050f0,0x1a005f2a09405aa86c405c5f4c402a9b6c60380e3c40380e2,0x1dbc78bc3d50a8ee3f8add50bb3cea0fc81218ae0920ba7d0,0x190d3e9e2d701c2a992b2db02ba899af3b502d0c8e6c3b504,0x1c02f010212fead8003cb12fead8003a30fc3938001904303,0x1c403edd2c434b2c603b9a1c403b9a0c415d6c01a94805ee0,0x105e0809403b696c437b68474aac63ea5c403c0b4c403d2c3,0x1dca5ec8d9519e2dbf58902f98cf7ccc11fdbc09213eda098,0x102fc80e3c3ad1cefbfc59505e683f5edd502c7a3898dd502,0x1d74da6d4c2d70293a99f82db04dfb2f9b2cb0484e7b6e3b5,0x108bcc016d6c020e4805f80c02e0301cde4fe82df63e0ded3,0x1c401e386c602bda3c402cf82c403f3c1c403c7e0c42be084,0x1e09805e1c09401fda6c401f6a6840197cac657f5c403a4a4,0x19503a0a6889d8503a0ac87dcd137ccf7ccc120acc09212d0,0x1b2cb03e587b6e3b502e3ca91e3b507ebc3f5edd537c5ec8d,0x1c017d4804eb0c02a02a7e4fe82df02c9adc082db059e92f9,0x1028cf2c40288b2843781c403deb1840495b08405ecc02196,0x102efc09805cd80940495b68401f9d5c40495b4c40495b384,0x1a4a48d9505bceea0fcc104dfaea0fc811fb9d0920ee8d0a0,0x180ded3d701f8c2f7e3f502e3a6d8d3dd01d287e693950ac8,0x190c02d12dad0c0019d12dad0c003b912dad0c0039f4302cb,0x1c40195f28446d2860480818402b0d0c401cfb08429c4805a,0x104c6d68411cac651b5c204f6d4c446d6c60480838402ea82,0x1cd9502f2ecf7ccc11bd4b0920f8dd0a00bd2d09804f6d094,0x1e3b3b505e5878bc3d504b9c3f8add53ac2c1edd502f2e5ee,0x101aac3b7f2df19e2c293d75ca8f493b5019188]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![31744000,0,26466560,0,29879040,10158080,22617600,101580800,130785280],![45235200,18094080,40632320,18094080,44044800,20316160,32557440,105644032,131420160]⟩
private def d20 : Tree := packed [0x1c604b3c404b2c402c2c603e1c403d0c466c070c02e010402,0x1c111eea0fc8130b09208e0940686c4268475c406c4c401f6,0x193d50ec3babdd502a5fcad9528d4c58927aee5a102aafcac,0x1db06a3d9c2db018499b2db04ac8cf3b508e5a1f3ad0186da,0x1038180845eb6c033c0c02a0490fab2d72187ccd701cf8bba,0x1c402eff6c601bc93c47fd38402bbf2c402aad286038181c4,0x19208db90a00686b09401e7c6c403c4968401c0d5c205abd4,0x1a8b3b504c3a6da93d50acae3babdd50ca4eea0fc8121fbb0,0x190fab2d703e2d1c5eadb4fa8cbe2db02ac8c8cf3b503b3f0,0x1c603b9a1c401baf0c401f580840aec8077d0c031030101ae,0x141dac602d795c40481b48472a6c602daa3c403c682c477f2,0x1acc10497e8cbad811ffbb0920fcaf09805e7909404acc684,0x104a6899d9cd556e6ebcd95168792e58914e7dbbd916bcafc,0x1cb04b98c8cf3b503c9e1a283ad14e6abc5a506a084e6add5,0x19bc2df5191b9c2d71ce2b2ecd703b6c6a992db03c2aab6e2,0x1c401e4a2c602abe1c402abe0841786c05cb0c02e00018bc2,0x1f68417a5c4019dc4c402ffa484029096c602808384028082,0x1dcc13fa8cbad811fa3f0921882909805c9a09424c6c403e9,0x1e7e3c2cdd505f7e293cdd53fa9d7fcd546e58cbd9546eca0,0x1d7c6a992db04b9cadbb3b5048082d7a3ad0184a6e183d503,0x197a1840397a0846de0c02e02bae29bc2df018ab1b9c2d704,0x1845285c404f9a4840192f68603afe38403afe28433a28603,0x140a8cbad811e98d0920ce2c0a00baf909805b0b09404bfd6,0x1d505af84e6add540aabcccd10483e882ed910483eca0dcc1,0x18fd3dd01a1e4a1b3dd47cd94dbad55a7e4a3d50284c5f383,0x1029e829bc2df32f1b9c2d702e3ec8cf3b518c5a1f3ad12c4,0x1bac2c401dba28602b891c402b8908414f6c059d0c02c0003,0x10493b684148ac601a0d4c402f3c48402c1c6c601cfb3c401,0x1cdd574858cbd95748ca0dcc11fb5a09218a9f09805cca094,0x1b3b50391d1d883a50198e6e183d50481a3c2cdd505efc293,0x1829bc2df63a2ff82df04de8ab6e2db128ec582cb0596eadb,0x1d3840395d28401bcb2860397c1840397c0847bb0c02c02e2,0x19805aed09404d3f68465fac60395c404abd4c449d6860395,0x1d504c5e882ed8504c5eca0dcc11e8ee0920cdbf0a00bb180,0x1a1b3dd3fb38aa3d556e7e4a3d501dc85f383d505b584e6ad,0x1fea29bc2df7ad1b9c2d703eab6e2db02ac8c8cf3b502b084,0x1d38404f7d284128603d3a18403d3a08412b6c071a0c02e01,0x103d3a6c4129a865985c402a1a58404f7d48401c4e78604f7,0x1a0dcc120a8cbad811debe0920ddea0a00389809805a8b094,0x1eeceb3d520a8d98cd50ab0c69edd950389cabcccd107a78c,0x1d702d3e2d583d73dafafd3d502c8c080dbad5c93dc83d547,0x1c049d7d0c02e0112c1e78003b912c1e780039f4227a3bf93,0x18401f89092c401aabc92c601f0fc81c401f0fc8084119fa6,0x1a6843fefa5c40385eea4c41cd8a48401a3a886c601f89093,0x1ad8118e4a8c09211b7c3e09804b588e0942ac0d6c402ecad,0x1bdd57983ca8d8cd538f2c5fcad9538f2cafcacc17983c8cb,0x1f0a0a2ead3ad4ddbc78bc3d50191f7a3f8add5068ae0c383,0x1e2d701b992a0dbc2f703e1f884bdc2db02d4eceeb8f3b503,0x15ed28603b4c1c403b4c08417d6c05e90c02e030192d1d3e9,0x101c785c402fec4c4019eb48402a4d6c601e283c401cea2c4,0x1dbbd91728afcacc120b8f09213ced09805e3e09403ffb684,0x18a8d8cd501bdeabcccc5018ae882ed8518ea8cbcd102afe7,0x12cc0f083dd03c492a0c3a50685e3f8add50287a293cdd572,0x1d0847980c02f0198d3ce9adb06e6a992b2db04f68eb8f3b5,0x168d68604a9d38404a9d284029ab3867ec28604a9d18404a9,0x19804e4a09404a9d68424eac60284a5c404a9d48401f0c786,0x1ccc50490cca0dcc127e8cbad811aedc09210a2f0a002d1e0,0x1c293d50488e8d98cd501bea9a8c39507ece69edd9553eabc,0x11bc080dbdd558ffa93d50188d19ce3d576a78bc3d501dbc4,0x175c3e6c3d7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![31744000,0,26466560,0,29879040,10158080,32557440,101580800,130785280],![45235200,18094080,40632320,18094080,44044800,20316160,42497280,105644032,131420160]⟩
private def d21 : Tree := packed [0x1410003010212fead8003cb12fead8003a30fc39380019043,0x1a2d2c603ee91c403ee90843aa6c054e0c02b12c685c0019d,0x1d0bac603fcc58402c0b4c402a5e6c603abe3c403c9a2c402,0x1aaa7ecad8103998df59c81229fb092068ce09404e1b68403,0x101f5868ec3d501a4c2dc8dd509b3aa8b9cd577899d9cd50a,0x10183e0cf93d705878886b2db02d5accca2cb0580f1f3c3a5,0x104f2c602c1c402c0841bc036c00180c02e0403b9e094c2f7,0x107a094078684048ac601d5c403a4c40486c603a3c403a2c4,0x106a99d9cd528f8e58927c295a10687ecad8127d09212a098,0x1a5f3d2d70588b5a2db06c1a283ad04c6a8e3d506c2fdedd5,0x1c03011f2bec003cf41439ca2df01e28d92df05c2adc2f701,0x1840686c601e3c401f38402b2c405a2c603b1c401c0840180,0x1adf59c811ed0920ae09808e09403a68406da8604c5840394,0x1cb839cd54d85ac8502e7d5d58905c3e1c5a106e7ecad8105,0x14bf492cb4da5c4d301c1a283ad05c2e8bbad07e692a3d508,0x14bd0c02d01a1e8f2df0687eae4d70793bbd2d708e7aef2db,0x18403e782c4038bc1c402f6a0c415a0846cc028b6c012a480,0x19094048cc6840197aa8603b3b58404dcc48425c6c603e783,0x1a6889d9109988ca0dcc120e2d0920afee0a002e2b09805eb,0x1c2f7e3f501b6ebdcbbad02d6b0a293b502beaca0dcc50bd6,0x1c4804d80c02b01de85a8b2df23e2adc2f703b1a0ded3d753,0x1c401c5b28402b881c401b6b18403eec08406fcc02386c013,0x1c6843e9a8602faa584058ef484018fa3c402dfa38402a992,0x10b9e8ca0dcc11fc4d0920ddeb0a002d5809805cf809403ee,0x101aea5f1f3dd0180a2f7e3f502c190a293b50b9e86889d85,0x1dad0c0019d12dad0c003b912dad0c0039f4302fb80ded3d7,0x1f7f2c603e2a1c403e2a08418a6c015a4805ef0c02c030112,0x183aa860686e58403d7848401e1f6c6038fc3c403e782c401,0x1d50c8dc7ecad8121fd909201bfd0980686e09404d5968402,0x1b2cb03f8ae8ba3b503b5d2b6b3a50bcfcbaefcd53de99d9c,0x1c3b7e2df01a1d692df3ae3d6f2f70389c885e2db04bb8cd4,0x10290828403f9c1c4029480842cd6c00984804ab0c02e01a9,0x1ea8603fdf58403f9c4845bb78653a68603f9c38401e9c2c4,0x1dcc12189e09206ce90a00393b09805f29094049cf6840284,0x1dbdd04f6aca0dcc501b6eabcccd10be4a6889d9105b7aca0,0x1c3de82f701fda3ddf3d704b2e3d8d3a97f83b7e3dd26e080,0x1e5b08408ec801df6c019e4804bc0c02d02cbc3b7e2df02f3,0x18403e5b38403e5b28440f38622828601bbf1c402a9c18403,0x180a002ef809805c1b09403e5b68439aa8602f185840580d4,0x10b82e6889d950181eabcccc50a818ca0dcc11ef880920ea9,0x1f3d709e3ddd3f501dd83b7e3dd03e080dbdd02b6cdf0c3b5,0x103b6a3dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![31744000,0,26466560,18094080,29879040,0,22617600,101580800,130785280],![45235200,18094080,40632320,36188160,44044800,20316160,42497280,105644032,131420160]⟩
private def d22 : Tree := packed [0x103b28401e28602c1c402b18404f08456c050c02904020605,0x1a007909406d6c402c5c20794c401b6c6468604f38401c2c4,0x1aaa1b3b507e6da93d50bc3babdd50dcea0fc8127e0921190,0x18404b3e18404afd08477a0c03003d2d6f2d702a7cdf3b502,0x157eac601adc5c204bff4c43a97865fe68604b3e38404b3e2,0x188cbad811b9b909210c980a007cea09804f1909404ebb6c4,0x1a2d385a101a0a69edd910288ead8dc9102b4ecf7ccc1018f,0x1a3d57a84d883d504b384e6add538a0cffdd508c792e58906,0x102a2d583d709a2b2ecd718a7cdf3b57ae0abc3dd05dae7e4,0x186c062d0c02b12c1e78003b912c1e780039f426eb1b9c2d7,0x1c2b3840198a2c401aa92840280828602c2b18402c2b0840c,0x1f2e09402c7f6c401fac684018eb5c204c2a4c40280868602,0x1b5c3f8add502f8a0cffdd51bbef09209bcf0a0149b809804,0x101d2e99af3b54ad0c783d502ada8e6c3b50487878bc3d505,0x112fead8003a30fc39380019043039f93e9e2d76180dbc2f7,0x104bfa18404bfa08408d6c01aa48053c0c02612fead8003cb,0x1968404bfa58403fdc4842df3c40491b3842df2c40491b284,0x18d91199da0920ffdc0a00d9df09804bfa09402c196c401fe,0x127d6c051e0c02e020605efe4a48d9507dce7e693910dc1b7,0x1860bb68604aee38402b582c401f9e28404ae918404ae9084,0x1b2c0a005c3f09403b3f6c47d968403b0f5c404e9b48414f7,0x19edd9529e8d98cd113a69edd910adeaca0dcc11f86a0920f,0x1a080dbad75d0a8b3b501b58499e3f502e5c9a8c39509cea6,0x19f420782ff82df01ff83bf93d761c7e1a3dd0fe080dbdd01,0x1c1840380b0841bb6c062c0c02d12c1e78003b912c1e78003,0x1b6c4038ec5c404eca4840183878604bfc38404bfc28404bf,0x1dcc15de8cbad811ee6b0920f9ec0a05f909805bea0940486,0x1a0fc8502e3e8d98cd101a8e9a8c39109d0a69edd9109aca0,0x1a9e5a3a90185c3fdc3f501fdc080dbdd088feca0dcc5638e,0x10fc393800190430198c3fde3d7448080dbd759ceb8f3b572,0x1818405b08436c0148070c02812fead8003cb12fead8003a3,0x113b0a006f09406f68405b58405a484668606938406928404,0x1ad03869ee3d507a7e693910a84a48d910d8ca0dcc126e092,0x101a080dadf01a5a8a2f724fe82f701a080db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![31744000,18094080,26466560,0,29879040,0,22617600,101580800,130785280],![45235200,36188160,40632320,36188160,44044800,20316160,42497280,105644032,131420160]⟩
private def d23 : Tree := packed [0x103e28402d2860491c4608603c08476c050c0290402060503,0x10da0a007c09402e6c403b68401f5c207c4c40396c603e3c4,0x1b501caa1b3b504e6da93d50da3babdd50fcea0fc812a8092,0x1841cc046c060c02a00030106b2e3aadb40e49bdb05e7cdf3,0x1840295c206d4c403e6c602f3c402f2c402828604d18404d0,0x1c2cdd50482af8dd510cea0fc812bc0920ae0a007e09406d6,0x1c582db53d5b2db0485b7e3b503c69eb3b504c6e183d509e3,0x18406d38601d28606e18406e08401b0c02b0582ff82df03ae,0x19806e09404f68402dac603b5c202f4c401c68602f3c402f2,0x1d503c69edd850daad8dc8503ccf7ccc12690920bb0a00290,0x10493d5b2db0593d0a3d501e688f3d505e4e6add503e2af8d,0x18404f284028386128605e18405e08401c0c02c048ec582db,0x1b09806e09404f6c401c5c40294c402e48401c786668604f3,0x1cc95018ad8dc8504aea0fcc105aea0fc8125f0921290a005,0x1d701f3d5b2db01e0abc3dd058f94b3d50dc4bacd950388f4,0x18404a386078184218607a0841cc01c8001f0c02e0283bf93,0x1f0920db0a007c09405a6841ac601a5c403c4c403c38403b2,0x10de4bacd8508e8f4cc854095d5d94cf7ccc10a8ea0fc8128,0x1db04a3ee93db018880fc8351b8e3d5078cf6e3d56c9fa585,0x1e0c02e12c1e78003b912c1e780039f4222ff82df02f2d2d2,0x1f2841f83860287a28602c5f18402c5f08402c6c005b4805e,0x1809404bcd68401ccf5c204c1a4c401f6e68602c0838402c5,0x13e8ad8dc850eccf7ccc11b9bb09209c9f0a013b2f09804f4,0x1d50ecff7e59503e0e78bc3d505f5e3f8add502b9c0cffdd5,0x1e9e2d70f84dfa48b01f1899af3b5028688e6c3b571f1eff3,0x1c02a12fead8003cb12fead8003a30fc3938001904303edd3,0x184048de2840d81c40480e1841581860496808422d4805fc0,0x1940496868403a6d584028ed4c401ff948401ff83c4028ee3,0x1e6938507a184a48d8519f2d0920ecde0a00fd3c09804ceb0,0x12a87ecacc33985f1f3dd35a080dbdd0181a080dbf50586e7,0x1d1c44db08603cda08435a6c050d0c02c0402066083fcb3d7,0x18ac4c402afd3c401eb838425b2c403f5928401a9e286049a,0x1f990920eedd0a005aae09404f6f68401defac6029b85c405,0x1d509a69edd9508c0c69edd8508c9eca0dcc174cea0fc811d,0x1d6f2d74cb0fab2d701abcc8cf3b534b0a8b3b5069fc6da93,0x18402a284018386428605918405908416c001a0c0290287b2,0x19213a0a00480980780940596840495c40184c40684840593,0x1b3b502c080dbb50288d98cc50e869edd850c8ca0dcc127b0,0x1e78003b912c1e780039f4203e3bf93d7028080dbdd01b0a8,0x1019fc38645d2860490f1840490f0841386c07180c02c12c1,0x101809ac6028db5c40291f4c402a9d48402dfd3840490f284,0x1ad8101eecea0fc811f8ef0920fc5f0a005c5c0940490f684,0x1d98cc50aaaa69edd8505e4eca0dcd10286eca0dcc160c8cb,0x1e3e6c3d755aeb8f3b502b0a080dbdd02948080dbf5039fc8,0x170c02b12fead8003cb12fead8003a30fc3938001904302ab,0x101848406b38405828401b386328606c18406c08426c03480,0x1eca0dcc124c09216d0a006c09404a6846b8603e58405c4c4,0x19ee3d50587e6939502e8d98cc509c4a48d8503aca0dcd106,0x106d28401d18405a08476c040c02733f4d2db2080dbb505a6,0x1a006d09406d684458406d48403c78601f68601d3c4058384,0x1a2d78d95058ad8dcd101ead8dc9106aea0fcc125a09217b0,0x106a6c693d505e6c6939509]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![31744000,0,12300800,0,20316160,20316160,22617600,101580800,130785280],![45235200,36188160,26466560,36188160,44044800,40632320,45235200,105644032,131420160]⟩
private def d24 : Tree := packed [0x198d18001ea42020605030114a1ea8003cf0e9fd68001f242,0x102c2c604b1c403a0c401908476c050c02a11cffd8001f212,0x1920fb0a007c0942c8606e68406f48402c6c604b3c404b2c4,0x183d507e28f9dd50588a3fcd50589e6fd810acea0fc8129f0,0x10403a29bc2df01eb81e2d7028aaa83b50381e193bd0785d0,0x1c40382c603b1c410c403b08476c040c02b1298d18001ea41,0x1920bf0a007e09401ad8607968406b48402d6c603e3c403e2,0x183d50aa28f9dd503e8a3fcd506a9e6fd810bcea0fc812bc0,0x1a9f2d7048d8fe2d74dbad3b569e0f3ad04e1e193bd05a5d0,0x103f3c403f2c40292c603e1c403e0c446c070c02d030103d2,0x1b09807d0942c8605e6847a8605958401b4c403e4840286c6,0x10187a1fcd50186ebcd95018aa18cc10989e6fd812ae0920d,0x1c6a992db02adbad3b507e5e183ad0583babdd508a9cfecd5,0x1c60583840582c403b1c403b0c446c070c02c048e9dd2d707,0x1fd812ca09209b0a007f09406c6846a8606d58405c4840186,0x1ad028d85ac850dc8bcfcd102a882ed9102aaa18cc10dc9e6,0x1d701c8c6a2db53bae3d50389e0f3ad02a080dbbd01eebe9b,0x101cce1840494e08431a6c04ab0c02c028080dadf058e9dd2,0x1860dda8603e785840596e48403d2938403d292c402c881c4,0x106b4aaa18cc1208980920cedf0a005dba0940494e6847a9b,0x1dbbd6b93fdabb529c6da93d50ba8c882ed8506e8caa18cd1,0x18dc2db01c7d3bae3d501898dbad3b501e5c2ce9bbd38e080,0x18001ea12fead8003cb0fc393800190446ec2ff82df0185ce,0x103a1c401c0c401e08466c00180c02807f0db8001ee10eaa1,0x107f09406b68401cb8601da8605d58406c48403a3c403a2c4,0x1cbb3d506a080dbbd12eaa18cc10fe7ecad812cb0920b80a0,0x10ec4808001ce46038080dadf0392cea2d701f1b8b2d701f1,0x10feb8e8001f207ba9c8001ee13fdc08003d513fdc08003cf,0x18403a2c403a1c440c402f08466c00180c02a12d6b28003cf,0x10b80a007f0947d8602ac8605b6847b8605d58406f48403a3,0x1bd02a080dbbd01b2abfbb511c8a0ecc111a9e6fd812c9092,0x156c060c02b048080dadf02d3b593d502f1e583b502e5a8bb,0x18403e58405d48405d3840192c404c28402e1c4118405d084,0x109c9e6fd81038ea0fc812a809211d0a007c09401b6c404f6,0x1f3fdfbb509c6d8ecd505caa18cc501a9a8c39105869edd91,0x18444d6c045b0c02d01c080dadf02b3bae3d502a7fcb3dd02,0x195938472f2c403a2a28429b38601d581c402c0a184049590,0x105dff0940495968426aa8602bbe5840288a4c402d3c48404,0x1caa18cc101b2a9e6fd8102ffaea0fc8120a390920d8ca0a0,0x1d3fdfbb50a8dc69edd95028586d8ecc501aaaaa18cd10890,0x102b7b3bae3d50288c7e1a3dd018ce080dbbd0288]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![31744000,0,26466560,0,20316160,20316160,22617600,101580800,130785280],![45235200,18094080,40632320,18094080,32180480,40632320,45235200,105644032,131420160]⟩
private def d25 : Tree := packed [0x1c02c0aefaf8001f2118c958001ea4202060fac928001d141,0x1c673f286028ef1c401e1818403eff084258bc04ed6c04ea0,0x1e68403d1958404f6b4c40186c6c603eff3c403eff2c412d2,0x1fd8131cea0fc811ee790920daae0a005beb0942bad8605a5,0x193b501f8a2c1b3bd03dac5fd83d509ef88fcdcd50ac5c9e6,0x101f212c1e780039f4201c690d2f2d701a691add2d714f1ac,0x103a7d1c40394908421fbc04df6c04ed0c02d03010ac69980,0x1c461958404d1f4c401a4b6c603ac93c403ac92c401a8f2c6,0x1e6fd8108f4aea0fc8125b7a09206d5b09404dee68402baa5,0x1f482d78dd506a8898cfcd50f86dadd950f8aa18cc106a889,0x1b70688e290a2db46c8f993a90691e4a4a3ad25f2f5c3b506,0x1a7908428fbc051d6c05090c02c03b4e1b1e2f702a5e0c3e3,0x10581c4c401c5c6c603bc83c403bc82c403beb1c417b0c403,0x1cea0fc81208e80920c93b0a005dc909405ae8684048ed584,0x1868a93d502e9c9e6fd850abba8bcfcd107d289e6fd8101a2,0x1f75ca0c3e3b70ae7c5eadb02a3da8bad02aed3d283b5039b,0x1d1d0840bebc048f6c04b90c02c02a6919da2d701b5a1b1e2,0x1dff4c40395d3c40395d2c402d4d3860196e28604d1d1c404,0x1a0fc811f80e0920b9080a005c2f09404ec868403e5a58404,0x1bcfcd507bac8bcfcc505a9a882ed8504d689e6fd8101f0ae,0x187dfd2db01d2f3d283b513ebccd3b503bbc68a93d502c4c8,0x1e68003a31096da8001904234c1b1e2f701ae80c3e3b702f8,0x1c401fd91c42b918402a8a0842b9bc058e6c065d0c02a12aa,0x180942f8d8604eeb68405e7b58405c9d48402a8a3c402a8a2,0x18cc10dba87c9fd8101c6aea0fc8123d9e09207d790a006ae,0x182d701f8b3c1d3b502d4e080dbbd01f5e9d0e3b50cdc8aa1,0x104c0a2c1e2df01c8e5a4e2f710b3c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![31744000,0,26466560,0,32180480,20316160,22617600,101580800,130785280],![45235200,18094080,40632320,18094080,44044800,40632320,45235200,105644032,131420160]⟩
private def d26 : Tree := packed [0x1c04d90c02c0006030102051395ae8003cf1395ae8003b542,0x1c3c402dbc2c401cf92c6039ea1c401d890c401c6908435d6,0x136ec8604c6d68473da8604bcc58403f9e4840291f6c602db,0x1d561c7a1fcd508f989e6fd8121c6f0920897c09805fd8094,0x1db02bccff0d3b505b783a1d3ad0381a3bdcdd50897c9b6ec,0x11ea6c05bb0c02f0406c1d8d2df02cab0e9c2d706bcc5e6a2,0x1c602d193c402bde2c401d2f2c602e7c1c40282b08410abc0,0x19210848098069af09404c5d684049f858404b1a48401fcc6,0x1c7a1fcd55d8c95bc9502bfada4f5a105fee9e6fd811bedf0,0x1a5e183ad01a6f2fb93b503f7c3d0fdd5049789ca9cd501d9,0x105f5c3cb92db328aa1b4c30299f0bfb3b52b8da6d4c905a2,0x162c602e1c402b0c401d0c02f01f0e39aa4d70395f0aab2d7,0x102bd8607c6841a8608c58406b484668603938402d2c41284,0x195a10a8aa18cc10f89e6fd811ce09206a0a00cc09808c094,0x1e583a330bfb3b54da6d4c902c7bd83a906aeff83b506e8e7,0x103cb4105c080dadf01cfc6a2d70590e9c2d706aaa1b4c361,0x136c60393c40392c404d1c402d08446c001b0c02a13c4cb80,0x12ee09208b09406868401bb8603ca8608b58402e4c402a484,0x1a7a293a9038c9093b504aaa18cc50faaa18cc110e8898d81,0x16890c02d05c080dadf05c189e2f7038982e2db70bfb3b506,0x18603c0e38403c0e2c402aba1c40195b18403c0e0841ee6c0,0x105dfd0944eb6c403cba6847c8b860491d58405abc4845986,0x1a882ed9503bbe882ed910db78aa18cc120a1c0920cd0e0a0,0x1c080dbd701c2f0bfb3b502bc82ce9bbd0187c080dbdd0883,0x1c02c0ba69ce2df6f8080dadf3e80f2a2f708a2c7f3d701dc,0x103dab2840de28601b581c402bfc18403f4b0841de6c062f0,0x1a005dad094048296847b9b8604aee58405c2b48403d0e384,0x1b5a882ed8507dbaaa18cd105d0caa18cc12085e0920cb2f0,0x102b290bfb3b52ae1e193bd01b78080dbbd01a78080dbdd0b,0x1039f4328869ce2df01a4a3b1b3d734a080dadb43eeaae2cb,0x1c054c0c03006030112cf9080019d12cf908003b912cf9080,0x102bee2c401d5e2c602f5d1c40283d0c40dac800acbc022a6,0x106baa09404c9f68405a6e58404ceb484028cd6c602f2d384,0x1ca9ba58903d6eac6f5a106ccc9e6fd8119b8b0920ebdb098,0x14cefa9c3b502a783f8add506e1a9e39cd501a0ec95bc952a,0x1db01a0ec98f4c302e993ba93b505e4e3bfd3ad028f8bcbad,0x1c480018bc0c02f02cbe6a0a4d702c193d292d706d2e3d7d2,0x1a48403a5838403a5828445b2c603a7e1c4489084179c800d,0x1a098078a8094049df68404f7ab8601889a86078a85840691,0x108c1a5cfd5a10f9fcaa18cc104cec8988d810f8e909209ab,0x1b506ca83a6d3a97ad2f383b501dd8d85ac850184a58e9589,0x182d701efc3deb2f705a7f2b2db08e38c98f4c304de93ba93,0x104e18403b0841bc026c00190c02c0592c080dadf01b4b095,0x19807909405a68404d58406848401d786268605e384059284,0x1d50b8aa18cc50388bcfcd10ea882ed912880920fe0a004a0,0x1e301f3ba93b5038080dbdd018080dbad0192f383b528bcfc,0x18404b2908415fc803086c052f0c02d01e080dbd702aab492,0x184840384f38404b2928401a8b38621e286019ba1c40396f1,0x1b380a003b8f09805def09404b2968409ba86058ad5840487,0x1b502d0e882ed950bbde8bcfcc508ed89e6fd91209de09206,0x188c2cb02cab3ba93b54fa3ec83f550a080dbdd0298f2f383,0x1c001c5c0018b90c02c13fdc08003d5410983eca3d705b9aa,0x103d8c38442f2c401dfd28451f1c401d0c18403d8c08423a6,0x1a00699e094019ded862bdc86059cc6840699e58404bdb484,0x19d89e6fd950cb3c8a0ecc107d289e6fd8122e8809205d8f0,0x10196e4c383b763ebafa3a303b8e5b7a2e303ebe080dbbd07,0x103dcc080dadf0fa5b9e2d7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![31744000,0,26466560,18094080,20316160,20316160,22617600,101580800,130785280],![45235200,18094080,40632320,36188160,44044800,40632320,45235200,105644032,131420160]⟩
private def d27 : Tree := packed [0x15092c404d0f28413f18405a180841e9bc05ee6c035f0c02b,0x18605a186840289958405a1848401b6d7861ca68605a18384,0x1a69edd910192caa18cc11dc280921191f0a005a18094629d,0x189caa18cc5019e8ea0fc8525c69b83d1019689a8c39109c3,0x1068aa69b83d501a986d8ecd506]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![31744000,18094080,26466560,0,20316160,20316160,22617600,101580800,130785280],![45235200,36188160,40632320,36188160,44044800,40632320,45235200,105644032,131420160]⟩
private def d28 : Tree := packed [0x15f92860590e1840590e0843bc6c03cb0c02810b3e2800741,0x101d7f584028aa4c40386c48402e0c3840590e284029cc386,0x18cd102d5eea0fc911ce7809210dd80a00590e09404fb8684,0x1e69b83c544a6d8ecc57de9a8c38507d5a69edd8503d78aa1,0x103f4e6d8ecd506f1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![31744000,0,12300800,36188160,15713280,0,0,101580800,130785280],![45235200,36188160,26466560,72376320,44044800,36188160,22617600,105644032,131420160]⟩
private def d29 : Tree := packed [0x10e9fd68001f210aef68001ad21cfd68001a90997d6805044,0x10587c2843de2860493f0c462e0845096c03ed0c029050301,0x196c40382d5c247a88602acb4c402d1c4843de68604c0a384,0x1e3babdd509eaaea0fc811f8db0920ff3d0a005c5909405c5,0x1d745a9dbc2d77bacf8c3b56d93faebb507e786da93d508bb,0x1bb91c47ac0c403b1b08437b6c01b94c04480c02736b09582,0x104abf6c40191b58435888603f6f48403f6f38404abf28402,0x103988ea0fd810acfcea0fc8121ffd0920dd3c0a006879094,0x103c2f3bae3d503b6c7fcb3dd02f2b3fec3d50c8ea3e0ccd5,0x18407c38407c28406c0c476c024c060c0210897bb8001ad41,0x10ae3e0cc910caea0fc812a809214b0a007c09406c6c406c4,0x162a6c04680c02b19f190800295410293bae3ed0d86da93d5,0x1d38401afa48603f3a28411a38609a28603f3a18405a2d084,0x1bbf0920eb2d0a005cdc0940486b6c47ae68404c0948405a2,0x107e1c3c8ec9522cad8dc8501cd8ea0fd8108dfcea0fc811f,0x101dd87e1a3dd01d7a7fcb3dd069786da93d501b0c3babdd5,0x11f8080dbeb01a691cd88eb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![31744000,0,26466560,36188160,15713280,0,0,101580800,130785280],![45235200,36188160,40632320,72376320,44044800,36188160,22617600,105644032,131420160]⟩
private def d30 : Tree := packed [0x1290503010e9fd68001d110aef68001ad21cfd68001a94304,0x1a9928401b2b28602f0c1840484f08448abc07ac6c042d0c0,0x1b7a6c402a4b5c205b7a4c4018be68604abc3c40182b48603,0x1f283babdd50aa98ea0fc811ec8e0920cd980a005b9809405,0x1d72e81bfb3dd1ec2a1e3dd02e4efd5abad05fca6da93d508,0x18403e7f084628bc0019086c001d4c041f0c02702e4eac3e2,0x19df5c405f2e4c45fc3c40593a38452b4860395c28402d8d1,0x18109cfeea0fc81218db0920bfde0a005f2e09403e7f6c401,0x14103efb3bae3d505bac1bfb3dd0be5c4989cd503bbaea0fd,0x102d28404808401bbc001c6c024c001a0c0260897bb8001ad,0x1a0fc8129f09211d0a007c09405d6c405d4c407c3c404e486,0x1e3d503c7b4f3ed09c1bfb3dd0187b182910ec3e0cc9110ce,0x1e0c45bc001f6c030c02919f1908002954133bae3ed01d3ba,0x1e4c405868605e3c404848601e28403b38606f28601e18405,0x19506ead8dc8503eea0fc8121b0921290a006809405b68405,0x10581bfb3dd03a2a1e3dd03c6da93d508e79ef29507c3c8ec,0x1d28404818406d0c42bc046c014c00180c025040206050301,0x10beea0fc8126c09217c0a006f09406d6c406d4c406d38406,0x1c02a4ff1a3d525d4e3dd2499e3f50b86da93d50a83babdd5,0x106e48406d78601d68607b38407b28405e18440c450840290,0x1ace99d8104eea0fc8122d09209a0a007b09402e6c404a582,0x1f1a3d501ab98d5d50ba4e6add508c5ebc2a90da7918c9102,0x112c1e780039f420192bcf9d701d1a4d2ed02b098d4d509ef,0x18606b38406b28404b1842bc016c00280c02612c1e78003b9,0x10aeea0fc8128a0920f80a007b09403e6c404f48406d78676,0x1c1dfa5d50587f0bbed09a3f8add501e5ebc2a90da7918c91,0x104abf1842080c4048be08405f6c072a0c0280891a9d3d505,0x194129cc604b3e6c403d185c404abf48404c5f38404c5f284,0x1a0fcc101968c95bcc11adca0920faad0a00ae6909804e1a0,0x1ea80e3d56aea9eabed05e6e8a3b395078fa4f48d910192ce,0x104ab80841bcbc021f6c02d94c05ac0c0280fe080dad701b5,0x1a4840192c78634a68604e9a38404e9a28404e9a1843ea0c4,0x190921183c0a004e9a09403bdb6c401abf68404e9a58404e9,0x1a79ef2d106ca83c8ecd102a587918d9106b8cea0fd811b89,0x1c060c02608d0b08002ab0ebf948001ad0f87e8800b4308bc,0x10790940796c407948405838405828403d18407908436c024,0x106a79ef3d108c3c8ecd123c8ec912ea0fd8127f0921990a0,0x1a8c88007430183c8edd506a79ef2d52ea0fcc50aeea0fd85,0x105918405e0c401a6c050c02a19f1908002950f87e8800b20,0x19402f6c401e68405e48409868605e38405e2841386098286,0x1ecd5279ef39512c79ef29501aea0fdc11fd09212a0a005e0,0x180dbd327eeccc301a494c2ad09879ef3d5279ef2d501a3c8,0x101a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![31744000,0,12300800,36188160,15713280,0,22617600,101580800,130785280],![45235200,36188160,40632320,72376320,44044800,36188160,45235200,105644032,131420160]⟩
private def d31 : Tree := packed [0x18405d7d38405d7d2840290f0c401fda08460b6c03290c021,0x1811ff4d092108dc0a005d7d09405d7d68405d7d58401f9f4,0x10aa6a6c69391088082d78d9109dccea0fc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

section
private def b32 : Box := ⟨![31744000,36188160,12300800,0,15713280,0,0,101580800,130785280],![45235200,72376320,40632320,72376320,44044800,40632320,45235200,105644032,131420160]⟩
private def d32 : Tree := packed [0x18001b70997d6805044020511a0e080029511a0e080028942,0x196c03df0c0290601030e9fd68001f210f7ca8001c12298aa,0x183c40184828467b2866581c403f8818417d08604c5a08455,0x1c4b09401c5b6c403e7a68402d4e58205c4b4c467b68604dd,0x1da93d508b1c3babdd509deaea0fc811f88c0920eee80a005,0x1258050c02701ceecbf82d769c8fca3b565afaa93b50880e6,0x18401c58405c4c402b3c403938402d2c405c18404908456c0,0x1a0fc91048ea0fcc10aaea0fc812cd09211a0a008809405c6,0x1c1410593bae3d50587fcb3dd0393fec3d51083d1cd85048e,0x1c4c406c3c407c18407c08476c025800180c02308bbe58001,0x1d50b83d1cc850ccea0fc8129e09214a0a007c09406c68406,0x1f1908002914133fec3db01e7add3db0193fec3d50be6da93,0x105d38401e48604f284428604f18406d0840186c050c02a19,0x18127d09212f0a007909405f68405c4c401948446860183c4,0x1dd08c6da93d5279ef2d50ba3c8ec9501aea0fcc10beea0fc,0x106c08401d6c030c0250401d1be89ab02a7e1a3dd02a7fcb3,0x106c68402d5c201958206c4c40583c403e38604928606c184,0x1078a80d28504a7918c8503eea0fc8124909214a0a006c094,0x18403fe908473b0c02602050603010ba6da93d50983babdd5,0x1e09403fe968403e9f4c46de3c402fc938403fe928403fe91,0x180c4e6add516eea0fc811ba7f0920dd3d0a012deb09804f3,0x101d0a7e1a3dd02bbb0eda3d565e1fdc5d502cbe7e4a3d508,0x112c1e78003b912c1e780039f42019ac3bf93d71ea6d2828b,0x101d5c207a28407838602c28607f18407f0841c8002a0c026,0x187918c8507cea0fc8122d09206b0a007f09401c6c406b684,0x1a5c7a28b0dd29183d506cad9e5d5278bc3d509a3f8add50e,0x19ca384048c828469e38604d2b18404d2b0840186f0c0290c,0x1f3e0a00783b0980586a094049ca68402e895c404a084c404,0x1c501c487918d85019eac95bd8103c4aea0fc811cac80920e,0x1c3d503b488b9f2d507bfa590ecd51eea80d29501958590ec,0x1f6c01ed58060a0c02b01d489e6cbdb07c080dbb502e8abad,0x1828401c4838645f28604cf81846991860de08603a9c08414,0x1b09404ebb68404a0e58404cf84c401b6c3c40398c38404cf,0x1f38507ada3c8ed850683aea0fcc11bfaa09210a780a004fd,0x1a880fc835ce7e1a3dd5ce080dbf5038887918cd50799e79e,0x19c08e28605d18405d08401b6c040c0260f87e8800d4101d2,0x19212e0a005d09405d68404a4c40a868605d3c405b28401a1,0x1879ef2d50ae79ef39509e79ef2954080dbe528c4dda11ef0,0x1029508d0b08002890f87e8800d0f87e880074443efd2db0a,0x1b09409b68408d28606818406808466c00280c02208d0b080,0x19ef28504e582dcf106cea0fd814ea0fc8127c09208a0a009,0x109d8808001ce410e86d2828b0e8080dbf50aa3c8ecc51487,0x19fd28445f38618f286059fd184059fd08452c6c03d90c026,0x1059fd68401adf58403d8b4c401c7a4847ca3c404a3b38405,0x107a2a390ccc50887cea0fc811dbac0920fae90a0059fd094,0x1018be7918c9509ade6f392c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c32 : check b32 d32 = true := by decide +kernel
end

section
private def b33 : Box := ⟨![31744000,0,0,0,44044800,0,0,101580800,130785280],![45235200,36188160,14165760,36188160,58210560,20316160,28331520,105644032,131420160]⟩
private def d33 : Tree := packed [0x1c43ba2c6048081c4048080c40bacc05ae6c04980c02a0301,0x1bba6c42495c27df58204bba4c401a2c6c60398e3c40398e2,0x1feb3d50dd9e3e88dd50fc8aea0fc8126bdb09206edb09404,0x1a9aba7a2db5789a0a2ab05dac5a1f3ad02c583c483b502c6,0x1c0f0c43ab6c05480c02806019ec9fae2d702c2a09cc3d707,0x18204f7f4c404cac38474f4c603d5d2c409e2c603cbf1c404,0x1cfeea0fc81218dc0920af290a005f2e09405f2e6c401bab5,0x1ef90e1baab02df90caebad04bce6feb3d50a9de3e88dd50b,0x1d6c056f0c0290501eee09cc2df75a58bd2d728c6b892db01,0x1e3842fc4c604afa2c40a92c604a591c404d4d0c41cacc03f,0x1b0920eefb0a005b5d09404dee6c402e5b5c205b5d4c404de,0x1b3a0e39505e286feb3d508e9e3e88dd50a83aea0fc811eb6,0x1022aaaba82df0ac0f3a3d701c9ee82c3dd2ccafc8bad019b,0x166c060c02a0b82df8003cf17bee18001f211a6e78001ea43,0x184668605e38414c602c2c403a28462c605b1c405e0c41cc0,0x1cea0fc8125b0921480a006d09406c6c403e5c201f4c404e4,0x1a3a6a2df48a6b2df01c2c3b3b50aa5f4a3d50aa2bc9dd50c,0x1b1c401c9b18404afd0c40a908411ccc04c86c04cb0c02b01,0x103d1a4c401bdf48463a68604b9e38404b9e2c463a2c602f0,0x1811dec90920f84c0a005a8c094059d86c40deac602c4c5c2,0x183b528eba293b507e5a6feb3d507f4e3e88dd508fecea0fc,0x182d084348186c0409a90c02a060301c6c58bd2df0182a3c4,0x187d3c472a6a4c601f4e1c2c40392aaa1c401afcdf0c402d5,0x1d0c6c419889ac601b3bfe58203ebc8b4c4019dc8e6c602e7,0x108f8c8cea0fc811aa8d8a09206c7dab0a004d88690940484,0x194dbad018c9aeba293b504a7c7a6feb3d507efc4c3e88dd5,0x1a6eba09cc2df02d3fbacd4b2db01a6eba394dbab0195d0ad,0x1c0270b82df8003cf17bee18001f211a6e78001ea43020501,0x1e5c20784c405b3c405b2c405b1c405b0c42cc046c0158070,0x1e2bc9dd50fcea0fc8127a09212e0a00780940596c4368403,0x180c028019193e3d5038e82c3dd03f0e9c39504c5f4a3d50c,0x1d384048be2c4048be1c4048be0c41bbcc038d6c00fc5805c,0x105d5d09403fca6c40fc68402d6c5c205d5d4c403e793c424,0x186feb3d50ad4a3e88dd50c8e8ea0fc811fe9f0920de990a0,0x18001ea43027ce0f3a3d7038eae82c3dd03a3d3a0e39501f9,0x190c43cc066c070c0280b82df8003cf17bee18001f211a6e7,0x19476c405a68403f5c206d4c416c60683840592c40691c406,0x1b509e5f4a3d50ac2bc9dd50ceea0fc8125b09214e0a006d0,0x111a6e78001ea410448a6b2df6cc3abdb0180b2e3b522c3b3,0x195c20784c405f38402d2c405f1c405f0842cc066c060c026,0x1e2bc9dd50eaea0fc8127809214e0a00780940586c4768404,0x103cf4101f193e3d5018af1f3dd028ba293b507c5f4a3d50b,0x1af90c4018fe084299cc02cc6c006c5806be0c0290a90f580,0x1e1a5c205acc4c404bf838401c1d2c402fdb28404bf81c403,0x1a0fc811e82e092108fe0a005acc09402c6b6c401f8c68402,0x1a4b3dd01db83c483b5058786feb3d508f783e88dd50a92ce,0x18454d0c40499a0843db6c045a0c0280645a0f3a3d701d88a,0x1c470f48404edf38434a4c665e48603d3f28403cbc1c408b1,0x1811ea1d0920fbff0a005b2809404edf6c403c8e58203fd84,0x1dd01fa8af2e3dd05d0e6feb3d508e8a3e88dd50a81eea0fc,0x191c44fa0c403dcc08413bcc04896c03ee0c02901c2ae82c3,0x18447d4c403e4948404abe38447d4c64d8486039792840397,0x1a0fcc10ac2eea0fc81228990920dece0a00688f09404abe6,0x1caf2e3dd3fefe1f3d502c8a3e88dd509c9c4abcd9502f4ee,0x103baa0f3a3d705cf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c33 : check b33 d33 = true := by decide +kernel
end

section
private def b34 : Box := ⟨![31744000,0,0,0,58210560,0,0,101580800,130785280],![45235200,18094080,14165760,36188160,72376320,20316160,14165760,105644032,131420160]⟩
private def d34 : Tree := packed [0x1848408938424c606f2c407e1c40880c44cc001b0c0270503,0x197ecd10a8df59c8127c0920190980890940886c40794c401,0x1f1f0d8ab40e3c3ad0d8992d3d507e6bf9dd502d1a3d5852b,0x105c2c40681c406d0c42cc036c00180c02b0202a1ad8cdb11,0x1f09807c09406d6c4019bc66ac602d58206c48416c606c384,0x107e888c3d50be593add502aafcacc106adf59c8129e09208,0x1414291c3d703e98c92db09d0fdb2a348b393a50385a1f3ad,0x105ada1c405d8d0c4129cc015d6c070d0c02f1f91998003b9,0x19bc672dac601eae58205b7a4845386c60585e3840492f2c4,0x104eeadf59c811deda09205d2e09805f4909405d8d6c40194,0x10881e888c3d507bbe593add5018ef28f958502a8aafcacc1,0x1bf92a30de8f6d4a1018dc5a1f3ad07e4bbb4a96383c483b5,0x1d0c02902054ee085ecdb02b3c7f4f2db40a087b4db08fe92,0x1c3842ae4c60496e284049ce1c404c7b0c414bcc012e6c060,0x19804e6a09404c7b6c45195c209958204c7b48406868604c1,0x1ad06f1e888c3d506e984ca9dd51af8a0920ebbb0a00ee280,0x18003b9410be096f3df0187a98c92db71c8e3a3ad15eafc8b,0x18606a384248606828406b1c406d0c42cc001a0c0271f9199,0x1f59c812590921880a001f09806d09406d6c41ac606c48436,0x1f4f2db4effe39d0ac7e8d3d501e593add507c4ca9dd5098d,0x104c8e28404c8e1c404d9b0c410ecc00fe6c063d0c02d0267,0x19804da809419918e04da86c401f8d58204d9f48404d9b384,0x1d8dc915ceafcacc106ecc69d811ab3c09210eed0a00ae0f0,0x1048b8593add50196a2cfcdd506e99d9cc55ceae6bd8563ea,0x18c92df2ee5dd93dd2581f88ddd0182c3b3b507b0a888c3d5,0x1c405c1840580c470841cc00190c0281f91998003b94101a4,0x1f09405f6c403958205f48402978601968605f38405f28431,0x108a593add504aad8dc916ea0fc8121809216c0a009c09805,0x104e888c3d504e6a1f3d5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c34 : check b34 d34 = true := by decide +kernel
end

section
private def b35 : Box := ⟨![31744000,18094080,0,0,58210560,0,0,101580800,130785280],![45235200,36188160,14165760,36188160,72376320,20316160,14165760,105644032,131420160]⟩
private def d35 : Tree := packed [0x124c604d2c404e1c40580c41cc036c0258070c02a04020503,0x1a0fc8129909219c09807b0940586c405b4c403f3c4019384,0x1d992ab05a1f7ebad01c6feb3d50ea3e88dd549e1dba503ce,0x103b0a78003cf4102c4c582d702a099b3d7058dbaa2db0589,0x1948405a38464c604a2c403f1c404d0c41cc035800180c028,0x1d50189e1dba52790921d909807809404d6c402b5c254c405,0x1038291c3d703cc91c2db05f3f8f28b04e1f7ebad0e8593ad,0x1dcc00db6c012b5806380c0291f91998003b94101e096f3df,0x1c402d7b3840ea4c603bc82c436f28403f2e1c4048190c416,0x1d09804d78094048196c401bf95c252b58204d784c401a9d3,0x1b39504b8c7e8d3d507d08593add51aa390920facc0a00ff2,0x1fcc020d6c013858059d0c029040201c8d193e3dd01b1f3ab,0x18451e3c403d3a3841e94c6048782c4048781c404a580c411,0x1a006f0c098058bf09404a586c402ccd58203c2a4c401c9d4,0x18da6feb3d508b3e3e88dd5068e8ea0fc811ccbf0920fb2d0,0x16690c02b03b0a78003cf4101f09193e3dd01cde2c3b3b505,0x1cbc3846084c602ebc2c4038791c403e790c410ecc012d580,0x11285909804e5d09403e796c402c8e582049e84841bd68603,0x1a888c3d502b786e7a3d508d3e593add51af4f0920ddfb0a0,0x1f3df37aa96f3db3e80b2e3b501b4abf6d3dd6782c3b3b522,0x106f6c07480c02d011f91998003b94137a291c2df01c4c096,0x1968603d7b384039792c440a28404acd1c404acd0c41b8cc0,0x19804da8094048886c424c68405fbc6028c858204afe4c455,0x193add534e3bfbdd50beafcacc11ab3c0920e8d80a00fbef0,0x18ad7a2db0186c3c483b52aaba293b505cf86fad3d50785a5,0x1f0841cc025800180c02a00031baaf3c2df34afa08bdb019e,0x104f6c402f58205f484468604b38402e2c401d28404f1c404,0x19dd50182cfcdd5018ea0fc8122a09210e0a016d098069094,0x1c2df01898ed3db02a0d283b561dee3b504e6a1f3d509c3f0,0x105b38403c1c402918402c0c403b0842cc00190c02a02aaf3,0x19212b0a013f09806a0940686840385820194c404f4844686,0x1d2a3018ba293b504a888c3d50486a1f3d509c593add523a0,0x181840680840190c02e6af3c2df6dbaa2db298ed3db01ede4,0x101ba86758405c48403978602a68605c38401948604c28405,0x1a0fc8123d0921590a002909806b09401c6c404968401db86,0x1d3d50ac590ecd503aabcccd1038cbcec9102cea0fd8102ce,0x104020570b8cbdb698ed3db02abf1d3dd02c888c3d504c4f1,0x1a38474c605b28405b1c40690c410841cc046c0158070c029,0x1a09216a0a006d0940586c401a68401b5c202e58206a4c406,0x193e3dd01cbf1d3dd08e6feb3d50aa3e88dd50bcea0fc8125,0x184c6328431c40680c41cc001a0c02a03b0a78003cf410191,0x105a6c4668403b58205a48402f78601c6860683840295c605,0x1addd07c593add505ead8dc9121b09216e0a00aa098068094,0x11f91998003b94105a6feb3dd04c586f3dd0183e88ddd218b,0x1d68605a38401b48604828404818401b0c403f0840190c02a,0x190a00d80980680940496c401968403f58204e48403878601,0x102c586f3d507e593add502a18badd5068ad8dc9121c09214,0x130d990845cac90c02c01f193e3dd02cbf1d3dd03a888c3d5,0x183841a8ee5860292d084866aa0c2846aa0c18402d5e1f0c4,0x1329c9a866aa0c5840386bb848473c7f786329c96860386bb,0x10cfaaeb09803ddfe80940188f886c401fdc3868473c7fb86,0x10787dec590ecd501e78fe8d98cd114fbb5e0920af9b8f0a0,0x18080dbdf029498ccd6f3dd029187e2b6d3dd13958080dddd,0x101af86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c35 : check b35 d35 = true := by decide +kernel
end

section
private def b36 : Box := ⟨![31744000,0,14165760,0,44044800,0,0,101580800,130785280],![45235200,18094080,28331520,18094080,58210560,20316160,14165760,105644032,131420160]⟩
private def d36 : Tree := packed [0x1c476c606f3c474c60692c406f1c407e0c41c8001c0c02605,0x1d50bc6bf9dd50badf59c812cc09207f09407e6c44ac607b4,0x10203e6b892db0db1f0d8ab65a6f3b50280e3c3ad09a992d3,0x1b4c603bea2c42c92c60485a1c404a9c0c42686c059a0c028,0x105c0d09404e986c404d5d4c47396c602a6c3c401bc838415,0x1e5a1f3ad03c1c888c3d509cc8593add51ef3c09213fff098,0x187c2f2d70484e6b892db04ceb2ffc2a301e6a6d4d3b502f6,0x104b2c462c604d1c40580c436c070c02818b0cb8003b9417f,0x1921af09807909405e6c40694c40186c602b3c402b38424c6,0x182a302e9e5a3b50585a1f3ad038888c3d50d8593add527d0,0x101c8c8d2d705c4c892db04d3a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c36 : check b36 d36 = true := by decide +kernel
end

section
private def b37 : Box := ⟨![31744000,0,14165760,0,44044800,0,14165760,101580800,130785280],![45235200,18094080,28331520,18094080,58210560,20316160,28331520,105644032,131420160]⟩
private def d37 : Tree := packed [0x1738405b2c412c605e1c405e0c42cc066c00180c02b040205,0x1fc8102cdf59c8130b09208d09405f6c406a4c446c604c3c4,0x1b505e0e3c3ad0fa3e88dd50285dddd95028cf7ccc10faea0,0x1412bab82d70580a0a3d706ca8cf2db0585e4baab038295d3,0x18407b2c407d1c407d0c44cc026c001b0c0260a90f58003cf,0x1f59c812ad09203d09807d09407d6c41ac607c4c416c607b3,0x1f082db0fd39cc8ab2295d3b50ca888c3d50aa593add5098d,0x191c404d0c43cc01c8036c00180c0290118b0cb8003b94128,0x12a809214e09807c09405b6c406848405f38405b2c462c604,0x1e0e3c3ad0b8593add5048789cd95048cf7ccc101adf59c81,0x190c02a048e8e82d701c383a3d704abebc2db058fd8b2a306,0x1b384038bb2c403e681c40980c403dd808418acc00eb6c064,0x104faf09403b7b6c42ed68401bbf5c204d6b4c45ad6c6038b,0x102b5c7dce3d508fea4bbedd51beca0920a93d0a013ccb098,0x1df0190ea8cf2db0194b29d82db0395e5a6f3b57080e3c3ad,0x104d280c439c08425fcc028b6c068e0c028040201b9e5ba82,0x1fac673a5c237a582058bc4c4058bc384058bc2c4058bc1c4,0x18ea0fc811cc9d09212a2b0a037e098058bc094058bc6c41c,0x1c6feb3d504c9c3e88dd502dc87d3fd9502dc8afcacc1059f,0x104d3e1c404d3e0c4129cc079d0c02e0a90f58003cf4108a2,0x1eac6019ee5c226c58204ca848436a6c6049db384049db2c4,0x180a006fda09804e2e09402c0c6c40298968401e0abc60184,0x10194e996acd503c0cafcacc10194eabfdd811ae4e0921099,0x1d3b51cce96d3b506dec7b493d505c9a593add528a487fdd5,0x1c02d030118b0cb8003b94109e2d4b2df6cc8f082db3ce6d4,0x1c602a2b38447c2c455f2c603c7f1c404adb0c422dc805ee0,0x1d09806cfe0940583a6c42caac6039885c404d7848403eab6,0x1d50481e5909dd503a5ed85ac91608df59c810df0d0921898,0x1d304e9a9e5a3b504c4e1a283ad08a6e3e9d5a502a7e888c3,0x182d707e4a6c8b2db76cbebc2db03a7c08afccb04ff8dd2c4,0x1840392c40292c603f1c403f0c426c00180c02c0001f28e8e,0x1d09807909401d6c404b684028ac635c404a48402f6c60393,0x1d543f09dd50a83b0bdd502e6a8dd9502eafcacc127d09219,0x1d707a6c8b2db4bebc2db02a880c3b506a2d7a3ad02c6eee3,0x101f492840293f2c602b3c1c402bdb08466a0c02c04ce8e82,0x1d68401aac601a4a58204d0948401f5b68602dbf3845e82c4,0x1b0bdd51cfe9092078cc0a013a090980594f09423e6c404ad,0x1ad94dbad5f8fd1c3b503f486eee3d506f48593add5028aa3,0x1c68383a2df61ee8e82d701bed1f7a2a3029489e5a3b501b2,0x10393c403f2c40182860591c405908426c00180c02c000303,0x115e09807a0940186c405968402dac60195c40484840286c6,0x1a503a6eee3d50983f09dd504c6a8dd9504cafcacc128b092,0x1df25ba82df04ca8cf2db05cdd282cb05c880c3b502d1a183,0x18286029791c467818402fe908405dcc068d0c02a01e383a2,0x1f58201c9f4c402f3e484029bc6c60298e3840298e2c401b6,0x1bdd51cce809208fbd0a013aad098058ca09404b496840193,0x1a3b501e1cfd1c3b503c2a6eee3d506c9a593add502b583b0,0x1efe0846af0c02f0002ec8383a2df01caea8cf2db02e8a9e5,0x1c78673a68604efe38404efe28403b28639d1c404b6918404,0x101da909804f5a09406c6c404ebe6846d958204f4f48401b3,0x18cbcec9101facafcacc103a0c9e89d811bccd09212d4a0a0,0x1e5e3f09dd52cc1d0ddd501a688d98cd501facad8dc9502e7,0x1df0aa880c3b50686abb3dd05b48785a3d501f8a5bdf3d503,0x1838406828401b38652860681840680840180c02c058383a2,0x1a09806809416c405e6843ac675c406848402c78601968606,0x1f3ed9502aabcccd101cca0dcc169e89d8121c09218b0a005,0x1068888c3d502c5bdf3d501c593add503e8d98cd506c7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c37 : check b37 d37 = true := by decide +kernel
end

section
private def b38 : Box := ⟨![31744000,0,14165760,18094080,44044800,0,0,101580800,130785280],![45235200,18094080,28331520,36188160,58210560,20316160,28331520,105644032,131420160]⟩
private def d38 : Tree := packed [0x1b2c603b6a1c40182818404b890c41386c06180c028020506,0x1e2d09404d6d6c404daa4c40182c3c403d4838404d6d2841e,0x18d8593add503b9a4ca9dd51ae3f0920ff790a00df7809804,0x1c2df2c87c2f2d736e8e3a3ad0daafc8bad07b68888c3d503,0x1c403f1840590c401c08401a0c02318b0cb8003b94110e09c,0x19219b0a006d09406d6c406d4c406d3840182c405d28402e1,0x12804020b87e8d3d508c593add524ca9dd509cdf59c8125a0,0x10284f2845cf2c670e1c403dcf18404cdc0c42cd6c05780c0,0x1a005b1a09405aac6c405aac4c45cf68604cdc38402c8d2c4,0x1e4c6feb3d50886e3e88dd50992eea0fc811e9dc09210c480,0x127018aedf882d72f85e5d2d72986d4d3b501918e96d3b507,0x18601868605f38405f284128605f18403e0c40290840180c0,0x1aad8dc9121e09216b0a00cf0980680940686c406848401d7,0x1209cc2df26d4d3b505e888c3d503e6a1f3d508c593add503,0x1c284428605c18402e0c402e0840180c02918b0cb8003b941,0x114f0a00fe0980690940686c40684c4778601868605c38405,0x1b505c888c3d503a6a1f3d5098593add501ead8dc91229092,0x1c046c070c0280402056fb9e2d728c8d2d729e5a3b56fd1c3,0x1d4c4368606b38406b28432c60691c4218402b0c40480841c,0x1d509e3e88dd50b8ea0fc8125f09216f0a006e09406e6c406,0x1260a90f58003cf416383a2df4295d3b524cef3b50b86feb3,0x1d4c402b4840593840592840591c404d0c450842cc001a0c0,0x19993d50aa593add522909213e0a015c0980690940596c403,0x103b94142adc3d701ebf1b3dd01e295d3b501c888c3d503e6,0x18404a2b28404a2b18404a2b08411fcc06ef0c02918b0cb80,0x1a09404a2b6c402a9d5c204cda48401a7e78659d68604a2b3,0x1a1ec9dd502cfcad8dc9119eca09210abf0a00b80b09804cd,0x155e5a6f3b504a0e888c3d501cce5d3e3d506bde593add547,0x1c40485c0842eb6c04ea0c02c040225b39fa3d555e6aec3dd,0x139b78650e68604e0b38404e0b28402f2c1c401edf1845af0,0x11da0f0921187e0a0059b9094058fb6c401e0f5c205948484,0x1029b8ad8dc9101a8aafcacc101bfc9e89d8105b0cea0fc81,0x1d3b5218e96d3b507d986feb3d5069ee3e88dd517a8d98cd1,0x190c403f0840190c0290a90f58003cf415e8383a2df46a6d4,0x10696c41a8606948402a78601868606938406928406918402,0x1f3ed914ca0dcc1018abfdd8122909217a0a008e098069094,0x188c3d502a4d2b3d5038593add520c98dd505c8d98cd104e7,0x1e9928403eda18404d9d08471c0c02c18b0cb8003b94106e8,0x186c410bac65095c404e994840292d7866a968604e9938404,0x19109e9e89d811afc8092128880a005b8809804e9909404db,0x1d503a8a8d98cd501abcca0dcc50188a8d98cd105d0e7f3ed,0x1a4d71ac3b1e3ad04d68888c3d501f0c48dd3d501cfa593ad,0x11ac080dbd704c7a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c38 : check b38 d38 = true := by decide +kernel
end

section
private def b39 : Box := ⟨![31744000,18094080,14165760,0,44044800,0,0,101580800,130785280],![45235200,36188160,28331520,18094080,58210560,20316160,14165760,105644032,131420160]⟩
private def d39 : Tree := packed [0x1d3c404d2c461c405f1840290c404b08466c070c029040205,0x1a0fc8101adf59c812fd09208c09406c6c406c4c40286c604,0x192ab048295d3b502a0e3c3ad04c6feb3d50fc3e88dd510ae,0x1d5805fb0c02a02adf882d70185e5d2d706abd1e2db0789d9,0x1c403a2d28402e3b1c401aea1840491d08402dc8009d6c006,0x1a09804eb80940491d6c401f6958204b6f4c46f868603a2d3,0x1f3b504a6e7e8d3d507fee4ca9dd51b92f0920cc2f0a011a6,0x1e0f3c2df48acd4b2db0195e7e5a3db01c9e295d3b55ee4ce,0x18404bac0840b8c800e96c065b0c02918b0cb8003b941019c,0x1fac604b8d4c479b68603c183c403c1828401c6f1c402f3d1,0x1ca9dd51bb5a0920db790a010b2c09804f1909404bac6c401,0x1abd1e2db019385a6f3b55ca8bbb3b505cf87e8d3d507c9a4,0x18ca08431b6c05380c027040230f0b8cadb46a8ce8bdb01c2,0x1a4c467868603c883c45da38404a5a284049891c474918405,0x109d4eea0fc811f8790920fb3a0a005c4909405ace6c4058c,0x1db018ca6d4d3b541ee96d3b507a9e6feb3d508c0e3e88dd5,0x1f3b18404b9a08410ec8071d0c02b4f90b8cadb01c08bd1e2,0x1028bc582048a84c40191d68603a7d38403a7d28445f1c403,0x1d51ae090920cd680a01086d09804e1f09404b9a6c42faac6,0x1d3b501d9a888c3d50498c6a1f3d506c7e593add57cc2cfcd,0x1e0f3c2df02808cd4b2db2387e5a3db018686d4d3b53f8e96,0x1c403f2a18404b8808411cc8073a0c02818b0cb8003b94124,0x1e9b09404ceb6c404b884c459e68603deb38403deb28445e1,0x107abe593add521a2cfcdd51b8aa0920ea7b0a00ff8d09804,0x1e2db6ea9e5a3b5458fd1c3b501f8c888c3d5048486a1f3d5,0x136d0b8cadb01a9ebd1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c39 : check b39 d39 = true := by decide +kernel
end

section
private def b40 : Box := ⟨![31744000,18094080,14165760,0,44044800,0,14165760,101580800,130785280],![45235200,36188160,28331520,18094080,58210560,10158080,28331520,105644032,131420160]⟩
private def d40 : Tree := packed [0x18404aee1c404aee0841c9cc029f6c00995805280c0280402,0x1a6c40285c68402e1a5c205b994c404aee3846fb2c403bfb2,0x1a3e88dd50ae3cea0fc811ec9b0920fd5d0a005b9909402a9,0x1c0cd93d701cfeaf1f3dd0294c4cef3b5048386feb3d509be,0x1c401dad08429dcc002ac807e80c02b0a90f58003cf4101a3,0x1e5c204c1a4c420e68603c8938403c8928403e8f1c4028ea0,0x1ddd51ab5b0920dd2c0a011ebd09804daa09403e8f684029d,0x1f1b3dd01f28295d3b503a4869993d507bd8593add575e2c3,0x1414c87a2a3d706a9fae2d73baf8bd2db06a7e5a3db01c7ab,0x1c40581c40580842cc026c00180c02a00030118b0cb8003b9,0x1e09807a0940196c403e68401eac603f4c436c604838404a2,0x1a543da83b50b83cbfdd503a4c9cd9503acf7ccc128d0921a,0x10385ba82df0384e8bbdb07f19792cb0682dcf3b501aa8bc3,0x105f4c401a68603f38403f2c40581840580842cc00190c029,0x1d502a3cbfdd52390920ef0a017c09806a0940586840295c2,0x1db5380f28b02c5a6f3b501c8bbb3b5048784d3d5098593ad,0x10bdcc0159c800186e0c02f01e383a2df6dd282db01e0eeb3,0x1878672b68604ce838404ce828405b38604d0b18404d0b084,0x104d1a09404ce86c41aeac64185c201a7858204d184c401b9,0x102e7acbcec9101af8cf7ccc11a82a09211d380a006d2c098,0x1d504d4a5d3e3d505c0e593add501af868fdd950ae8f4cc95,0x1c02b000304e080dbdb0685a6f3b501c59393dd02d78888c3,0x102ffa38402ffa28403e8818403e880841cdcc00e9c807cc0,0x1a013e2d09804ddb09403e886840299a5c204a8f4c468e686,0x1bda5d3e3d50690a3f09dd502a8a1ec9dd51ac6f0920bbbb0,0x1ebdb7ad19792db4786fcd3dd02d3a2dcf3b50cc785a3d503,0x1a18407a0841cc001d0c02a77e5ba82df32e8ce8bdb50c5c6,0x19807a09404f6842ac604e5c204c4c404c384328405a38607,0x18593add501a68fdd950ac8f4cc8501acf7ccc12780920ee0,0x1f380f28b45dfb48b04efc8f3d501e481c5d501e5d3e3d50b,0x105a38405a284538605e18405e08401d0c02a04c68cb3db09,0x126d0921480a006f09401d6c403d68404e48403a78602a686,0x167918cd50187ebe3950da4abcd9505acbcec91098ea0fc81,0x101a5b9e3d7018080dbdb028af1f3dd05ebe283d56a80d2d5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c40 : check b40 d40 = true := by decide +kernel
end

section
private def b41 : Box := ⟨![31744000,18094080,14165760,0,44044800,10158080,14165760,101580800,130785280],![45235200,36188160,28331520,18094080,58210560,20316160,28331520,105644032,131420160]⟩
private def d41 : Tree := packed [0x1edc2c404c7f1c404c7f0841ddcc041b6c04fa0c02a010402,0x19403dca6c46bd68402aae5c205b084c45ab68603edc38403,0x1d509c2c3e88dd50ae8aea0fc811fbbe0920debb0a005cdc0,0x1c7a3db22a78ee3dd029de6d4d3b5678e96d3b504ec86feb3,0x1c025b6c00585805fa0c02b019fe5ba82df40edd282db74a2,0x1b0c4c446a48404f6d384049ec28404f6d1c404f6d08414ec,0x101e7a098058ee09404f6d684019afac617b5c40183a58404,0x1c68fdd8503f8eca0dcd103f9eca0dcc11cdbe09211d7d0a0,0x14130a0a0a3d730a1fab3dd2ff1f9a3d506d8a6feb3d507f2,0x10392c405b1c405b0842cc00190c02f0003010a90f58003cf,0x1b09402c6c402f6841bc60295c274c404d48401f6c603c384,0x1d501afd995852a8cbcd12afcacc120f0920dd0a019809806,0x102c4a9a3b501a7ea93b505e683a3d507a3f09dd502c2a89d,0x18078f0c02d62d4b2df01c897dbdb02ebfdc2db0181dd9cdb,0x107868603d5b38403d5b28404c5918404c590840f9cc00a8c,0x1920effb0a009fe80980599d09404c6d6842afac604d08484,0x1e8d98cc503eea7f3ed8503eeaca0dcc120eabfdd811d98f0,0x151e7fb93dd01dee888c3d502c6a683a3d504e8a593add520,0x1c02a3787a2c2df40aa83fbdb01bfcbfdc2db01f5a6d4d3b5,0x1a58406a484049786668606a38406a28404f18404f08401b0,0x1078ca0dcc124809212d0a006b09404f68402bb8601aa8602,0x1e080dbad02e4d2b3d501e4908dd50ac68fdd9508aabcccd1,0x105b08426c00190c02a01e2d4b3d701cfe7a3d526cde3dd02,0x19405b6842b8601ba8604f58406b48403e38403e28405b184,0x1c68fdd850f8ca0dcc14df59c8129a0920ec0a002809807b0,0x1a2a3d701ecc3abdb02cf8bd2db0181a0d3dd05a080dbb50e,0x117ccc07690c02b00030118b0cb8003b9410187a2c2df01e7,0x1c401ae94846be68602cc838402cc828403b7e18403b7e084,0x19209f7a0a015ef909804f1909403b7e68401ffe5820390e4,0x1c785a3d545c5bdf3d50694e3f09dd5038981d0ddd51bb5d0,0x157c080dbdb03e4a880c3b5029ac6abb3dd01caefc3b5018c,0x184058e908413ec80018580c02c57c383a2df01808dd282db,0x1b5c404b7e48404b7e38401ccc28401e5a3860ab286058e91,0x1d88092129190a004b1c098058e909404b7e68433bac6018b,0x10380c7f3ed9503e9e7f3ed85039feca0dcc167c9e89d811c,0x10295e888c3d501dda5bdf3d5019e8593add504b288d98cd5,0x18fe184048fe0840184f0c02f01ace2c7a3db01c7cf8cf3d5,0x1840582a4840380b7865fd68604c7838404c7828460a38604,0x10ee5c0a00582a09451c6c4039d868455db8628ca8602cec5,0x1dd9504c0aabcccd104ef8ca0dcc10188eea0fc811c95f092,0x180dbad76e080dbb502b8848dd3d501c0c6f4fcd509c4c68f,0x12d7de5b9e3d75dc080dbd742c080dbdb11eaf1f3dd01b180,0x1fdd38403d3d284199386048ac184048ac0840bf6c07ee0c0,0x19805b5809403f5e68421ca8602d7b5c433858405ad948403,0x1850785cca0dcd103abaca0dcc11eb2c0920f80f0a002c6f0,0x1e080dbb523e6f4fcd51da4e5e3c51da9ebb2c50ae3868fdd,0x101ff85b9e3d729c080dbdb019e8af1f3dd71c2e483cd02ee]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c41 : check b41 d41 = true := by decide +kernel
end

section
private def b42 : Box := ⟨![31744000,18094080,14165760,18094080,44044800,0,0,101580800,130785280],![45235200,36188160,28331520,36188160,58210560,20316160,28331520,105644032,131420160]⟩
private def d42 : Tree := packed [0x1848604c4e28404c4e18404c6e0841196c05f80c029020506,0x102bad5820387b4c401bfb484018ce7864ba68604c6e38402,0x1cad8dc9119e1909210abc0a00ac0909804cba09404c6e6c4,0x18cf9f3d507f0e888c3d503dea593add502a1e18badd50299,0x18606918406908401a0c02918b0cb8003b9410d8e82c3dd0e,0x190940696c403b4c402f48402978601868606938406928423,0x1914cf7ccc14cc69d8101eea0fc8122c09217c0a006d09806,0x106a888c3d503c586f3d508a593add50187918c95048ad8dc,0x18604bdb3843ef48603fec28403fec18404bdb08477e0c02b,0x1a6a6c4029796844bc5c40281e58404bdb484018ac7864a86,0x19103c1aea0fd811bbfd092108a80a006e9809804f2f09402,0x1dd01d9c3c0e3d5038e88b9f2d50897e590ecd502958ad8dd,0x1c02ad6c05ce0c02a24ae82c3dd01898bf6b3d501c4caf2e3,0x186860581d3840581d2840581d18401ef80c40392d0841cdc,0x1a00581d09434a6c404cdc68402b895840581d4845bd78631,0x101b7aad8dcd10687aea0fcc12eeea0fc811c92b09211ff80,0x104a5c7ebe3d56dc080ddd504bee7ebe39505dda4abcd95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c42 : check b42 d42 = true := by decide +kernel
end

section
private def b43 : Box := ⟨![31744000,0,0,0,44044800,20316160,0,101580800,130785280],![45235200,18094080,14165760,36188160,58210560,40632320,28331520,105644032,131420160]⟩
private def d43 : Tree := packed [0x1e2c40191b2c603c3d1c403e6a0c450e6c042d0c02a050603,0x15cc58204f7d48401d9a6c601c7e3c401d6e38422d4c602fb,0x1e88dd50efdcea0fc8125fdf09206e2809428ecc604cef6c4,0x189e0f3ad0499a882b3b5018deebe9bad7ea6feb3d50d9883,0x18001ee13fdc08003d54301d1a58bd2d707ccc6b892db05af,0x192c401a2c604e1c404e0c466c050c02815d9f28001f259ce,0x1c0920db0a007d09407c6c402a5820684840286c604938404,0x19493bd0585a8bbbd04e6bdb3d50dc396edd5108ea0fc812a,0x111a6e78001ea430205409cc2df05a58bd2d701a6b892db25,0x1c60591c40590c476c050c02b0b82df8003cf17bee18001f2,0x1c45b865a8602d5c2258206b48402e6c60483c40482c401c2,0x1bc9dd501aaa18cc10deea0fc8128a0920de0a007909406d6,0x1a2df02c9c1f2db03e4f1e3b50181e193bd0885f4a3d50c82,0x1c2c605a1c405a0c466c060c02b11a6e78001ea41040383a6,0x1940486c402d6842b862ac606f4840286c604d3c404d2c401,0x1d505a89ead9505eaa18cc109aea0fc8129909210b0a007b0,0x1018a8cf2db038882b3b501a1e193bd07a5f4a3d507c2bc9d,0x1c404bfb0c429f6c054e0c02d0a90f58003cf41038383a2df,0x1abe4c403e884842ad6860494e38403c4c60491a2c404bc81,0x1a005b090940cec86058aa68401cf8b8615fac602ad95c401,0x1c2e7eabcd5039e8aa18cc107c2ebbc8d811e97b0920ef890,0x101aba882b3b552e1e193bd04aa86feb3d501dca3e88dd507,0x1f259ce8001ee13fdc08003d5440195c2c5b2df55a8f082db,0x1e0c434dd80018696c04af0c02c0ce7ce8003cf15d9f28001,0x105c3f48429a6c602aaa38402aaa2c410f2c602c2e1c402c2,0x1c3f09402d89d8637fc8603e0f68407c5ab861dfa862cd5c2,0x196edd50f8ac8a0ecc105b0abbc8d811f85f09207ce90a005,0x1a19e82df41a585ebdb03c6cbf593b502ece59493bd0b87e3,0x1e2c603aea1c4048180c407cd8044c6c049e0c02905060385,0x1c401be9582059ff4841b8686048fe38452e4c603bd82c429,0x1e88dd50bf0eea0fc8120e5b0920ce4c0a005ebd09405ebd6,0x1a58bd2d702eda2ce9bbd28a5adabed03c186feb3d50abac3,0x1f28001f259ce8001ee13fdc08003d54301e5a09cc2df01f0,0x106d38404d2c402828406c1c406d0c42d8056c070c02615d9,0x1aea0fc8125809215c0a006d0946cc606d6c401f58206d484,0x1c0c02c0ba6bdb3d505c396edd50484d8ccd1048cc69d8107,0x101efe2c402b1a28403cae1c4028b80c40296808446d6c043,0x18ec6c412c684338b861a9a8601f6a58404a1848404a18384,0x18d8175aea0fc8120a4c0920dcad0a005e0909401afec8604,0x1e1f3d5668aa18cc505ffebbc8d850bc0a6d8ecd105c0cbbc,0x102fea0f3a3d702ed8af2e3dd01e8ef]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c43 : check b43 d43 = true := by decide +kernel
end

section
private def b44 : Box := ⟨![31744000,18094080,0,0,44044800,20316160,0,101580800,130785280],![45235200,36188160,14165760,36188160,58210560,40632320,28331520,105644032,131420160]⟩
private def d44 : Tree := packed [0x1908456c060c02917bee18001f211a6e78001ea4202050603,0x1019bc603a58205a4c401c48436c605f38406a1c40280c404,0x19dd502aaa18cc10ccea0fc8127e09214a0a00790940786c4,0x1d4b2d76cd4b2db41e193bd01a080dbbd09a5f4a3d50bc2bc,0x105c1c401a0c404a08466c060c02911a6e78001ea410401e2,0x19406f6c403b58206b4c40196c60283c403a38405b28472c6,0x1bd0985f4a3d50b82bc9dd50dcea0fc8126b09212d0a006f0,0x13ce6c049a0c02a2af3a2d702a383a2d74bd1e2db02c2ce9b,0x1c48443d686048ea38403a1b28404d1f1c479b0c403d8c084,0x1e0a005c080940599d6c40181dbc601fdf5820395f4c401fe,0x108efc3e88dd50283aaa18cc108cfcea0fc811ef080920ee0,0x1df0187acd4b2db01bfc882b3b54ce080dbbd068c86feb3d5,0x12d15d9f28001f259ce8001ee13fdc08003d543018fc09cc2,0x1840cf2c61e928604f481c40597b08402ad8044f6c046b0c0,0x1e0a005d7f09405b686c433bb8601b4a58205d7c48404f3e3,0x1ccc56788a0ecc161ecc69d8108c9cea0fc811fc8a092109c,0x1bfdddd10f3dce59508cc86bdb3d505bbe396edd502eee4d8,0x12b053da09cc2df36e683a2c33d8bf593b57a859493bd10c0,0x1a2c402eefea1c401ffdda0c46fa0f0843babf6c031fab0c0,0x188d5842f9c84c40492e294841cdcd3c402d2a1c384028792,0x1d990a004c1fe90946f9ecc8602eefea6840284f0ab860294,0x1bc8d910489e0caa18cc103848d8bbc8d8119aceac0920992,0x12aafe1e193bd01e09ae3e88dd507a3e1c6d8ecc5049fd4cb,0x18001ee13fdc08003d54402fbd0ae82c3dd02fbd0a882b3b5,0x105e0840186c00190c02b0ce7ce8003cf15d9f28001f259ce,0x1a008c09401dc8607868404eb8608948401c3840381c440c4,0x1b1d1a5850ea4d8ccc509e8a0ecc10eabbc8d812bb0920880,0x1a59493bd02a5a8bbbd03c080dbbd4eedd59d018080dddd01,0x101a08466c050c02704a7ccdadb04e683a2c304abf593b502,0x1c404b68402c58405c48405c38405c28451c404f18404b0c4,0x1f392d50de390ccd510aea0fc8129d09211d0a007b09401a6,0x103e0f3a3d703eaf2e3dd02afe1f3d50386]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c44 : check b44 d44 = true := by decide +kernel
end

section
private def b45 : Box := ⟨![31744000,0,0,0,58210560,20316160,0,101580800,130785280],![45235200,36188160,14165760,36188160,72376320,40632320,28331520,105644032,131420160]⟩
private def d45 : Tree := packed [0x191c403e7d0c40bd6c066a0c02a0205030106e0ce8003cf41,0x1c601a6f58204dbc4840ba68603dcb38444c603dc82c403e7,0x1c11be0e0920dae80a00d80b09804f8f09404de86c401e3ab,0x193bd04af8888c3d50890a4939dd503b3aaa18cc113a981dc,0x18003b94101ece48c92df16c98c92db01c7c4f1e3b536c1e1,0x1d5f2c43bb28403b4d1c403b4d0c401a6c06b90c02b1f9199,0x103b4d6c403afabc601def5820590e48423c6860391a38402,0x1a18cc11ee981dcc11ce7b0920c8090a00baac0980590e094,0x1e193bd028287bcf3d5019fc593add508a1e4939dd506bfea,0x103d541019c8af3c2df01c7acf0abdb02e3a882b3b5019c81,0x103baf1c403baf0c42f9d8026a6c00183b0c0280213fdc080,0x103baf6c404edab860299a58205bba48403baf38403baf2c4,0x109dac8a0ecc10695aea0fc811ed5c0920cb5e0a005bba094,0x101af859493bd02e9c7c7c3d503a384c2ddd506cae298cdd5,0x18001b0c02c1f91998003b94102d1d394d3dd02d1c8c4d3b5,0x1089b8603a5c2089484768603f38401c28401c1c404e0c42d,0x110a8a0ecc1098ea0fc8120b0920ee0a00890947c8603f684,0x1a8f6d4a103c59493bd04e0b0f5dd0285f6e3d50b84c2ddd5,0x12e020501e1d0b3b303edfbf483058fa893dd03abf593b502,0x18663f68603aef38402a0a28402a0a1c403aef0c40193f0c0,0x103aef6c4358bc602829b861fdac6029cc58204f9b48431a7,0x1eaa18cc11be3f0920c8ac0a00dacd09804f9b0940192918e,0x174c888c3d5079fc593add501c789d5c2d102a6d8ecd1048b,0x1dd01d6a4f1e3b501bee1e193bd21e496b3dd029da080dddd,0x1c18401c0c403908401c0c02e1f91998003b94103d8ee9af3,0x1039b861a8603d58206d48404a78601d68605d38404c28404,0x1dc9101e6d282a107cea0fc8123b09212c0a006d09404c6c4,0x193bd4080dddd04a888c3d508e593add506a6d8ecd102aad8,0x1d541039086c3d56c82a5d501eac3d3dd01a1e1e5d501e1e1,0x18406c68604c384038486628403d0c40280c02c13fdc08003,0x1812490920dc0a006d09405d6c402bb8605da8605d58406c4,0x10ba88ee2d10884d8ccd101a6d283a10588a0ecc1068ea0fc,0x107aba0e2dd01cba0e3d525ffd3ad03859493bd01c5a8bbbd,0x1c404d0c416c0158001b0c02a040205032f8094d14be4f59d,0x194518e04d68404ebc65b8603a58207b48404d38415c603f1,0x1d50d83e88dd50aeaa18cc109aea0fc8129c09210d0a007b0,0x1cf41068e9af3dd04e4f1e3b561e193bd01d394e5d566feb3,0x1d0f38401ea81c403b380c4178c8001c0b0c02d03b0a78003,0x102819bc604a2db860183aa8602a9c5c205cc84845db68602,0x1920a9c80a001a1a09805cc809401cff18e5dbc8602d0f684,0x1d4addd07f8a593add50cc7caa18cc1038bcdf59c811fb3b0,0x18689bb04bbb086c3dd01c184f1e3b502f0e1e193bd039fe0,0x1038cc0c40192a0c0291f91998003b94117e080dbdf01c4b3,0x19bc66dcb860281b58205a4d484038cc38442d284038cc1c4,0x1d6d0920bedf0a00becd09805a4d09468d6c402a3f684039c,0x189e1e193bd08918593add502b8a0d4add50893aaa18cc11d,0x1a9aaf3a3d7018fa080dbd701caaac3d3dd02a6c882b3b502,0x13af1c402d3a0c401a6a08401ac80c02b13fdc08003d54101,0x1058be68404a5db8604efd58405f6e48403c5f38401e3c486,0x108e0e8a0ecc107c8aea0fc811dafa0920ac3f0a005f6e094,0x193bd01b2a080dddd4cd2d3f58509eee4d8ccc52c8af0c2c1,0x1adfbf48367a683a2c35c8ca9d3cd0487eba0e2dd04e1e594,0x1148605e28406b18406c0c456c060c027019ce1e4e2a30185,0x1809217a0a006d09406c6842b8604858405c484278605c384,0x12080dbad0ba6f392d509a390ccd546d8edd10aeea0fc8125,0x12080dbdf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c45 : check b45 d45 = true := by decide +kernel
end

section
private def b46 : Box := ⟨![31744000,0,14165760,0,44044800,20316160,0,101580800,130785280],![45235200,18094080,28331520,18094080,58210560,40632320,14165760,105644032,131420160]⟩
private def d46 : Tree := packed [0x1a38434c603f2c40282c604a1c404d0c466c060c02a040205,0x1d09208c09401ccc60596c401b58206d48402b6c60283c402,0x1e0f3ad01d0c79bb502a6feb3d510a3e88dd512aea0fc812f,0x1ff90c47080c02a01a5e5d2d709a4c892db04cb93d3b508c9,0x18204de948423968603dc838403bda2c41ee28403ff91c403,0x1920e9ec0a00dc4a09804ea909404b8e6c401a3ebc601c485,0x18593add503c9c4939dd52d8aa18cc1029ac981dcc11b8e90,0x146a6b892db01a1cb93d3b562e1e193bd04f1e7bcf3d504a1,0x102e6f0c416d6c05c90c02d0118b0cb8003b94173a09cc2df,0x151e6c6578686039b838402e992c431f2847ae2c603c991c4,0x1921295e09805dba09401aabcc603ca96c466f5c404c3f484,0x188c3d508bbc5838dd502bca6b28cd502bcacc69d81208980,0x1e0e3a901c0e9e0f3ad01db81e193bd0188c2ce9bbd019ba8,0x1c40380840190c02a0304f7c8c8d2d7029d818382db04f5ad,0x1f6c405a48402a6c601d3c401b3840382c401b2c603f1c470,0x19dd501a986dd9501a981dcc128c0921dd09807a0943cc604,0x192db048ea4a3b50685e183ad42ce9bbd01a19083f50da493,0x10281e1c402dea18404e080846ba0c02e0288c8d2d707e4c8,0x18cd5c204ecc48455d7866a868604bee38404bee28413b286,0x11bc5f0921198b0a005e3c09804f480942e8cc604e086c401,0x101a2cad8dc9501abacbcec9101a2c981dcc102a5acc69d81,0x104dbc888c3d502b4a68cd3d504f1c593add50182e6d8ecd5,0x1040213fdc08003d54142c4c892db33aea4a3b528a1e193bd,0x1c601968604b38404b2c40292c604c1c404c0c466c050c02a,0x1aea0fc8129a0920fc0a007b09406f6c402858206d48401a6,0x1a8bbbd07a6bdb3d50ba396edd501a5eeccd501acc69d810d,0x1eac0c46bc0c02f0485e5d2d701acf0aadb04859493bd0185,0x1842cb68603bfe384029fa2c401a0c28401e2c603eac1c403,0x10df38098058ef09430fcc604ddc6c4209bc677e5820580f4,0x1c4c2ddd5028088a0ecc101d3ccc69d8118c2809210a1e0a0,0x1ace6b5d501bfe5f3a5b5069bc7c7c3d501d285f6e3d502cc,0x1df55a6b892db01d3d292d4d55fefa6a3b562e59493bd01d3,0x1b1c40296a0c437a08473a0c02b18b0cb8003b94126a09cc2,0x1e58204b2948401e4e68602cdb38402cdb2c401e4e2c602cd,0x19d811c9ee09209fcd0a012d4a0980583f09404c8f6c4019e,0x1a5f6e3d505cea4c2ddd502c9e298cdd551a799ecd551acc6,0x102dea8c8d2d703c9c59493bd2dc5f3b3dd55e7c7c3d503aa,0x10198efb9e2d7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c46 : check b46 d46 = true := by decide +kernel
end

section
private def b47 : Box := ⟨![31744000,0,14165760,0,44044800,20316160,14165760,101580800,130785280],![45235200,18094080,28331520,18094080,58210560,30474240,28331520,105644032,131420160]⟩
private def d47 : Tree := packed [0x199a2c43392c6049491c4049490c424a6c056b0c02c010402,0x1c40296c684779bc602a2b5c40593a4842e86c60499a38404,0x1d7caa18cc11ee280920bfc80a0048de09805bdc09402b0f6,0x10fc1e193bd03c1a6feb3d502f583e88dd506e989ca9d9508,0x10366a383a2df01d2c6c8b2db01e4ab93d3b501dce9e0f3ad,0x102f6c603b3c403b2c401b2c60581c405808476c050c02b00,0x1c111cea0fc8130e09208e09402e6c403c684018ac605c484,0x106e3a1d3ad01e5fb93d50e82c4add502e8a78d9502eaa18c,0x145ba82df02abab82d701c0a0a3d70a8a8cf2db04a9ccf3b5,0x1dea2c41b928659c1c40484e18404e5d08404f6c058a0c030,0x19805a3b0940583968429fbc67bf5c4059ef48403b8f38404,0x1fd8504a8aaa18cc147a9e89d811689a09212a3e0a009cc80,0x1f9e6feb3d572e3e88dd5039f89ca9d9547a8bcfcc531e9d7,0x18cc373eb93d3b541c2ceb3dd20e8a2b5d502dc93e4f59506,0x1c403b08436c00180c0293b8383a2df02d0b394e4c30882d7,0x1c6c40286847b8604858407848405c38405c28405c1c40290,0x10ce7f3ed950eeaa18cc12ea0fc8127809213f0a007809403,0x180a0a3d7018b93d3b5018497e3dd01e1e193bd0386feb3d5,0x1fdf2c403fd91c402efd0c457a0c030010a90f58003cf4102,0x104c2968403c2eb8602eac58405fcf4842dd68603f0a38402,0x18cc104b78bbc8d8114e7c0920eebf0a005f2d09805fcf094,0x1c891ecc50ccd85ac856cd19e858903e7ca80a5a105ef8aa1,0x181e193bd03c28888c3d501b9a593add504a6c996acd50196,0x1a0efe4c2db01a38bc2d4d34fac82a4dd02cdcb93d3b501cc,0x1c1c403b3e0840188b0c02f01ace4faf2df02f2a380d4d701,0x106bddb863c8a860686b58406d1a48403c1d3842992c403db,0x1d18bbc8d8113aad09209c2b0a006d09806d1a0940497f684,0x1d55be4d2fcd506d1d39ea5857aa8bcfcc50d9c8aa18cc106,0x1c3a904bfeb93d3b550c8b0d3dd01dfc1e193bd04fae8bcfc,0x1dec2d745a585ebdb06b18080dcdb01c6b1ca92dd0286edf8,0x18426c070c02b00030118b0cb8003b9410187a080dadf7dee,0x1c48402a6c673c40283840382c401a2c60481c40180c40380,0x1a18cc1018981dcc129c09218909807b09405a68402b5c405,0x1b2db058da493b50683a1d3ad0a83f09dd504e888bd9503ca,0x190c40291a08462b0c02e06018383a2df01ce8e82d70886c8,0x1a1f484018c96c60395e38402e4a2c402a9c2c602afc1c41e,0x11bdfd092158f909805f4a09401fc8604bc868402a095c404,0x1d502dcc7a1fcd501e589cfed8501decdab95a17e8bbc8d81,0x1a4a3b506abc5e183ad0ae1e193bd53c0aafbbd07a78593ad,0x18bab82d704df83e5b2db01e588d2c4d318eedcc4a101bbee,0x1da8609b58409b484268604c38442c604b08401e0c02c0499,0x108ea89ad8118b09203c09809b09401cc8605a684089b8601,0x1b52690c4dd098080dbbd6d85ac850a86d685a118eaa18cc1,0x1dadf0392e0f2d751f7a2a30a8ce3a4c308d1f7c2a34ea4a3,0x103d2e38403d2e2c403d2e1c403d2e08475e0c02d0006c080,0x1e098058fb09404e0f6c435a5c404dab48479878601bec686,0x1d7fd9102858aa18cc155a9e89d811cdfc0920dfba0a00ac4,0x1a5a8d3d504ae83f09dd502c9d2ad9502c7a8bcfcd103f4c9,0x1d770eda493b54085dae3dd019ed285d3b5728785a3d503d4,0x18405e28404f18404f08401a0c02b01aaa383a2df71ee8e82,0x11480a006f09405c6843b8604958405e484029786568605e3,0x1a3f54888c3d50a8aa18cc504a8bcfcd10dc9d7fd9126d092,0x182d74080dbd701b0d0f3d501e9e0f3ad01c4e5a3dd01e1a5,0x10286b1c402d3f18404dfc0845ca0c03000034080dadf6e8e,0x1968459fbc601a7b5c405afa48402f2d38404daa2c41cc286,0x1e89d8113fcd0921295f0a00aaa809805b4a0944ca6c404b4,0x1f09dd502f9c9d2ad950186c8bcfcc504ab8aa18cc10186c9,0x122f285d3b523a5f4c5d503dbf3f5e59506ffe785a3d52ec3,0x1a2df02ced390b4c3018fb3b594c97d8da493b548a5dae3dd,0x1c58406c48405838405e28405d18405e0840190c02a428383,0x1a9d7fd850eaaa18cc127909211c0a007a09405e6844b8605,0x1dd01c1e193bd61c4a3dd44e995a501a888c3d545a8d3d50d,0x1b0c02d45b9e3d70389e3d2cb4ce3a4c3038ea4a3b544e5a3,0x104b58406d48402f78606d38406a284128605918405908401,0x108caa18cc1018df59c8124d0921290a006d0940596846b86,0x1e3d549d5c2d50cc7f3ed9565a0c3a505e8bcfcd129d7fd91,0x18080dbd73390b4c371ea92d32280f3ad02e080dbad01c3f7,0x103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c47 : check b47 d47 = true := by decide +kernel
end

section
private def b48 : Box := ⟨![31744000,0,14165760,0,44044800,30474240,14165760,101580800,130785280],![45235200,18094080,28331520,18094080,58210560,40632320,28331520,105644032,131420160]⟩
private def d48 : Tree := packed [0x104e2c404e1c40580c436c00180c02d040213fdc08003d541,0x107a09401bc8601c6c404d68401cb8603f58407a48404e384,0x1bdb3d503caefed950ec8a0ecc107ebbc8d8126c09212b0a0,0x102afa6a3b502859493bd43e3a3dd48b98d9d65f3a5b50686,0x10280c02c0a90f58003cf4101e080dadf2380d4d74280ecc3,0x102bc8603e6840ecb8601ca8607958409848401938401b0c4,0x180a5a10181b3ada11ee8a0ecc1078bbc8d811df092098094,0x1f8c3a906a59493bd05a0b0f4dd05e5f3a5b503e4c2ddd56a,0x1e2d703c080dcd701c6b5c3a303e280ecc3048fa6a3b506cd,0x102c6c08401b0d0c02c18b0cb8003b94102c080dadf04caa0,0x102b8ab8605eb85840698f484029da38402b6c28402b6c1c4,0x1cc8bbc8d811dded09209a3c0a0069fd0947cbc8604d19684,0x1dd43e9b6c5b5018eadab95a12182e68da10fbcc8a0ecc10a,0x1d4c3038eb2d6e3b5019fa59493bd0393a080dbbd69a080db,0x101838080dadf039287a9e2d720e89dc2cb01f389c8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c48 : check b48 d48 = true := by decide +kernel
end

section
private def b49 : Box := ⟨![31744000,0,14165760,18094080,44044800,20316160,0,101580800,130785280],![45235200,18094080,28331520,36188160,58210560,40632320,28331520,105644032,131420160]⟩
private def d49 : Tree := packed [0x101f2c601a1c403d18402d0c402a08456c050c02904020506,0x111c0a007909406f6c402d58206e48401f68604f38404f284,0x1b503c1e193bd0886feb3d50bc3e88dd50d8ea0fc8127e092,0x1a7b0c40392a0846db0c02c01adf882d702e5e5d2d72b93d3,0x1d9a48401d5d7860191e68604b9e38404b9e28404b9e18401,0x11185a0a006bf809804de80943cecc604b9e6c401e1858204,0x1dc9501c7a6d8ecd103a4ead8dc9101c7acc69d811aca8092,0x196e888c3d565a4dbe3d504c9e593add554c0d4add506cad8,0x1b0846cb0c02b18b0cb8003b9415ad086c3d548c2ce9bbd06,0x1c48401a3d786018fb68604b5b38404b5b28404b5b18404b5,0x1f4d0a006a5d09804ebc094538cc604b5b6c401aaf5c204eb,0x1ecd102f28ad8dc912ae981dcc10288ecc69d811b96809210,0x1c888c3d526e4dbe3d50481c593add547a0d4add5028aa6d8,0x1c064b0c02913fdc08003d5417b9086c3d56ca1e193bd06c2,0x1b0d2840297f1c40298e1840392b0c4019eb08413cd8008b6,0x104c2f09404b0f6840491f58408898604c2f48404c2f38404,0x1d106a5c4d8ccd124c8e6f3a119b280920fdcb0a00d96a098,0x14ca0c028408ba0e3d502c3c8b2dd228080dbdd06e4c88ee2,0x1d6860580c3840580c2840580c18474f0c4048bd0841fe6c0,0x101f5b6c4038b968428eb8602c0c5840580c4840185b78624,0x101b9a7f3ed9106d88bbc8d811c8bc09211fad0a00580c094,0x107c9e6d8ecd5058087c083d102bcc9d5c2d1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c49 : check b49 d49 = true := by decide +kernel
end

section
private def b50 : Box := ⟨![31744000,18094080,14165760,0,44044800,20316160,0,101580800,130785280],![45235200,36188160,28331520,36188160,58210560,40632320,28331520,105644032,131420160]⟩
private def d50 : Tree := packed [0x18603faf1c459b18404d490843696c04ac0c0280402050603,0x187b6c4029d9582059ee4c452f686049bf384049bf2841ad2,0x1c0a3e88dd509d4aea0fc811ec990920f91f0a005b9809405,0x1db5aabd1e2db01a2ab93d3b563a1e193bd06ec86feb3d508,0x103dba28404c2e1c404c2e08405ec807590c02d017cd0b8ca,0x19404cd86c4018f958203b6e4c4018c848433d68603dba384,0x1d8ecc501c68cc69d811bd590920e9bf0a00db2909804f6e0,0x1b7e5b3f3d505f3c593add53d81c49dd52ce9d5c2c501b0c6,0x1db018b8b93d3b543e1e193bd0fe6bd93dd0393e888c3d502,0x18405d38406a18406a0840190c02714c09cc2df01cee9c6a2,0x19123d09215c0a00df09806b09405d6840185c403f58406a4,0x1028483d3d506c8a4d2d50188a4d2c509a4f4dcc502eea0fc,0x10118b0cb8003b9412cc3abdb52a1a39b67e5a3db6080dbb5,0x18603bdc38403bdc2841eb28604a7f18404a7f08475c0c02c,0x1980583f09404a7f6c41db5c216f58203d6c4c46ff4843d96,0x1d503c4c6d8ecc50190acc69d811c9ef0920da9f0a00ef380,0x1d3dd03c9a888c3d501a2a5b3f3d503fce593add562a1c49d,0x180c02801d4e88cd2db01ffaea4a3b512a1e193bd01a5e4bb,0x1968404e5c40194c404d48405938403f28405f18405f08401,0x1d507c8a4d2c508c4f4dcc521d09213e0a012a09806809405,0x1538689bb668cb3db2ea4a3b521e193bd43a4bbb501c483d3,0x1ada08410ed8006e6c064e0c02713fdc08003d54128ce8bdb,0x104be848404be838404be82840388e1c401b5a18410e0c404,0x11996b092108c90a00da4809804be809404be868403f2c584,0x1d3d521a88ee3c506b2e88ee2c505ea84d8ccc525e1e7ecc5,0x18cf38407f28404f4f18404f4f08417c6c069f0c02b75e395,0x111d180a005c2e09404f88684308b860381c58405b8e48405,0x1ecc503f4e7f3ed8504d4eaa18cc105fb8bbc8d811efff092,0x180dbdd5ca080dbb5039087c083c501d1e9d5c2c50595c6d8,0x10d41368ab9e3d73ce58bd3d706aea3a2c72beff6f3a57fe0,0x18406f48406f384128406e18406f08436c060c0240d8eae80,0x1d5268593a50baea0fd812690921890a006f09406d68404b5,0x12080dbdb04c6f393d507a6f392d509c390cc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c50 : check b50 d50 = true := by decide +kernel
end

section
private def b51 : Box := ⟨![31744000,0,0,36188160,44044800,0,0,101580800,130785280],![45235200,36188160,28331520,72376320,72376320,40632320,28331520,105644032,131420160]⟩
private def d51 : Tree := packed [0x1c402d797d08439c9b6c02a8bc0c025040211a0e08002ab41,0x1e48418a3e78608d3e68603e0b5e38403e0b5e28401899e90,0x1909803e0b5e09403e0b5e6c47ff8c5c2018f9e958203e0b5,0x1f783e88dd530c7c7918c9115898be0920bfcc6f0a00bc1e8,0x101a680c02a05030106e0ce8003cf4106c1a286feb3d5059d,0x102e4e78604faf38401a4b58602ab948601a0828403db80c4,0x1a004cba09805b3b09433a18e03db86c403b3858203db8484,0x1ffc6bf9dd50781c7918c9105e0cea0fc811ea990920da8e0,0x18fe6feb3dd019ac3e88ddd01e2c080dddd01dcca9eabed05,0x107d384228476c001a0c02701d4aca4d3ed048febbb83dd01,0x1018ea0fd810aaea0fc812d90920ba0a00b90941b8607c484,0x1aea0fd8505e3c8edd102c79ef2d105c3c8ecd11086d282a1,0x1108080dbdf068396d58f2cedbd872080dddd09e3c8ecd506,0x18605f384548666c001b0c02508d0b08002ab0e95fe800b42,0x11086d282a10c8ea0fc812cf09209c0a00ad09409948403a6,0x1cab8b39502c6feb3dd02aea0fd8505879ef29111c3c8ec91,0x1800b1fb6de8007430ee080dbdf0483a38d8f01a5c1ad8702,0x18604e28404b1840680c466c060c02819f1908002950e95fe,0x18128b09215c0a007a0940686c404d48401978606a38401d4,0x102a3c8edd50a83c8ec9502a7918c9102cea0fcc10aaea0fc,0x1f28003b94102c080dbdf02ccd6f3dd6080dbed06c79ef3d5,0x1918402f9c0c401a4e08404e6c07990c02c02060503011be0,0x19eb6c401d9e58204eeb48441e78604b8838404b8828404ae,0x1ccc69d811b9090920fa8d0a00af4e09804eeb09408ecc604,0x1a4c7918c9517e6d282a90183c7918c9101a4cc95bcc101a4,0x1b7e0edc5d50180d0f48bad059ca888c3d504f3a593add501,0x18401f0c430840280c02b18b0cb8003b94101c98f92a3d501,0x19403d6c403e58206c48406878601c68607938407928406c1,0x1a90c87918c91028cc69d8104cea0fc8122c0920c80a00790,0x1d507ef92a3d52c82a5d501a888c3d50bc593add506e5c7a2,0x1f0c402c08436c00180c0296080dbd701b2c5f2ed0292a494,0x106b09406a6c405c58406a484478606b38406b28406a18403,0x1ebe39106a4abcd9102c7918c9101c9e89d8123e09216d0a0,0x12b2cbdd3952080dbed6080ddd5088ea0fc8567ebe3d109c7,0x18606c48404e38406c28406c18404f0c401908436c00180c0,0x1fd8123d09215e0a006c09403d6c402a68405f58401898628,0x1cafca501eea0fd8566d282a90ac79ef2d127918d9107cea0,0x18002ab0e95fe800b426080dbd72080ddc70983c8ecd50285,0x186348407a68609e38402a58603e28466c002a0c02a08d0b0,0x1a5cafca1018ea0fcc107cea0fd8125e0920c90a00a909438,0x183c8ed9526d283e90d86d282a90de79ef29101e3c8ec9102,0x1e080ddcf0da080dbd74bbb839105879ef2d505e3c8ecd506,0x18466c060c02719f1908002950e95fe800b1fb6de80074306,0x10696c4568406e484019786368606e38403f28405f18406e0,0x18dd147918d914ea0fcc109aea0fc8126809218a0a006e094,0x10be79ef3d504a3c8ecd50583c8ed9501e791]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c51 : check b51 d51 = true := by decide +kernel
end

section
private def b52 : Box := ⟨![31744000,36188160,0,0,44044800,0,0,101580800,130785280],![45235200,72376320,14165760,36188160,72376320,20316160,28331520,105644032,131420160]⟩
private def d52 : Tree := packed [0x1f5804fc0c02b05060103040b88e68001c11ca9c68001b742,0x1c3c47eb4c602bf82c402ee81c418d184048580842bb6c015,0x1ff809805ebb094048586c40397a58204fbf4c447d6c603bd,0x1a0e3950bd6e3e88dd50be2eea0fc8120e480920b8d80a002,0x1f3a3d7018fabe3a3db02cb8e82c3dd01feeaf2e3dd038bd3,0x1c02817bee18001f211a6e78001ea4202018fb1a4e2d755c0,0x1c426c60593c401b38422c40681c4518406d08446c0258070,0x19dd50d8ea0fc8127809216a0a007809406d6c403858206f4,0x153d0c0294ec9a2d749af93db62c3b3b50ba5f4a3d50ac2bc,0x1dbe2c401e292841fe1c4049ea18404be80841cf6c01c9580,0x18ba09404be86c402d48582058ba4c4019883c403a6838402,0x186e3e88dd50684aea0fc811cc890920f92f0a0069da09805,0x1426ee0f3a3d73ece82c3dd019acba293b5068ac6feb3d508,0x1d08411e6c02ed58057b0c029019c9b8001b81084c58001b4,0x195c204d5a4c404d3a3840391f2c401c1b28404f2d18404f2,0x1fc811bbde0920fafe0a008dfb09804f2d09404f2d68401de,0x1feb3d504f6c3e88dd50282a4eccd8506abf9fcc103aaaea0,0x184c58001b4433eccdeb2db06a7edbbb5158fe1f3d50893c6,0x105d08426c055800190c02a05c4b38001c1019c9b8001b810,0x19404a68405c5c204d4c40193c403c384748603b2c404f184,0x1e88dd502889de2850bcea0fc8128c0920de0a008909807a0,0x1a3d7038abbe3db0185e682a504eaf2e3dd01afe1f3d50dc3,0x104a2b08438a6c012d5803db0c02819f1908002914102e0f3,0x1c403e6a4843ca3c403e6a3840188d4860399e2840399e184,0x107facea0fc81229ad0920dcf90a0068c809404a2b6843ca4,0x1dd5fcfe1f3d50c9883c8ec9503868ea0fcc103868ea0fd81,0x128040205010306e0ce8003cf4103d380f3a3d705cfaaf2e3,0x1c20594c463c404a38464c604a2c404a184058084358070c0,0x1a3e88dd521b0921280a016f09806809403b6c401d6840485,0x1b18683dd018bf1d3dd3195a39501ce8793d50586feb3d50a,0x1eb80841aacc0039c802dd5806d90c02703b0a78003cf4102,0x1b3e09401b386c40481e5c203eb848403eb838403eb818403,0x1028cd6f3dd0ae7c593add51eabb09205a9c0a016c4909805,0x1df039ff2fdcbdb04aacdb1c3db32abcaa3db04f28088a2a5,0x1e2808403cc802be58059f0c02a1f91998003b941058096f3,0x18db5c203f0d4c403e2838401b3d2c40281d28403e2818403,0x11b82c0920d8ac0a0128be09804e8809402cab6c475868403,0x1dd1eb3abb3950191909cd3d502ace888c3d508d6e593add5,0x128040201f88af3a3d759a9bca3db59a4c3c2a501858bf1d3,0x105c5c204e48404e38434c60481c4318404e08455800180c0,0x1d504eea0fc812690920ce0a015c09806e09402b6c401c684,0x1d702a8bce3db02a4c3c2a504cbf1d3dd4e8793d50dc3e88d,0x18405d18405d08455800180c02803b0a78003cf4103c1e6a3,0x129c09202c0a01ed09807c0945684019a86658404d48404c3,0x1e3db64c4d3db07c088a2a52b8be4850ec590ecc52ca0dcc1,0x11f91998003b94103c096f3df3380a39b07edb1c3db01a8d0,0x1840491b384039fd28403fac18403fac08421c5805390c027,0x1920f8cc0a010d9c09804ee909403feb684019fc5c40491b4,0x1d09cd3d503bca888c3d508a9a590ecc52b8ea0fc911ba4d0,0x14401d58af3a3d70acdb1fbcb31a4c3c2a56c8bf1d3dd0195,0x121a5a58003b905c4b38001c1019c9b8001b81084c58001b4,0x194038ae484038ae38404e3b18404e3b08468a58058f0c023,0x1cc850287aea0fd811daea0fc8122dee092168c809806afb0,0x1bcc3db01bbe4fca2db06d6d2be82856ea8b9d4850bf0c4ec,0x1c022c58053f0c02b19f1908002914103a5f3addbdb07fdd0,0x104c3938465a48603ddf28403ddf18461c0c403e1d0840e96,0x192109ee0a00ad4c0980583b09461c6c403e1d68404c39484,0x13283c8ec953faea0fcc102cb8ea0fd8153cea0fc811c9bf0,0x1df01caccd6f3dd07bbe3c8edd505e4a79ef2d524879ef295,0x10180c080db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c52 : check b52 d52 = true := by decide +kernel
end

section
private def b53 : Box := ⟨![31744000,36188160,14165760,0,44044800,0,0,101580800,130785280],![45235200,72376320,28331520,36188160,72376320,20316160,28331520,105644032,131420160]⟩
private def d53 : Tree := packed [0x18405b08416c0358070c0260402050603011be0f28003b941,0x1d09806809405b6c40684c404c3c4738404a2c401928405b1,0x1f3dd01a4cef3b507a6feb3d509c3e88dd521f09213b0a015,0x184a1840484a084128c8018e5806c90c02c60cd93d7018af1,0x104e2e094048586c425e58204c7c4c4048393840483928404,0x18c8505ecf7ccc105ecc69d811ae4d0920fb4b0a010d6e098,0x1cc8eb3d503888888c3d571e586f3d508858593add505e791,0x1c2df6887a2a3d702888da3db748e82c3dd0188e4cef3b558,0x1e184049ae08413ac80018ad0c02c18b0cb8003b94103e0f3,0x104a6f6c430dac603f7a4c413d68603f7a38402b3a284049a,0x1c69d8111aea0fc811bf580920f86d0a00fd5909804fcc094,0x106cde593add501a3e18badd559c7918c8559ccf7ccc159cc,0x1db01a4ecb4abdb0baaf1f3dd02ff8df5d3d503af8888c3d5,0x184208606a08426c0158070c02c040216efb9e2d748f1d0ba,0x1940186c405d68402858206e4c401b3c405938405b28406b1,0x19101cafcacc102ccc69d8106cea0fc8125d0921790a006e0,0x10a86feb3d507c3e88dd5018590ecc501c7918c85018ea0fc,0x18404c1e18404c1e08412f58064c0c0286df882d746d4d3b5,0x1d09404c1e68473d5c403af84c40195d48404d9e38404c1e2,0x1e590ecc501a6ecc69d811ac2909211a4a0a00c89809804dc,0x1dd05c080dbb506a4c888c3d51883c0e3d5528bdac3c506f0,0x104aa808476c0c02818b0cb8003b94115c7a2a3d72dee82c3,0x186844985c404aa84c44bd3c40496e38404aa828404aa8184,0x102a68cc69d811b83809210c9a0a00cb8d09804e8909404aa,0x1c3d57a8080ddd506cf8590ecd501a7adb9d3c532e8b9f2c5,0x18055b0c02542c5b9e3d76a8af1f3dd18a9d2e3d504d8c888,0x103d0f38404bab28404bab18404bab08413fc8008c6c028f5,0x1d09804bab09404bab68404bab58469c4c403d0f48469c3c4,0x1c02807d0a7ebe38505f684abcd851981f0920fff80a00d82,0x1f48401b786668606f38405928403918406f08436c0258060,0x1d107eea0fdc1018ea0fcc126a09218c0a006f09406f68406,0x101c79ef39503a3c8ed9504a79ef2950683c8ec9502ead8dc,0x19508d0b08002890999848001c10e95fe80074406879ef3d5,0x106f38406f28407a18407a0840195800180c02508d0b08002,0x1f28507cea0fd8104cdf59c8128e09215d0a007a09406b484,0x1b2cb07879ef39505c3c8ec9560c0b3a504c3c8edc505a79e,0x16080dbfb01ebcd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c53 : check b53 d53 = true := by decide +kernel
end

section
private def b54 : Box := ⟨![31744000,36188160,0,0,44044800,20316160,0,101580800,130785280],![45235200,72376320,28331520,36188160,72376320,40632320,28331520,105644032,131420160]⟩
private def d54 : Tree := packed [0x1a3c405afe38405ce818405ce808428e6c017f5804ff0c023,0x11fbee09211f2b0a005ce809405ce86841ea4c405afe4841e,0x104d4e6f393d505abe6f392c507e2c390ccc50999cea0fd91]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c54 : check b54 d54 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨23,2,true,40632320⟩,⟨26,5,true,40632320⟩,⟨4,4,false,5096448⟩,⟨13,4,false,15713280⟩] hb (by decide +kernel)
  rcases box_cases 4 hN with hL | hR
  ·
    have hN := bounds_sound hv [⟨4,2,false,1683968⟩,⟨13,2,false,12300800⟩] hL (by decide +kernel)
    rcases box_cases 1 hN with hL | hR
    ·
      rcases box_cases 3 hL with hL | hR
      ·
        rcases box_cases 6 hL with hL | hR
        ·
          rcases box_cases 5 hL with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
            ·
              rcases box_cases 4 hR with hL | hR
              ·
                exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
              ·
                rcases box_cases 1 hR with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
                  ·
                    exact check_sound hv b3 _ (rebox hR (by decide +kernel)) c3
                ·
                  rcases box_cases 3 hR with hL | hR
                  ·
                    exact check_sound hv b4 _ (rebox hL (by decide +kernel)) c4
                  ·
                    exact check_sound hv b5 _ (rebox hR (by decide +kernel)) c5
          ·
            have hN := bounds_sound hv [⟨11,4,false,20316160⟩] hR (by decide +kernel)
            rcases box_cases 2 hN with hL | hR
            ·
              have hN := bounds_sound hv [⟨13,4,false,29879040⟩] hL (by decide +kernel)
              rcases box_cases 1 hN with hL | hR
              ·
                exact check_sound hv b6 _ (rebox hL (by decide +kernel)) c6
              ·
                exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
            ·
              rcases box_cases 1 hR with hL | hR
              ·
                rcases box_cases 3 hL with hL | hR
                ·
                  rcases box_cases 4 hL with hL | hR
                  ·
                    exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
                  ·
                    have hN := bounds_sound hv [⟨24,2,true,40195840⟩] hR (by decide +kernel)
                    rcases box_cases 6 hN with hL | hR
                    ·
                      exact check_sound hv b9 _ (rebox hL (by decide +kernel)) c9
                    ·
                      rcases box_cases 5 hR with hL | hR
                      ·
                        exact check_sound hv b10 _ (rebox hL (by decide +kernel)) c10
                      ·
                        exact check_sound hv b11 _ (rebox hR (by decide +kernel)) c11
                ·
                  rcases box_cases 4 hR with hL | hR
                  ·
                    exact check_sound hv b12 _ (rebox hL (by decide +kernel)) c12
                  ·
                    exact check_sound hv b13 _ (rebox hR (by decide +kernel)) c13
              ·
                exact check_sound hv b14 _ (rebox hR (by decide +kernel)) c14
        ·
          rcases box_cases 5 hR with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              have hN := bounds_sound hv [⟨4,4,false,19262208⟩,⟨13,4,false,29879040⟩,⟨25,6,true,42497280⟩] hL (by decide +kernel)
              rcases box_cases 1 hN with hL | hR
              ·
                exact check_sound hv b15 _ (rebox hL (by decide +kernel)) c15
              ·
                exact check_sound hv b16 _ (rebox hR (by decide +kernel)) c16
            ·
              rcases box_cases 4 hR with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  exact check_sound hv b17 _ (rebox hL (by decide +kernel)) c17
                ·
                  exact check_sound hv b18 _ (rebox hR (by decide +kernel)) c18
              ·
                have hN := bounds_sound hv [⟨25,6,true,42497280⟩] hR (by decide +kernel)
                rcases box_cases 1 hN with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      exact check_sound hv b19 _ (rebox hL (by decide +kernel)) c19
                    ·
                      rcases box_cases 6 hR with hL | hR
                      ·
                        exact check_sound hv b20 _ (rebox hL (by decide +kernel)) c20
                      ·
                        exact check_sound hv b21 _ (rebox hR (by decide +kernel)) c21
                  ·
                    exact check_sound hv b22 _ (rebox hR (by decide +kernel)) c22
                ·
                  exact check_sound hv b23 _ (rebox hR (by decide +kernel)) c23
          ·
            have hN := bounds_sound hv [⟨11,4,false,20316160⟩] hR (by decide +kernel)
            rcases box_cases 2 hN with hL | hR
            ·
              exact check_sound hv b24 _ (rebox hL (by decide +kernel)) c24
            ·
              rcases box_cases 1 hR with hL | hR
              ·
                rcases box_cases 3 hL with hL | hR
                ·
                  rcases box_cases 4 hL with hL | hR
                  ·
                    exact check_sound hv b25 _ (rebox hL (by decide +kernel)) c25
                  ·
                    exact check_sound hv b26 _ (rebox hR (by decide +kernel)) c26
                ·
                  exact check_sound hv b27 _ (rebox hR (by decide +kernel)) c27
              ·
                exact check_sound hv b28 _ (rebox hR (by decide +kernel)) c28
      ·
        have hN := bounds_sound hv [⟨16,5,true,36188160⟩] hR (by decide +kernel)
        rcases box_cases 6 hN with hL | hR
        ·
          rcases box_cases 2 hL with hL | hR
          ·
            exact check_sound hv b29 _ (rebox hL (by decide +kernel)) c29
          ·
            exact check_sound hv b30 _ (rebox hR (by decide +kernel)) c30
        ·
          exact check_sound hv b31 _ (rebox hR (by decide +kernel)) c31
    ·
      exact check_sound hv b32 _ (rebox hR (by decide +kernel)) c32
  ·
    have hN := bounds_sound hv [⟨24,2,true,28331520⟩,⟨25,6,true,28331520⟩] hR (by decide +kernel)
    rcases box_cases 1 hN with hL | hR
    ·
      rcases box_cases 3 hL with hL | hR
      ·
        rcases box_cases 5 hL with hL | hR
        ·
          rcases box_cases 2 hL with hL | hR
          ·
            rcases box_cases 4 hL with hL | hR
            ·
              exact check_sound hv b33 _ (rebox hL (by decide +kernel)) c33
            ·
              have hN := bounds_sound hv [⟨25,6,true,14165760⟩] hR (by decide +kernel)
              rcases box_cases 1 hN with hL | hR
              ·
                exact check_sound hv b34 _ (rebox hL (by decide +kernel)) c34
              ·
                exact check_sound hv b35 _ (rebox hR (by decide +kernel)) c35
          ·
            have hN := bounds_sound hv [⟨24,4,true,58210560⟩] hR (by decide +kernel)
            rcases box_cases 1 hN with hL | hR
            ·
              rcases box_cases 3 hL with hL | hR
              ·
                rcases box_cases 6 hL with hL | hR
                ·
                  exact check_sound hv b36 _ (rebox hL (by decide +kernel)) c36
                ·
                  exact check_sound hv b37 _ (rebox hR (by decide +kernel)) c37
              ·
                exact check_sound hv b38 _ (rebox hR (by decide +kernel)) c38
            ·
              rcases box_cases 3 hR with hL | hR
              ·
                rcases box_cases 6 hL with hL | hR
                ·
                  exact check_sound hv b39 _ (rebox hL (by decide +kernel)) c39
                ·
                  rcases box_cases 5 hR with hL | hR
                  ·
                    exact check_sound hv b40 _ (rebox hL (by decide +kernel)) c40
                  ·
                    exact check_sound hv b41 _ (rebox hR (by decide +kernel)) c41
              ·
                exact check_sound hv b42 _ (rebox hR (by decide +kernel)) c42
        ·
          rcases box_cases 2 hR with hL | hR
          ·
            rcases box_cases 4 hL with hL | hR
            ·
              rcases box_cases 1 hL with hL | hR
              ·
                exact check_sound hv b43 _ (rebox hL (by decide +kernel)) c43
              ·
                exact check_sound hv b44 _ (rebox hR (by decide +kernel)) c44
            ·
              exact check_sound hv b45 _ (rebox hR (by decide +kernel)) c45
          ·
            have hN := bounds_sound hv [⟨24,4,true,58210560⟩] hR (by decide +kernel)
            rcases box_cases 1 hN with hL | hR
            ·
              rcases box_cases 3 hL with hL | hR
              ·
                rcases box_cases 6 hL with hL | hR
                ·
                  exact check_sound hv b46 _ (rebox hL (by decide +kernel)) c46
                ·
                  rcases box_cases 5 hR with hL | hR
                  ·
                    exact check_sound hv b47 _ (rebox hL (by decide +kernel)) c47
                  ·
                    exact check_sound hv b48 _ (rebox hR (by decide +kernel)) c48
              ·
                exact check_sound hv b49 _ (rebox hR (by decide +kernel)) c49
            ·
              exact check_sound hv b50 _ (rebox hR (by decide +kernel)) c50
      ·
        exact check_sound hv b51 _ (rebox hR (by decide +kernel)) c51
    ·
      have hN := bounds_sound hv [⟨0,3,true,61980160⟩,⟨15,3,true,36188160⟩] hR (by decide +kernel)
      rcases box_cases 5 hN with hL | hR
      ·
        rcases box_cases 2 hL with hL | hR
        ·
          exact check_sound hv b52 _ (rebox hL (by decide +kernel)) c52
        ·
          exact check_sound hv b53 _ (rebox hR (by decide +kernel)) c53
      ·
        exact check_sound hv b54 _ (rebox hR (by decide +kernel)) c54

end CellZeroUpperCert

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 :=
  CellZeroUpperCert.fromMass CellZeroUpperCert.closeModel
