import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-! Exact rational Farkas certificates for the branch where cycle cell 0 lies in `(57/512, 57/320]`. -/

open scoped BigOperators

namespace CellZeroHighCert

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
      ring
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
  peakK : (1/50)*ev K v ≤ (1/2-ev B v)*ev (ST R 0) v
  peakOrder : ev (ST L 0) v ≤ ev (ST R 0) v
  adjacent : ∀ (j : Fin 7) (root : Bool),
    let f := if root then R else L
    ev (S (j+1)) v * ev (f j) v + ev (S j) v * ev (f (j+1)) v ≤
      ev (if root then B else A) v * ev (S j) v * ev (S (j+1)) v
  nonneg : ∀ i, 0 ≤ v i
  capZ : v 30 ≤ v 7*v 8
  capLA : ∀ j, v (li j) ≤ v 7*v (mi j)
  capRB : ∀ j, v (ri j) ≤ v 8*v (mi j)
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
  simp only [cutMass,SM,ev_cat,ev_flatFn,ev_cutScale]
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
    simpa only [cutMass,cutEdges,ev_cat,ev_flatFn,ev_cutScale,S,C,L,R,A,B,Z,ev_V] using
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
  | elo | ehi | tlo | thi | weakElo
  | root (root : Bool)
  | zLo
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
  | .elo => rootCutRow l u K B (ST R 0)
  | .weakElo => ⟨times (-1) EC,-3/500⟩
  | .ehi => ⟨EC,11/250⟩
  | .tlo => ⟨times (-1) TOT,-197/2000⟩
  | .thi => ⟨TOT,1/9⟩
  | .root root => if root then rootCutRow l u B A Z else rootCutRow l u A B Z
  | .peakCap root side => if root then prodRow l u K (times (-1) A) (ST R 0++JJ) (1/2) side
    else prodRow l u K (times (-1) B) (ST L 0++JJ) (1/2) side
  | .zLo => ⟨ST L 0 ++ times (-1) (ST R 0),0⟩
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
  | elo => exact rootCut_sound hb _ _ _ (hn 0).2 h.peakK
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
  | zLo =>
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
    have hm : 0 ≤ M := by cases root <;> simpa [M,m,A,B,ev_V] using h.nonneg _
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
      simp only [newBox,hs,Bool.false_eq_true,if_false]
      refine ⟨?_,(hb s.coord).2⟩
      change (s.endpoint:ℚ)/denom ≤ v (boundId s)
      linarith only [hg,hl,h.2]
    · simpa only [newBox,hs,Bool.false_eq_true,if_false,hi] using hb i
  · by_cases hi : i = s.coord
    · subst i
      simp only [boundOK,hs,if_true,decide_eq_true_eq] at h
      rw [h.1] at hg
      simp only [newBox,hs,if_true]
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
  simp only [lowerInt,withCoeffs_eq,List.sum_ofFn,Int.cast_sum]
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

private def initial : Box := ⟨![45235200,0,0,0,0,0,0,101580800,130785280],![72376320,72376320,72376320,72376320,72376320,72376320,72376320,105644032,131420160]⟩


set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi s0Lo hsum ak kb cover top sp qb rLo rHi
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
  have el (j : Fin 7) : ev (CellZeroHighCert.L j) v = L j := by simpa only [CellZeroHighCert.L,ev_V] using vl j
  have er (j : Fin 7) : ev (CellZeroHighCert.R j) v = R j := by simpa only [CellZeroHighCert.R,ev_V] using vr j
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
  have ePL (j : Fin 7) : ev (ST CellZeroHighCert.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST CellZeroHighCert.R j) v = R j+R (j+2)+R (j+4) := by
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
      simp only [el,es,ev_times,ev_cat,eqN,eb]
      rw [show 1/2 + (-1)*(s (j+1)+s (j-1)+b) = 1/2-b-(s (j+1)+s (j-1)) by ring]
      exact (hlin j).1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sp j).le)
    · intro j
      simp only [er,es,ev_times,ev_cat,eqN,ea]
      rw [show 1/2 + (-1)*(s (j+1)+s (j-1)+a) = 1/2-a-(s (j+1)+s (j-1)) by ring]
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
    · simp only [ea,eb,ez]; nlinarith only [haZ]
    · simp only [ea,eb,ez]; nlinarith only [hbZ]
    · simp only [JJ,ev_cat,ev_times,eC,ec,ePL,ek,eb,neg_one_mul]
      change L 0+L 2+L 4+((∑ j,s j*s (j+1)) + -(s 5*s 6)) ≤
        (s 0+s 2+s 4)*(1/2+-b)
      change L 0+L 2+L 4+((∑ j,s j*s (j+1)) - s 5*s 6) ≤
        (s 0+s 2+s 4)*(1/2-b) at pa
      linarith only [pa]
    · simp only [JJ,ev_cat,ev_times,eC,ec,ePR,ek,ea,neg_one_mul]
      change R 0+R 2+R 4+((∑ j,s j*s (j+1)) + -(s 5*s 6)) ≤
        (s 0+s 2+s 4)*(1/2+-a)
      change R 0+R 2+R 4+((∑ j,s j*s (j+1)) - s 5*s 6) ≤
        (s 0+s 2+s 4)*(1/2-a) at pb
      linarith only [pb]
    · intro j h
      simp only [ev_cat,ea,et] at h
      simp only [ea,et,ePL]
      nlinarith only [tA j h]
    · intro j h
      simp only [ev_cat,eb,et] at h
      simp only [eb,et,ePR]
      nlinarith only [tB j h]
    · simp only [ek,eb,ePR]
      nlinarith only [pk]
    · simpa only [ePL,ePR] using po
    · intro j root
      cases root
      · simpa only [Bool.false_eq_true,if_false,es,el,ea] using (adj j).1
      · simpa only [↓reduceIte,es,er,eb] using (adj j).2
    · rw [vz,va,vb]
      have h := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => (nn j).1)
      linarith only [za,h]
    · intro j; simpa only [vl,va,vs] using (show L j ≤ a*s j by
      nlinarith only [(hlin j).1, mul_nonneg (sp j).le (show 0 ≤ a+b-(1/2:ℚ)+s (j+1)+s (j-1) by
        linarith only [abLo, (sp (j+1)).le, (sp (j-1)).le])])
    · intro j; simpa only [vr,vb,vs] using (show R j ≤ b*s j by
      nlinarith only [(hlin j).2, mul_nonneg (sp j).le (show 0 ≤ a+b-(1/2:ℚ)+s (j+1)+s (j-1) by
        linarith only [abLo, (sp (j+1)).le, (sp (j-1)).le])])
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
    rw [show (initial.l 0:ℚ)/denom = 57/512 by decide +kernel, show (initial.u 0:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨s0Lo.le,cellHi 0⟩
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
    rw [show (initial.l 6:ℚ)/denom = 0 by decide +kernel, show (initial.u 6:ℚ)/denom = 57/320 by decide +kernel]
    exact ⟨(sp 6).le,cellHi 6⟩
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
    | 9 => .elo
    | 10 => .thi
    | 11 => .tlo
    | 12 => .root (bit a)
    | 13 => .zLo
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
private def b0 : Box := ⟨![45235200,0,0,0,2063360,0,0,101580800,130785280],![72376320,36188160,27141120,32180480,19641600,27141120,35156480,105644032,131420160]⟩
private def d0 : Tree := packed [0x1f9ea80039f04c7d68001ee1a90ce8001ea09aeea8001d147,0x116c0130585a4805008b0f28003df08b0f28003a31d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![50790400,0,0,0,19641600,0,0,101580800,130785280],![72376320,18094080,13570560,32180480,37219840,21585920,35156480,105644032,131420160]⟩
private def d1 : Tree := packed [0x1a3c406a2c406a1c402b0c403f0845d8056c00190c0270306,0x10a84eebdd525f09215a09806e09406a6c402e58206a4c406,0x10ba1bf8aab018acbe3ad0189f2b3b524d083ed0987eac3d5,0x1c05090c0290cccfc8001f201a9c48001ee42000180cfe2db,0x104ecc2c401c492c603a8b1c403a8b0c419cd8051b6c002d4,0x1a005dac09404e1e6c401e7a5c26f858204ecc4c404ecc3c4,0x1a0c698c3d509e582e8cdd50be78ea0fc812085a0920af7e0,0x10388b2f492d502a0ee95a3ad67c793e3ed01dc8acc8bbd05,0x1801ca6c014b4c055b0c02b0592e08003df0592e08003a342,0x10486d3c430c4c603d692c42c82c60399b1c403dad08415cd,0x19216a6e09805c0e09401fdc6c4028996845ed5820486d4c4,0x1e692b3b570a394c3bd02acc7b4e3d50a9284aafdd51ef490,0x1ed9a9ad302e581a3aadb04c5cce6caab03c7ec86d3ad0283,0x18051b6c043c0c02a0cccfc8001f201a9c48001ee42000362,0x1b1f3c404b1f2c401d0f2c60396a1c434a0c402e2808412ed,0x10488d0a006b1c09404e7968401b185c204e794c435a6c604,0x1c3b50480c698c3d50bc4a2e8cdd50df4aea0fc8123ed9092,0x1ac92df0393e7d1f2d703f18a8992db06a8a8f8c3ad6ac88f,0x1ad801ea6c05490c02a0592e08003df0592e08003a3420ea0,0x1c404a8c3c438a4c603f0a2c45f92c6039191c403c9b08438,0x1921583f09805b5d09404a8c68401afdac601a0c5c202f8e4,0x187cdf3ad358692b3b503b8e7b4e3d509c884aafdd51eb690,0x1e9e692d2d702b98a8992db51ead4f2db0487efc78aab04c9,0x1dd805596c049e0c0290cccfc8001f201a9c48001ee420001,0x104cde4c404cde3c404cde2c460a28603edc1c403edc08422,0x11fc6e0920cdc90a005cfb09402d2b6c402c6b68402d9c5c2,0x101a3cacc8bbd05fc8698c3d509b2c2e8cdd50baa8ea0fc81,0x103a3425fe0ac92df01f6c7d1f2d773ce95a3ad4d8793e3ed,0x19f2f9d8001ee1dddfd8001ea51040592e08003df0592e080,0x1ee1e8d9a8001ea04e3c38003df04e3c38003a32292a38003,0x103df04b4a68003a321e38680039f09c29a8001f25eba8001,0x1039f0aa0d48001f2018dd78001ee1ebcb78001ea04b4a680,0x1293ecbc03ec6c0140485898003df0485898003a321b3e980,0x1048382c401c9f1c4049590841add800796c017d4c064e0c0,0x110fe909804ed809404ed868402abb5c2049594c4049593c4,0x180ab8ddd05aec7b4e3d507aea4aafdd51a9ee0920efad0a0,0x1d2d711e7cca48326eea384a10188f1e5f3dd26a4bad3dd25,0x101afe692]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![50790400,18094080,0,0,19641600,0,0,101580800,130785280],![72376320,36188160,13570560,32180480,37219840,21585920,35156480,105644032,131420160]⟩
private def d2 : Tree := packed [0x1842d8066c060c0280cccfc8001f201a9c48001ee42000306,0x1b6c403a5c2258206c4c406b3c406b2c401928605b1c405b0,0x1a698c3d50ae2e8cdd50d8ea0fc8126b09211e0a006f09406,0x1e08003a34202b2f492d50288f8c3ad6acc8bbd27b0dbed09,0x1c4728603a1c40590843d8036c070c02b0592e08003df0592,0x1a09207b09808a09406868465c20684c40683c401f4c60492,0x192b3b502a7b4e3d50fe4aafdd508aea0fc8105cdf59c812e,0x18adb03caac92db03b0c1caab01ca9282ab07c7cdf3ad02c6,0x12d8066c060c0280cccfc8001f201a9c48001ee420004ead2,0x18206a4c4148406c3c406c2c43386228641c406818406c084,0x1d8dc850acea0fc8124909215a0a006c09406c6c403a5c265,0x10592e08003df0592e08003a3420bc698c3d509a2e8cdd56a,0x13ff28603cb918404db9084138d802fe6c00ac4c052d0c02a,0x185c246b58204db94c404db93c4019084c603cb92c477c386,0x1088ceea0fc811de2b0920fd9e0a005a6e09404db968402eb,0x10197a08a93fd05a6e7b4e3d508d284aafdd501ef8ad8dc85,0x150c02b0cccfc8001f201a9c48001ee42000302a08abbc3dd,0x105b3c405b2c4738601e28603b1c402818405b0841d8076c0,0x18125d09211e0a006e0944cc606a68403c5c206e4c401b6c6,0x1b563dbe3bd0aa698c3d50aa2e8cdd501ead8dc850b8ea0fc,0x1c02b0592e08003df0592e08003a34201e0aee2df01e88fc3,0x1c40183e3863df28604e0c1840581b084249d801ff6c052d0,0x1ad8611ec860581b68402dde5c20581b4c40581b3c404e0c2,0x1dc8506a88ea0fc811c90d09210d9a0a00581b09432b18e31,0x1a5dddd07eee7b4e3d506a984aafdd562c79dcd8501a58ad8,0x1c28604c8e18404f7e08442d6c04680c02b5ca5e293dd4aa2,0x1c40385c48404f7e3c42f948602eaf2c401ddf2843ea38616,0x18e90a00590d0943ead8616cc8604f7e68404c8e58401f2b4,0x1a39507acc488cd957cc79dcd8507dccea0fcc11ce6c0920f,0x15eaabbc3dd31e096d3fd07d2c7d0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![45235200,0,13570560,0,19641600,0,0,101580800,130785280],![58805760,18094080,27141120,32180480,37219840,27141120,17578240,105644032,131420160]⟩
private def d3 : Tree := packed [0x108b3c40882c401c2c60591c40490c402e08401a0c02c0503,0x19d9501ca809da90fcdf59c8122e09208f09408a6c408a4c4,0x189d3ed03edab95a50ba7eac3d50784eebdd568988cd567b7,0x1d2e5c8ab01efa3f2a304c1ede4d3718cf4c903e5d8a3ad21,0x1ebc18001ee15f8958001ea4f0402e5bea2d701a0cfe2db0b,0x1a7b28001ea0cc9ab8003df0cc9ab8003a31bd5ff80039f06,0x19a8e8003df0c9a8e8003a31ba6e280039f079ade8001ee16,0x1eaf18003a31af7c580039f07c9fb8001ee16d6cf8001ea0c,0x1cd804fc6c04fc0c02e023ecbc03ec6c0140beaf18003df0b,0x12696c604bab3c404bab2c4018492c603dcf1c403dcf08420,0x18124e5909206cda0940dfcc604d396c401d8b58204e0c4c4,0x1b3b501b586e6d3d50ccea3ca8dd5028abccd850ec5cea0fc,0x18cf4c903cecbe193b50398caa7c3ad02c88189d3ed30c5a2,0x1ecc1ebb2d704a5e0cfe2db039485a48aab0292c6c4d10cf1,0x1a1c40394a08413fd804996c04d90c03018e78a80039f4101,0x1f1b4c45fc6c602acf3c401e583840490f2c401e382c60394,0x18124a2b09201afd0a006d6f09404bad6c43cd6846db58204,0x1cbad01d4a5a2b3b50cdfa3ca8dd516eabccd850ee78ea0fc,0x1ede4d302a58da5b3b535cbc084c904ae8985d3ad02d791aa,0x103c685bea2d70589e0cfe2db40c5a48aab02c2cbc4c316e1,0x18003a31bd5ff80039f06ebc18001ee15f8958001ea4c0405,0x18003a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab,0x18003a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a8e,0x103e1c40490c41bc076c070c02b023ecbc03ec6c0140beaf1,0x1c60686c40195c206b4c406b3c434c601f2c404928402b2c6,0x1a3bd03c6e6d3d50fe3ca8dd512aea0fc812fc09208c0943c,0x1d70380cfe2db05aea3aaab07cb94f3ad01e792c3b502809c,0x103b1c4718404a0c446c070c02918e78a80039f410481ebb2,0x107b09406c6c406c4c402b3c404938401d2c404f28402a2c6,0x1dfcbed0786e6d3d50cc3ca8dd50eaea0fc8129c0921080a0,0x1ea4f0401e7c292d702c5bea2d703ca81b3ad7097cbad0187,0x1df0cc9ab8003a31bd5ff80039f06ebc18001ee15f8958001,0x1a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab8003,0x19f07c9fb8001ee16d6cf8001ea0c9a8e8003df0c9a8e8003,0x13ecbc03ec6c0140beaf18003df0beaf18003a31af7c58003,0x1f2c43ce286049b91c4049b908432ad804886c05580c02902,0x190940599b6c402d1e58202d794c40280f48404d7f3c404d7,0x1d3d508e9e3ca8dd50a968ea0fc811eb980920ee1f0a005b6,0x1a381ebb2d7498fe3c3ad65cabcbbbd78cbfbcbed05f8c6e6,0x18007dbc00ed6c06590c02b18e78a80039f4159a3add2d701,0x103b5838403b582c445d2866181c4028eb18402efb08413ed,0x115c9d09804e8909403bbd6c401acc68401f395c203b584c4,0x1a6e6d3d503ac83ca8dd505ba81f19dd51b8390920ad7e0a0,0x187c292d7029fe5bea2d701bfc5bcbbbd01e3a7dfcbed02b9,0x101d2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![45235200,0,13570560,0,19641600,0,17578240,101580800,130785280],![58805760,18094080,27141120,16090240,37219840,27141120,35156480,105644032,131420160]⟩
private def d4 : Tree := packed [0x18003a31bd5ff80039f06ebc18001ee15f8958001ea4c0405,0x18003a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab,0x18003a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a8e,0x10391c402d0c4408476c050c029023ecbc03ec6c0140beaf1,0x108e0940696840185c20694c401a6c604f3c404f2c40382c6,0x1c3b509e5d8a3ad46e6d3d511a3ca8dd5148ea0fc81319092,0x14101c0aee2df03cba4e2d702cbf9a2d706aa8992db02c792,0x1f2c472c601d2860491c404908456c060c02a18e78a80039f,0x1c0a007a09403e6c403868402b5c206e4c401f6c604f3c404,0x101cfbca3b507a6e6d3d50c83ca8dd50e8ea0fc8128f0920f,0x101ea4f0403e0ac92df01cef782d702a889a3b501a3e9c3ad,0x103df0cc9ab8003a31bd5ff80039f06ebc18001ee15f89580,0x103a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab80,0x1039f07c9fb8001ee16d6cf8001ea0c9a8e8003df0c9a8e80,0x1023ecbc03ec6c0140beaf18003df0beaf18003a31af7c580,0x10382c603b1c403b0c40186c050c02a0df6c08001f2410001,0x194018cc60596c4368401c5c206c4c401e6c604e3c404e2c4,0x142ede3bd04a5e293d50fe2a5ddd513cea0fc812fd09208c0,0x120ac92df048ba4e2d706e59ad2db038ad7d3b509c985d3ad,0x1c604a1c403a0c40180842bc056c070c02d09dab68003df41,0x1e09807e0942c8605d68402c5c406d4c405f3c405f2c401d2,0x18dd507c7b79d9507cbcb8cc107cea0fc812bc09208d0a002,0x1d703e59ad2db01c9b9c3b50787fff3ad02c6e6d3d507a3ca,0x15fc6c036f0c02b0df6c08001f2410002aba4e2d701abf9a2,0x1c603bdd3c403bdd2c448c386029ac28603bdd1c403bdd084,0x1b4a0944eacc603faa6c462b68402cea5c205aaf4c401eda6,0x1a5ddd501918cbcec8509e9cea0fc811eaec0920ca4b0a005,0x1a4e2d70292ead7d3b501c7e2ede3bd07ab85e293d508da82,0x1841d8036c00180c02d09dab68003df4102a5e0ac92df18cb,0x1c406c4c40693c406a2c402c38601a28604a1c402918406c0,0x1ead1ecc104eea0fc8122a0921890a006c09406c6844ac635,0x1a6e6d3d50183ca8dd521b09dd506e7b79d950589e6fcc501,0x1c02b060118e78a80039f416a80a4c368b1b5d561fc95b50a,0x103e4b2c402ed82c601b3b1c401b3b08418abc02996c064a0,0x1f09447ccc6048ac68402c5c5c404a0b4c43c96c603e4b3c4,0x1bcd503d4eae5ed8101dca9d68d8120cab0920fefc09805e6,0x185d3ad1382ede3bd018ba5bcbbbd069ce3ca8dd505b187c7,0x1d08419e6c06180c02e05aeaa9ad2d702e6e0bea2db07c8e9,0x10491c48468d6c6048ac3c403fed2c46cf28603fab1c403af,0x1920f89b0a005c7a09401fe9d8605c7a68461ca8602f2c5c4,0x1ca8dd508d0ea9dfcd501adb1a3c5a10cd2c988cd811bb2e0,0x102aaa7b1b3dd0aea8194dd08d1aacbad02e6e6e6d3d50be3,0x1c02f39e0ac92df01ada1bd84d702c8aef782d715c080dbbd,0x13dc2840291a38601a7a28604bfa18404eab0840b86c05ab0,0x1980587909404fad6840586e4c410a68603e8f3840481e2c4,0x1c501feccbcec850184a9fe8cc116d9f09211fe80a00895b0,0x1d3d53c83ca8dd501b7a0dcbdd503a8c8dbcd9502a489e6fc,0x18da5b3b518e2ede3bd028386bd85b50fe391c5d5088b86e6,0x120c0ac92df02838dab94c320]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![45235200,0,13570560,16090240,19641600,0,17578240,101580800,130785280],![58805760,18094080,27141120,32180480,37219840,27141120,35156480,105644032,131420160]⟩
private def d5 : Tree := packed [0x18003a31bd5ff80039f06ebc18001ee15f8958001ea4c0405,0x18003a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab,0x18003a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a8e,0x1918404b7c08432b6c051c0c029023ecbc03ec6c0140beaf1,0x1058eb4c401cfc3c403b1b3840580f2c449b28669b1c403ce,0x1811ded80920fc590a005a8d09401bcc604ffc6c402cce5c2,0x1f3ad1b809ca3bd07f0a6e6d3d507fac3ca8dd50995eea0fc,0x1c0c02c18e78a80039f4134c0ac92df5bcba4e2d70192eb94,0x104bbe38404bbe2c401a7828603dc918403dc908428b6c058,0x1a005cea09403d586c401ae968401a0d5c205a6b4c447a686,0x1dac692ed9501dacccd8cc108ebeea0fc811fc090920decb0,0x14e8fbca3b506b1c6e6d3d50684c3ca8dd501a7c18dedd501,0x10401e8c0ac92df65cef782d701bfca81b3ad01878889a3b5,0x1c9ab8003a31bd5ff80039f06ebc18001ee15f8958001ea4f,0x1a6e280039f079ade8001ee16a7b28001ea0cc9ab8003df0c,0x1c9fb8001ee16d6cf8001ea0c9a8e8003df0c9a8e8003a31b,0x1c03ec6c0140beaf18003df0beaf18003a31af7c580039f07,0x131c405d0841d8076c050c0290df6c08001f2410001023ecb,0x19406b6c4368403e5c206e4c401968605d38405d2c4019286,0x1bd0ac5e293d50b82a5ddd50deea0fc8127d09213f0a00780,0x1dab68003df4101a0ac92df018ba4e2d76ad7d3b501c2ede3,0x18405a7d38405a7d2c405a7d08418cd8027a6c060a0c02d09,0x105bab094228d8612ac8605afa6842edac60290f4c403a9c4,0x1f4ebcb8cc1608ae5ed8103b2cea0fc811ed0d09213e2a0a0,0x18dd530c082bdd504f4e7b79d9522eae5ed853ee5fdccd104,0x1c0aee2df25c9b9c3b51683e9c3dd07f5e6e6d3d502b8a3ca,0x18402b2c402f28401b386528605a18405a08456c050c02c0f,0x10790942d8601cc8605a68402b5840294c403948423c40583,0x1d1acd502e981dd850beae5ed8102cea0fc8127f09212c0a0,0x118e78a80039f4102af97f3d503e8a1d3dd03e2c3a3f50ea6,0x1f2c404a3f2840193f184058ae08412ebc01ba6c06080c02c,0x194278c86058ae6840182b5c41384c40585c484058ae38466,0x1fe8cc103edaae5ed811d92909212f6e0a00487c0980598c0,0x180ddd50590e8b5bcd501a3eae5ed8501e7e7d09d9101e7e9,0x11bada5b3b51ba6ddb3dd078de6e6d3d50183a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![45235200,18094080,13570560,0,19641600,0,0,101580800,130785280],![58805760,36188160,27141120,32180480,37219840,27141120,17578240,105644032,131420160]⟩
private def d6 : Tree := packed [0x103a31bd5ff80039f06ebc18001ee15f8958001ea4c040503,0x103a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab80,0x103a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a8e80,0x1e18404f5b0841fa6c05ff0c0273ecbc03ec6c0140beaf180,0x1c404f5b4c415d6c604dfe3c415b4c604cac2c47aa1c403e5,0x182aea0fc811bf8e09210d2b0a008cea09804fd909404fcf6,0x1db1e8aac92db2ba09ca3bd07e9e7eac3d506f2a4eebdd503,0x11bd5ff80039f06ebc18001ee15f8958001ea4f041caad28a,0x1079ade8001ee16a7b28001ea0cc9ab8003df0cc9ab8003a3,0x116d6cf8001ea0c9a8e8003df0c9a8e8003a31ba6e280039f,0x10beaf18003df0beaf18003a31af7c580039f07c9fb8001ee,0x102d1c402f18405b0842d8066c060c02c023ecbc03ec6c014,0x1c403b68403958206d4c401a6c605b3c405b2c4438601c286,0x1d5018ad8dc850b8ea0fc8125f0921380a006e0942cc60396,0x14163add2d701a1ebb2d702c4eaf3bd09c6e6d3d50aa3ca8d,0x18402c38602e28605818405808436c070c02b18e78a80039f,0x1d09406b6840285c201858206b4c401b68663c404a3840582,0x18dd504a1bf9dd5058ad8dc8508cea0fc8125809212e0a006,0x10501a7c292d701c5bea2d702e2ede3bd0986e6d3d505e3ca,0x1ab8003a31bd5ff80039f06ebc18001ee15f8958001ea4c04,0x18e8003a31ba6e280039f079ade8001ee16a7b28001ea0cc9,0x1f18003a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a,0x104e4a1840581b08436c6c051b0c0293ecbc03ec6c0140bea,0x190e3c401f0c3841d948601bea2c403a682845db38631f286,0x1c8809211c880a0058ba0940581b6c402d8b5c20581b4c403,0x1ebc7eac3d5078de4eebdd501baead8dc8506baaea0fc811c,0x1ebc18001ee15f8958001ea4f042fe8a1d3dd1ead8783dd07,0x1a7b28001ea0cc9ab8003df0cc9ab8003a31bd5ff80039f06,0x19a8e8003df0c9a8e8003a31ba6e280039f079ade8001ee16,0x1eaf18003a31af7c580039f07c9fb8001ee16d6cf8001ea0c,0x11bad803fc6c04c90c0293ecbc03ec6c0140beaf18003df0b,0x1938424a2c404e7f284019493864f9286058c9184058c9084,0x18c9094058c96846ab5840196d4c403f5c48402dc83c402b0,0x1aad8dd854caea0fd8104fa8ea0fc811ccd909211ede0a005,0x108c3e7eac3d506ed84ed9cd502a8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![45235200,18094080,13570560,0,19641600,0,17578240,101580800,130785280],![58805760,36188160,27141120,32180480,37219840,27141120,35156480,105644032,131420160]⟩
private def d7 : Tree := packed [0x103a31bd5ff80039f06ebc18001ee15f8958001ea4c040503,0x103a31ba6e280039f079ade8001ee16a7b28001ea0cc9ab80,0x103a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a8e80,0x18605818405808466c050c029023ecbc03ec6c0140beaf180,0x1809406e68402f5c206e4c401e6c60583c40582c4138601e2,0x1e6d3d50b83ca8dd52ad8dc850ccea0fc8127b09211d0a007,0x19f4102a0ac92df018ba4e2d701e792c3b501e09ca3bd08e6,0x18403938602928606a18406a08416c00180c02d18e78a8003,0x1e09406e68401bac602f5c20694c4468603c3c401b38406a2,0x18dd506aad8dc85038ccd8cc104eea0fc811bc09217a0a006,0x18b01938293d50391b7d59501c2a2b5d50bc6e6d3d50583ca,0x19f06ebc18001ee15f8958001ea4f040180ac92df03e4e3d4,0x1ee16a7b28001ea0cc9ab8003df0cc9ab8003a31bd5ff8003,0x1ea0c9a8e8003df0c9a8e8003a31ba6e280039f079ade8001,0x1df0beaf18003a31af7c580039f07c9fb8001ee16d6cf8001,0x18404bcd08426e6c060e0c02d3ecbc03ec6c0140beaf18003,0x1c403f193c44bc38417f2c404a4d2847083860a928604bcd1,0x1e0920fd6f0a005b3a09433bd8604bcd68402f3b58404bcd4,0x1ca8ba38508e0e79dcd8508a1ebcb8cd101cbeae5ed911ea8,0x1978080dbdd01a58abca3f538a79dcd9502c58882ecc501cf,0x18404f8908440d6c048a0c02901fbd1bef3d548a4eaf3f501,0x1d48403dbd3c4019cc38404f8928401a4d38659828604f2b1,0x1e0920ff8e0a004f8909404f8968404f0b58402b0e4c402bf,0x1d18488cd9502cd8ad8dc850491bb81e905bbeea0fcc11bd2,0x10bc694e2d30bc080dbed08b8a7d0a39506]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![45235200,0,0,32180480,5039360,0,0,101580800,130785280],![72376320,36188160,27141120,64360960,21129600,27141120,35156480,105644032,131420160]⟩
private def d8 : Tree := packed [0x1b5e58001ea07d6898001ad17829b8001a905a2bf8001a64a,0x11395ae8001a90585a48050098bdb8003a31d9f8180039f19,0x116c01303e99c8001ad06a0b78001aa]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![45235200,0,0,32180480,21129600,0,0,101580800,130785280],![72376320,36188160,13570560,64360960,37219840,27141120,35156480,105644032,131420160]⟩
private def d9 : Tree := packed [0x1ee42000601189c808001ea08efee8001ad189c808001a943,0x104e1c404e08436c034c060c0290cccfc8001f201a9c48001,0x190940686c403d5c201958204e4c463c404838472c403f284,0x1858483f50ea2e8cdd50eaea0fc812890920fc0a005f09807,0x1df0592e08003a34402f2f492d504e8e593dd04818e83f501,0x12fa4c04cf0c0290a99b28001aa16f2bc8001a90592e08003,0x1c401c293c401e2f38403a5928403a591c403b1f08404fd80,0x1c0a012f7b0980581d0940489c6844f85c202bdb58203a594,0x1f559c096d3fd0a83a4aafdd501c7cea0fc811c92b0920b8f,0x142004bad9a9ad30189b2a6d2d502dfeabbc3dd02dfe394c3,0x1f28406b08446c034c060c0220cccfc8001f201a9c48001ee,0x1d09216d0a006f09404f6c402868404a5c206f4c406f38406,0x1df0592e08003a3440ca698c3d50a82e8cdd50c8ea0fc8126,0x12f94c06890c0270a99b28001aa16f2bc8001a90592e08003,0x1e5846db4c4029ad48403c083c403c082c4049dd08402fbc0,0x1cd911cd4c0920ac2b0a01696e09805968094049dd68401e8,0x1c796f3ed03ac8080dbfd19a3d683ed0cc080dded0a9b84ba,0x101f201a9c48001ee420006029ee199e29302becdb9b3d54a,0x104e2846386328604e18405808466c014c040c02a0cccfc80,0x1a007a09403e6c401a68403f5c202a5820584c40583842486,0x1c18e83f50ec2e8cdd501cad8dc8510aea0fc8128c09210c0,0x10592e08003df0592e08003a344038d99c3d50588e593dd04,0x10291c405c08444c00180c02a0a99b28001aa16f2bc8001a9,0x1840384c401a48403d3c40193840294c60282c45284019386,0x108e4ae8c9502aad8dc8524c0920eb0a018d09806d09405c6,0x1c199e2d304aabbc3dd03e080dbfd0183cc83ed04a4aafdd5,0x1b68401c3c406e38408b28401d18408b08403d6c040c02002,0x1daeb108595a3950cc0f2fd9510eea0fc812ee09208b09408,0x110e080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![45235200,0,13570560,32180480,21129600,0,0,101580800,130785280],![72376320,36188160,27141120,64360960,37219840,27141120,35156480,105644032,131420160]⟩
private def d10 : Tree := packed [0x1be8cc001ee15cae0c001ea4c04050306011c859c80039f41,0x1bff58001ee15ccc98001ea0cf6dfc003a31c83b3c0039f06,0x1c1ddc001ee15ceb1c001ea0cf4f78003a31c81cb80039f06,0x1847bc00186c024c070c0290cf38ec003a31bffe2c0039f06,0x1e09406d6c403d5c20694c40693c4069284228605f18405f0,0x1dbed0986cac3d50ac3a78dd50caea0fc8125f09213b0a006,0x1c053e0c0280261c3f2d761b5d2d72ba7d3ed40e7cbbd6ecd,0x18463c2c403dfa28404c2f18404c2f0840fbbc022b6c015a4,0x1a003ae90980594b0940594b6c402e1a5c204c2f4c404c2f3,0x182e6e6d3d508a2e3ca8dd507edaea0fc811cfba0920ffa80,0x118e78a80039f4101a383add2d7648d8783dd61e7a683f506,0x1c406e4c406e38406e28402a18406e0843bc046c00180c022,0x1ca8dd501e1b2ddd50baea0fc8126909219c0a006e09406e6,0x1c001ad14b0fbc001a907f3dec001a652040c86e6d3d507e3,0x18001a90cf6dfc003a31acde1c0039f15cae0c001ea0bc18d,0x180039f07f5c78001ee15ccc98001ea0bbfa58001ad14af93,0x1c001ea0bbdbcc001ad14adaac001a90cf4f78003a31acbf9,0x180c0290cf38ec003a31aca90c0039f07f7afc001ee15ceb1,0x1c405f28401a28603e1c4718404d084018bc00196c044c001,0x1eea0fc8127e0920fd0a007909406c6c403c58205f4c405f3,0x1cdf3b502c6a593ed02a2f3b3bd06a690b3d50ca2df9dd50e,0x15cd0c02b0c8e808001ad14fdee8001a9420203e1c3f2d72c,0x1a9838404a9828423b28603fce1c403fce08402f6c032a4c0,0x18bf09804d9d09404c686c402919582018ff4c40399948404,0x143e59fecd143ec9bdd812baea0fc811ab1c0920e82f0a00f,0x1b2d758c4d1f3ed58c49ed3bd069c86e6d3d506e183ca8dd5,0x1c6c024d4c058c0c02c18e78a80039f4133e3add2d75ec1eb,0x1820598a48405acb38405a5c28422c184059a908410ebc01f,0x1811ce0909213c0f0a005acb09405acb6c4019bb5c201c3e5,0x1a3ca8dd539e7f5dc9120a8c1aca13c8c9bdd81089f8ea0fc,0x1a156abe384d116e0d6f3ed39868cb5cd098986e6d3d506be,0x17ed4c001bfa0c02607d6898001ad4124c7c292d707b38d94,0x1c405f4c3840184e48604efe28401d7b18402dc908417dbc0,0x1f88ea0fc812286e09208fbf0a00adb90980688b09402dc96,0x101f4a8a1d3dd3d8d8783dd03f0a894b2910ac6c4e08c9105,0x101ee15cae0c001ea4c04050303aef1bef3d506b0e9a4a3ed,0x101ee15ccc98001ea0cf6dfc003a31c83b3c0039f06be8cc0,0x101ee15ceb1c001ea0cf4f78003a31c81cb80039f06bff580,0x1c002e4c04ba0c0280cf38ec003a31bffe2c0039f06c1ddc0,0x105afb4c405afb3c47b848604b4b28404fdd084489bc06af6,0x1f2cea0fc811fae909211ddd0a005cb809405afb6842aa5c2,0x1bf83a78dd501ffaea0fc8506b184bacd9102a0eccd8cc105,0x1f4c048e0c02601c9a5c0c3dd648b89f3dd06fea6cac3d502,0x18da3847b948621c2c403f0e28404e8b08414dbc03696c002,0x1bdd0921280d0a005b78094058da6840492a584058da48405,0x17fed8783dd06b7e7f7839508a7c4bacd950988aea0fc811e,0x106f38406f2840680842bc066c014c050c02501c9e8a1d3dd,0x18126c09216d0a006f0946d8601fc8606f68401b58406f484,0x1898001ad410ac59fecd50b85edb3d10c8ae5ed8101eea0fc,0x19209909409968409938409928402e6c054c00180c02207d6,0x1d39506e5bcd3d10dc1a5cd910ccea0fcc1058ea0fc813380,0x1f1908002954107c080daaf02c080daeb088080daab0ac5bc,0x186018ee28602b4818404aac08420abc06fa6c02fb0c02a19,0x1b68403d3e4c456f48404aac38401f6c48602b48284028ba3,0x1aea0fd810998eea0fc8120caa0920ea4c0a005e6f09403a9,0x1c18d8783dd01aea4ae8cd50a9fc4ae8d950496cad8dcc535,0x102a4d1bef3d502a4e8a1d3dd04]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![45235200,0,0,0,2063360,0,35156480,101580800,130785280],![72376320,36188160,27141120,32180480,19641600,27141120,70312960,105644032,131420160]⟩
private def d11 : Tree := packed [0x1f9ea80039f04c7d68001ee1a90ce8001ea09aeea8001d148,0x11df9ea80019d0585a4805008b0f28003df08b0f28003a31d,0x116c013]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![45235200,0,0,0,19641600,0,35156480,101580800,130785280],![72376320,36188160,13570560,32180480,37219840,27141120,52734720,105644032,131420160]⟩
private def d12 : Tree := packed [0x1f201a9c48001ee430003010aa5c08003df189c808001ea42,0x1a1c404a0846cc001a6c050c02a15f4c48003cf0cccfc8001,0x19406cd860786843a860385c204a4c404d3c404d2c432c604,0x1d50cc2e8cdd50d87aadd8108cea0fc812780920df0a00780,0x102a692d2df03adb8b2d7028eb5b3dd01a7b0dbed04a698c3,0x1c026cbc04bc6c05580c02b0592e08003df0592e08003a342,0x1c6e4c403c6b3c403c6e2c404e28603c281c403c280842ecc,0x1f0d0920bdbc0a005c0809405a8bd8605c0868401e9e5c203,0x1b7c7b4e3d509dda4aafdd50ad0e7aadd81059dcea0fc811e,0x1df09d2b8b2cf01c8cfcc82d74891aeabbd0180d3c083dd03,0x1f4c48003cf0cccfc8001f201a9c48001ee430002aaa9e5c2,0x1c604ca83c404ca82c404b1f084039cc062b6c046a0c02915,0x1d0920ebdc0a005f2809401d8fd8605f2868404b1f4c43ad6,0x19ca4958d9149aa95a381038cc7aadd8109908ea0fc812188,0x133edb8b2d701cdc58483f506d7a698c3d503bf82e8cdd506,0x10592e08003df0592e08003a3420290a692d2df3ca3fd8aef,0x18606b68402c58405b48405b3c405b2c405c08456c070c029,0x1a0fcc106a7aadd8105eea0fc812ac09212a0a007d09402ed,0x184958d9501eea0fc8572c0d9f90184958d9169a0fc9104ae,0x1842cc076c070c02404ab80d2d703c080dbfd03e7b4e3d50c,0x19406e68406e58403b4c406b3c406b2c401d1c405818406e0,0x1bb0be7b2f3850983e38d850aaea0fc9125d09213e0a006e0,0x151b798]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![45235200,0,13570560,0,19641600,0,35156480,101580800,130785280],![72376320,36188160,27141120,32180480,37219840,27141120,52734720,105644032,131420160]⟩
private def d13 : Tree := packed [0x106ebc18001ee15f8958001ea4c040503011c859c80039f41,0x1079ade8001ee16a7b28001ea0cc9ab8003a31bd5ff80039f,0x107c9fb8001ee16d6cf8001ea0c9a8e8003a31ba6e280039f,0x19d8003cf413ecbc03ec6c0140beaf18003a31af7c580039f,0x1e3c405e2c401c2860591c40590841cc056c060c02a0214fa,0x18128809211f0a007909406d6843ac601a5c206e4c476c605,0x108c6e6d3d508a3ca8dd5038692ed95038ccd8cc109eea0fc,0x1c02f18e78a80039f4103858992df028792c3b501a5d8a3ad,0x1f183c403f182c401e4b28603bbd1c403bee0842c96c057a0,0x10de480a005e7d09405a3a68426eac605b6d4c401af86c603,0x192ed957feccd8cc1038987aadd8107b7aea0fc811fa5c092,0x1b1b7d5950694c6e6d3d50494e3ca8dd502cccbf38cd53ac6,0x1d702a0a889a3b56ae3e9c3ad2eefbca3b501a687a2f5d545,0x1ee15f8958001ea4f0402fcc58992df10a281a2df3ca286bc,0x1ea0cc9ab8003df0cc9ab8003a31bd5ff80039f06ebc18001,0x1df0c9a8e8003a31ba6e280039f079ade8001ee16a7b28001,0x1a31af7c580039f07c9fb8001ee16d6cf8001ea0c9a8e8003,0x1fa9d8003cf413ecbc03ec6c0140beaf18003df0beaf18003,0x106a48403b3c401f2c461c401918403908426c001e0c02d14,0x1aadd812bc0920880a008909402bd86079684019a86089584,0x180dbbd02addf939d03c9f3e3b561debda10f8bcb8cc114a7,0x103c080dadf02f3d3b2d742d78cc302b0e6e3a165bdb4dd40,0x1ff80039f06ebc18001ee15f8958001ea4c040503c58992df,0x1e280039f079ade8001ee16a7b28001ea0cc9ab8003a31bd5,0x1c580039f07c9fb8001ee16d6cf8001ea0c9a8e8003a31ba6,0x1c02914fa9d8003cf413ecbc03ec6c0140beaf18003a31af7,0x18405f4840293c403f38405f2c405f18405f0842cc036c070,0x18d9105cea0fcc124a09214e0a005809806c09405f6840595,0x18783dd2080dbdd6abca3f508a7daa39502eea0fcc509e495,0x107d48407c38406c2c401828401d6c070c02801b1bef3d52d,0x1e7aadd812a90920bf0a007d09401ed864c8607d68403f584,0x1d3bba90685d0d3d10587daa3910bc4958d910dabcb8cc103,0x106d08436c060c02a06c080daaf01c48b92d726bda4ad01c5,0x1d58405f48405f3c401a2c404d28401d386728605f1843186,0x18509e3e38d8507eea0fcd124f0921380a006d09406d68405,0x1c3018d8783dd6abca3f503aad8dcd50487b2f39505a7b2f3,0x101c8cfe2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![45235200,0,0,32180480,2063360,0,35156480,101580800,130785280],![72376320,36188160,27141120,64360960,37219840,27141120,70312960,105644032,131420160]⟩
private def d14 : Tree := packed [0x1938409928404c6c010c01e208df68003cf02b3ca8001aa42,0x1c59fa3910dc1808d9112aea0fc8133909209909408b68409,0x16080daef11c080daaf11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![45235200,36188160,0,0,2063360,0,0,101580800,130785280],![72376320,72376320,27141120,64360960,37219840,27141120,70312960,105644032,131420160]⟩
private def d15 : Tree := packed [0x18001d1470411a0e080029511a0e08002891e99a88001c143,0x18003a31df9ea80039f04c7d68001ee1a90ce8001ea09aeea,0x19c808001ea420216c0130585a4805008b0f28003df08b0f2,0x10cccfc8001f201a9c48001ee42000603010aa5c08003df18,0x1d4c406d3c412c4028386628606d18406d0840186c050c024,0x1918c8509cea0fc8125a09215f0a006d09406d6840495c206,0x192e08003df0592e08003a3420c8698c3d509c2e8cdd50487,0x10285c604c4c60493865286618406b0842d8036c070c02905,0x1a0fc8126909212c0a006e09405c68404e5c205c4c405c3c4,0x1e3dd0685e293dd02a2a5dddd09c4aafdd508a7918c8509ae,0x1d3c406d2c406d18406d08466c070c02202c7a4dbdb02f1f1,0x10aaea0fcc124f0921490a006d09406d68404f58406d4c406,0x106e0840196c040c02903a79ef3d508a79ef3950983c8ed85,0x107b09404a68405e4c405e3c401c48604a28402d38605a184,0x10587918dc52a80d2c54ea0fdc10b8ea0fc8129a09211d0a0,0x12acfe3db038080dbfd0983c8ecd506a79ef39503c3c8ec95,0x108d0b080029508d0b08002890f8cd48001c1430387a4dbdb,0x12f909208b09401d3860ea28608b18408b0840496c010c01d,0x103011c859c80039f4110e080dbfb2cc79ef28503e3c8ec85,0x18476c38610b2860593f1840593f0843eb6c052c0c0270506,0x1a00593f0940593f68401d995c20593f4c40593f3c40593f2,0x1bceccd8cc101bcec95bd8102cdcea0fc811cf8f09210e690,0x1ffc7eac3d505dac4eebdd503a9c7918c8501a6eea0fc9101,0x102dbc28403dde3860587d1840587d0845b96c060c0c02907,0x108ec90a0068ad09402dbc684018ea58403da94c402dbc3c4,0x1918d8505b1e7918c8578aea0fc9108c98ea0fc8122939092,0x1eacfe3db04d9c080dbf507ea80d2950c95a4baccc50285e7,0x184418606a08456c070c02a04d3a7a4dbdb01fdc3c98bbb0d,0x1c09406a68404c5840684c40683c406828401e38652860681,0x18cc507c79ef38509c3c8ed8508eea0fc9124a09213e0a006,0x1cfe2d30185acfc8368a1d3dd6080dbf502a79ef3c503c791,0x1948604b28402d38601a2860481840690840186c050c02a28,0x1fd8126d09213f0a006f0940586840694c402d3c403e38402,0x1d502a79ef2950ba3c8ec9505a7918c8505aea0fcc105aea0,0x18cd48001c14303e8a1d3dd01ad8783dd6080dbed04c79ef3,0x1818408808404b6c010c01d08d0b080029508d0b08002890f,0x1fb24c79ef2850fc3c8ec852ce09208809406b3860bd28608,0x1108080db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![45235200,0,0,0,37219840,0,0,101580800,130785280],![58805760,18094080,13570560,18094080,54798080,27141120,17578240,105644032,131420160]⟩
private def d16 : Tree := packed [0x1038ff2c408e2c60387c1c40497e0c401a3a0846ce0c02905,0x19216daf0980698809405cab6c43085c405c3e4c405c3e3c4,0x1b7d58d04e2e9cef5a5079dc8b8d3d504b2c5cfadd514fab0,0x1a0adc1d2a304e1a9cef4d315f1cdf4d903e7a6afe3ad14b1,0x18415bd8051a6c051a0c02a041ee59892d703d5e6ebb2db07,0x1b6c604b283c404b282c46f82c603e7b1c402bdd0c401a9d0,0x1a0fc8125c0e09206d7909404dbd6c401b5a58204d6b4c424,0x1b9c3b501e4a1e193ed01d0a78db3d50ce4c3faedd50eb28e,0x1aea2d704caa4a9c2db0384a6e1baab03fbaafeb3ad03b0a9,0x1c1c401f1a0c4038da08412cd8026e6c059e0c0290201e8e2,0x102d6a58204fec4c436c602bef3c402bfa38404fe92c404fe,0x18ea0fc811c81c092128d80a001eb809804fed09404fec6c4,0x1b2db4792c3b524eaf3bd08bfa7b4e3d506eae4aafdd506cc,0x101f48407c3c40792c452c606f0c41d8001a0c02b030166eb,0x114edf59c811fe09209f0945cc606f6c43bc603b5c405e4c4,0x187f4d3ad08d0a4d5a503a8b8d3d50a85cfadd501cea0fc81,0x1e3c4f2db0988bfa2d307d392e4d171cdf4c9018ec3c4d90f,0x1d2c417e2c60191a1c402f5e0c449c08404c6c069a0c02c04,0x105e3a09417fcc603bfb6c417f5c404cee48403d6d38403d6,0x1d50288dced9502898e9cc5028c9bdd811fbad09218ebf098,0x1feb3ad25c9b9c3b501cae4eaf3bd2c8080ddad0b96c4e5dd,0x1c0c0290302cec3c4f2db04b0a8bfa2d32e9392e4d107adaa,0x1d3c44b938402a382c40be28603c5c1c403c5c08407c6c065,0x19805d3f09402bcc60391e6c43da68404bdc48428c6c602dd,0x1c3b5049ce7f4d3ad0ba7e4e5ddd51fdff0924fe0a01892c0,0x1c02a0013859892d706e1e6ebb2db028bacc3a3a502a9c9b9,0x184768604f38403d2c401b284728604a1c4518404f0840190,0x18121c0921380a012e09806809405f6c402e58203a4c402c4,0x101e2ede3bd08a6cdd3d506c4aafdd502c386cdd5018ea0fc,0x1840cad8065c0c02f09dab68003df41409eb2df01c59892d7,0x18c948442968604c1b38403f5f2c442928603b1e18404c1b0,0x1c380a00cb8f098058cf09401dba6c403a8a68401d4958205,0x1f3d5069de5cfadd517aad1ecc101bfadf59c8119c2d0920d,0x1c3a3bd14a5c993dd018b93cef5a504cae8b8d3d502c5a78f,0x1bceabca2a3018b90d69c930288edc48302aa92a4a10195c2,0x10184a09eb2df02]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![45235200,0,0,0,37219840,0,17578240,101580800,130785280],![58805760,18094080,13570560,18094080,54798080,13570560,35156480,105644032,131420160]⟩
private def d17 : Tree := packed [0x1c401ccd2c602fcb1c402fcb0c406bcc053a6c04490c02904,0x11196c404b7e68476c5c204cea4c464a6c603e4e3c403e4e2,0x184eaf3b50de6e3faedd50fc4eea0fc8126df909206f3b094,0x1ca80b2d702ea8d8bc2d705f8ebfbd2db07c9c6afe3ad01d3,0x1bcc043d6c05180c028020cc9ab8003cf4124c48ce2df01f7,0x104adf4c404adf3c402dae2c43392c603fae1c403fae0c409,0x1f7eea0fc8125b7f092059bb09806d5c094058886840fa5c2,0x103a6a8d7b3a505b5c6afe3ad25c7b4e3d50d9da4aafdd50b,0x1ecc054c0c02d010296a5f5f2d70baca6f2d707f5ca8682db,0x1b4843286c604a0f3c402d692c41a82c63fa1c404b8f0c406,0x11d9ef09806b1f09404d2f684328ac602a5a5c478c4c403a8,0x1d58d0696e9cef5a501fae8b8d3d505bbe5cfadd511e3b092,0x1e8aef3d30496cbd9f2d32991c2d4d908c1e6afe3ad27d1b7,0x1c06a90c0280196e8b2e2d703f8e6dfc2db0695a99ee4d362,0x1049993843394c603e682c403e681c41ed0c403fac084139c,0x1a00ee1809804d7c0940bd6c404cba68401def5c204ccf4c4,0x104ffe7ada3d50797a5cfadd50ee3ffedd51aa5f092109c90,0x17bc3b982df67c09ca3bd47a8b8d3d5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![45235200,0,0,0,37219840,13570560,17578240,101580800,130785280],![58805760,18094080,13570560,18094080,46008960,27141120,35156480,105644032,131420160]⟩
private def d18 : Tree := packed [0x106a0842d8056c070c02b0b9fe78003df17a1d98001ea4202,0x1f6c402d6843ac601d58206d4c406c3c406c2c422c606a1c4,0x18791dd95048bcb8cc1088ea0fc8125c09215c0a006d09403,0x1df2786f2d749e483ad25f7c3b50aa689c3d506a2d5edd504,0x1c602e481c40398c0c40efd802386c060e0c02b0301248ce2,0x1ffe6842adac601aa85c403ffe4c403ffe3c4038382c467a2,0x102bccbcb8cc15fe9fe8cc120cb909212fbd09805e7809403,0x1a5068687f4d3ad70878db3d5088a83faedd5039ca78a9d95,0x12a0001ceca80b2d705c88884c2db698df7c2d301f9ccc3a3,0x1648401b6c60593840592c402c2c60481c40480c476c050c0,0x1a0fc8129c0920e90a007b09403d6c402f68402e5c205e4c4,0x1e3ad018889a3b50282ede3bd088689c3d50ca2d5edd50f8e,0x18070c02e09dab68003df4102e48ce2df02ca80b2d702a9e7,0x10185c407848416c606d38406d2c40182c602d1c405e0841d,0x1fd9503abcb8cc115f09215d0a013b0980780945c86069684,0x1c3b504f3f2858d01d3cef5a50ac78db3d563faedd503a7e7,0x165aee2df6d8bc2d76f80acc305d390f4d101e8d7b3ad6792,0x1b6c604a3c404a2c402c2c60491c404908466c040c02a0003,0x129a0920ee0a007b09406d68402d5c2158203d4c403848402,0x126aae3ad02a2ede3bd088689c3d50ca2d5edd50f8ea0fc81,0x1c02e09dab68003df4103e48ce2df01aa80b2d702c889a3b5,0x1c601a4c406b48405d3c405a2c401c2860391c406f0840180,0x1cdf59c811c809215e0a004a09807d09401bc8606f68401ba,0x1f695950da78db3d502a7e7fd9501a9e1fcd102abcb8cc107,0x1ecc303e5cd83ad038c83959d01e08beddd01a6a4d5a502b1,0x184058cb08423c6c05480c02e4d8bc2d701e5c1d2c304e1ab,0x1e694c403aa948420e3c404ebd384058cb2c40ab386058cb1,0x196e0a00592c094398c86058df6842ac60181f5c44ff58401,0x181dd8550ebcb8cc10787aae5ed8156cea0fc811cf0d09212,0x10ca7ba93dd06efc78db3d5079c8882ecd550e79dcd9514e9,0x108cd8bc2d707e9b9c3b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![45235200,0,0,0,46008960,13570560,17578240,101580800,130785280],![58805760,18094080,13570560,18094080,54798080,27141120,35156480,105644032,131420160]⟩
private def d19 : Tree := packed [0x1d0c402dbb084128cc02396c05ee0c029020cc9ab8003cf41,0x1a5c4058584840392f3c401f2a384058582c4058581c402a9,0x112a5e0a00199f098058580940192fdc6689cc60585868431,0x1aafdd52782a08dd505a5a9aaacd507cbaae5ed811ca59092,0x1c402a480c401e1c08474b0c02b03010797a7b4e3d501e9a4,0x18cd5c403fcc48457e6c603ceb3c403ceb2c420d2c602a1c1,0x18120fdb09210aab09805eff09419cc8604a3a68429dac602,0x1d3ad07c6e5cfadd50499a89eacd57c8ae5ed81039da9d68d,0x1b2e2d704c386dfc2db03c7ebd9f2d35ca9b9c3b5079ce7f4,0x1b2840e92c603d6b1c401dde0c401f7e0845fc0c02f003be8,0x1059886841985c204f6e48444868604b2d38401f492c401ac,0x1c1cae5ed8117cea09210d1a0a00dfad09805a1d09411bdc6,0x1e085fcb3d502d4c4aafdd501e5a9aaacd5028ee1debda102,0x101998ddbe4dd018882ede3bd75e0a4eddd05cb87b4e3d501,0x13009dab68003df4176a8b2e2d76be6dfc2db01afb2f7a4d5,0x1a48452a68603e6f38433d2c402eb818203fbf08401a5e0c0,0x1048ead8679fc8606f8f68402f6ab8638fa8604a9f58405ea,0x107f8ebcb8cc10ce5aae5ed811386a09206f8f094028fddc6,0x1dd06fa93cef5a5048ac5cfadd5028ca981dd9113a1debda1,0x1a30687859ebaa307b6d390f4d105d1c080dbbd0193c4f7f3,0x100030389e3b982df02f0c080dadf2bc6dfc2db01c58abca2,0x1a38402fab2c41ca28604d6a1c404d6a084078cc05590c02e,0x1b094059fc6843285c47a94c4049c94841ca6c66db3c40480,0x1c9fe8cc102a38ae5ed81138a809212e2e0a00dd4d09805a6,0x1b8a7b4e3d501b0a4aafdd501f489aaacd503e9b3f2d58531,0x182df3c88b2e2d703e6e1f78cdb07c889a3b549e2ede3bd08,0x1c402e38401828605b08401d0c02e09dab68003df4127e3b9,0x1809407fd8601dc8609868402ab865a8604a58407b48402d3,0x106f3f2d58504a981dd8508ebcb8cc10feae5ed811ff09209,0x1068080dbbd03a4f7f3dd018386cddd40f8cddd04e5cfadd5,0x1a3b982df04a080dccb02cabca2a308a59ebaa302a1abecc3,0x104d4f38404d4f2841981c404b8f18404d4f08479e0c02f07,0x19211f7a0a0059bc094318d86059bb68402c9e5840586a484,0x193f2d58503c5abcb8cc105ddeae5ed8125edf59c811cfa80,0x103e9e881d3d55884cc93d504fbe882ecd503c5a79dcd950f,0x1a1bcd2b30ee0f2fcd361e385b3dd088586cbad5bc088b3b5,0x103c3b982df25e080dadf64a8b2e2d705]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![58805760,0,0,0,37219840,0,0,101580800,130785280],![72376320,18094080,13570560,18094080,54798080,27141120,35156480,105644032,131420160]⟩
private def d20 : Tree := packed [0x191c401f0c405e0843d8001a0c02c02040606bca48003df41,0x190920d909808e09403b6c404968407c4c407d3c40682c403,0x1a19eddad08e891f3d507c59f9dd527e7fd950a8df59c811f,0x1878382a367a6948306b1c094d10588f6d3ad01a286d3f506,0x1c02e1fa3ae80039f4105c4a9c2db22c0accb059396a8ab05,0x1448405f3c40283840692c402b3c642c602b1c407b0840180,0x1811bb09208e09808f09402bdc64cc604e6c402d68407b4c4,0x107a7e4b3ad05d3f2858d07e891f3d50de59f9dd50badf59c,0x101c3d3a48b08cdc1d2a301ea9d92d305e7a694836f96d4d9,0x193c40792c401f2c605c0c41d8001a0c029010204c4a9c2db,0x120d0920cf09808d09401fcc605c6c402c5c406a4c4748407,0x105e0fb8dad0389bd93d509a6f3ddd56babed850acdf59c81,0x16790c0290383c4f2db088681e2d306d1b7b4d10e88f6d3ad,0x194840489a3c44ee3840284d2c40284d1c404c5b0840cbd80,0x1c5bdd51f9c909214c7b09805f9e09404f7b6845685c205a0,0x1a8f6d3ad0190a3f6d3bd01ed88b8d3dd4289aee3d50af0e6,0x10489a6ebb2db3fc5f4848305a6f2f3c2a151a8fca4a10489,0x1c404b18405c0841d8070c0291fa3ae80039f4163e09eb2df,0x19806b0940196c405968401d5c206b48404b3c401938404b2,0x193bd64aafddd06a9bd93d50986f3ddd521d09214e0a01290,0x129020401c09eb2df01f3afa8a345f4848348fca4a101e2a2,0x104b6f2c455e286039fd1c403e1908413ad8005d6c06ab0c0,0x19804e0809404b6f68401f9b5c204aa94c41bc48404b6f3c4,0x1d50584c59f9dd50298c482fdd51ad5c0920ea0e0a00facd0,0x18ce2df76e786f2d701abc8f6d3ad1de3f6d3bd0695e7afe3,0x101928603d1c404f0841d800190c02d1fa3ae80039f4134e4,0x1c0941dc606868402b5c206a4c40483c402838404f2c41386,0x1a7afe3d50a859f9dd5028df59c8122e0920ff0a011c09806,0x1b2a347a6948302a7e4b3ad62a293bd22878ddd33f2858d07,0x104dab0847b80c02e020cc9ab8003cf4102a48ce2df0280ed,0x18d94c47494840581a3c403d5c601dae2c40de28601cd81c4,0x19805eee0940291edc603ad8615cc8605eba6840290c5c204,0x1dd09f4c6f3ddd504aecae5ed811c89a09206cf80a00bdb90,0x184d501b5a8fca4a11bc596d3ed01aa90e1bbbd04e0a7c393,0x1039f41029e83b982df0188a5f4848306cd92f3c2a104d1ae,0x1d4840693c40292c4128601f18406808401b0c02d1fa3ae80,0x10aa0a002809808909403edc61cc60886840385c203b4c402,0x1dd0182f3eddd0ea6f3ddd507cae5ed8107cdf59c81288092,0x1a301a5f4848301c8fca4a127e4b3ad03f0efe3dd03a6bed3,0x104a3b982df07d3afa8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![45235200,0,0,18094080,37219840,0,0,101580800,130785280],![58805760,18094080,13570560,36188160,54798080,27141120,17578240,105644032,131420160]⟩
private def d21 : Tree := packed [0x1dde2c401b5c2c602a8b1c403cfe0c43ca6c052f0c02a0405,0x104eaa6c401c6c5c205b9f4c467b3c4049de38401a7b4c603,0x1faedd50bd6cea0fc8121e1e09208eea0a00681e0941b8cc6,0x1918aeb03e4acc3a3ad01f9a0f8bbbd04d5c78db3d50aafc3,0x18426a6c057e0c02b02019f87fe92d7028faaff8adb0184a0,0x17dc48405a3c38433d4c604efe2c412f2c603a5d0c401eb80,0x1d09805afb0940fc18e05a3c6c402aba5c232d58204b1d4c4,0x1b4e3d507cb84aafdd507fdeea0fc811e93809212d080a05b,0x12825e09eb2df25ecc3a3ad17c09ca3bd6186b0a3dd07eea7,0x1c5e38404c5e2840eb1c404b7b1841a80c404abe0845cb0c0,0x10cd6f09804caf09404cae6c40297f5c21394c404b6d48404,0x1cbc7a5e3d505eea5cfadd53083f5edd519ded09211c890a0,0x1020402a09eb2df08859892d708a09ca3bd04dbe8b8d3d502,0x1a0843d8056c014c070c0280b9fe78003df17a1d98001ea42,0x1e6c403f58202d4c403a48405f3c405f2c405f1c401d0c404,0x18689c3d50b82d5edd50dcea0fc8125e09214b0a006e09406,0x196c002f4c054b0c02801f3c4e2d501eeb183dd51aac3d508,0x18404fcf38404fcf2c437f1c404c5918404fcf0841e8d802f,0x19211dfd0a0058cd094058cd6c402e6c58202b7a4c402c5e4,0x1f8a3f50898c78db3d507a583faedd5089aaea0fc811ccfe0,0x18414ed8007e6c065e0c028021fc2aea2d71f8bc793dd09e0,0x1c58204bff48404bff38402ffa2c464e28403c0f1c404bff0,0x110aad0a00ecab09804bff0947fa18e04acf6c412f68402cc,0x1c3dd01be80d38ddd05fca7b4e3d504e684aafdd519a0e092,0x10581c405b0841d800190c02d0003014ae6b0a3dd01ade4da,0x11cc60696c402f582068484368605d38402c2c402c2843286,0x1aafdd56c9bdd81028ea0fc811ee09215f0a00fd098069094,0x1d4d4a162ede3bd01a18adddd0387b4e3d50786cdd3d506e4,0x1169d807ac0c02c09dab68003df41659892d76fc6e4d501ab,0x18204f1c48404ddd38403dc82c44a82c6039281c40493d084,0x1811c82e09208b0c0a0108da098058ca09404e696c40285b5,0x193dd01abe8b8d3d503f0a78ff3d507f3e5cfadd510ec9bdd,0x1d160cbe193ad1aea92a4a133c391b3ed5bc2c3a3bd60a5c9,0x184098d807fe0c02d01a5809eb2df04a08abca2a310efd3f4,0x1f48404d0f38462a48603baf28403b2f18401ed90c402a880,0x1db809210c7f0a00f95f09804f0b09403f7d6c41dc68404d0,0x101a5a5cfadd503b6869edcd548c8c0e2a5029cc69edcd11a,0x1bce5dd2a82cbb5d5228abcbbbd2dacedabed04dba8b8d3d5,0x1fd806b80c02829ed93f3d521ea8bb5d5028d899fa3dd1ee5,0x104d2e48404d2e38404d2e28404d2e18421f0c404b0f08409,0x11aa3809211fad0a00cfba09804d7809402cba6c40287c684,0x1d501a984c4d3d501ee85cfadd50dc0b6fdd504cf869edcd5,0x10f8bb5b3d508cfa4d3dd0280f8a3f505f0a8b8d3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![45235200,0,0,18094080,37219840,0,17578240,101580800,130785280],![58805760,18094080,13570560,36188160,54798080,27141120,35156480,105644032,131420160]⟩
private def d22 : Tree := packed [0x1f2c432c650c405f08456c060c02717a1d98001ea41020405,0x1a006f0943cc606a6c4268404b5c206f4c40293c404e38406,0x16cc3a3ad0c8689c3d50a82d5edd50caea0fc8126a09216b0,0x125828404f6d1840589c0847cc02ea6c052f0c0244dc7e3d5,0x1940589c6c402e9c5c20589c4c468f3c404a0d38404e4c2c4,0x1d50785a3faedd507f6cea0fc811cbea092128cc0a00589c0,0x1048e808403c6c06a90c029020cc9ab8003cf4108e0e78db3,0x185c204cdf4c40492c38402c2a2c455e28402f5f1c404c0c4,0x18690a010f3b09804cdf0940186e18e0485b6c40d968402c6,0x1dd01fea0dcbddd0586a7b4e3d5059f84aafdd519efe0920f,0x18404aaf0846bd0c02f01c3ebffe3dd76e09ca3bd40e4e283,0x1ced4c40182e4840bf68604b0d38404aaf28443d1c403e7a1,0x110f4f0a00d8cf09804d6e09403f496c448c68401f895c203,0x1d542879dcd910ac1debda1428ccd8cc14ae5ed811a83c092,0x1fd85d505b9a8b8d3d57ec5a4a3d505cfa5cfadd53ae1b09d,0x102041988b2e2d70b9387c4d54d89b283dd41e4eaf3b50f8d,0x1841fcd8048f6c049e0c0250b9fe78003df17a1d98001ea42,0x1b68404dac60394b58205a994c405a9938405a992c404e6b0,0x10987aea0fc811deff09212baa0a005a9909401d3e6c403d5,0x1c02809c4e689c3d507b6a2d5edd529c791dd9529cbcb8cc1,0x1c401a4b28404f2c1840591d08407dd8025a6c004a4c053d0,0x18601b7d6c403da968401c6a5840591d4840591d38403eda2,0x1a882ecd102ebcae5ed811cec909212a9e0a00591d09444dc,0x1ab8003cf410796e78db3d504f1eae5ed8552eea0fc8507dd,0x1a384019cf48601d3d284039b808419d6c0019cf0c02e0cc9,0x122cd8605e0f6846edb8601dd8a8604e1958404fad4840580,0x1a108978bcb8cc14dcae5ed8120aff0920989e0a00689b094,0x1dd01b8a8addbad04b3abcb8cc50aed879dcd91028ea5e8b3,0x1b280c4d14ef0e6e3a144a4aea3ad02828fa4d3dd4ec080dd,0x105cde080dadf748f9ebaa357]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![58805760,0,0,18094080,37219840,0,0,101580800,130785280],![72376320,18094080,13570560,36188160,54798080,13570560,17578240,105644032,131420160]⟩
private def d23 : Tree := packed [0x1d1c402ab80c402a2b084238d8021b6c06590c02903010204,0x180940386f6c401c6d68404c884c404c883c404c882c401b7,0x1a5d3ad0a9cc59f9dd52bababed851dd3809215cbe09805e5,0x1e4c2a901adaf8094d104908bb6d3ad01ada096d3fd039da6,0x105a08424c070c02900018cc0b2b2db06b9a3abf2d301e2f2,0x1809405e6c402a5c2558205a4c405a38434c60582c404f1c4,0x1878db3d50483faedd505c3f5edd521b09212b0a015a09806,0x1410190fdaad360b2b2db2da6d3ad4994d3ed01aaf8bbbd07,0x1c492c6019781c403e89084199d807990c02f039e928003df,0x10481d6844495c201acc58204f1e48405b1938403a6c2c401,0x1cdd503c9adf59c811dc9c0920fb9a09805ffd09401aaccc6,0x1f5eddd018dc28cdded1da3b18dad04dbe7e883d508d984c9,0x1018dcbdaf4911daadda4d10ee286d3bd018ea096d3fd1083,0x12c048581fdaadb58a3d3a483048893d0d2a106c6ac86d3ad,0x1c439b38623e286038d818404b4c0841fed8003f4c071f0c0,0x1d5c201d9c58204b4c48404b4c3c426d5c601a7c4c6038d82,0x1bcec8519e7c09210dd80a00cfa909804ccc09404b4c68471,0x1a68bb3dd01e7a891f3d502c7e6cdd3d50781a59f9dd572ec,0x18075e0c02a1fa3ae80039f414eec94b3dd329394f3dd01fe,0x103db83c462f38404bde2c42ad28602dde184049390841aad,0x19804d1c094079cc604b6d6c4029fd5c20183e4c403ba8484,0x1bd06d5c7a5e3d506ebe59f9dd51a83f09210e6c0a00e96c0,0x110a7fe92d736e2aea2d746cda6d3ad0f8994d3ed218af8bb,0x18408838402e2c401b2c601a1c406b0840180c02c00030102,0x1a0920bb09808f09401bcc603b6c402f68401e5c235820884,0x1f8bbbd0584aafddd06e8b8d3d509e5cfadd50a8df59c8123,0x1a5f4848306d2f3c2a109aac5c3ad04a8fca4a126b3c3ed4a,0x191c40690842d800190c02e039e928003df4106c3c4f2db03,0x1947cc636c405f68401c58207a48407f38403f2c40192c602,0x1d50be6f3ddd50189c6bc91088df59c8126f0920bd09808c0,0x1ad01e885c4a147d6d3ed02a5cfaddd0180b1aded04e998f3,0x100409eb2df06e3c4f2db02c2fac48306d0f9c2a108e9c6d3,0x1d48407d38401b5c601f2c432c6528606b0841d8001b0c02b,0x1d09203e0a001d098089094018cc606b6c403d5c201a58207,0x194d3ed018af8bbbd0886e3c3dd0dc5cfadd50dadf59c812d,0x12b039e928003df410bd2f3c2a103cea3d3dd01cda6d3ad49,0x18206e48406f3840195c60282c40182860590842d8001a0c0,0x1d527f09204d0a015f0980790944cc64c860596841a860485,0x1d3ad6a96d3ed4286d3bd04a8b8d3dd01a7a5e3dd0c86f3dd,0x18419c6cd805ebbd0c0280309f0f9c2a1048deda3dd01ac86,0x1b3c426ef8384168af58601c1c6c2c401c1c6c18403afe9d0,0x1d0941cfcb18e03afe9d68402b8c0a58203bdd6b4840396e7,0x1ba94e6f3ddd51794fe9092069fd4c0a00ddab39098049091,0x1afa9b3dd60eda080dbfd4da3f1cfb3dd02adc6e6e3c3dd07,0x117f18403f0c0840a9d807bf0c02c03f89ff2f3c2a101fbb7,0x1f0c68459e5c20486c48404e093840198d58671d28459e286,0x18d953787918c9520c5a09203ebf0a014eef09805e6809403,0x1d3dd0288e5cfaddd01e3a6f3ddd503c0a7918cd503c0a791,0x1b3dd01bbaae3c3dd01b3ca96d3ed028bc096d3fd0196c5b2,0x10dcd806bb0c0271fa3ae80039f41069ef2f3c2a10382efa9,0x102b3c5c204d0b48401e0d3c402efe3840487928404ad8084,0x11bdbc09211ffe0a00dbec09804f7f09402d6f6c401f5c684,0x1a3dd5991e1c3dd04cea9bd93d57c87a5e3d507ab86f3ddd5,0x10192d2f3c2a1218eeaf3dd67ec8c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![58805760,0,0,18094080,37219840,0,17578240,101580800,130785280],![72376320,18094080,13570560,36188160,54798080,13570560,35156480,105644032,131420160]⟩
private def d24 : Tree := packed [0x104dc83c452948603e6e2c40490e08420ad807ea0c0290204,0x19444d18e2d861c8604dc868402c585c2018a84c403d28484,0x191c59f9dd54ae5ed811abed09211f2c0a00e9fd09804dc80,0x14102a6c48cb3dd22c3faeddd2ac080dddd05bce891f3d506,0x195b2c401c8e28403f4a08410ad807190c0271fa3ae80039f,0x186158c8604de868402baf5c2049cb4c441d48404de838403,0x1d54deae5ed811acaa0921395f0a00cf1e09804de809426fd,0x1cf4106cba891f3d501a8a4ced3d505f7859f9dd547c0c3bd,0x10c858601ab92c40198c2840486c0846f80c02b0cc9ab8003,0x1909411dd8604aef68401fb85840493d4846fa3c403c3a384,0x1b8e79dcd9123aae5ed811ee5e09209b9d0a012a7a09805be,0x1ed0297a080dbfd2ae8b8d3dd01a4a5a4a3d515c5d0d3d90a,0x150e080dadf03ddf2f3c2a102ccefa9b3dd3dea96d3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![45235200,18094080,0,0,37219840,0,0,101580800,130785280],![58805760,36188160,13570560,18094080,54798080,27141120,17578240,105644032,131420160]⟩
private def d25 : Tree := packed [0x116c605f3c401b4c604c2c404d1c406808446c070c0280405,0x1eea0fc8127e09212d0a0709807909406d6c402c5c20794c4,0x165e49bdb66afe3ad02a09ca3bd06e78db3d50be3faedd50c,0x138d4c604e5c1c4059e80842ab6c05990c02b0202afbffadb,0x1c4018c868401c385c2019dc58205aed4c422d6c604fbc3c4,0x108ed8ea0fc811edd9092128390a005bcd09402f18e049296,0x1bd11e6b0a3dd07ede7b4e3d505e184aafdd5029e83f5edd5,0x1846690c0293c80dd82df0badb982db39e783e3db66a09ca3,0x1a4c402b9a3c401cea38436c48603d1828403d181c40487c0,0x1d4f09804dda09401fea6c402d8d6841aa5c201a6f58204dc,0x1a5e3d506b385cfadd5019be3f5edd51ac5e0920fd7f0a00f,0x19ec09eb2df2fe4eaf3b57a809ca3bd019ec8b8d3d503cfc7,0x10497e2c404b7c1c404d6c08413cd8040c6c056d0c0280401,0x104eee6c4318684028cc58205b7a4c456c604d5f3c41f84c6,0x108c783faedd509d0eea0fc811ebfb0920fdcd0a005b7a094,0x102018ee7fe92d7058fbffadb01c2e4eaf3bd06c0e78db3d5,0x1e38402cab2c40388c1c42ac18404a0e08404a6c06690c029,0x190940187a18e02e7a6c401dee684029fb58204cec4c404a0,0x1e7b4e3d50599e4aafdd51a81d0920fb9d0a0109fe09804d1,0x15bc4eaf3bd07ac9e83dd01bae4dac3dd01e2e0d38ddd05a2,0x1860ae1c403efc18403fa908469f0c02b0003014ae09eb2df,0x101eff58203e0e4c448a4847786c603b1f38403b1f2c42ee2,0x11ae9e0920d8d90a0109bf09804e3d09402a296c402ad8684,0x1bd05cc86cdd3d50597c4aafdd502c3c386cdd54ccea0fc81,0x1df4101a9e59892d70190ca92c2db1ba889a3b501d382ede3,0x1c401a38404d2c4528604d18407808401a0c02e09dab68003,0x10ba0a007e09403f6c403e68402d58207c4c4248456c60583,0x1d3d502c78ff3d509a5cfadd52ad1ecc10c8df59c81279092,0x1ecc301c2c3a3bd6da6f59d0385c993dd01b2a1a5950688b8,0x104d6808403fd8064c0c02801a09eb2df08cabca2a301c1ab,0x174c404d5948404d6838406f58615d48603fca28404c0b184,0x1a0921287a0a00cd3a09804d680944296c40494868476a5c4,0x1d2e8b8d3d501afc59ce3d512a1a6edd506ada69edcd51a9d,0x1c38404b9c28404c2818404c280846ac0c02a2ba6b0a3dd05,0x104dc909404b9c68408cac667b5c401e8a4c402d1a48404b9,0x1dcd536a69edcc524ac9bdd811abfe0921198f0a00da9c098,0x1ebe4c3d505c988b8d3d53084c4d3d52ba0b6fdd5069f869e,0x124aad28bdb0ab2edf3d521ae9ed3dd75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![45235200,18094080,0,0,37219840,0,17578240,101580800,130785280],![58805760,36188160,13570560,18094080,54798080,27141120,35156480,105644032,131420160]⟩
private def d26 : Tree := packed [0x101f2a1c403a9d184059c808414ccc03396c052c0c0240405,0x1059c868402f3e5c2059c84c402e3b3c402b8d3840396d2c4,0x1079ee3faedd50893aea0fc811da5f09211c8c0a0059c8094,0x1c0842cc036c00180c027020cc9ab8003cf410980e78db3d5,0x1518e06c68403d5c206c4c40383c403c38401c2c40691c406,0x1e3d50884aafdd507cea0fc8124c09217d0a005a09806c094,0x104a5f08413ccc073e0c02b0184e283dd0180dcbddd0a87b4,0x1b2d4c404a5f38419d4c61c82c403f0a2845ad1c403b1d184,0x1a1b09210cd90a00dc2e09804d6e09404abe684029085c204,0x1a3d505e285cfadd55b81b09dd55fa79dcd955faccd8cc11a,0x1d1b9d2d719c4eaf3b5019589d983dd04cac8b8d3d56185a4,0x1bde2c401eae1c403b7e18405a2b0843596c052f0c02a045b,0x18403bac6419a8601bcf58405a2b4c402a1a3c40381938403,0x181548ea0fc811dcaa09211dea0a005a2b0941a8c8605a2b6,0x1cd9502f78882ecc50296cae5ed9104f5abcb8cc160aae5ed,0x18436c001a0c0270cc9ab8003cf4107cba78db3d504f5a79d,0x105c684019b8606958407f48405d384448631c402c18405d0,0x1bd44c7ddc50fa79dcd8511cbcb8cc12ca0920c90a007f094,0x102c080dadf04cbe292a3038e9ed3dd04c080db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![58805760,18094080,0,0,37219840,0,0,101580800,130785280],![72376320,36188160,13570560,18094080,54798080,27141120,35156480,105644032,131420160]⟩
private def d27 : Tree := packed [0x104c480840fcd8001c6c06cf0c02a02040606bca48003df41,0x1d58204c484c404c483c404b282c43893861e828604b28184,0x11197d0a00bfef09804c480941ee18e04c4868401cee5c260,0x187a5e3d505eaa59f9dd518e3f5edd570aad8dc8519b88092,0x18077c0c02b1fa3ae80039f4136c6e3c3dd2b83a28ddd0782,0x13ad2c404aed28401de838676d28604e9b1840590908409bd,0x1a0059090940590968402d3c5c2059094c404b593c45b8384,0x198a59f9dd503bc8ad8dc8504fb8df59c811ca4f0920dffb0,0x183128bfae4a14dc5df83dd01b3e891f3d506ae87a5e3d507,0x1b1840593808411fd807bc0c02b0203abb0b0c2a30bc7a694,0x1d4c40b848404fbd3c473b5c602c6b2c422838612a28602c6,0x1c4a0a00cc7e098059380940593868443f5c201ece58204f0,0x1c3dd02cbe9bd93d507a286f3ddd5448ad8dc851cf3b0920a,0x1039f410599b2cd82832ec080dbfd01ffc8b8d3dd02eb86e3,0x18406a28402838601928606a18406e08401a0c02a1fa3ae80,0x18125f0921180a006e09406e68402e5c206c4c403d3c402c3,0x106e9bd93d502a7a5e3d509c6f3ddd5048ad8dc8505edf59c,0x1c02804058fd3c28b72cd828362a293bd2ef6b3dd52fba3d5,0x1c404f393c401aca2c40185838602bbd18404f39084018dc0,0x1b0a00ee8f09805a780944ac18e01858d8604f3968404f394,0x1dd1ec3faeddd03e2c6c3cdd507c7a79dcd851d9ca09209db,0x1a301a0ecf293dd01b88ba183dd02b5878db3dd01bfc3ca93,0x101ddf18405aaf0845ea0c0280cc9ab8003cf4104d6e0edb2,0x105aaf68401fae584059ec48403b8d3c401d1f3840194c386,0x1e79dcd851a87c0920794c0a010aa909805e3f0940194cd86,0x18ae080dbfd3a8dddf39d05b2e8b8d3dd0281cffaf58509cb,0x1079ab2cd828302a3c5f484830194efa9b3dd01]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![45235200,18094080,0,18094080,37219840,0,0,101580800,130785280],![72376320,36188160,13570560,36188160,54798080,27141120,35156480,105644032,131420160]⟩
private def d28 : Tree := packed [0x1f2c46e928403d7f18404e9e08437a6c04680c02804050600,0x18403bec5c204e9e4c404d3c404e5938423a4c66ed48602e9,0x1e58ea0fc811e85c092109fb0a005ad809403e1d6c4018886,0x1ef8ba093dd01bb8eb183dd05d3e78db3d508d983faedd509,0x183c48602dbb28445a1c40296918404def08469b0c0290201,0x101c8b5c20198a58202b0c4c402aeb48404def38440a58602,0x11acf8092119ba0a009d0d09804def09401eb86c402f3f684,0x102b9c482b3dd03f3e7b4e3d50784a4aafdd502f5cea0fc81,0x1e4c405e38405828405e18405e0840190c02601cdc6b0a3dd,0x1d520f09216b0a011809805f0940586c466840295c2758205,0x1d3dd2be4c3d50788b8d3d50284c4d3d50885cfadd520b6fd,0x144c28403b9e18404f7f08410ad8037f6c04a90c029042e9e,0x1e6c40487968404f7f48404f7f38470e4c64dc48602f5a2c4,0x1aaaea0fd810891aea0fc811fc7c09210cf80a005cfc09470,0x1f48eb183dd04eac78db3d5028983faedd507bac4baccd502,0x1e1c402c4f18404d3b08418f6c050b0c02c02b7eba093dd01,0x1d2d684038e858404d3b48404d3b38401e4b48602eaf28426,0x110a1d1ada50abacea0fc811edaa09210ef80a005c4a09404,0x1d3dd06c080dddd4682e2b2dd03d1c7f782d509afc4baccd5,0x18dabac93048f80acc30ab280c4d102bdae9ed3dd02a7cfa4,0x1348606928405f184118606c08446c060c02a01a080dbdb03,0x125e09214f0a006e09406c68403e58406a48404d3c401e384,0x103e7a8f3d50687a8f39509e3d5fd95279dcd850b8ea0fcc1,0x10606bca48003df4145edb2934e9ed3dd6fa4d3dd4080dbed,0x1c460c38633d28602d9e18404b0c08412bd8073e0c02c0204,0x1c68402d5d5c204b0c48404b0c3c41c94c60197948602d9e2,0x1d8dc8519dea09210cdf0a00cdcc09804cae09467818e04b0,0x1a482b3dd478080dddd02d3a891f3d506bde59f9dd501c18a,0x1a3ae80039f4150ecf293dd34c096d3fd01f5e78db3dd01ee,0x18401d48604f28403a38601e28604f18406b08401b0c02a1f,0x129909203b0a007b09406868404e5c205d4c4748453c405f3,0x1e891f3d503c4c4d3d50ce59f9dd506cad8dc8508cdf59c81,0x104e380846df0c02a0bb3cb82a9038c94b3dd0291aac3dd02,0x1c48404f9c384018df58601c0e28419a38619f28601e7f184,0x18dd91fb4a092079af0a00ff4c09805cc909404e3868404f9,0x1c4d3d503b9c7918dd505b9c7918c950180ead8dcc54ea4ae,0x192cfa9b3dd01a5a080dbfd03b088b8d3dd60e4ebb2dd28e4,0x1940596840894840893840590840190c02206b4b2f3c2a102,0x19502f3ddb58505eea0fc81088df59c8125e0921ed0a00890,0x14f80ac8302b2bba49102e080dddd0fa7a8f39505a3d5fd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![45235200,0,13570560,0,37219840,0,0,101580800,130785280],![58805760,18094080,27141120,18094080,54798080,13570560,17578240,105644032,131420160]⟩
private def d29 : Tree := packed [0x193c407d2c472c605f1c405c0c401d08416c001a0c02a0204,0x1d508c59f9dd50ecdf59c8125d09208d0940896c408a4c408,0x1e4d92792c3b502e6afe3ad50f8c58d03cd8a85a50c8891f3,0x19f4101e5a7e2d70184a9c2db0e9396a8ab03c4b984d32ece,0x1b4c60592c452c604c1c406c08416c00190c02718e78a8003,0x19c812ce09205c0980880940796c40794c402a3c404f38401,0x1db07b0e1a2a306e4cca3ad05a891f3d50de59f9dd50bedf5,0x13bc001a0c02e03010cc9ab8003b54101a8a1a2d705e4a9c2,0x19407d6c403f5c407f4c407e3c40292c402a1c407c0c43c80,0x183d503a885add56d85ac91058df59c8113e09218e09808e0,0x1c3a52997e3b507e3a683ad01ce91958d09c7e5e5a506cab2,0x1f2db0987e5e4d306a2f7f2a371cdf4c901aec3c4d901aca1,0x1c402d38405e2c421c406b0c40190c02a0229eea2d708e3c4,0x1edf59c812180920ee09809809406f6c40395c406b4c403e3,0x10291b7d58d04acf995a50bc6eaadd5298e9cd524b6bda90c,0x105a3c4f2db2c8cb3d306a3f194d307aaea82d30ce6afe3ad,0x1e0840180c02e18fed8c003b918fed8c0039f4201a7c3c2d7,0x104f4c402b48401868606a38404c2c40282c602c1c430c404,0x1d50acdf59c8120d0920ed09808d0940696c401868401f5c4,0x1ad42ead4a901cef0958d0489e7a5a503a986e3d50aa6b0ed,0x106e2e4d2db03c9e6d2a305c5fdf4d30287ef83b508e4dad3,0x193c41492c404d1c1c40587e0846890c02c02030489b2f2d7,0x18ee09806fff09404b196c456c68402b8a5c4059fd4c404ff,0x1eaadd51c88dced95458080dda5099cedf59c8119c580920c,0x1c781d3b503f0a3a683ad04aea3f195a539e9b5d3d508d5c6,0x1238a92c2cb0382acf994d301e991cdf4d905fcaa8bb3a552,0x118fed8c003b918fed8c0039f4209ecc6ebb2db23e4b6cccb,0x1c406c4c436c606a3c40182c4628605b1c405e0840180c02b,0x10ca6b0edd50b8df59c8122c0920fe09808e09406c6c402b5,0x1d906cba8f3a567ef83b50681a0e3ad0582f8c5a54986e3d5,0x10201c9b2f2d70bc69ec2db438fe48b038cec84d30290b3c4,0x101a792c402dad28401e5a1c4029cc1840481f08465e0c029,0x1f0809403d4c6c46bd6843695c259b58204def4c40481f384,0x1f086eaadd50294a5d5cdd51baef0920f8590a00f9a909804,0x1df5fe6ebb2db01ba8781d3b55fe6afe3ad03fae8d6d3d505,0x105e08401a0c02c18fed8c003b918fed8c0039f427cc09eb2,0x10794c401c68605e38402a2c402d28401c2860391c401e184,0x10aedf59c8128b09211b0a0109807a09405c6c401d6845582,0x127ef83b502efd0f3b508a8d6d3d505e6b0edd50585d5cdd5,0x102f2d6a2d729b2f2d703caadf2a3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![45235200,0,13570560,0,37219840,13570560,0,101580800,130785280],![58805760,18094080,27141120,18094080,46008960,27141120,17578240,105644032,131420160]⟩
private def d30 : Tree := packed [0x1e4c426c607e3c407e2c442c60790c41d8001a0c02c030102,0x1a0fc8115adf59c811d809209f09401acc606e6c403f5c407,0x1f4b58d07f1c3b5a504a891f3d507e59f9dd56ab0dd95018e,0x19ef2d309d2bba4d16ecee4c901aafeb3a90e87f4d3ad01f2,0x192f1c403b5c0c40bcd801c96c064a0c02d04a0b2b2db0989,0x1b6c40bf58203fff4c402d6c603fcc38403fcc2c449d2c601,0x18cc16b8c9bdd8120aae09216c7f09805e1a094349cc603da,0x153e5daabed0abdc4e5ddd56b86bf9cd51a88dced951a89fe,0x102a5e0b2b2db04c5a99ef2d307bdaafeb3ad018beabcbbbd,0x1038bd1c4038bd084049d8016f6c05df0c02d0349e5a7e2d7,0x1c401dfc4c402b5a4843df6c60382c3c403d1d2c4018482c6,0x1eef09215e1909805d6c0943accc602c1e6c40193b68412f5,0x17ce2c3a3f50a8ae4e5ddd501a2a8dced9501a2a9fe8cc11f,0x10489e4a9c2db028dc8a1a2cb0393ebe193b50595e7f4d3ad,0x101d2860491c40490841d8016c00180c02c00019385a7e2d7,0x1c604f6c4668402d5820484c401e48401868604e38404e2c4,0x1d501c3faedd507e386cdd521d0920fe0a016b0980680941c,0x1416bffa2d70285a7e2d701a9e7e3ad0282ede3bd07e6cdd3,0x105f38405f2c472860591840590840190c02c09dab68003df,0x1b0a00ec09806a0941cc605f6c401958203c4c402c4841686,0x105c78ff3d507859f9dd502c98cad9502cad1ecc122f09214,0x1d70185a7e2d73298b2a301a8d7b3ad42c3a3bd02a891f3d5,0x103ac80841b9d8001a6c057f0c02a18e78a80039f414bffa2,0x194c403bfd4844bf68603bbf38403bbf2c45be28603ac8184,0x1c4f0a0119de09804eab09402c7e6c402a2d68401cac58248,0x1bbbd2092e7abad03fea7fdf3d50889a4e5ddd51b8fd0920d,0x1018dadffc2d701efc8a1a2d701fa85bc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![45235200,0,13570560,0,46008960,13570560,0,101580800,130785280],![58805760,18094080,27141120,18094080,54798080,27141120,17578240,105644032,131420160]⟩
private def d31 : Tree := packed [0x1f1c40289f0c401ef808465a0c02f0203010cc9ab8003b541,0x1018785c404c0848461c6c603dfe38403d8b2c44982c601ee,0x1811f99909213d9d09805eec09452bcc601ee96c4028ae684,0x15dc89eacd5658abccd9502ababed856589fe8cc15dcc9bdd,0x1a101c0cbd0a3b507bfc7f4d3ad4991bd95a509cf86c5bdd5,0x1039f42049dc3c4f2db4ba3f194d303d48aea82d305cbd4d4,0x1a2c602a1c1c404a8a08451e0c02c18fed8c003b918fed8c0,0x1c402b7e6844b95c405b5a48462e686049ae38402d7d2c455,0x186e3d507d886b0edd519d7d09216f190980682e09402c5e6,0x1c6b7f3ad01c6a2fe83bd11b0cce58d02e48d9ed5a50397a9,0x104b68aadf2a302ed85fdf4d36eed85c3b508acf9d4d903ff,0x18cd08402fd8066f0c02b000201aac9b2f2d7049ae2e4d2db,0x1a1a68603b5c38402abb2c4018a928401ca82c6038cd1c403,0x10ff2f09804eb909434ccc604a2a6c401d4f58204d6e48401,0x1c4c7fdf3d531c5c5fdd5078a84e5ddd51b93f0920ce6f0a0,0x1df66c7c3c2d7019beac4a3b551c9e7e3ad01a6e2ede3bd05,0x103a1c404e0841d800180c02809dab68003df4101c4c09eb2,0x19403c6c402d68401d58206d484668605c3840482c401c2c6,0x1c3a3bd05e8c093d50ae6eaadd52590920cb0a013f09806d0,0x118fed8c0039f4203809eb2df03e59ea2a301c8d7b3ad02a2,0x1e28401bd828602d0e1c403e6f08464e0c02a18fed8c003b9,0x18455a5c274b58205a3f48401bd868603e6f38401ff82c451,0x1d2d0920687b0a00ff3c09805a3f0941cacc604a386c464e6,0x1fa82fe83bd01dae986e3d503d887fdf3d508a8c6b0edd51d,0x103bfb0845cc0c02c00020302c1f2d6a2d704eeeaadf2a302,0x18416d6c6019ba6860390f3840390f2c40183b28603bfb184,0x1f0e09401da86c402e8f6842595c2019ce5824aa4c403f8c4,0x1a685c5fdd505baa4e5ddd51bb3d0920cf880a010a7a09804,0x1d75da6ebb2db6baac4a3b501f8e2ede3bd058587fdf3d502,0x1841d800180c02a09dab68003df416aa09eb2df019ce7c3c2,0x18206c48401a6c605a38403b2c401b28601e1c401c1840590,0x10bc6eaadd526e0920780a015b09806f0941cc606b68401c5,0x186ebb2db05a59ea2a302a5cd83ad02c2c3a3bd05a8c093d5,0x1840180c02a18fed8c003b918fed8c0039f4202c09eb2df02,0x18206e48402968604e3840392c401f2860281c401a18404f0,0x1edd526d09205e0a015a09806f0942cc601c6c405868401f5,0x1db06eaadf2a304a2fe83bd01c986e3d50587fdf3d50b86b0,0x1a1c402d5a18403d6f0846bb0c02c000229b2f2d703d2888a,0x188a58204f6e484019ff68603d6f38403a1c284019ff2864c,0x107fce0a010aae0980583f09433ecc602d2a6c401f0e68402,0x1e3bd029e88b193d503a186cdd3d50886a5c5fdd51c9ef092,0x187c3c2d703bfef9ea2a3538af393dd65aac4a3b501dac2ed,0x18405f0841d800180c02c09dab68003df410197a09eb2df41,0x18224c405d4847786468605f38405f28402838601928605f1,0x1856c9bdd812180921a90a006b09805f09405f68415c201f5,0x102a78ff3d506c6eaadd501a882ecd501ead8dc9502acbcec,0x1f0840190c02b18fed8c003b918fed8c0039f4206e9b5d3d5,0x1c48403b78601f68605f38405f28403a38601e28605f18405,0x112c0a004f09805f09405e6c4168401a5c201c58201b4c404,0x1e3d503e6cdd3d50886b0edd506cad8dc954cbcec9120e092,0x103d28e88ab05a986]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

section
private def b32 : Box := ⟨![45235200,0,13570560,0,37219840,0,17578240,101580800,130785280],![58805760,18094080,27141120,18094080,46008960,13570560,35156480,105644032,131420160]⟩
private def d32 : Tree := packed [0x1b6c605d3c40182c401d2c603e1c405a0c40180c02e030102,0x19c811ac09215b09808f09406f68401bac60385c405d4c401,0x18891f3d507a59f9dd5278a9d954bddecd12ccd8cc108edf5,0x1ea94d304aa9ca3a507a3a683ad01cd81b58d07a498c5a504,0x1f0c456c060c02b0003acf9f2d750f9a2d70ac884c2db08ac,0x145c205e4c401b6c60193c403e38404e2c402a2c603e1c403,0x101accd8cc111cea0fc8130c09201c09808d0940696845ac6,0x1e884c2db01e5bbc3b509e4cca3ad1083faedd501a5aabd95,0x18603aba1c403ada0846880c02c04acf9f2d702f0f9a2d707,0x179c5c204c594c413f686049ec38403bed2c45de284018592,0x11c91d0920ceec0a00ec6d0980581c0940192c6c403bda684,0x105f7c59f9dd501858482fdd5019da7e7fd95019daccd8cc1,0x1f2d72db298b2a34dc792c3b501e2a6afe3ad04f9c7afe3d5,0x1f6f08402dcc01c86c062c0c02c000301caa48ce2df7accf9,0x1c601ece4c404d993c404dfd2c445c28604baa1c43cd18404,0x1a2cdf59c81218af09207e7d09805f2b09405bcb68404978a,0x1d7e78db3d5068d83faedd503d5c6c3cd9503d5cccd8cc103,0x107c8aff3b2cb01b9c8f8c3a52985bbc3b501f7818fa3ad05,0x103c3c18403ce808462d0c02c018b8cf9f2d702a5cbfbd2db,0x1c204e3d4c46a96c6019ab3c402d6f38403e6e2c4018db286,0x1f0920af890a00ee0e0980583809404dbb684059ac601a695,0x105bfc7afe3d50792e59f9dd57087e7fd95708ccd8cc11c99,0x1f2d701e8d298b2a301bc8792c3b546c3a683ad28e09ca3bd,0x1c401b28604d18404d0840190c02a00028fe48ce2df0aecf9,0x1a00de09806b09406868402c5c20694c401968604f38404f2,0x1edd542a39dd546c3cd954ccd8cc104aea0fc8123d09211d0,0x18ce2df02a5bbc3b524cca3ad2d9aabad07e5fef3d509a3fa,0x106838406828402c38601d2860681840680840180c02802e4,0x1c121e09217b0a005d0980680940686842ac602a5c20684c4,0x10385fef3d507859f9dd501c79dcd95058cbcec8501cccd8c,0x102f8a08461a0c02b18e78a80039f415298b2a306e891f3d5,0x196c62da68602f8a38402f8a2c401c7b28640b1c402b7f184,0x1b5e09804f6c09424c6c4049b868401b9f5c204cbc4c4019a,0x1afe3d504ada59f9dd503dfa482fdd51bd3a0920bf3c0a011,0x18ff3b2d7028fe889a3b50196efbca3b579a891f3d503dae7,0x10387e48ce2df07]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c32 : check b32 d32 = true := by decide +kernel
end

section
private def b33 : Box := ⟨![45235200,0,13570560,0,46008960,0,17578240,101580800,130785280],![58805760,18094080,27141120,18094080,54798080,13570560,35156480,105644032,131420160]⟩
private def d33 : Tree := packed [0x1c4068cc07880c02f0203010cc9ab8003cf0cc9ab8003b542,0x1e4c445e6c604c3e3c401dfc2c40195e2c603d9e1c403f3e0,0x1aa90920b8dd09806b9d0940583e6844adac6028bb5c404c3,0x1d548e7f6ad953dcccd8cc101c289d68d8105dc8df59c811e,0x1a5058be3a683ad028ca3f195a508dca6ceedd501c28aedfc,0x1dfc2db0e83edbccb01adccd884d35c91c2d4d903fc8a8bb3,0x1c02f18fed8c003b918fed8c0039f4202a08ade92d707e7c6,0x1e48401b6c60383c402e38401f2c401e2c604a1c405908470,0x19c8121f09211c09808b09406f68401aac60295c40284c403,0x1f8c5a5028986e3d50ac6b0edd527f6ad956bddecd108cdf5,0x1d384d333e0f4c904eba8f3a506c1a0e3ad018bb6a58d0482,0x10190c403d08401a0c02d000203cce0a2d70aa69282db04cc,0x18401aac604c4c464840196860593840482c401d2c60481c4,0x1979d9501accd8cc106adf59c812bb09210909807e09406a6,0x1a2e3a525a8e3b507c4cca3ad028885b3d50da4ef8dd501a6,0x1c0c02903aade92d707c6dfc2db6f9ea2a301ae84d2d3028c,0x16986860498d38402f982c401bae2c602a7a1c403c6f0846a,0x10feec09805a1a0940585968401abb5c203f0b4c40191a484,0x1e9b5d3d503a7c885b3d508caa6eaadd51dc3a09208a390a0,0x1c2a2c2df03b0a59ea2a301a3c6afe3ad01d2809ca3bd01a5,0x10180c02a18fed8c003b918fed8c0039f4202eee3b982df0f,0x1c402c48402968604b38403b2c432c601f28603b1c404b084,0x1edd52590920a80a014c09806d09406d6843ac601f5c203d4,0x1a2d704aaadf2a327ef83b503cfd0f3b506a885b3d50ae6b0,0x1c401b28604f1c404f08401a0c02c00020303e2d892df4ce0,0x19807f09406a68401aac60594c40196c603a3c401f38401d2,0x19cd566979d956ccd8cc129d68d8106edf59c812c809210e0,0x182db0788e5e3a503a18fa3ad01e885b3d50e84ef8dd5298e,0x151c403a1840580840180c02802c3b982df2ade92d709ea86,0x106c09406c68401f5c206a4c401a6c605838403e2c401a286,0x103e9b5d3d5038885b3d50a86eaadd524c0920ef0a012e098,0x1d8c0039f4202e3b982df2793c2df03a59ea2a302c09ca3bd,0x101f28601d1c402818404f0840190c02918fed8c003b918fe,0x19806e09406e6846ac601f5c20684c402c6c60493840382c4,0x1a303efd0f3b506a885b3d50b86b0edd525f09207b0a01580,0x1c069e0c0280203a2d892df4ce0a2d701a9cbf2db058aadf2,0x195848404acf38404acf28443b1c403e9c18404acf08409fc,0x1fcc0a00cd8a09804dd809404cab68401c1a5c40297f4c402,0x1b3dd04b2c9b5d3d575e6d593d5078a879dcd951ac4b09211,0x1fed8c0039f423baade92d723e18ea3d70ba2b2b3f560aad5,0x1938601928605e18405f0841cc00190c02d18fed8c003b918,0x105f684158204e4c401848402a78601a68605f38405e28402,0x19dcd9504aad8dc952cbcecd12190921790a008a09805f094,0x1adf2a328aa83dd068986e3d502c6d593d50386b0edd50587,0x16fe8e28b6a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c33 : check b33 d33 = true := by decide +kernel
end

section
private def b34 : Box := ⟨![45235200,0,13570560,0,37219840,13570560,17578240,101580800,130785280],![58805760,18094080,27141120,18094080,46008960,27141120,35156480,105644032,131420160]⟩
private def d34 : Tree := packed [0x1c4019ad2c602d2e1c402d2e0840ec6c05980c02c00030102,0x1d6d09403edb68403f3f48471f6c67af3c40280d38402fbc2,0x1898cad9540878a9d95019889fe8cc11fefb09217ccb09805,0x105f786aae3ad51e6d7d3d50293c3faedd507e6c3938dd558,0x1df0292ecf9f2d773b0f9a2d705a5c884c2db01f18ad7d3b5,0x1a1c403ddc08402bbc055e0c02f09dab68003df4111848ce2,0x104c8c68465e5c404ce948403a3c3c403eaa2c46b82c602d0,0x1e1fcd16aead1ecc11695c09209a8b0a014ddb09805e2a094,0x1c1fc95b5049ae891f3d503bfc59f9dd501c5e98cad955ba9,0x10fa9b9c3b504bba5cd83ad0192c0c3bddd5baaedd5a502f6,0x1d701a5f0f9a2d702b8c884c2db03d1ea80a4c335b298caa3,0x1e2c401c3a1c401fcd18404d3f0845e80c02f0001bcecf9f2,0x199a09401ae96c403d286840589948407f68604d8a38404d6,0x102a389fe8cc178c8e9ad8116fb909211bbf0a00cc9909805,0x1b507ecc78db3d501dc83faedd549e9e6fcd101f4a981dd91,0x1a9e7e3ad1ac2ede3bd01ecd3dfe5a569e8c5b5d52ee1fc95,0x1df4138e48ce2df1fecf9f2d7029ba0f2fcd318cad7d3b544,0x1c403d1c402a1c18404eed08413fbc059c0c03009dab68003,0x10f8c860596a68464b5c405aad4c41bc6860582b3840582b2,0x1d1ecc11baae5ed810fe6a09213d8f0a00ed7a09805b1e094,0x196e891f3d502cbcb8cc501d4e981dd9101b0abcb8cc1228a,0x1b527c8d7b3ad0be2c3a3bd03caf3f2858d01caf3dfe5a509,0x1c02f000344e48ce2df0ea5aee2df05b19390f4d14589b9c3,0x18403d9d2c40cd38668f28603d9d184048db0840ec6c056e0,0x19098059ed09404f0868401d0c4c403b884846dc3c402ec93,0x181dd8502dcabcb8cc140c9fe8cc11bb4d0920fb1b0a00bce,0x1c1fc95b506b4e78db3d502c7c3faedd519a9e6fcc503b689,0x1d75bc2d78cc301908ad7d3b572c2ede3bd01c188c5b5d55b,0x106a0840180c02e09dab68003df4101bcc48ce2df098cf9f2,0x1a6843ac615c406d4c404a3c405a2c401d38601a28605a184,0x1e1fcd14d85ac9119b09219c0a00e809806d0941d864c8606,0x180dddd03e1fc95b50bc891f3d503a9e6fcc503a981dd8529,0x1840190c02d048a80a4c349b9c3b547d1d3dd6c83959d0180,0x1e68403a58405e484278605e38405e28401b38605e18405e0,0x18bcb8cc104cae5ed8125c09215d0a001909806e0944d8605,0x1c3f5f3d506a882ecd54a8ba39507879dcd9502a981dd8507,0x101d296b3d501aba093dd22c3a3f561aad3dd01e080dbf501,0x1a2c602dba1c402f9f0846ab0c02b06030118e78a80039f41,0x102a0f5c4049ca4847fc6c66ff3c402acf384039cd2c401a2,0x1e9d68d8120b78092028f90a00fc5909805e3b09404b9c684,0x182ede3bd0785859f9dd504c1e89eacd502af8ae5ed810292,0x104b0c49b92db3dd081e2d301a28da5b3b505b3c6aae3ad5d,0x1c402f492c402f6d1c402f980840191e0c02d02ff8c8a82d7,0x1ad86068e968401afca8603d7958403f8d48402c6c602f493,0x1cbcb8cc10e9f8988cd811cf590920be2d0a0068e909402f6,0x18ca681b3d501ca859f9dd51aac95bc9501f5c8d1f5a108b2,0x101d1adab94c324a2d78cc30297e7c2a3dd0289afa283b501,0x1d08476d0c02d0602cce48ce2df03ddaff3b2d7058884c2db,0x14295c4049b948429c68603f0e38403f0e28403aad18403aa,0x11ec1c0920dbfc0a00887a09805b7d09401bc8dc6058fa684,0x1fcd503a7c9e6fcd122e981dd9122e9fe8cc106e3aae5ed81,0x1a7b2d3dd28e891f3d501c5a5fcb3d50696859f9dd543e9e6,0x15280a482df02f7ac8a82d7018ca9e7e3ad54e2ede3bd01e7,0x103c6a38403b5a28430d2860388b18401d0808401bd90c02f,0x19453cd8605d1b68401d9da8606bea58404f6a48401fc9686,0x10aa3ebcb8cc142e988cd8104e5adf59c811d9be09206e280,0x1b547c4d193d502c3ade5b58901b0e8d1f5a10aa3e7a4bd91,0x1f2fcd31beec282a305b1c7e6f3a959e080dbad02e087d383,0x15dd0c02805d2e080dadf04d1aff3b2d765d2e5f2a3038fe0,0x18404fcc3840398928401fa93866e828604fcc18404fcc084,0x19180a046b09804fcc09404fcc68401ecb5841bf4c404e0c4,0x1fcc504e3e981dd8502deeae5ed916fc9fe8cc11bf5809214,0x105c9e891f3d556c4ced3d504c2c9e6fcd50290e9e6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c34 : check b34 d34 = true := by decide +kernel
end

section
private def b35 : Box := ⟨![45235200,0,13570560,0,46008960,13570560,17578240,101580800,130785280],![58805760,18094080,27141120,18094080,54798080,27141120,35156480,105644032,131420160]⟩
private def d35 : Tree := packed [0x1b4b08468c0c02b000203010cc9ab8003cf0cc9ab8003b542,0x1018c96c60185e3c40291e3840397c2c46f92c603b4b1c403,0x19204dbd0a010dce09805c9809404b2a6847cf5c404a3d484,0x1e5c5fdd502e3e89eacd544cae5ed81029fa9d68d811fa2f0,0x1f9eac4a3b5048ae6aae3ad1ea2ede3bd01a7e7ada3d507f0,0x101d0c02d09dab68003df4101fbeade92d704c4e6dfc2db01,0x108f68406cb8615c404958408f48402f38462c45182058084,0x1d168e69d910bcbcb8cc10e8ae5ed811dd09209a094079d86,0x102a1b59ddd02aad795a505c1cf95b507e6eaadd502a9e1fc,0x1a0c592df07ea80a4c30a859ea2a301c5cd83ad06a0bed3bd,0x18071b0c02b18fed8c003b918fed8c0039f4203c3b982df04,0x103bef38401e7b2c42282c60190b28601e7b1c403bef0846c,0x19805d6d094109d8605bc968401c985c204f1a48401b2b686,0x102c3e7ada3d50ab5e6b0edd520aae5ed811fefd09213c5a0,0x1d706fdeaadf2a302e4e2fe83bd01c4ea9583dd01a986e3d5,0x1b2840497918404f080846ea0c02a03b582d892df45ace0a2,0x1a1b09405a1b68404d0b58404b494842997860590d38404b8,0x1fab5a10a96e9e6fcd109c4cae5ed811ce8e09211a2e0a005,0x1d3dd4ec2f783dd4b85daabed1083f9fbad52a981dd9520cc,0x10fe3b982df538080dadf20c0f2fcd301b0cf9ebaa308afa4,0x1d194840496a38402eef28402f5f184049da084019090c02a,0x19241c5e041d4e00bebf0a005e5d0940587868405cbd58405,0x1c4c883b53485a4a3d50b93a981dd850b93abcb8cc11fcda0,0x1db0cef9ebaa302c28be292a302b1c080dbbd0dedf1a39d44,0x1018d83b982df0283e080dadf0e8a8682]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c35 : check b35 d35 = true := by decide +kernel
end

section
private def b36 : Box := ⟨![45235200,0,13570560,18094080,37219840,0,0,101580800,130785280],![58805760,18094080,27141120,36188160,54798080,13570560,17578240,105644032,131420160]⟩
private def d36 : Tree := packed [0x104948604bdb28440828603fdc1840481c0845ca0c02a0204,0x19804d7c0940efcc604b2d6c4029595c204c1c48404c1c384,0x1e3d505f8a59f9dd571c3f5edd51aa5d0920f9be0a00ea780,0x18cc3a3ad0ac0f8bbbd1c8cedabed02e6a891f3d503ece7a5,0x11bc00190c02918e78a80039f4127cbffa2d73ac5a7e2d776,0x1c405a4c44484168605d38405d284728605818410c404e084,0x10887a5e3d509a59f9dd522a0921480a013b09806909405e6,0x1b5414dffc2d70188a1a2d7018bc6f3ad26aae3ed70cdabad,0x10187a2c602f2a1c402f2a0c46e90c0290203010cc9ab8003,0x1b6c423c5c212a58202d184c40284a48403f9c38403f9c284,0x10793a5d5cdd51decf0920784c0a013d2809805a8d0940488,0x1ad0189e781d3b52dc09ca3bd01bde8d6d3d502ebc6eaadd5,0x118fed8c0039f4202aca7c3c2d702b0c3c4f2db04bf89b9c3,0x1b38406928401a28603f1840590c401a0c02718fed8c003b9,0x1f59c8129a0920bc0a007b09406b6c407b48403a786768607,0x1c3ad06e8d6d3d50386b0edd508e5d5cdd506cad8dc9106ed,0x1a1840494a0846aa0c02b0202d2d6a2d7058aadf2a304c894,0x194a6c401c8e5c204ec84840df78604979384049792840494,0x1ec9bdd811b98c0921197a0a00c8eb09804ec8094039cc604,0x1eaadd56c83f5edd54de8f4cc951be8f4cc914deccd8cc14d,0x1ecc3a3ad01a9c09ca3bd03daa9b5d3d543e7a5e3d506a6a6,0x101f0c02718fed8c003b918fed8c0039f4201b992b083d505,0x101e6c407b58204e48411d78602e68608c38408c28401e0c4,0x1ead4a907a6b0edd51ce8f4cc9102eea0fc8110c09208c094,0x1e3d50590c6a49109cfdf92a909e8a8c5d507c6b7f3ed0ba2,0x1838604c8d18404c8d0846c90c029020301c080dc9307b3c9,0x101dee5c203a7c4c401aea4841e878604bea38404c8d2841e,0x1cc9bdd811a9c909212efa0a00a8ba09804d5e09404c8d6c4,0x1d502a987a5e3d50696c6eaadd56de8f4cc9531cccd8cc131,0x103b918fed8c0039f421cd2b083d51ac09ca3bd048da9b5d3,0x18406b28403838601b28606b18406b08401a0c02a18fed8c0,0x106b09406b6c402f5c2158254c405e48403a78601c68606b3,0x1e6b0edd50688f4cc954ad8dc9104adf59c8123e0920cf0a0,0x1f6b08401a9a0c02907d28e88ab04e986e3d505a7a5e3d508,0x18630b68605ceb38405b5e28430e386018cc286038f818402,0x1c0a00ada809805ceb0946986c4028da684038f848404afa7,0x1049587918cd50694a7918c9507fda8f4cc911fc1a09201d9,0x105b4f2c9d2a904c98ef2b3d504fee7f4d3ed01d58296ddd5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c36 : check b36 d36 = true := by decide +kernel
end

section
private def b37 : Box := ⟨![45235200,0,13570560,18094080,37219840,13570560,0,101580800,130785280],![58805760,18094080,27141120,36188160,54798080,27141120,17578240,105644032,131420160]⟩
private def d37 : Tree := packed [0x1e2c401d2c603f1c403f0842d8016c00190c02b0003010204,0x117d09806909405c6c402c58201a4c404a484768604e38404,0x1bcbbbd06e6cdd3d501a3faedd508e386cdd522a0920ec0a0,0x103df41018bffa2d702a5a7e2d701eda5b3ad22ede3bd0285,0x182847de28603ad81c403b7c08415bd807390c02f09dab680,0x1ccc604aee6c401b0e58204b9d48404b5b38403a9b2c4018c,0x1ecc106ac9bdd811aeec0920df3e0a00ee7809804f0809408,0x197a78ff3d506a2859f9dd547c3daadd56da98cad956daad1,0x1f4d101b8ebe193ad4183eec3ed49a2c3a3bd1781d5ddad05,0x10590842d8001a0c02a0049abffa2d701a5a5a7e2d71dafd3,0x19806809405c6c403b58205c48405c38405c284328601d184,0x1faedd502c1a6edd5269edcd12c9bdd8121d09213a0a015f0,0x1d7d3b501878ca3dd6380c3ed05e78db3d502859ce3d506e3,0x114cd8011ebc0018580c02a09dab68003df410185a7e2d76a,0x10490f6c404eba48404eba38404eba284029cb1840490f084,0x19edcd107ec9bdd811bcef0920fba90a00edc809804f5d094,0x18891f3d503b6a5df83d502e3c59f9dd504a1facdd504d3a6,0x1d302848eeaf3ad01c9b9c3b514e7b9f3dd01c3eec3ed03b7,0x1c38639d28604cfb18404cfb08413ad8071d0c02b50e4e192,0x101dbf6c402f3c6840b95c404cfb48404cfb38404cfb2845c,0x1dcd501b98cbcec851aafc09211c2f0a00b97d09804d9a094,0x191f3d501fcc4c4d3d501e2e59f9dd50cc0b6fdd50587c69e,0x1e78a80039f410df296b3d513e4f2b3dd13e2c3a3f504fba8,0x18403e7928452c2860289c18403e5f08416fd8073f0c02d18,0x1e1909404c6e6c40288a5826ee4c403caf48452c68603e793,0x1d56dc1a6edd502ec9bdd811abda0920fb4b0a00fe7c09804,0x1e3bd0186e1cd83dd04c68891f3d553e59ce3d506c4c59f9d,0x101bfa8a1a2d702f1b2b4d50aefc694a137eda5b3b56da2ed,0x18601a1840680841d800190c02b000203010cc9ab8003b541,0x11cc60696c403958206b48401a78601968606838405c28432,0x1d3d509a5c5fdd502cad8dc9123d09210e0a00ee09806b094,0x19eb2df03ef9ea2a34af393dd62ede3bd0588b193d504a6cd,0x18650b18404bce08413ad800181e0c02d09dab68003df4140,0x1bce6c402ae858204d8f48431e78604f3c384049df2841782,0x1ac9bdd811be690920feaf0a00ca6b09804f9e0941f8cc604,0x1d501bce78ff3d507a4e6eaadd51aa882ecd163cad8dc911a,0x1e193ad01abaae4e3dd0cc2c3a3bd41e0e183ed048189b5d3,0x1e0c02718fed8c003b918fed8c0039f4201e8859ea2a32beb,0x1a6c404e58206b48407b78602e68607c38407928404d08401,0x10e86b0edd50eead8dc9102cdf59c812aa09260a007c09405,0x104d1dcf3d50aefdf92a9689df3dd02a2fe83ed0386cdd3d5,0x1b8d28403dfd18403caf084079d800198a0c02801caadf2a3,0x102bf868404fa8601d6f58403dfd484038cd78605b8d38405,0x1f4cd950b82a69edcd11ef6a0920dc4c09805c190947eb6c4,0x18ef2b3d103edad93f3d503a8e7f4d3ed1aacedabed0699a8,0x1b3e1840fe0c404b5a0840ffd8062b0c02607bfb2c9d2a924,0x104b7f68403fdb58404b7f48404b7f38404948603d8f28404,0x1c2d5068ec69edcd519bde09212aa80a00be7f09804c58094,0x11aa080dbd322cfa4d3dd52c4c4d3d50686e9a8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c37 : check b37 d37 = true := by decide +kernel
end

section
private def b38 : Box := ⟨![45235200,0,13570560,18094080,37219840,0,17578240,101580800,130785280],![58805760,18094080,27141120,36188160,54798080,27141120,35156480,105644032,131420160]⟩
private def d38 : Tree := packed [0x104b2c4328401b28604a1c404a0840190c02c000301020405,0x1a015b09806909404d6c40186840295c205e4c4668604f384,0x1d50683faedd50382a39dd566c3cd956ccd8cc122b0921080,0x1df2cf9f2d701a889a3ad01e5bbc3b501c78db3d505e5fef3,0x104eb8484059193840580928404f6c0846ba0c02b02c48ce2,0x1af90980597909443a6c404cdf68427aac601af95c227d4c4,0x1e79dcd9514c79dcd9102afaccd8cc11d8ac0920edbf0a00a,0x1a09ca3bd069b8891f3d501d0c5fef3d504fd859f9dd5029a,0x1c02707c48ce2df02f8b298b2a31ca88693dd07c198d3ed0a,0x195c404cca48404cca38404cca28401f0f18404cca0846ea0,0x1dbe09211b790a00ba5d09804f7f0940de6c404bec68401e3,0x167a4ced3d501bca8d9e39507d085ba8d950291eea0fc811b,0x1c0290196abcf83d54baeb183dd21a7a683f503bfe891f3d5,0x18404d282845cf3863a828604d2818404d2808403acc06de0,0x1809411b6c404c0d6840181a5c4039094c401c1f48404d283,0x1b9ecbcecc5158ea0fcc11a86f09211ccf0a00accb09804d2,0x105c5a891f3d501dca3f5f3d51cc8d9e39506cc85ba8d9501,0x18606b38406b28403e18406b0840180c02918e78a80039f41,0x19219f0a006909806b09426c40696844ac60185c206b48416,0x1bdd501e79dcd9102aad8dc91048ccd8cc102a8e9ad8123f0,0x1cf0cc9ab8003b54209c891f3d544ced3d504c59f9dd520c3,0x104d3e284049ef184049ef08468f0c02a0203010cc9ab8003,0x104ebb09401cbf6c40387f68401a2d5c4049ef48404d3e384,0x19502a5879dcd914beccd8cc11b95a09211c2f0a00bc7b098,0x1bcabed53c080dbed0584c9b5d3d56ac6d593d504df879dcd,0x19f4229e3b982df40aade92d733b0e4a3d511a4eaf3ed0aca,0x106928401a18404908401c0c02d18fed8c003b918fed8c003,0x106d09807b0940186c405968404d48406b78602b68607a384,0x16f92c58928e795a108a79dcd910d8ad8dc9126d0920ab0a0,0x104caadf2a305a2fe83ed03c6d593d503e6b0edd5438ffdd5,0x18401d0c02c01e2d892df6080dadf02afa682d7018080dcd7,0x19406b6c403d58405e48403978607e38407a28405a18405d0,0x1a5ba8d9501a8d9e39106a8f4cc910a8df59c812be09207e0,0x1c9d2a901cda7a3d50487f4d3ed02c5a4a3d502a8d9e3950d,0x14793c2df2080dadf449392d705d3afa8ab048f9ea2a30292,0x1c48406d38406c28406c18406c0841cc001a0c02a23b982df,0x108edf59c8124f0921480a006d0940186c405c68404f58406,0x1d501a4cc93d548f4ccd507a8d9e39508c5ba8d9549d68d81,0x1c02b0193afa8ab01f2cd828b4f9ea2a32080dbed0288d9e3,0x11497860583d3840583d28404f1e18404f3f08406e6c069f0,0x11cebe09212a490a00591d094058c868402c6958404f4a484,0x19503f7e881d3d164c3f5f3d105ffebcb8cc1029deae5ed81,0x1bbbd35a080dbed02c68882ecd501e0ca8ba39505b6e79dcd,0x13bc080dad711ccd7f3b111cc9892d90aaabc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c38 : check b38 d38 = true := by decide +kernel
end

section
private def b39 : Box := ⟨![45235200,18094080,13570560,0,37219840,0,0,101580800,130785280],![58805760,36188160,27141120,18094080,54798080,13570560,17578240,105644032,131420160]⟩
private def d39 : Tree := packed [0x10683c401f2c404928402d1c403b1840680840190c0230204,0x19f9dd521c09216d0a011909806809404d6c401b6840684c4,0x1840180c02a18e78a80039f4102e891f3d50787a5e3d508a5,0x194c401a68602d3c402a384058284638601d2860581840580,0x101cad8dc8523a0920fe0a012a09806a09401c6c404e68406,0x10293ac828b4889a3b5028fbca3b507c7a5e3d509e59f9dd5,0x18467f0c0280203010cc9ab8003b54101edffc2d768a1a2d7,0x1e4c462c6c60395d3c401fc92c40199c28403f8918403f890,0x1ef90a011e4b098058fd09401e4e6c402e6868459f58204b9,0x1ad02bda8d6d3d50489e6eaadd5058be5d5cdd51ce0c0920a,0x14201a5a09eb2df02ceea92c2db02c8a781d3b50189e3a683,0x1728606b1840780840190c02818fed8c003b918fed8c0039f,0x10fc0a00790940786840684c401b68604d3c404928403b386,0x1d504c6b0edd507a5d5cdd506ead8dc8506cdf59c81289092,0x104e9d982db02aaadf2a30187ef83b501efd0f3b506a8d6d3,0x104dce38404dce2841ab38604dce18404dce08467f0c02c02,0x101a9e6c403b886841ac601b9958204dce4c424a786069686,0x18cc10181cc9bdd811ae0909213c2c0a007b1c09804e1f094,0x1a5e3d505bcc6eaadd501b6c8f4cc9513ccbcec910181cccd,0x1d8c0039f420ac0dd82df0b92fba3d5059089b5d3d501dea7,0x103f38601e28606d18406d08401b0c02b18fed8c003b918fe,0x105968402b5c201858205d4c403878601b68605d38406d284,0x1cc9501ead8dc8504cdf59c8125809208b0a006d09401c6c4,0x18b0293b6d3d503a986e3d504e7a5e3d50a86b0edd50688f4,0x186d2841db38604e8a18404e8a08473b0c02c020309cfe8e2,0x1c68467fac60189e5c232b5820486d4c425d6860486d3c404,0x101d2ac9bdd811c9df09210df80a007a9e0980583e09404ec,0x101d9e7a5e3d505fde6eaadd5028d88f4cc8501d2accd8cc1,0x1df0196cdb982db2cc783e3db018cd2fba3d503ed89b5d3d5,0x1842c8001f0c02818fed8c003b918fed8c0039f423780dd82,0x1909405c68407b5c202e4c402e3c40ca38632860991840990,0x106d3d5f4851288f4cc8505aea0fc8104adf59c8113d09209,0x18fe8e28b0ba38fe48b07d3b6d3d507a8a085d50b86b0edd5,0x104828405b386328607918407908401d0c02907a6b893db0b,0x1a00e90980790940486840194c402e484578601b68603e384,0x1a296ddd505e7918cd507c7918c9509a8f4cc8527e09203a0,0x106a783e3db06d2cd828b05efaff3d502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c39 : check b39 d39 = true := by decide +kernel
end

section
private def b40 : Box := ⟨![45235200,18094080,13570560,0,37219840,13570560,0,101580800,130785280],![58805760,36188160,27141120,18094080,54798080,27141120,17578240,105644032,131420160]⟩
private def d40 : Tree := packed [0x104a2c401c28601b1c402f18404a0840180c02a0003010204,0x106809403d6c40296840185c201c58205e4c401c6c604a384,0x107c6cdd3d50183faedd508e386cdd521d0921090a016b098,0x1b68003df41018bffa2d701e5a7e2d72ad7d3b502e2ede3bd,0x105e3c406928402f38601a28606c1840780840190c02e09da,0x1cdf59c8122c0921080a007909407868401d58206f4c426c6,0x18ff3d506c59f9dd501c98cad9505ead8dc8501cad1ecc105,0x151b2b4c942c3a3bd4c83959d01c1fc95b504c891f3d506a7,0x1d3c08408cd807190c02968a1a2db05b298b2a301aa80a4c3,0x1c401c9f48404d3c38404d3c2845fb38633828604d3c18404,0x1d2d0a00afac09804d3c0946eb6c403e5a68442e5c40389e4,0x19dd51de1a6edd505df869edcd501beead8dc851a8fb09211,0x1b18406b08401b0c02604e9c891f3d502bec59ce3d55c859f,0x10ee09806b09405868404f4c405838403928403b386128606,0x1b6fdd505e8f4cc9508a69edcc50188f4cd8523d09212e0a0,0x118e78a80039f4102e4c6a3db038ea3a3d504a891f3d502e0,0x1c4168605d384728403d38602928605d18405d0840190c02a,0x1dc8522a09216d0a009809806909406968465c202b58205e4,0x1d506e891f3d501e59ce3d507a59f9dd501e1a6edd507aad8,0x12a000203010cc9ab8003b541018dffc2d722ede3bd70b9b3,0x104f48401b68604f38404828401b28604b18404f0840180c0,0x19bdd8124c0920ba0a014b09806c09406a68402a58201b4c4,0x1e2ede3bd03c8b193d503e6cdd3d50a85c5fdd52882ecc52c,0x12f09dab68003df4101c09eb2df01a7c3c2d704af9ea2a302,0x102b3c401b38404a28405838601a28605e18407808401a0c0,0x18522b09209f0a00b809807909405d68401f5c2158205d4c4,0x101afcaebb5028080ddb503c78ff3d50b86eaadd50a8ad8dc,0x18b4a80a4c303c59ea2a301d1b2b4c902c2c3a3bd4fe1e3b5,0x1d8c003b918fed8c0039f4202e3dda3db03a9dff2cb4a80bc,0x1c4148405c38404c38602b28606d18406d08401b0c02618fe,0x18ad8dc852590920fe0a005b09806d09406d68403b58205f4,0x1e8e28b01d1cb83d5058986e3d503c6cdd3d509e6b0edd509,0x104b5e28413b38604bec18404bec0840bfd8068c0c02b068f,0x1b5f68403ece58401a184c40394e48413b78604bec3841486,0x180dbe52ad8dc851999b09212a1f0a00b9b909804bec09404,0x180e59ce3d505ea89a8c2d50680869edcd526e8f4cd9511a0,0x1c38604bfc18404bfc0846ad0c02811a080dbdb2fa4d3dd01,0x104b186840395c403dac58404b184c404bdf38404b182842d,0x1f4cd851fc9fe8cc119bbf092128dd0a00aebf09804c4d094,0x18584c4d3d505ba89a8c2d521efaff3c50686e69edcc57ac8,0x1018ad28bdb26a783e3db01]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c40 : check b40 d40 = true := by decide +kernel
end

section
private def b41 : Box := ⟨![45235200,18094080,13570560,0,37219840,0,17578240,101580800,130785280],![58805760,36188160,27141120,18094080,54798080,27141120,35156480,105644032,131420160]⟩
private def d41 : Tree := packed [0x14bd38632e2860496a1840496a0840f9cc079b0c02e020405,0x1d68410bac6028295c204a984c428f3c403edb3840496a284,0x101b7cccd8cc11adbd0920feaa0a00bedf09804e1909404a0,0x19dd5018380c3bdd5558ad8dc9501b7c79dcd8542aad8dc85,0x192c3b50195e6afb3dd598ec2c3d504c68891f3d5059b859f,0x106a0841cc00180c02c18e78a80039f410188b0f9a2d725c7,0x1845ac60295c206a4c405c38406a28401f38601828606a184,0x103aad8dc8502accd8cc11ec0921690a008c09806a09406a6,0x19509c891f3d50184ced3d506a59f9dd54ad8dc95679dcd85,0x18003cf0cc9ab8003b54201d3ac828b01e3d3a48b01d1f695,0x195938604c2918404e4e08404ecc0018290c02b03010cc9ab,0x10481b68402a7b5c47484c402c6e48403baf3c402eaa28401,0x1a38502a1ead8dc851cf290920bd8f0a00de2a0980592e094,0x191a9a3d522e6d593d508cad8dcd509d0c79dcd950191ca8b,0x18bb6daa3018d8dad92db02a2e3dda3db01a189b2f3dd01f0,0x1b48406b38406c284138606d18406d0842cc001a0c02801a1,0x1d8dcc509adf59c8125a09212e0a006d09406c68405858406,0x16dddf3d501c8d9e3d565a4a3d507c8d9e39509a5ba8d952a,0x184238606d18406d0842cc001a0c02827c28bdb0492cd828b,0x1920ff0a006e09406c68406a58403d4c403948406a38406c2,0x1cc93d508e8d9e39509c5ba8d9548f4cc8509cdf59c8125d0,0x1b08416b6c053c0c02b4ad28bdb05b2cd828b018ed0f39544,0x1d4c4038ae48404f1b38404ffb2840184838604ffb18404ff,0x112c480a05ea09804ffb09419fd8604ffb68402b1858401f4,0x182ecc5128a8ba38507d9c79dcd850698ebcb8cd11bf49092,0x11c8080dbb5059ce881d3d57b8a8ba39506b3ddb58501d4a8,0x11c84bcc2cb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c41 : check b41 d41 = true := by decide +kernel
end

section
private def b42 : Box := ⟨![45235200,18094080,13570560,18094080,37219840,0,0,101580800,130785280],![58805760,36188160,27141120,36188160,54798080,27141120,35156480,105644032,131420160]⟩
private def d42 : Tree := packed [0x10683840682843386128603f1840680840190c02902040506,0x121c09216d0a00ee0980680940486c402868402f5c20684c4,0x1a59f9dd540b6fdd547918c956ad8dc854ccd8cc14c9bdd81,0x1e08401b0c02a18e78a80039f4107c891f3d502a4c4d3d507,0x18206d4c46786268606d38403a28404a38602928606e18406,0x1dc8504adf59c812680920aa0a006e09406e6840295c201c5,0x1f5078891f3d503e4c4d3d509e59f9dd501c7918c95078ad8,0x1840484b0846490c02b0cc9ab8003b54108d3ac828b2080db,0x184019fc7860487c38401a1848602e3b2840199e38602e3b1,0x1d5b0a00ebbb09804e580941e86c403e6b68401e5c40484b4,0x18dd501d080b6fdd507d0e7918c950bcad8dc911af1b09210,0x1bcb3e501f4efa4d3dd01f6ea80d3d51b84c4d3d501dbc791,0x1228604818405e0841d8016c00180c028028ece9ed3dd06a2,0x1909805e09405e68405958434c405b48405e38405e2843386,0x1c7f782d543e6f2d506a4baccd56ad8dc8520a09215e0a010,0x1c284218406f08426c070c0260bc2f6800b4101a080ddd509,0x1fc8125f09218d0a006f09406f68404958406b48406f38406,0x1a8f3d506e7a8f39509a3d5fd952ad8dc852080dde90acea0,0x165edb2936080dbed04c7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c42 : check b42 d42 = true := by decide +kernel
end

section
private def b43 : Box := ⟨![45235200,0,0,0,54798080,0,0,101580800,130785280],![58805760,18094080,17578240,18094080,72376320,13570560,17578240,105644032,131420160]⟩
private def d43 : Tree := packed [0x1c4d2c4029dd1c40287d0c4028cd08407dcc05080c0290402,0x104ded6845ba5c401c5d4c402ced4840494a38401b7c4c601,0x10ab2a6b0edd501af8080dda51d91d09217e3809805f4b094,0x1c2db01b6c0ab8cdb7ce09fa2a307ac86afe3ad07c3fbe5a5,0x117dcc066b0c02a0498b98003cf410194e5de92d707a988d4,0x18404ddc38445e4c6029af2c402dab1c403ec90c40188d084,0x1dd851fb7b0921390a09805ffd0940580a6840fd5c404ddc4,0x16683f1d4a113e6b0eddd6a8ab283d50ae2a885add5528ba8,0x1df06ccc7ce92db5280ab8cdb03bb92ca88a3069fc6afe3ad,0x1f1c405e0c42c800180c02d03011ea9878003b9411782ce92,0x1d09406c6c403a5c464c405f48405b3c401a38472c462c604,0x1f58d05a1d8c5a50ae885add508edf59c811fa09213909808,0x1c4d32baca2d302b1c2d4d90789a383a50683a683ad018ef8,0x1098c8076e0c02801c8bff2d70ae5e892db4fdfc8ab04abd8,0x19fb3840386d2c41c92c602fcf1c40396d0c47f908402acc0,0x114b2c09805e2e09404dd86c402eca4c401f3948412b68604,0x1c3c2a305cbe6afe3ad7fe699a3b50bc5c7b5add520b3d092,0x1c0028c8074e0c02803018ec8bff2d705b8a5e892db02f383,0x1f6c602af83c401d5a38401eec2c404b791c404b7908404fc,0x19214b5b09805e3d09403e6c6c460868432fac60484a4c432,0x1baf8ab04aba9a383a502d983a683ad0bc7a7b5add520b8a0,0x18084058cc066e0c029001ee8bff2d707eaa8d4c2db0197b1,0x1a5b4c401b5948410e68604a0b38403c8a28403d8f1c404b1,0x1dad0a00eccd09804f9c09403b9b6c401c0868401aca58203,0x1abad04e0c8d6d3d507d3c6e0fdd517c5d5cdd51be4a0920d,0x1b0c0280190e2fcb2df5da8d4c2db01d683c3c2a301b0ad9a,0x18473f78604cc938404cc928444838604cc918404cc908460,0x1909402eab6c401e1e68404c5c201afa58203b5b4c40196e4,0x1888ad8dc95608cbcec9119e5d09215a9a0a007f0f09804cc,0x10488cab283d501c0e8d6d3d506b6a885add501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c43 : check b43 d43 = true := by decide +kernel
end

section
private def b44 : Box := ⟨![45235200,0,0,0,54798080,13570560,0,101580800,130785280],![58805760,18094080,8789120,18094080,72376320,27141120,17578240,105644032,131420160]⟩
private def d44 : Tree := packed [0x174c406848406a3c404c2c401c1c40690c40190c02a030104,0x1e6b0edd50ccdf59c812280920f80980980940696c402f5c4,0x1a7f4d3ad01a7e9b3b501b39b958d04eea1a5a54986e3d50b,0x1e5e892db05e3b0e4d304c8c9f2d351c2d4d902aaf393a50a,0x1c606c38403a2c402a1c404c0c402e0841cc00180c02c0007,0x109edf59c8124c0920fd09808e0940386c404968407848446,0x1bd52e7abad03f3f6b58d05a7fdf3d50ba58cbdd54babed85,0x1db04a3b0e4d306809fa2a306c9e7e3ad67e394a10285bcbb,0x1e1c404bcf0c475a08466f0c02e09dab68003df4108a5e892,0x18459ebc63fa5c40681b48410b68605c18384038aa2c401e5,0x1abadf59c811f98d09205f8909806fc909401ede6c403db96,0x1e9f3f6b58d03ade986e3d509cc86b0edd501a68bcb8cc109,0x104edd1fed2a10694c8d7b3ad01c6e1e4a1018182c3a3bd02,0x100032dc2fcb2df06b5a5e892db368f80acc302c1b390f4d1,0x1c615c406e48476c606e38401b2c404c1c407c0840180c02b,0x1ebe5850aadf59c8122e0920e909808e09401f6c405d6846a,0x1e394a107e6aae3ad43b7addd0787fdf3d509c58cbdd504d3,0x18003df4109c8d4c2db04c0ab8cdb05c09fa2a329f4c48327,0x184059ac38402a6f2c4029cd1c405c9908468a0c02e09dab6,0x1e6d092078df09806eea09465d6c40597f68443958205bcb4,0x1d50abbe6b0edd50de9e1fcd136cad1ecc108d28df59c8120,0x1d59d01c0c4cdaddd0df18a858d0182a986e3d501e4c8c093,0x187b7d4830181c6e1e4a10698e5cd83ad1d82c3a3bd36ce9d,0x182a0c02f0068e2fcb2df069288d4c2db0580b28c828301d9,0x1a68605c5e38445f2c41082c601a391c406a3908403acc001,0x102cce09806e3e09405cba6c467e684039f858206b384846d,0x1a5f7b3dd0aff858cbdd50aa5cdf59c811eeda092029390a0,0x1c4e7e394a101dac2ede3bd1eed91d3dd02f0c6d7d3dd05b5,0x1b288d4c2db08ffe09fa2a30180a080daa301eea9f4c48301,0x1b08401a0c02f09dab68003df4157cadd82df13aaff8bdb01,0x104958208c4844786568607b38401c2c4528601b1c4118407,0x1adf59c8126909206d0a008c0945cc603c6c403e68401bbc6,0x1c3a3bd07c7dbc3dd01c6b9d3dd0dc6b0edd501abcb8cc10c,0x1acc30cb2fcd8a30187b7d48302efa0d3dd0386e1e4a102a2,0x1ec80c408bcc003fc806cc0c02a010498b98003cf4101af80,0x104ec86c429e58205a0e48404f5c384028ef2c402c581c404,0x1d50adac885add558ac98cd851fde809212de9098068ab094,0x1a4eaf3bd6de3f1d4a156cabcbbbd01dac8d6d3dd068ab283,0x1058a858e92db58a3b0e4d305bed0e6e2a104aceafeb3ad2d,0x1848436c606d38402c2c404b1c420c407a0840190c02b0003,0x1b8ed850acdf59c812a809208809808e09404b6c403968407,0x1c3f1d4a162ede3bd64e5dddd03e9ae93d50da6e0fdd5028a,0x1a7ce92db0280ab8cdb06b2ca88a328c5c48307a6aae3ad02,0x102b2c40391c40680c401c08401a0c02d09dab68003df4109,0x10980940286c4069684019bc64a86758207d48466c606e384,0x193dd45b9bddd10a885add502abcb8cc10ccdf59c812dc092,0x1a301c6b4b4830585cd83ad01a3b1a4a101e2c3a3bd0388c0,0x1c4028be0840181b0c02d01c2ce92df06c7ce92db09f19fb8,0x1c9d78662e68604fe838475b5c601e4c28401e4c1c402b0e0,0x105afa09404bcc68401c9db8654ca8601f2e584058ca48401,0x108f3e882ecd50393a9e6fcd11e92d09207d880a00ad2a098,0x1d0f3dd3beabcbbbd2fb0b6f3dd03d2e986e3dd47e6cdd3dd,0x114e080dbdf06b390e6e2a101fbb0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c44 : check b44 d44 = true := by decide +kernel
end

section
private def b45 : Box := ⟨![45235200,0,8789120,0,54798080,13570560,0,101580800,130785280],![58805760,18094080,17578240,18094080,72376320,27141120,17578240,105644032,131420160]⟩
private def d45 : Tree := packed [0x1d1c1c40593b08408acc058e0c02c0003011ea9878003b941,0x1c402c5c68404b5c40590d48457e6c604b8f38401e782c402,0x1c6e0fdd509cbabed851cfad0921589a0980680e09402d1e6,0x1c6aae3ad01afc2ede3bd01c4e9b4d5a502f3a9ae93d50985,0x101c5abd8c4d304a7a09fa2a3099198e4d90dc7e394a104ca,0x1c0840180c02709dab68003df410882fcb2df05ffc5e892db,0x103e6c402e68401ebc62ac606b48406a38403c2c403e1c406,0x1d547999dd501abcb8cc102aad1ecc12a909213f09807c094,0x10007c5e892db05f2fcd8a30785cd83ad22c3a3bd0ec885ad,0x104cab38401e5d28401fba1c402acf0c402b390846ea0c02b,0x1a012aeb09805d3d09405c586c401d7a58205b0e48415d686,0x1dd43a9ae93d508c7fdf3d509f0a6e0fdd51cbea092059480,0x1f4c4835ce7e394a101cce2ede3bd298d9ca3dd03f185fcb3,0x1b68003df4101ca82fcb2df2ba5e892db06e2a3c3c2a370a9,0x192b38402d0b28475e1c401ca818403fef0847780c02c09da,0x19403b496c44ad68401b8fbc601d4958205a6a4842a978604,0x1e6fcd1029dcbcb8cc11d82e0920c9990a00cf2f09805a6a0,0x1bd1ad3f6b58d0793da95a579a8c093d509f7e885add552e9,0x1000322f390f4d10383f1fed2a10383efacc3dd02a882c3a3,0x103ddd384019de2c401ada28402f5c1c40488a08464d0c029,0x1c098059ed09402bcf6c402d2b6847cf58204e984842ac686,0x1a3dd02d487fdf3d509b5c6e0fdd51db4e0920a8aa0a011c1,0x188d4c2db02e4a3c3c2a301d6e2ede3bd4180a4dbbd2ccd9c,0x1d1840490808471e0c02d09dab68003df41028ea2fcb2df55,0x186bbc601d2858205b4c48403c68603f6b38402bf828402c2,0x11ea180920bd4d0a00af2d09805b4c09432e6c403ddb68402,0x1959574a8c093d50ab0e885add50484cbcb8cc109ead1ecc1,0x181abecc302cfcfacc3dd02f782c3a3bd058e9dd59d01d3e1,0x1f0846ca0c02b000faadd82df0feaff8bdb0395d28c828305,0x1eea4840180a78650868604c6f384049792840497918404c6,0x1d4e0a00886b09804eea09403bdc6c40189b68401ac858204,0x1fdd501aec882ecd50280ccbcec9172cc9bdd811ba5809211,0x1aff3dd4ec2ede3bd04bfc9ae93d501ade6cdd3d505e7c6e0,0x1846af0c02b09dab68003df417483c3c2a324d0eef3dd3bac,0x1f7862ba68603fba38402a4c284038d818401a3b0c403aaf0,0x110bfe098059ce09403e5e68414fb86028ce58404a6d48414,0x186878ff3d50a89e882ecd529e9e6fcd11daab0920acd90a0,0x1db03adf1fed2a166f19de3dd56c2c3a3bd02a8cff7e3dd01,0x168eaff8bdb01a28080db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c45 : check b45 d45 = true := by decide +kernel
end

section
private def b46 : Box := ⟨![58805760,0,0,0,54798080,0,0,101580800,130785280],![72376320,18094080,17578240,18094080,72376320,27141120,17578240,105644032,131420160]⟩
private def d46 : Tree := packed [0x129dcc029d0c0150301020406bca48003df06bca48003a342,0x1d48407b38424c603c2c401d1c40790840180c0290029dd80,0x1d50c8df59c812cc09206c09808f0940396c403f68455c207,0x1ad01c5fde4a142a293bd01e6808ddd02a9e3f3d50ee7a4bd,0x1928003df4108a5e892db06f1d288a301a4fae48308e7e4b3,0x183c404c38404c2c401b1c430c406e0841d8001a0c02b039e,0x1f59c8130909203e09808e09401e6c405b684158207c48403,0x133f6b58d01aac993d510c8c8edd52ba5cc912da1bcc10bcd,0x16da0c0260308a5e892db07b0a6e8a322bdf48309a786d3ad,0x193c3c433c38402dba2c402fef1c404eac0840b8d8003acc0,0x1fcf09213aeb09805eff0940580a68402a2d4c402a4a48404,0x196d1d288a305b6c6b6d3ad08cde8c8edd50391e7b5add520,0x18602b18406c0840190c02e002bc2fcb2df05fde8d4c2db04,0x102c68402d5c201d58205c4c401a48406d38425c602c2c412,0x187a4bdd50aedf59c8128f0920b80a004809808809404a6c4,0x101a5fde4a14af8bbbd01f288f3dd04e894b3dd6d9aabed0e,0x1928003df414add82df09b1d288a30184fae48302f1c283dd,0x104b38465c603b2c4638603b18406b0841d800190c02a039e,0x12ab09210d0a007c09406b68403b5c202a4c40494840283c4,0x189e3f3dd01a8d6d3dd0dc8c8edd501ccbcec8509edf59c81,0x1039f21a6c080254207b0a6e8a302d1e083dd02a096d3fd02,0x18401ce91c402bca18404aaa084019bc05cb0c0271fa3ae80,0x186c40ce5c204ceb4c4018be3c4039ec38402e0c2c401a9f2,0x1099fc8c8edd519faa092148490a00eebd09804cfe09404bf,0x19980254413a2fcb2df2fcadd82df48d1d288a34882a293bd,0x18061b0c0250498b98003cf0498b98003b504a6fd802920ac,0x18404e7a38432a5c602cee1c404e7a084019d8004dcc017d1,0x1d0a00e86809804e7a09407e18e01a596c403c2968404e7a4,0x127cff498a374888bcddd08dae9e08dd51afeb09217c8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c46 : check b46 d46 = true := by decide +kernel
end

section
private def b47 : Box := ⟨![45235200,0,0,18094080,54798080,0,0,101580800,130785280],![58805760,18094080,17578240,36188160,72376320,27141120,17578240,105644032,131420160]⟩
private def d47 : Tree := packed [0x18401e3ced1c401a7d0a0c40297b9a08458a5c0c029040205,0x1019a84e58201b294e4c402a1dff48403bf89d38401e3ced2,0x10dac9e90980487e9809434a8b18e03bf89d6c401848485c2,0x1dd3fa38986e3d5078591a6b0edd516d7c6a0920780e5e0a0,0x1ed90d7e3dd29d6a09ca3bd018dcdaed5a3dd02cbf586d093,0x111acc00182d0c02b0498b98003cf4103b6f6809fa2a301ad,0x1b7863386860584c38475c5c601e8b28401f4f1c404cf80c4,0x1f7b09805b7e09402ded6c401e4868402d9f5820584c4845f,0x1a5e3dd0984c885add501beead8dc911ec1d09207e8e0a00c,0x1f2b083dd06b8b0e6e2a174f0b6f3dd02eae986e3dd01c2a7,0x1a680c475a0c0290003011ea9878003b941198596f3db01e3,0x1978639f686059c938404d5e28439a2c61881c403c7d18404,0x180920fd0e0a005a8c09404f8e6c401d2a582059c948401de,0x1e6e0fdd502eaa5d5cdd503bcaad8dc9105a4adf59c811dec,0x1c2fcb2df01ab83c3c2a301eca889a3ad05e6c8d6d3d505a4,0x18402b78606b38405d284328604818404e0c40190c02a01a5,0x1ead8dc9124c09212d0a00c809806c09405a6c401e58206a4,0x14fe0b3dd02e9b9c3ad24eaf3ed03e8d6d3d50bc885add504,0x184019ad0c02b0182fcb2df2add82df4293f3d701f1fed2a1,0x18b978623c68605d7938422b48604c5828401d4a18402a390,0x18e809805d7909402a396c40183b5c203a7b582039fd48406,0x1c885add521a3f5edd50c96a8f4cc9119bdc09206c9c0a009,0x1e7f4d3ed03ca87e6f5d502a4a7e394a102a4a4dbdddd059e,0x1840690840190c028000303e6d2b083d503b8d0e6e2a904ee,0x185c201e58206948401f786018686069384258605c28402f1,0x1e0fdd503ead8dc9122b0921790a009f0980690940696c401,0x1c02a01c3c3c2a301a6d7d3dd04c9ae93d503c7a5e3d508c6,0x1858205848403e78606b38405b284738604818404f0840190,0x105ead8dc9123e09212e0a00ab09806b09404f6c402a5c201,0x1e4eaf3ed01e7a5e3d50ae885add501a3f5edd501e8f4cc95,0x1a18404e0c40280c02801f1fed2a1719fd3d501f19de3dd02,0x1c0a007d09403d68404a48408978601b68607d38407d28404,0x105c7918d9506a7918c9510a8f4cc91058df59c812b909201,0x191c0e3950890e6e2a902eef2b3d506e7f4d3ed03c296ddd5,0x102d381c44ec0c403ec90847880c02b01040202a0b6cbd301,0x1c6c4078bc6029eb58204fee48407878604a6e38402d38284,0x182ecd11cd3c0920ab7e0a010b68098058da09442a18e04ba,0x1a7dbc3dd0181e59fa3dd0193a986e3d508d3c6b0edd50e88,0x103cf81dbdaa301d2cd9a93dd6de4eaf3bd37cabcbbbd01ff,0x18408d586028ef284028ef18402f7d0c4019db0846890c028,0x19805ad909401aaa6c402eae68401cda58404958484049583,0x1dd018384c4d3d50aa5869edcd51df4f09208ab90a013dee0,0x19fa2a302e1b19de3dd02fe8ff7e3dd1d87dbc3dd40a3eeb3,0x18608b384458604e0c4408460c0290498b98003cf41048ca0,0x19808b09405b68405cb8601ca860195c208b48405c78601c6,0x18bb9e5dd0783f1d4a10b8986e3dd0f8882ecd11b80921080,0x103b94102e080dbdf02d280c4d110f0e6e2a102aeb8f5d503,0x18603ffd28403ffd18426f0c403d3a0846680c0291ea98780,0x1fa868422cb8602d7e584049cf48401a3e786049cf3840cc4,0x1d10282cad8dc911ce080920a9790a00dbb9098058fc09403,0x1c2a303b490e6e2a9029feff7e3dd24e59ce3d50adac882ec,0x102ab8080dbd728e3c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c47 : check b47 d47 = true := by decide +kernel
end

section
private def b48 : Box := ⟨![58805760,0,0,18094080,54798080,0,0,101580800,130785280],![72376320,18094080,17578240,36188160,72376320,27141120,17578240,105644032,131420160]⟩
private def d48 : Tree := packed [0x1c0840190c02c000301020406bca48003df06bca48003a342,0x196c402f5c201b582078484478607838425c602c28440c405,0x1ed0dc7a4bdd507cdf59c8127e0920b80a009e09807f09406,0x1fde4a12af8bbbd019288f3dd68e083dd04a894b3dd4fbcab,0x1039e928003df410192bba491049197c3dd098ff582a101c5,0x1f48404fbc38433e5c602fa92840492f0841ecd806c90c029,0x190920abf80a01082e09805b3f0940498a68402e7f5820492,0x1518096d3fd21b39ac3dd01f4e8d6d3dd09fde8c8edd51ea5,0x1e8a30282bdf48301f5d1e083dd01d1a7d6d3ed02a5aeb4a1,0x1c602d28402c0c404c08401c0c02b00178add82df04f7d0a6,0x108f09406b6c4468401e5c202f58208e48401a78608f38445,0x1e4a107c8e083dd0ea7a4bdd528f4cc910d8df59c812b9092,0x182a90caff582a102afb1c491038ea3d3dd2994d3ed02a5fd,0x106e0845bc00190c029039e928003df4101f1c283dd05aff5,0x1a01cc09808b09406e684658208b484278608a38415861284,0x1c5aeb4a10aa9e3f3dd02e7a4bddd01c8c8edd51a809204b0,0x1a39e929303d1e083dd0eeea2b2a1088de5e4912a96d3ed07,0x1938425c6458602b2c4638602c18407a0840190c02e000301,0x18128b0920ac0a008809407968403a5c27582079484678607,0x1a501f288f3dd07c8e083dd0ce7a4bdd54cbcec850badf59c,0x1e3d901d2bba49151c283dd01aea3d3dd45fde4a10182f484,0x18405e0841d800180c02b039e928003df410b91d288a332d1,0x19405c68403c5c205c48406a384758603a2844386128602e1,0x1a5e3dd0c88c8edd5018cbcec8526c0920cd0a011b09806f0,0x1e8a301f1e083dd01a7d6d3ed01a096d3fd02e9e3f3dd0187,0x105e384258602f28410c406e0840190c0274080dbdb07b0a6,0x1d507c7918c9526e09211b0a015b09806f09405b68405e484,0x1a102a096d3fd69e3f3dd02ca80d3d50185f4f3d504a7918d,0x1a3ae80039f21a6c0802542439183db02c080dbdb03eff582,0x104d3c38404d3c28401d3a18404d3c08409bd805dd0c0251f,0x1809804d3c0940391b6c401c296845f85c204d3c48405c786,0x1a5e3d507d088c8edd50b8ad8dc911a8f809216eb90a00c8e,0x198b98003b504a6fd802920ac9980254402feaae8b3d516e7,0x1b28402d8a0c4028290840481805ef0c0280498b98003cf04,0x1c40282968405858204ded48401978604ded38410a58604c9,0x102aad8dc911acdc09217af90a00dd3c09804ded09402d8a6,0x180dbdf188cf6c2a1038ab6b3dd1f888bcddd099ce9e08dd5,0x108c0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c48 : check b48 d48 = true := by decide +kernel
end

section
private def b49 : Box := ⟨![45235200,18094080,0,0,54798080,0,0,101580800,130785280],![58805760,36188160,8789120,18094080,63587200,13570560,17578240,105644032,131420160]⟩
private def d49 : Tree := packed [0x1b3840181b4c60185b2c40387a1c40488d08465c0c0290301,0x1968449dac61c85c202df84c45da48449d6c601a283c4029a,0x1a3a683ad0bb685d5cdd52087e09216fdc09805db809404e0,0x168eadd82df07c4abc0f2db4d92cfc28b02f0c6a4c3a503c0,0x101868607938462c401e1c40890840180c02b007ec2fcb2df,0x126a0920380a006d09808d09408b68403e5820184c4078484,0x101f288f39d0ae6d093dd2d9aabad0dc58cbdd50b8df59c81,0x101cbc0f2db45f0a3db0ce09fa2a302c9f4c4830287e394a1,0x101d7a28436838601d7d1c40689b08474a0c02f0182fcb2df,0x14aa6c405bf968460d5c202ebc58205d3e4c4368605d3b384,0x1dca109c9adf59c811dd4a092078bd0a001c1e09806bef094,0x1f7e3dd04d387dbc3dd01f1e6d093dd0ac8c6b0edd56fb3b7,0x1830295a7b7d4837ab19de3dd5fa6e1e4a160f8bbbd028d8f,0x184028cc059d0c02b000301eadd82df63cac3db08e3d28c82,0x1fb84c401a3848466f6c604f5e38414d2c401b7f1c405dcd0,0x101bc90a013aaf09805fde09405dcd6843aaac6038ca58203,0x188f39d15ade6d3dd089dc6d093dd099f858cbdd519f8b092,0x1cdeeada2db42c8e993db028889f4c48301da87e394a159b2,0x1a3c4069384538602918408c08401a0c02a098c8192baa301,0x10fadf59c8129e09209909408c68402a5c203958207b4c401,0x1dd26d093dd01aacc85d50dc6b0edd550c29485018cfaaca1,0x10cf28c828303a7b7d48301b19de3dd03eed5a3dd08c7dbc3,0x1d38401b58601b28401d1c406d08401a0c0290004b28c828b,0x1c0920680a00cb09807b09406d68404d58203d4c403948406,0x1c6d7d3dd02c59fa3dd23b7addd0c858cbdd5078df59c8129,0x10180c02d018fbffbdb0aa192baa328e993db02abce83dd05,0x1e5820184c406c48407e38435c602a284638601f184089084,0x1910cadf59c8126c0920890a0109808b09408968402b5c201,0x1dd5098f3cd0c86b0edd50190c2958501d0c29485018cbcec,0x10cb28c82830387b7d483719de3dd01eff7e3dd0a87dbc3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c49 : check b49 d49 = true := by decide +kernel
end

section
private def b50 : Box := ⟨![45235200,18094080,0,0,63587200,0,0,101580800,130785280],![58805760,36188160,8789120,18094080,72376320,13570560,17578240,105644032,131420160]⟩
private def d50 : Tree := packed [0x103e781c404d3e08403bcc07080c02b03010498b98003cf41,0x1c4c416e48401aac6c6019e93c4028b93846ce4c60187d2c4,0x1abc09805dbb0940198e6c403bb968401aacac626c5c20392,0x1a503e8e3a683ad0684e885add505b286c2add5208a809214,0x1c02b004d8584e2d708daca8e92db4d87d6f3db02ea86a4c3,0x1768605f3840195c601b28402a1c40290c405b0842cc001a0,0x1809205f0a004c09807f09407b6847ac603e5c2658205f484,0x1dd9283048ec6f3dd06a7a5e3dd0dc6e0fdd50acdf59c812c,0x18401f1a18404ee808469c0c02a6080dbdf01ea8e92db0ab1,0x102e7958204aec48448d7862da68604aec3845c858601f1a2,0x1acbcec911eafd09208dfe0a00de2909805b4c09404ee8684,0x17a8e87e3dd02e4a986e3dd3f87a5e3dd09b18885add50191,0x1018d8096f3df01d7919fb8a304c08fcc828301dcb0b6f3dd,0x1f7c3847595c601c6a1c405bbd084229cc00180b0c02b0003,0x104c5c684018a9ac603fb85c203f8c484018a96c60193c403,0x19686e0fdd51ef0e0920282e0a01186d09805c09094769cc6,0x107eb91dd92830ceec6f3dd02dbee87e3dd0582c7a5e3dd09,0x10dfc80018490c02908e096f3df27ecce92db01ecaa96f3db,0x1cfb48404cfb3846dd58616838601f5d18405e7e08409ccc0,0x1ced09201f390a01084909805e7e09405e7e68402edc5c204,0x1028cae87e3dd04cac986e3dd09c6a885add52c8e9dd4851f,0x12b0382cfcc828b07e4cfcc82832e86b4b483018dd0b6f3dd,0x161b58601caf48624828402a5b18404f0a0841c8cc079a0c0,0x112d8a09805c4a09402f4b68403bc94840194e68603d0d384,0x139c5daabed1f87918dd509a787918c951f88c09208bac0a0,0x18301d984e6c2a501e3f0b6f3dd02cbe5f4f3dd60e6b0eddd,0x1748096f3df04abea96f3db01be91dd92]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c50 : check b50 d50 = true := by decide +kernel
end

section
private def b51 : Box := ⟨![45235200,18094080,8789120,0,54798080,0,0,101580800,130785280],![58805760,36188160,17578240,18094080,72376320,13570560,17578240,105644032,131420160]⟩
private def d51 : Tree := packed [0x192c18404dbf084099cc064b0c02b0003011ea9878003b941,0x101e3e58204afa4c46eb68603edc38401fbf2c401a8a28404,0x1b0920cdca0a00e83909804fa80943696c404a5f6842ceac6,0x14dc6b4abad6acd80d3b505b9e8d6d3d507c5c6e0fdd51be7,0x1c0293caadd82df01f5ebc0f2db1c85fbc3db01b2a3c3c2a3,0x186938403b3e2840185f386049de18404f8e0840bfcc069a0,0x1e6b0a00adfa09804f99094048ee6840280f58204c1e4c404,0x1d50296e8d6d3d508a2a885add5028bead8dc851be290920f,0x1928c828340809ca3bd3a80f8bbbd3ccedff3dd01a7cab283,0x104b4d18404c4908406fcc06ae0c02a0001d485fdb3db01b6,0x103e6b4c45de4847fd7864fd68604c493840fb48604b4d284,0x113c2c0a008a5f09804cdc09402d5e6c401eeb684028ce582,0x193d502bae7a5e3d506abc6e0fdd501ffacbcec9119edd092,0x105f1840680840180c02916b0eef3dd1bade6d3dd049ce9ae,0x106868402858203e4c402848401a78605e38405928401a386,0x1e3d508e885add502c8f4cc9521f09216f0a00bc098068094,0x18ef1b28b328c82832ff7e3dd3093a3d505cab283d501a7a5,0x1c4c404cdc38404d1918404d6f0840dacc06ea0c028000302,0x1f1a0a00d96909804f2809404d5a68405d5c202a6e58204cd,0x1d504ada9ae93d501e7e7a5e3d5078ae6e0fdd51bbab09211,0x175b1aea28b0ea3c3c2a332f0eef3dd03ebd8d3dd57f093a3,0x18402928404c386228607f18407f08401e0c0270eefbffbdb,0x1812c909201909807f09406d6840495c20294c402f4840583,0x18b069093a3d50fa885add543f5edd50988f4cc8507adf59c,0x1d38604e1f18405a290840192a0c02c02c8e993db0daef1b2,0x18403baf4845fc7865ef68603baf38440a48603bbe28401ff,0x1f4cd851fa4d0923fc0a00faac09805c9b0945ef6c4039d96,0x1f4f3d502fea7918dd502a287918d9507a4c7918c9502c088,0x1e8e993db07dad1aea28b0180cff7e3dd03cdcd8c83d52be5,0x1658fbffbdb02b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c51 : check b51 d51 = true := by decide +kernel
end

section
private def b52 : Box := ⟨![45235200,18094080,0,0,54798080,13570560,0,101580800,130785280],![58805760,36188160,17578240,18094080,72376320,27141120,17578240,105644032,131420160]⟩
private def d52 : Tree := packed [0x18484668607838401e1c407e0841cc001a0c02c0003010402,0x19c8127a09203f0a006d09808c09401e6c406868404958208,0x1e3bd2d91d3dd04a6d7d3dd05c5f7b3dd0e858cbdd50badf5,0x1db01abc0f2db0c809fa2a302a9f4c48301e7e394a102a2ed,0x1e18409808401b0c02e09dab68003df414add82df018dffbb,0x19c8607f6841bc64b8603858208f4840196c605e3c4338601,0x173e8d48502abcb8cc10d8df59c8127c09202e0a009909401,0x1a081b3bd0987dbc3dd02a6b9d3dd0390ffb5950b86b0edd5,0x199e3db0eb28c828302a7b7d4830281abecc302c2c3a3bd01,0x1f4860287a28401fa8184029dd0c40287e0846df0c02b02a3,0x19434f18e41f6c403e6a68401d2b58404a5b48404a5b38423,0x1c793dd09df869edcd51dd4f09208e6b0a012e8f09805a4b0,0x1d19de3dd1ac1e0c3ad0296cff7e3dd018ba7dbc3dd01e4e4,0x18478c0c02a41c1dbcaa301bb83b6baa30298a2a4faa3029d,0x16ba5c46af58404dcc48403ecf38422e58602b8c18404d590,0x18c9bdd811fbea09205f0d0a013f0d09805cdf09403ecf684,0x12183eeb3dd01b184c4d3d50591e69edcd5059cc69edcc50a,0x101b6e8e993db01dfa080dbbd01b7cff7e3dd01a487dbc3dd,0x1c02d0003010498b98003cf41028bafbffbdb04dbe192baa3,0x15a8604958206e48401a68606a38402b1c40890841cc001a0,0x1d50b8df59c8127e0920590a004f09808c09401c6c406d684,0x101c5bcbbbd02cec6f3dd05a882f3dd02a6cdd3dd0ea6e0fd,0x101ca8e92db67d6f3db0bd1dd928302c8c5c48301e3f1d4a1,0x184628201a18407908401b0c02d09dab68003df4162ce92df,0x1812ae09209c09404f68404bb86018a8602e58408c4840593,0x104918a84850ba882ecc5018d85ac91098bcb8cc10a8df59c,0x1c350ebe3dd65cd83ad0782c3a3bd02878ff3dd0386b0eddd,0x12803a080dbdf2ca0fbdb04c7d6f3db0bb19fb8a303e29294,0x1f6844b8605b58406a484478606a38405c1840680c40190c0,0x1d50189e6fcd102cdf59c8123b09217b0a00ad09806a09405,0x1e6e2a14088a3ad459ce3dd45f2b3d507c9a8c2d508e69edc,0x1958406948404e38402e18406b08401a0c0286080dbdf01b0,0x16bcb8cc126c0920ee0a014809806f09404f6843b862a8604,0x102e080dbbd25f4f3cd01c59aa3d50589a8c2c50b869edcc5,0x103011ea9878003b941018080dbdf02ea96f3db0391dd9283,0x10585f48404dc838404c5d18404ead084059cc064b0c02900,0x11cb7c09212f9f0a00b87c0980588a09404e0a6840182c582,0x1fdd5208386cdd501e4e882ecd5348882ecc50196ac9bdd81,0x1a2ede3bd09ea9583dd05dfa9ae93d56aa6cdd3d504dd86e0,0x1e08401a0c02c09dab68003df4145adffbbdb5a83c3c2a34b,0x1ab860395840384c403a4840483c402928401f38604e18406,0x1e882ecc54df59c812790920a90a010a09807809404a68401,0x1c3a3bd018080dbbd02e78ff3d502e882ecd501aad8dd950c,0x180c02304c5fdb3db409de3db01b2fcd8a303928c828303c2,0x19406868404a584068484068384228406818430c405e08401,0x19ce3d50689a8c2d507e69edcd521f09219f0a00ee0980680,0x1848405e38405d28405d18405d0840180c02602e9a8c3d565,0x1f4f3c520d0921680a00fc09805f09405d68405958454c405,0x10191aea28b07c9a8c2d525eff2d508869edcd56d8c83c525,0x14fbffbdb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c52 : check b52 d52 = true := by decide +kernel
end

section
private def b53 : Box := ⟨![58805760,18094080,0,0,54798080,0,0,101580800,130785280],![72376320,36188160,17578240,18094080,72376320,27141120,17578240,105644032,131420160]⟩
private def d53 : Tree := packed [0x1e0840190c02b000301020406bca48003df06bca48003a342,0x108d68404a5c20794c406f3c402c2c401f386128602d1c408,0x102f3e8d485018ad8dc850c8df59c8127b09201d0a008e094,0x1aaf8bbbd02f287d3dd06c8e083dd01c894b3dd0e87a4bdd5,0x18003df4125fdb3db04cfcf928b0cafcf928303c4fae48301,0x1e3c455861282069386528601818409808401a0c02c039e92,0x10acdf59c8122c09209b09401dc8606a68405d5c205e4c405,0x107e7a4bddd0b88c8edd505d3e8d48506cad8dc854ea0fc81,0x1cd92a28b0b8d92a28306a2bdf48303a4c6d3ad05f39ac3dd,0x1a28401db938603c6a1840591a08470f0c02b05a5fdb3db01,0x152918e0496b684019de5c20496b4840496b38460e48602cb,0x1dcc5019e8ad8dc851cea90920f96b0a00994d0980591a094,0x1e3f3dd1f86e3c3dd06ae88c8edd502d0c8f4cd950298aad8,0x185fdb3db01f0f1d288a3108080dbfd01d0ef80b3dd02bac9,0x1838477958603a6a386049cc18405cbd084019cb0c02b01f6,0x10ac7a09805cbd0940398c684038994c406948402a5b3c462,0x1e8f4cd9504c9e8f4ccc50699e8f4cc851fb1f0920bda80a0,0x14287a4bddd01aca2b29ddd02f1aecfd3d575a8c8edd5049c,0x1254204e6a8e993db019cefcf92835c8080dbfd148fe1f39d,0x18401b3860691840690840180c0251fa3ae80039f21a6c080,0x115a0a00f909806909406968455c205c4c463c404e3840692,0x1a28b01a080dbf527a5e3d50c88c8edd502ead8dc85229092,0x1b98003cf0498b98003b504a6fd802920ac9980254403cd92,0x104d4b38466a58603cfb18404f4c08414ec805db0c0250498,0x1921488c0a00df3d09804f4c09404f4c6843ef58204cdf484,0x1aab6b3dd019ec88bcddd0fb0dcb3cd089ca9e08dd51bc8b0,0x101ebedbaf2834492f6a3dd58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c53 : check b53 d53 = true := by decide +kernel
end

section
private def b54 : Box := ⟨![45235200,18094080,0,18094080,54798080,0,0,101580800,130785280],![72376320,36188160,17578240,36188160,72376320,27141120,17578240,105644032,131420160]⟩
private def d54 : Tree := packed [0x1867ff486029b92840288818404e6d08463e0c02804020500,0x1b0980584f09404e6d68402ceb58204e6d48404a8938469b5,0x1c3cd01d78986e3d507d5e6b0edd51ca4d0920c88a0a00ed5,0x1b19de3dd21cff7e3dd03d9a7dbc3dd0192e3eeb3dd26b1dc,0x101f1840690840180c02a0498b98003cf4103bdc1dbdaa346,0x106968406948402c78601868606b38401c58602848602a284,0x18d9507a7918c95058ad8dd9125f09210e0a00be09806e094,0x1ca88a370b6f3dd05c986e3dd01c5c9939d4080dbed03a791,0x1818404e3808473e0c02a1ea9878003b94101a080dbdf04f2,0x189a6c403b4f68404b8b4840fb78604ecc38404be928404e3,0x1cdc555ead8dc911b9ba09211eea0a00afba09804ecc09401,0x10692e7918cd51aca80d3952fa5c9939568a080dbe53785d5,0x180dbd74a8080dbdb56d1aea28b12f19de3dd05e9aa80d3d5,0x107d09407d68406a48406a38401f18407d0840190c02402c0,0x1f782d501d3e8d48503cea0fc8108cdf59c8126a0921e80a0,0x1abac932f80acc3019280c4d101c080dddd06c4bacdd50de7,0x1840180c02706bca48003df06bca48003a30bc2f6800b432d,0x1921be0a00fa09806c09406a68406b48406b38405818406b0,0x1ca80d3d50387918dd525eff2d504c7918d9573e8d48522a0,0x180dbdb2f80ac8b52bba4992ff582a929e1c2a52080dbfd09,0x120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c54 : check b54 d54 = true := by decide +kernel
end

section
private def b55 : Box := ⟨![45235200,0,0,36188160,37219840,0,0,101580800,130785280],![58805760,18094080,13570560,68368640,54798080,27141120,35156480,105644032,131420160]⟩
private def d55 : Tree := packed [0x1b1c401b080c40383c0840ff6c022f4c056c0c02904050306,0x12c85c20299e58204b3c4c404b3c3841c94860497b2840497,0x18ea0fc811ad4a0920ee980a00ce1d09804dff09404dff6c4,0x16d8eb183dd0aa0f8a3f506b9c78db3d5079ae3faedd501de,0x1c5f48601e792841fe0c4048da0847cc0c0280258c7fe92d7,0x19403fcf6c430968403dd95c204ad848404ad838414e58602,0x1aafdd50685cea0fc811d9e80920fe6a0a008ebb098059ac0,0x19eefa4d3dd3dc6b0a3dd69a495e3dd01c6c7b4e3d509c284,0x1840497d2840497d1840497d08474a0c02a03a1aabff3dd02,0x104e2a0944cc60497d6c4029595c20ad58204dee4840497d3,0x1c103cc9bdd8101bacea0fc811ae290921096a0a00ce3b098,0x1abe5cfadd52cc0cffdd501eea0fc8503c7918c9103cccd8c,0x101b4b0c02a01fd8be6e3d50195a0f8bbbd04a888b8d3d507,0x18384029a82c402ec828401e9e1c4029680c409bd806fe4c0,0x1cfa09805cef09463b6c401b2d684039cb584058684840586,0x1f782d109e984baccd104b3cea0fc811fc3e0920692e0a00c,0x1edf3d5018bce9ed3dd06b8eb8fa3ad018280f8a3f503c8a7,0x1a0c02307d6898001ad12bac58001aa4258c3c5c2d302d7d2,0x1809209909402e6c405d48408e38408e28402e0c401e4c002,0x1eab3ad0987c6a2910ee3fbbc910a8ea0fc8106edf59c8133,0x1c013a4c054d0c02305c28de29306f2edf3ed4e9ed3dd0b8a,0x1968405c9d48405c9d38405c9d2840199c0c404b0908427f6,0x108d88ea0fc811fa6b09212e2a0a005c9d0940199c6c404b0,0x109e1a7a8f3d501b283d5fdd50698c3d5fd95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c55 : check b55 d55 = true := by decide +kernel
end

section
private def b56 : Box := ⟨![58805760,0,0,36188160,37219840,0,0,101580800,130785280],![72376320,18094080,13570560,68368640,54798080,27141120,35156480,105644032,131420160]⟩
private def d56 : Tree := packed [0x181c406908434c00180c02500010204030606bca48003df41,0x196c40195c202b58203f4c402a4840693840182c405928404,0x1d508c3faedd505adf59c8122d09217b0a009a09806909406,0x104f0842d802bc034c001a0c026039e928003df410ac78db3,0x107a0a01cc09806f09404f68405958205848405838401e284,0x193dd2a9b83dd01c096d3fd02d0f6d3dd0de59f9dd526c092,0x1c401f1b18404a3c08420b4c05680c02906d3d0d2a105ecf2,0x1c1f68404a3c48404a3c38401e5866ef48603b4d28401c3a1,0x1e5acfc951b94f092109cd0a01080d09804eba09461d6c403,0x17f8096d3fd1483bdd3dd04d0c891f3d50288a59f9dd505d9,0x1d4c06580c0261fa3ae80039f4101daacf293dd10c286d3f5,0x102bee5c204cdb48404cdb38404cdb28404c1808409fd8013,0x1d51ad0809212d2a0a00dfda09804df80940492e6c43ad684,0x194b3dd23caf8a3f506a2e891f3d56684d883d506dfe59f9d,0x1b384158601b28406b08401a0c0280001021fd0a5e3d5108c,0x19c8125909205b0a00ee09808909406a6c40595c207b48407,0x1d50388fca4a101d1e1c3dd08e7b4e3dd09a5cfadd507adf5,0x1410cb2f3c2a101aeeaf3dd4bd8b3d901ca9e93dd03c985d5,0x130e282018aa182058d908441dbc077a0c02b039e928003df,0x1b09806cab09405abb6847f95c206c6a48406cab38471e2c2,0x1cfaddd08a5f2b39d1886f3ddd5398688f3d911a4e09218b5,0x1ab84d4d10296e899c5dd0780a885c4a109d5a8b8d3dd4c85,0x10d8cd0f9c2a10281efa9b3dd08aed083ed5eece1a2dd05fc,0x1a094058684059484059384158602828405808414c070c024,0x1fd2080dddd63fff3d50e85acfd9528b0920980a01dc09807,0x170c0241fa3ae80039f4105f2f3c2a105efa9b3dd04a080db,0x107b09405a68406b48405e38402f48603b28403b18405a084,0x1a9bd93d50586f3ddd54688f3d10987918d91299092199098,0x12812bac58001aa410cf0ccc2a905ceeaf3dd02b1e1c3dd01,0x126d09209b09409b68409b38409b28409b0840284c001d0c0,0x1e7c6a3d103c3fbbdd106cea0fdc1048ea0fcc102eea0fc81,0x1d2c2ad07a9cff3a501c9cff2a501a5d7c3a904aea0fdc901,0x1074105f0e382d10ab0e3829107ae83e2a90ec6eb949101a5,0x1868407848407838407828407808434c00180c0211ce3d680,0x1e3d5fd9103cea0fc8107edf59c812790921ab0a007809407,0x101e3d5fdd50ca7a8f3d107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c56 : check b56 d56 = true := by decide +kernel
end

section
private def b57 : Box := ⟨![45235200,18094080,0,36188160,37219840,0,0,101580800,130785280],![72376320,36188160,13570560,68368640,54798080,27141120,35156480,105644032,131420160]⟩
private def d57 : Tree := packed [0x159b0c404efe0842696c01484c055b0c02319f19080029541,0x1a005c9909459b6c404efe68405c9948405c9938405c99284,0x1cd83c8ec9501f3aea0fdc106eecea0fc811fa3b09212e0c0,0x109e4e79ef39507]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c57 : check b57 d57 = true := by decide +kernel
end

section
private def b58 : Box := ⟨![45235200,0,13570560,36188160,37219840,0,0,101580800,130785280],![72376320,36188160,27141120,72376320,54798080,27141120,35156480,105644032,131420160]⟩
private def d58 : Tree := packed [0x18404a1b08424c076c0c0270204050603011c859c80039f41,0x1b6c402b4f5c2048ee4c45ef48404a2e38404a2e28401ecc1,0x101e0eea0fc811bb0e0921098e0a00da8a09804f1b09404a1,0x1d5019da0f8bbbd04b38891f3d507c9e59f9dd502a4a0fca9,0x1844bc001c0c02818e78a80039f410294abb5b3d53480eca5,0x106b6c403d5c204e4c401d484278606c384038284418406c0,0x1c4d3d509e59f9dd547918c9124c0920dd0a013e09806c094,0x18003b5410693bae2a94ff7c3d123f7f3ed05c891f3d504a4,0x1838434d48603b3b28403b3b18403e9e0846da0c0280cc9ab,0x192c0940184d6c402d6a68401cee5c403e8848447978603e8,0x1d587918d95018ea7918c911cf0f09209e7f0a01288809805,0x1d702f092c9d2a927eef2b3d103beafa4d3dd5080b6fdd509,0x105e28405e18401e0c40480841d8024c070c02402d1c080db,0x115e0a010c09805e09401e6c404868405e58405e48404d384,0x126c060c0220bc2f6800b4109e7f782d507c4baccd5209092,0x11ab0a0078094078684039584078484078384049284078084,0x1d506a7a8f3950b8ea0fc850687a8f39109a3d5fd91279092,0x1c070c02308d0b08002ab0ba3b8800d0ba3b8800b432080dd,0x18129a0921bf0a007b09407b68407b38407b28407b0840184,0x1c50583c8edd103a79ef29101aea0fd812ea0fc8104cdf59c,0x1a3b8800b1cc49880074409e79ef3d50583c8ed9505eea0fc,0x184518407b08426c00180c02619f1908002950ba3b8800d0b,0x1eea0fc8128a09219e0a007b09406868407b48405c3840592,0x19ef3d508e3c8edd5018080ddd508e79ef2d503aea0fd8108,0x1018080dbd33080a5d1018580d2ad03a7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c58 : check b58 d58 = true := by decide +kernel
end

section
private def b59 : Box := ⟨![45235200,0,0,36188160,54798080,0,0,101580800,130785280],![72376320,36188160,27141120,72376320,72376320,27141120,35156480,105644032,131420160]⟩
private def d59 : Tree := packed [0x1844fb0c02a04020500030108b0f28003cf08b0f28003b542,0x1e7c48437878604fb93840186b5867cf48601e6828404e7c0,0x1a00ef5e09805a3f09418f6c404ced68418f5c202cef58204,0x1dd3ae986e3d508a0c6b0edd56e87918c911dd2b09209f7c0,0x1c0eeaaa37bf19de3dd40c4aea3ed46eff7e3dd05b9a7dbc3,0x1b68609838403a5860680840190c02a0498b98003cf4104c9,0x1918c91038ea0fd8125f09209809406868407948407b78602,0x1d4a10bc986e3dd04aea0fc8507a7918cd102c7918d910be7,0x1e2e109b0e6e2a15080a49102efdbb39505cbb9e5dd04c3f1,0x1840190c0271ea9878003b9416080dbdf05d0e6e2a90390e6,0x19201a09808909405d68406e48406e78608938408928405d0,0x18c9506aea0fdc501aa80d3d106a7918cd10ce7918c912da0,0x1e2a902ee8893ed0387918dd501c5c9939505e7918d956791,0x1158406a48406a38410c407b08470c020038080dbd70dd0e6,0x1ccd106eea0fd8104adf59c812aa0921de0a007c09407c684,0x1a48003df06bca48003a30bc2f6800b430d87f782d10a84ba,0x119d09807e09407e68406b48406b38407e0840190c02006bc,0x1a905aff582a102c096d3fd02ca80d3d50ea7918cd52bb092,0x1b08002ab09aeea800b1ef7e280014305a080dadb07eff582,0x19409e68403e48404938401e28409e08424c00190c02508d0,0x1cea0fc8503c79ef29106a794f2a10ccdf59c8125a0920bc0,0x180dadb03c080daeb15e880c49102e7e394a90da794f3a508,0x19509aeea800b1acfca80071ef7e280014403e080dbdf0fe0,0x109968407848408838405d2840bb08401a0c02619f1908002,0x19ef2950ef3e8d585058ea0fd890fedf59c811680920bb094,0x1daeb0ce09fa2a30a9080a49105879ef39d01a4b2c3ad10c7,0x101a080dbdb078f80ac8b03a080dbeb05c080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c59 : check b59 d59 = true := by decide +kernel
end

section
private def b60 : Box := ⟨![45235200,36188160,0,0,37219840,0,0,101580800,130785280],![72376320,72376320,13570560,36188160,54798080,27141120,35156480,105644032,131420160]⟩
private def d60 : Tree := packed [0x1840794c40793c407918407908456c060c01f040506000301,0x18db3d50a83faedd50baea0fc812880921880a00790940796,0x18402d9f48601bab184049490840285800183b0c027020ca7,0x19401dc96c402b9968401feb5c2028a9582049494c4049493,0x1aafdd5079bcea0fc811df190920f8c90a008b8f09805a9b0,0x1a0dd82df03a08e9ed3dd04bc8ab883dd54a7b4e3d50ab3c4,0x10de3c40495d38403d3928404a3a18404a3a08478c0c02902,0x1f09804fee09404fbb684058ac677b5c2019fc58204a3a4c4,0x1cd8cc124cc9bdd8103a5cea0fc811c81f09210c3a0a009a8,0x1b6cbe4c3d503dfc8b8d3d5088ee5cfadd524c7918c9524cc,0x1348601c2c406c18407808456c060c0270401b780dd82df02,0x18128809217b0a007909407868406b4c4548403f3c4038384,0x10ae78db3d502a3faedd508a4baccd502cea0fd8108eea0fc,0x1c402b4d18404d8908416b6c04fd0c02c6ba093dd4eb183dd,0x1c09404d8968402f6f58404d9c48404d8a3840283f4861fd1,0x104ebcb8cc10ad9aea0fc811ff6e0921182d0a05ce09805dc,0x1a693cd038887f782d50a8fe4baccd504efde94856ea0fc91,0x18302f48e9ed3dd02e080dbbd02d6efa4d3dd42c2e2b2dd47,0x1e3c404f5e18403ff80840df6c01c858054f0c02209abe784,0x180a00b9bd09804f5e09403ff868404f5e58404f5e48404f5,0x108cec7a8f39506d8a3d5fd850287eea0fcc11bcfd09210c8,0x1d386018ec18404fcc0840183f0c02a040606bca48003df41,0x18684039d95c203ee84c403ee83c401dbc586028ac48602d7,0x1059787918c851c81a0920bf990a00cbfb0980582c09403ee,0x1dd03e8c78db3dd0291c080dddd06c6a6c3cdd530ea80d285,0x18bdb02928cb593db01b5c0edb2a30bef9eb2dd01d6ab81e3,0x1fde3c43b9384029de38668d18406d0b0846cf0c029178ac3,0x102b5e0a01285a09806d0b09405e7e68404fde4c43b948404,0x1b2dd04d3cfde958503c9a7918d8504a6c7918c8516d0d092,0x1f4848301a0c080dbfd088888b8d3dd01d0c5cfaddd56c4eb,0x184738601f08440c02401d1add0e3db0ab9d2cd82830598e5,0x18a80b58547a8f3854080ddf926aea0fc8105b09214a09466,0x1a6c6928308abfae4a927e080dbfd4a80b58d02b3b9e48527,0x1918407908456c060c02340edb2ab14e7a6948b42e2b2d327,0x190921880a007909407868402f4c404a48402f3c404a38407,0x19ef3d506a79ef29509e3c8ec95088ea0fdc103aea0fd8128,0x150c02008d0b080029508d0b08002890f8cd48001c14306a7,0x19218e0a007d09407b48407b38407d18407d08416c0018580,0x14080dbfb0aa3c8ec950da79ef2850c8ea0fcc12ae0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c60 : check b60 d60 = true := by decide +kernel
end

section
private def b61 : Box := ⟨![45235200,36188160,13570560,0,37219840,0,0,101580800,130785280],![72376320,72376320,27141120,36188160,54798080,27141120,35156480,105644032,131420160]⟩
private def d61 : Tree := packed [0x1e1b18404e1b084019fa0c02804050603011c859c80039f41,0x1c9e0940483b6840483b4c40483b38402ddf2840296a38604,0x103dc8ea0fd8111cc9bdd811fa6f0920fa2e0a002e2f09805,0x1d507b2a7918cc504b2e7918c85038eeea0fc9106accd8cc1,0x1b541038ceac38bdb04abeea3a3d502f986c3cdd56280b6fd,0x1d28401e9e3860491e1840491e084018ef0c0280cc9ab8003,0x1c9a098059ae09403d3d68403e094c441c3c403baa38403d3,0x1918c95018f8faff3c503d3c7918c851d9ef09208a280a010,0x1a080dbf54bcebcf39502d1c7918dd501bfc0b6fdd506a4c7,0x1b18406908426c070c027038eade1bbdb03a792cd828b0287,0x1a0a006d09406d68402e5840594c401c48406d38406d28404,0x1c50684baccc507eea0fd9101eea0fc812df59c8125a09219,0x1c2f6800b4103e7f783d503c7f782d502e4baccd50487f783,0x18405c58405c48405c38407928402e18405f0840180c0240b,0x1d5fd8506aea0fc8105cdf59c8125b0921580a007a09406e6,0x10b4203a6c6928b03a080dbf502aa80b58509c7a8f38508e3,0x18407b38403e18405808426c070c0220ba3b8800d0ba3b880,0x10aeea0fd81018ea0fc8129c0921c80a007b09406968407b4,0x1b880074501c080ddd507879ef39506a79ef29508c3c8ec95,0x108d0b080029508d0b08002890ba3b8800d0ba3b8800b0ba3,0x1fc8108d0a00f90940493860592860581840aa08402d0c023,0x1850ee79ef28504c080ddf906aea0fd9106aea0fcc10aaea0,0x111a7a6948b19e6c6928b04cecba48319e080dbf52189ddb4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c61 : check b61 d61 = true := by decide +kernel
end

section
private def b62 : Box := ⟨![45235200,36188160,0,0,54798080,0,0,101580800,130785280],![72376320,72376320,27141120,36188160,72376320,27141120,35156480,105644032,131420160]⟩
private def d62 : Tree := packed [0x1c02a00030104020500030108b0f28003cf08b0f28003b542,0x103ede4c403eab38446f5863aa18404f3f08405ccc0018480,0x103f0d0a015f9f09805d6a09404f3f684029495c20281b582,0x195dd038fa6d7d3dd019ce8baf5d507de858cbdd51ca19092,0x1c483019988cfe28301be90eef3dd04becbce83dd01ac85d9,0x101c18409c08401a0c02a06d2c0ee9aa324c8f7c3db6289f4,0x104a09809c09408c6840485c205d4c4448405d3c443842386,0x1dd05eacc85d503a6b0edd505e7918c850e8df59c81288092,0x101928c828b10928c828304e7b7d48303cff7e3dd0cc7dbc3,0x101ecf18403fee08408acc07ca0c02a6bd5c3db01a6d1e3db,0x1c09403b4b68403b8e48421a68603daa3843bd58601c28284,0x1ca84e3d50a83e5acfc951ee2a09206c590a0179f809805bd,0x1e3dd108aebf39d77a080dddd3fc080dbed12ed91d3cd01e6,0x160c02603b9f0b2fbdb03bfe0ee9aa358cbd5c3db02ddcff7,0x1a0a021e09807f094168405948405938405e18405d0845580,0x1db08c0d8a2a527dbc3dd0589f4c4850ac5acfc8525809203,0x14104f0ffebdb07cec1f3db01a783b3db01e3eeaddb2080dd,0x18604f5918404f0908428ccc00188f0c028010498b98003cf,0x180a013c5909805d490940283f68403bc848403bc838402e5,0x1d510e293cdd501f0c7918cc507f2e7918c851fe1d09208be,0x1e6d2a505c6b0eddd0199cbae93d501efe5f2b3d568a7918d,0x105d08455800180c02601b8e096f3df05e88cd6f3db02ffe0,0x1f59c812fa0920eb09808d09402f68406848406838405d184,0x1dd938d45acfd8d07d1dd92850188c5c5850fe5acfcc50b8d,0x18003b94104e096f3df06ef96f3db05d1dd928345acfcc371,0x1a3841ae48603ebc28403ebc1840486908476a0c0271ea987,0x1a8b0a012cc809805acd0940486968404a1e4846ec3c403d7,0x1dba5019eed8c83c50ad9a7918c8548e994bdd11e83a09206,0x191aea28b0382b19de3dd01ade080dbf533eca9f3956ec080,0x19407868407848405f38425860181840780840190c0250595,0x1a4baccc529dbfca103cdf59c8125a09217a0a00e90980780,0x1a6c692c302a080dbbd01a080dddd4d9b84850a87f782c508,0x1840180c02106bca48003df06bca48003a30bc2f6800b4302,0x1cdf59c8132f09209909407868407948407938403b3860990,0x18080dbfd25eff2d5068a80d2c50f87918cc506e7918c850a,0x108808401b0c02909aeea800b1ef7e280014212afcf928304,0x1edf59c8128a09214c0a008809408868406d4840883847184,0x19507e3c8ec9501ed9b858549dbfce12ad8dd916ea0fd810c,0x101e5edb29301a1e4dc9301e080dddd02a080dbed0cc79ef3,0x109aeea80071ef7e280014420ee9aeb03a0ee9aab25edb393,0x1840ab1840ab08401b58070c02608d0b080029509aeea800b,0x1a0fd9904aea0fcc10dcdf59c812890920ab0940684840683,0x1e29303d1a2b2d50df1a2b28513c6ce858503c79ef2c5018e,0x105e080dbfb68cfe3db0888cfe29b04a8cfe2cb0288cf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c62 : check b62 d62 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨23,2,true,27141120⟩,⟨26,5,true,27141120⟩,⟨13,4,false,2063360⟩,⟨25,6,true,70312960⟩] hb (by decide +kernel)
  rcases box_cases 4 hN with hL | hR
  ·
    have hN := bounds_sound hv [⟨9,3,true,64360960⟩] hL (by decide +kernel)
    rcases box_cases 1 hN with hL | hR
    ·
      rcases box_cases 6 hL with hL | hR
      ·
        rcases box_cases 3 hL with hL | hR
        ·
          rcases box_cases 4 hL with hL | hR
          ·
            exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
          ·
            rcases box_cases 2 hR with hL | hR
            ·
              have hN := bounds_sound hv [⟨13,0,false,50790400⟩,⟨26,5,true,21585920⟩] hL (by decide +kernel)
              rcases box_cases 1 hN with hL | hR
              ·
                exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
              ·
                exact check_sound hv b2 _ (rebox hR (by decide +kernel)) c2
            ·
              have hN := bounds_sound hv [⟨23,0,true,58805760⟩] hR (by decide +kernel)
              rcases box_cases 1 hN with hL | hR
              ·
                rcases box_cases 6 hL with hL | hR
                ·
                  exact check_sound hv b3 _ (rebox hL (by decide +kernel)) c3
                ·
                  rcases box_cases 3 hR with hL | hR
                  ·
                    exact check_sound hv b4 _ (rebox hL (by decide +kernel)) c4
                  ·
                    exact check_sound hv b5 _ (rebox hR (by decide +kernel)) c5
              ·
                rcases box_cases 6 hR with hL | hR
                ·
                  exact check_sound hv b6 _ (rebox hL (by decide +kernel)) c6
                ·
                  exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
        ·
          have hN := bounds_sound hv [⟨9,4,false,5039360⟩] hR (by decide +kernel)
          rcases box_cases 4 hN with hL | hR
          ·
            exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
          ·
            rcases box_cases 2 hR with hL | hR
            ·
              exact check_sound hv b9 _ (rebox hL (by decide +kernel)) c9
            ·
              exact check_sound hv b10 _ (rebox hR (by decide +kernel)) c10
      ·
        rcases box_cases 3 hR with hL | hR
        ·
          rcases box_cases 4 hL with hL | hR
          ·
            exact check_sound hv b11 _ (rebox hL (by decide +kernel)) c11
          ·
            have hN := bounds_sound hv [⟨25,6,true,52734720⟩] hR (by decide +kernel)
            rcases box_cases 2 hN with hL | hR
            ·
              exact check_sound hv b12 _ (rebox hL (by decide +kernel)) c12
            ·
              exact check_sound hv b13 _ (rebox hR (by decide +kernel)) c13
        ·
          exact check_sound hv b14 _ (rebox hR (by decide +kernel)) c14
    ·
      exact check_sound hv b15 _ (rebox hR (by decide +kernel)) c15
  ·
    have hN := bounds_sound hv [⟨25,6,true,35156480⟩] hR (by decide +kernel)
    rcases box_cases 1 hN with hL | hR
    ·
      rcases box_cases 3 hL with hL | hR
      ·
        rcases box_cases 4 hL with hL | hR
        ·
          rcases box_cases 2 hL with hL | hR
          ·
            rcases box_cases 1 hL with hL | hR
            ·
              rcases box_cases 3 hL with hL | hR
              ·
                rcases box_cases 0 hL with hL | hR
                ·
                  rcases box_cases 6 hL with hL | hR
                  ·
                    exact check_sound hv b16 _ (rebox hL (by decide +kernel)) c16
                  ·
                    rcases box_cases 5 hR with hL | hR
                    ·
                      exact check_sound hv b17 _ (rebox hL (by decide +kernel)) c17
                    ·
                      rcases box_cases 4 hR with hL | hR
                      ·
                        exact check_sound hv b18 _ (rebox hL (by decide +kernel)) c18
                      ·
                        exact check_sound hv b19 _ (rebox hR (by decide +kernel)) c19
                ·
                  exact check_sound hv b20 _ (rebox hR (by decide +kernel)) c20
              ·
                rcases box_cases 0 hR with hL | hR
                ·
                  rcases box_cases 6 hL with hL | hR
                  ·
                    exact check_sound hv b21 _ (rebox hL (by decide +kernel)) c21
                  ·
                    exact check_sound hv b22 _ (rebox hR (by decide +kernel)) c22
                ·
                  have hN := bounds_sound hv [⟨26,5,true,13570560⟩] hR (by decide +kernel)
                  rcases box_cases 6 hN with hL | hR
                  ·
                    exact check_sound hv b23 _ (rebox hL (by decide +kernel)) c23
                  ·
                    exact check_sound hv b24 _ (rebox hR (by decide +kernel)) c24
            ·
              rcases box_cases 3 hR with hL | hR
              ·
                rcases box_cases 0 hL with hL | hR
                ·
                  rcases box_cases 6 hL with hL | hR
                  ·
                    exact check_sound hv b25 _ (rebox hL (by decide +kernel)) c25
                  ·
                    exact check_sound hv b26 _ (rebox hR (by decide +kernel)) c26
                ·
                  exact check_sound hv b27 _ (rebox hR (by decide +kernel)) c27
              ·
                exact check_sound hv b28 _ (rebox hR (by decide +kernel)) c28
          ·
            have hN := bounds_sound hv [⟨23,0,true,58805760⟩] hR (by decide +kernel)
            rcases box_cases 1 hN with hL | hR
            ·
              rcases box_cases 3 hL with hL | hR
              ·
                rcases box_cases 6 hL with hL | hR
                ·
                  rcases box_cases 5 hL with hL | hR
                  ·
                    exact check_sound hv b29 _ (rebox hL (by decide +kernel)) c29
                  ·
                    rcases box_cases 4 hR with hL | hR
                    ·
                      exact check_sound hv b30 _ (rebox hL (by decide +kernel)) c30
                    ·
                      exact check_sound hv b31 _ (rebox hR (by decide +kernel)) c31
                ·
                  rcases box_cases 5 hR with hL | hR
                  ·
                    rcases box_cases 4 hL with hL | hR
                    ·
                      exact check_sound hv b32 _ (rebox hL (by decide +kernel)) c32
                    ·
                      exact check_sound hv b33 _ (rebox hR (by decide +kernel)) c33
                  ·
                    rcases box_cases 4 hR with hL | hR
                    ·
                      exact check_sound hv b34 _ (rebox hL (by decide +kernel)) c34
                    ·
                      exact check_sound hv b35 _ (rebox hR (by decide +kernel)) c35
              ·
                rcases box_cases 6 hR with hL | hR
                ·
                  rcases box_cases 5 hL with hL | hR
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
                  rcases box_cases 5 hL with hL | hR
                  ·
                    exact check_sound hv b39 _ (rebox hL (by decide +kernel)) c39
                  ·
                    exact check_sound hv b40 _ (rebox hR (by decide +kernel)) c40
                ·
                  exact check_sound hv b41 _ (rebox hR (by decide +kernel)) c41
              ·
                exact check_sound hv b42 _ (rebox hR (by decide +kernel)) c42
        ·
          have hN := bounds_sound hv [⟨24,2,true,17578240⟩,⟨25,6,true,17578240⟩] hR (by decide +kernel)
          rcases box_cases 1 hN with hL | hR
          ·
            rcases box_cases 3 hL with hL | hR
            ·
              rcases box_cases 0 hL with hL | hR
              ·
                rcases box_cases 5 hL with hL | hR
                ·
                  exact check_sound hv b43 _ (rebox hL (by decide +kernel)) c43
                ·
                  rcases box_cases 2 hR with hL | hR
                  ·
                    exact check_sound hv b44 _ (rebox hL (by decide +kernel)) c44
                  ·
                    exact check_sound hv b45 _ (rebox hR (by decide +kernel)) c45
              ·
                exact check_sound hv b46 _ (rebox hR (by decide +kernel)) c46
            ·
              rcases box_cases 0 hR with hL | hR
              ·
                exact check_sound hv b47 _ (rebox hL (by decide +kernel)) c47
              ·
                exact check_sound hv b48 _ (rebox hR (by decide +kernel)) c48
          ·
            rcases box_cases 3 hR with hL | hR
            ·
              rcases box_cases 0 hL with hL | hR
              ·
                rcases box_cases 5 hL with hL | hR
                ·
                  rcases box_cases 2 hL with hL | hR
                  ·
                    rcases box_cases 4 hL with hL | hR
                    ·
                      exact check_sound hv b49 _ (rebox hL (by decide +kernel)) c49
                    ·
                      exact check_sound hv b50 _ (rebox hR (by decide +kernel)) c50
                  ·
                    exact check_sound hv b51 _ (rebox hR (by decide +kernel)) c51
                ·
                  exact check_sound hv b52 _ (rebox hR (by decide +kernel)) c52
              ·
                exact check_sound hv b53 _ (rebox hR (by decide +kernel)) c53
            ·
              exact check_sound hv b54 _ (rebox hR (by decide +kernel)) c54
      ·
        rcases box_cases 4 hR with hL | hR
        ·
          rcases box_cases 2 hL with hL | hR
          ·
            have hN := bounds_sound hv [⟨9,3,true,68368640⟩] hL (by decide +kernel)
            rcases box_cases 1 hN with hL | hR
            ·
              rcases box_cases 0 hL with hL | hR
              ·
                exact check_sound hv b55 _ (rebox hL (by decide +kernel)) c55
              ·
                exact check_sound hv b56 _ (rebox hR (by decide +kernel)) c56
            ·
              exact check_sound hv b57 _ (rebox hR (by decide +kernel)) c57
          ·
            exact check_sound hv b58 _ (rebox hR (by decide +kernel)) c58
        ·
          exact check_sound hv b59 _ (rebox hR (by decide +kernel)) c59
    ·
      have hN := bounds_sound hv [⟨0,3,true,55313920⟩,⟨15,3,true,36188160⟩] hR (by decide +kernel)
      rcases box_cases 4 hN with hL | hR
      ·
        rcases box_cases 2 hL with hL | hR
        ·
          exact check_sound hv b60 _ (rebox hL (by decide +kernel)) c60
        ·
          exact check_sound hv b61 _ (rebox hR (by decide +kernel)) c61
      ·
        exact check_sound hv b62 _ (rebox hR (by decide +kernel)) c62

end CellZeroHighCert

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 :=
  CellZeroHighCert.fromMass CellZeroHighCert.closeModel
