import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Adapted the rational certificate checker by @bigdegenenergy from PR #396623.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4404d864c65911bfd272b733014a32e7f69da60/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Changed the model, geometry, root and cycle bounds. The subdivisions,
-- selected inequalities and Farkas multipliers below are new for this branch.

/-! Cover the input region by axis splits and derived bounds. At each of the
136 leaves a nonnegative combination of linear inequalities contradicts
the enclosing box. The kernel checks all splits, bounds, and sums over ℚ. -/

open scoped BigOperators

namespace HighSecondCell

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
  | 2 => ⟨B ++ times (-1) K,0⟩
  | 3 => ⟨K,9/25⟩
  | 4 => ⟨times (-1) (A++K),-1/2⟩
  | 5 => ⟨A++times (-1) B,0⟩
  | 6 => ⟨times (-1) (A++B),-1/2⟩
  | 13 => ⟨S 4++times (-1) (S 0),0⟩
  | 14 => ⟨QN 0++B,1/2⟩
  | 15 => ⟨QN 2++B,1/2⟩
  | 16 => ⟨QN 4++B,1/2⟩
  | 17 => ⟨S 1++K++A++B,1⟩
  | 18 => ⟨S 3++K++A++B,1⟩
  | 19 => ⟨S 5++K++A++B,1⟩
  | 20 => ⟨S 6++K++A++B,1⟩
  | 21 => ⟨S 5++times (-1) (S 4),0⟩
  | 22 => ⟨S 6++times (-1) (S 0),0⟩
  | 23 => ⟨QN 1,69/200⟩
  | 24 => ⟨QN 3,69/200⟩
  | 25 => ⟨QN 5,69/200⟩
  | 26 => ⟨QN 6,69/200⟩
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
private abbrev primary (j : Fin 7) : Prop := j=0 ∨ j=2 ∨ j=4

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
  cycleLo : 11/100 ≤ ev EC v + (9/50)*(ev A v+ev B v)
  zLo : (2/25)*(ev A v+ev B v) ≤ ev Z v + 1/50
  cycleHi : ev EC v ≤ 11/250
  totalLo : 197/2000 ≤ ev TOT v
  totalHi : ev TOT v ≤ 1/9
  rootA : (1/50)*ev A v ≤ (1/2-ev B v)*ev Z v
  rootB : (1/50)*ev B v ≤ (1/2-ev A v)*ev Z v

  triA : ∀ j, j=0 ∨ 1/2 ≤ ev (A++T j) v →
    (1/50)*ev A v ≤ (1/2-ev (T j) v)*ev (ST L j) v
  triB : ∀ j, j=0 ∨ 1/2 ≤ ev (B++T j) v →
    (1/50)*ev B v ≤ (1/2-ev (T j) v)*ev (ST R j) v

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
  | elo | ehi | tlo | thi | zlo
  | root (root : Bool)

  | tri (j : Fin 7) (root : Bool)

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
  | .elo => ⟨times (-1) EC ++ times (-(9/50)) (A++B),-(11/100)⟩
  | .zlo => ⟨times (-1) Z ++ times (2/25) (A++B),1/50⟩
  | .ehi => ⟨EC,11/250⟩
  | .tlo => ⟨times (-1) TOT,-197/2000⟩
  | .thi => ⟨TOT,1/9⟩
  | .root root => if root then rootCutRow l u B A Z else rootCutRow l u A B Z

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
  | elo =>
    simp only [tagsRow,Holds,ev_cat,ev_times]
    linarith only [h.cycleLo]
  | zlo =>
    simp only [tagsRow,Holds,ev_cat,ev_times]
    linarith only [h.zLo]

  | ehi => exact h.cycleHi
  | tlo =>
    simp only [tagsRow,Holds,ev_times]
    linarith only [h.totalLo]
  | thi => exact h.totalHi
  | root root =>
    cases root
    · exact rootCut_sound hb _ _ _ hz h.rootA
    · exact rootCut_sound hb _ _ _ hz h.rootB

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

private def initial : Box := ⟨![0,0,0,0,0,0,0,97517568,101580800],![50790400,101580800,16252928,101580800,50790400,50790400,50790400,101580800,105644032]⟩

set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b z s L R
  dsimp only
  intro _aLo ab aHi _bHiWide hhalf hsum bHi s40 s0Hi s2Hi _extra sp ak bk kup top
    rLo rHi zlo za zb totalLo totalHi nn hsimp hmax hd hp hlin haZ hbZ tA tB cut
  have abLo := hhalf.le
  have aLo : 6/25 < a := by linarith only [hhalf,bHi]
  have bLo : 1/4 < b := by linarith only [hhalf,aHi]
  have hA : 0 ≤ a := by linarith only [aLo]
  have hB : 0 ≤ b := by linarith only [bLo]
  have zn : 0 ≤ z := by linarith only [zlo,abLo]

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
  have qBound (j : Fin 7) (hj : primary j) : s (j+1)+s (j-1)+b ≤ 1/2 := by
    have h := (mul_nonneg_iff_of_pos_left (sp j)).mp ((nn j).1.trans (hlin j hj).1)
    linarith only [h]
  have degBound (j : Fin 7) : s (j+1)+s (j-1) ≤ 69/200 := by
    apply le_of_mul_le_mul_left _ (sp j)
    linarith only [hd j,(nn j).1,(nn j).2]
  have mid : s 3+s 1+b ≤ 1/2 := qBound 2 (by decide)
  have s1Hi : s 1 ≤ 1/4 := by linarith only [mid,bLo,sp 3]
  have s3Hi : s 3 ≤ 1/4 := by linarith only [mid,bLo,sp 1]
  have s4Hi := s40.trans s0Hi
  have s5Hi := top5.trans s4Hi
  have s6Hi := top6.trans s0Hi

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
  have el (j : Fin 7) : ev (HighSecondCell.L j) v = L j := by simpa only [HighSecondCell.L,ev_V] using vl j
  have er (j : Fin 7) : ev (HighSecondCell.R j) v = R j := by simpa only [HighSecondCell.R,ev_V] using vr j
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
  have ePL (j : Fin 7) : ev (ST HighSecondCell.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST HighSecondCell.R j) v = R j+R (j+2)+R (j+4) := by
    simp only [ST,ev_cat,er]
  have eqN (j : Fin 7) : ev (QN j) v = s (j+1)+s (j-1) := by simp only [QN,ev_cat,es]
  have hgeo (i : Nat) : Holds (geom i) v := by
    by_cases hi : i<27
    · interval_cases i
      · simp only [geom,Holds,em]; norm_num
      · simp only [geom,Holds,ev_times,em]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,eb,ek]; linarith only [bk]
      · simp only [geom,Holds,ek]; exact kup.le
      · simp only [geom,Holds,ev_cat,ev_times,ea,ek]; linarith only [ak]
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
      · simp only [geom,Holds,ev_cat,ev_times,es]; linarith only [s40]
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 0 (by decide)
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 2 (by decide)
      · simpa only [geom,Holds,ev_cat,eqN,eb] using qBound 4 (by decide)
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
      · simpa only [geom,Holds,ev_cat,eqN] using degBound 1
      · simpa only [geom,Holds,ev_cat,eqN] using degBound 3
      · simpa only [geom,Holds,ev_cat,eqN] using degBound 5
      · simpa only [geom,Holds,ev_cat,eqN] using degBound 6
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
      rootCap := ?_, deg := ?_, rootDeg := ?_, zLo := ?_, cycleLo := ?_, cycleHi := ?_
      totalLo := ?_, totalHi := ?_, rootA := ?_, rootB := ?_
      triA := ?_, triB := ?_, capZ := ?_, capLA := ?_, capRB := ?_, wcut := ?_ }
    · intro j; simp only [vc,vs]
    · intro j
      simp only [el,es,ev_times,ev_cat,eqN,eb]
      rw [show 1/2 + (-1)*(s (j+1)+s (j-1)+b) = 1/2-b-(s (j+1)+s (j-1)) by ring, add_comm (s (j+1)) (s (j-1))]
      exact (hmax j).1
    · intro j
      simp only [er,es,ev_times,ev_cat,eqN,ea]
      rw [show 1/2 + (-1)*(s (j+1)+s (j-1)+a) = 1/2-a-(s (j+1)+s (j-1)) by ring, add_comm (s (j+1)) (s (j-1))]
      exact (hmax j).2
    · intro j hj; simp only [el,es,ev_times,ev_cat,eqN,eb]; nlinarith only [(hlin j hj).1]
    · intro j hj; simp only [er,es,ev_times,ev_cat,eqN,ea]; nlinarith only [(hlin j hj).2]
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
    · simp only [eC,ea,eb]; linarith only [rLo]
    · simp only [ez,ea,eb]; linarith only [zlo]
    · simpa only [eC] using rHi.le
    · simpa only [eT] using totalLo.le
    · simpa only [eT] using totalHi
    · simp only [ea,eb,ez]; nlinarith only [haZ]
    · simp only [ea,eb,ez]; nlinarith only [hbZ]

    · intro j h
      simp only [ev_cat,ea,et] at h
      simp only [ea,et,ePL]
      rcases h with rfl | h
      · exact (tA 0 ak).le
      · exact (tA j h).le
    · intro j h
      simp only [ev_cat,eb,et] at h
      simp only [eb,et,ePR]
      rcases h with rfl | h
      · exact (tB 0 (by linarith only [ab,ak])).le
      · exact (tB j h).le

    · rw [vz,va,vb]
      have h := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => (nn j).1)
      linarith only [za,h]
    · intro j; simpa only [vl,va,vs] using (hsimp j).1
    · intro j; simpa only [vr,vb,vs] using (hsimp j).2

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
      linarith only [cut u z' w ⟨hu0,hu1⟩ ⟨hz0,hz1⟩ hw]
  apply closeModel hv
  intro i
  fin_cases i
  · change (initial.l 0:ℚ)/denom ≤ s 0 ∧ s 0 ≤ (initial.u 0:ℚ)/denom
    rw [show (initial.l 0:ℚ)/denom = 0 by decide +kernel, show (initial.u 0:ℚ)/denom = 1/8 by decide +kernel]
    exact ⟨(sp 0).le,s0Hi⟩
  · change (initial.l 1:ℚ)/denom ≤ s 1 ∧ s 1 ≤ (initial.u 1:ℚ)/denom
    rw [show (initial.l 1:ℚ)/denom = 0 by decide +kernel, show (initial.u 1:ℚ)/denom = 1/4 by decide +kernel]
    exact ⟨(sp 1).le,s1Hi⟩
  · change (initial.l 2:ℚ)/denom ≤ s 2 ∧ s 2 ≤ (initial.u 2:ℚ)/denom
    rw [show (initial.l 2:ℚ)/denom = 0 by decide +kernel, show (initial.u 2:ℚ)/denom = 1/25 by decide +kernel]
    exact ⟨(sp 2).le,s2Hi⟩
  · change (initial.l 3:ℚ)/denom ≤ s 3 ∧ s 3 ≤ (initial.u 3:ℚ)/denom
    rw [show (initial.l 3:ℚ)/denom = 0 by decide +kernel, show (initial.u 3:ℚ)/denom = 1/4 by decide +kernel]
    exact ⟨(sp 3).le,s3Hi⟩
  · change (initial.l 4:ℚ)/denom ≤ s 4 ∧ s 4 ≤ (initial.u 4:ℚ)/denom
    rw [show (initial.l 4:ℚ)/denom = 0 by decide +kernel, show (initial.u 4:ℚ)/denom = 1/8 by decide +kernel]
    exact ⟨(sp 4).le,s4Hi⟩
  · change (initial.l 5:ℚ)/denom ≤ s 5 ∧ s 5 ≤ (initial.u 5:ℚ)/denom
    rw [show (initial.l 5:ℚ)/denom = 0 by decide +kernel, show (initial.u 5:ℚ)/denom = 1/8 by decide +kernel]
    exact ⟨(sp 5).le,s5Hi⟩
  · change (initial.l 6:ℚ)/denom ≤ s 6 ∧ s 6 ≤ (initial.u 6:ℚ)/denom
    rw [show (initial.l 6:ℚ)/denom = 0 by decide +kernel, show (initial.u 6:ℚ)/denom = 1/8 by decide +kernel]
    exact ⟨(sp 6).le,s6Hi⟩
  · change (initial.l 7:ℚ)/denom ≤ a ∧ a ≤ (initial.u 7:ℚ)/denom
    rw [show (initial.l 7:ℚ)/denom = 6/25 by decide +kernel, show (initial.u 7:ℚ)/denom = 1/4 by decide +kernel]
    exact ⟨aLo.le,aHi⟩
  · change (initial.l 8:ℚ)/denom ≤ b ∧ b ≤ (initial.u 8:ℚ)/denom
    rw [show (initial.l 8:ℚ)/denom = 1/4 by decide +kernel, show (initial.u 8:ℚ)/denom = 13/50 by decide +kernel]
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

    | 14 => .maxCap (j (a / 2)) (bit a)

    | 17 => .zlo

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
private def b0 : Box := ⟨![34537472,0,0,0,34537472,0,0,97517568,101580800],![50790400,67043328,16252928,16760832,50790400,25395200,25395200,101580800,105644032]⟩
private def d0 : Tree := packed [0x10396b2c208ca81c408ccd0c445e6c001b5c0c02f13a0c0800a06c580801441,0x1e89abaab03bff0a208ccd094068cc608c6e6c405cfd5c407aef4c408c283c4,0x193d509fe829be3a51eedf8dba505ceb0a3a50688a3cec2db1d889ac2ab059d,0x18dcd828b0ee5e1c18da502e9b0a5a50ec182fadcdb01a3c580bcab05e5a3ed,0x1800d158399fdd503b6d39a8c8101eba3afa29b0191d28aea9b0486b9829343,0x1dae0a605d880841ee58006b38058c0c02803f080802814ac8080244214ac80,0x194e5c205d884c421c7ca0591e3c405a692c4028b91c403ccf18412dae0e612,0x1a8a3d54cb1d0839533878ff2db49d2a3b1b504cba0a205d8809405d886c404,0x1c05be0c023068780800f14ac808001ea4109d981cdcdd53186cdccdb0a80c2,0x1c405c88284029cb1c403bcd18413d1d0e613d1d0a601c2a0c40496e0841096,0x19acdd509efa3ed93d503fe90a205d9809405d986c405d984c405d983c41182,0x1d08411c6c011a58002c3805780c029018bc08001b819f5808001b74209bee3,0x1d4c445f1ce049ff3c4018a838405ca82c405efd18412ddd0e612ddd0a605ef,0x193d5019bb280e3956dc6a0d2db048690a205efd09405efd6c40383d5c205ef,0x108d3e39acdd501aab0b3e59569c5daccdb0992e3ed]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![34537472,0,0,0,34537472,25395200,0,97517568,101580800],![50790400,67043328,16252928,16760832,50790400,50790400,25395200,101580800,105644032]⟩
private def d1 : Tree := packed [0x19780801414ac808001d103f080802814ac8080244414ac80800d0ffe80800a,0x1c406d590e614f5e0a604b4a0c401f2f0840c95c006b4c001918073b0c02c02,0x1f0a2079b8094079b86c4079b84c4079b83c402af92c456a3c61dd2c605d291,0x1d30bf7c2a8a3d512e2b4e3ad01f482b6eadb30ec908ad307e3c080dcdb05ab,0x10b14ac808001ea4102bec1cdcdd502e1a1daddad07e3c4f48da502e3c9d9bc,0x1ce1283c606bdb1c409dea0e6149f90a606bdb0c41cb18067f0c02b03f08080,0x1f9b09406f9b6c475858206f9b4c40bb1ce03fef3c402f1a3840281a2c42a80,0x1cdccdb03efc4ececdb0bb2c2a8a3d51582a8a3b501e787a3badb04f7f0a206,0x1c00188d0c02807ff80800a04aac1cdcdd514a1cdcdb50889a4f48da504b0c1,0x1d4840799d3c403a3a2c40498c1c405d880e61490b0a60799d0c407c5c004d4,0x1a783b3a503c48eb0a2d304cfc0a20799d0940799d6c401abd5c406d384c446,0x10181c39acdd50682c3a78dad04fec6c18da50baaa9b0a4d30adac3ed93d575,0x104e1f1c47ad18413e4e0e613d3b0a605bb90c40ff5c072a0c030068780800f,0x1b0a2d303ebb0a205ddb09405cd96c402f7a58205ddb4c405a8a3c405da82c4,0x1b3c4d5078eb0a4d308eba3ed93d56aa3ed93b50286a0d2d523ed80c2d50293,0x1afd092c925c082a308bea39acdd50283a78dad0586c18da537e5daccd54fcb,0x1c47ff0c026098ac0800f0bfec0800a47e98a85a94090debd8114ce8394c96a,0x18402fdb4c404ed948407eac3c43fb2c404f0b1c402f5b0e60f94c0a607eac0,0x1b0f0a2d306fda686ada50499c6cdd3a504e790a207eac09407eac6c403ded5,0x1e0c471f0c02805d6e3a78dad0e8bcbf0a4d3089883ed93d51dc3f9d3ad07bd,0x1f584028a94c4059de48407a7e3c44dd2c207a7e1c403fac0e614c8f0a607a7,0x10ca9e4dfbda54be5add3a504d1e0a207a7e0944696c406e1d68402bb8601e0,0x10f07cab3f3d4d902afb3d8a4d302b993d9cccb0b8de3ed93d503c1e0dd92db,0x1028583840182c207a7c1c404a180e6169190a607a7c0c46fd0c025098ac080,0x1d3b0a207a7c094018be6c4069be68401aac584039694c40491a48405a2c3c4,0x1b08475a0c0260c97a0adccdb0bfa83ed93d502b9e18ec2db0ca8c4aaada504,0x184c40584f48407b3f3c41e92c207b3f1c403f1d0e6149ae0a604deb0c402d5,0x1e383bda50284a3dab3a504c9a0a207b3f0946c96c406c7e68401f9b58402af,0x114ac8080244314ac80800d0cb081cdccdb0af4e3ed93d502f482a8a2db0caa,0x1a0e61492e0a606c3e0840582c020f28049f0c02a14ac808001d103f0808028,0x186847385c201deb58206c3e4c403cb83c40581d2c402cad1c402b781840ed5,0x184cf80a3b502a6859bbccb02a0e6f0ccc304f2a0a206c3e09404dbe6c401e8,0x114ac808001ea41079cc1cdcdd504c1ea80a5b50b8de2a8a3d52bc2a8a3b501,0x1e0a6069e90840886c007d2c024828047e0c0261c8c808001b74103f080800b,0x194069e96c403bfd582069e94c404bea38404bea2c404bea1c410fc80e613f8,0x1d50af0c2a8a3d573e0e3b3bd02d0c6f0ccc302cc8080ddbd04e5d0a2069e90,0x1158ba0a6069be08414b6c00193800db28051d0c02a129580800e08cb81cdcd,0x1069be6c4029ea582069be4c403e8838405f6b2c40df1c405e8c1840fecd0e6,0x193d554e1b9d3b528e9b0a3b503b8a59bbccb37c6f0ccc3048f80a2069be094,0x1d6c002e5c05be0c02806c9839acdd501ebc0dacdb501fea4b0a5b50aab83ed,0x1a0e48404d3838405c3b2c433e28405f79184119bf0e6159ab0a605f7908408,0x1c6c2ceaccb0a83a792cb03d580a205f7909404dd86c4019a968403d6b4c402,0x102ae839acdd502c8a39acdb509c0a3ed93d5058e8693bcd502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![34537472,0,0,16760832,34537472,0,0,97517568,101580800],![50790400,67043328,16252928,33521664,50790400,25141248,25395200,101580800,105644032]⟩
private def d2 : Tree := packed [0x1806c80c02803f080802802c5c0801414ac8080244314ac80800d0ffe80800a,0x18bc3c4058cb2c44083c60992c60584d1c40ed6c0e61488d0a605c2b0c40591,0x1b6eadb14cc908ad301cdc080dcdb04f290a2068bc094068bc6c4068bc4c406,0x19e81cdcdd5028881c7adad01cdc4e0dda5028889d9bcd30b87e2a8a3d530e2,0x197e0c426c007a1807de0c02702c5c080144103f080800b14ac808001ea4107,0x1e0940797e6c40797e4c40797e3c4049dd2c4049dd1c405e290e615e0e0a607,0x1cdccdb05c0a39accd30cbbe2a8a3d53ac2a283ad37c2a8a2db058480a20797,0x191d0c402f6c066d0c02a01f3e1cdcdd505b9c1c7adad05c3a394ada505bce1,0x10181e38402af92c4038be2840693c64082c60583f1c414e8a0e612f090a605,0x19790fcdad3048b90a205d7f09405d7f6c405d7f4c40287c61af6c604b9a3c4,0x1800d09c9c39acdd51184d9cdad118ec68cd308d4c3ed93d5019787909bad01,0x1f0840595800282c003f28021805ea0c02503f080802814ac8080244214ac80,0x1f4c404d8a3c470d38402efa2c402d9d28405c8f184139a90e6139a90a605c8,0x1808001ea4109f8e1cdcdd50aabe2a8a3d504c9c0a205c8f09405c8f6c405c8,0x105c8b08405c6c011f5801093804ff0c0261c8c808001b74103f080800b14ac,0x105c8b4c41483c405b4b38401e8b2c403e0928405c8b1841398d0e61398d0a6,0x1f881cdcdd50aab82a8a3d504c990a205c8b09405c8b6c403b5f5c20193a582,0x18402d1c405c1918414bdc0e614bdc0a605c3f0840ef6c004a38057f0c02409,0x193d503efb0a205c3f09405c3f6c40ae5c20ad58205c3f4c405c3f38405c3f2,0x1099be39acdd509cae3ed]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![34537472,0,0,16760832,34537472,25141248,0,97517568,101580800],![50790400,33521664,16252928,33521664,50790400,50282496,25395200,101580800,105644032]⟩
private def d3 : Tree := packed [0x1b4c013a3806be0c02d148d808001ad03f080802814ac8080244314ac80800d,0x1e78605d2a384018082c404f0928405f3f1c41288e0e6128190a604ebf0c424,0x192d507c080dcdb04d4e0a205f3f09405f3f6c47ea5c20298e58205f3f4c403,0x193c682c908de81cdcdd501f6ed9a94d509b7e2a8a3d543829be3b50193cee7,0x1ad4103f080800b14ac808001ea41019483d6cda9358f80cd8150c3d6d3a943,0x1c412cd80e612cd80a605b2c0c40df6c01dc4c007e38058b0c02b148d808001,0x1d09405d4d6c403fb958205d4d4c41dc1ce05b7938405b6f2c42290ce05b2c1,0x1cd9a94d509efe2a8a3d544b1a3cbad5caee792d522a080dddd04dd80a205d4,0x1b0c41ff4c06e80c028068780800f098de1cdcdd522aeecfdad22b3d9cda567,0x1c40390d58205d594c405d5938405d592c405d591c413e7e0e613d3f0a60588,0x1839acdd57c8bb3c4d508f9c3ed93d57fcd80c2d503eff0a205d5909405cbd6,0x1fec0800c2984abcda917e8d695a92b90da8d8141e4f8c3a9118aa393a908d2,0x1c40682a0e613df90a6079790c40ab4c07db0c027098ac0800f07ff80800a0b,0x107979094079796c401aab5840596c4c40280d484079793840691f2c40287c1,0x1879da50b8ec1c8a4d30abba3ed93d50185c8c283a503d9c6c8a2d304c3a0a2,0x1e4b2c40782a0c401a5e0c02603ffc0800a019ea39acdd50a9fa4ededad36a8,0x1088da0940fbd86088da6841ebb8607fdf58404bdc4c403cfe484088da3c406,0x1c5b8a3ad0ad8e488a2d305c1c7f0fad3029688d493a11ee080dddd04d2b0a2,0x190c40190c0c02511fde0800e0ca1c4ededad0fdef3da84d159e6bbeccb0b87,0x184b0940984b68403d9c5842ee4c408d5d4840984b3c41aa2c60183c1c408ea,0x1b0a4d304b7e387f3ad0bd0e691d3a51186eeb0a2d34bcdf8cad305d9a0a209,0x1018780c02314fdb0800e0bca82b0fdad029fc5caada505d5e1c18cd30cb389,0x1eb909408eb968402dae58408eb948408eb93840396a2c4019fa18208eb90c4,0x1e3ad0bd68eb0a2d30af9a0f5bcd308b1e780f3a505c0c1d7d2d304fad0a208,0x101aa0afed08001a904e0b08001a6440da3c3cf8dad06a289b0a4d306f1c49f,0x1d38407e1c2c404edd182088bd08404c4c045f0c024159cb08001ea159cb080,0x1a51097a0e2b2d30cc7b3a490d30595b0a2088bd094088bd68404d5c48401ea,0x1a485bdad028492acf4d11aa3dbfccb028192aadc930cf9a4d7b3ad4fc6d2d3,0x1a1b18414baf0e614baf0a605c390c45c80c02111fde0800e098ac0800f0cf9,0x1f0a205c3909405c396c405c394c404fec384049b82c401a8828404a1e1c401,0x1c0a604bf90c402cc80840af4c067d0c029099ac39acdd509c9c3ed93d503ee,0x19094078b96c44ed5c2078b948406a3c38401d2d2c403f2a1c40ad0f0e615c3,0x1bcd5089c8af8a4d30686e492d502c6a1d7d2d303ebc080dddd04def0a2078b,0x10bfec0800a02c6a0e3b3dd0981e3ed93d508b7a686ada508f29ead8106e69d,0x101f1a3c405abc38429e2c40791d1c405fb80e615ea80a6079ce0c467d0c026,0x1c4dfbda516a080dddd04d4c0a2079ce094079ce68474958434d4c406e89484,0x1c6c05fb0c02466e39acdd50b91b3d8a4d30bd4a3ed93d502d4e0dd92db0b9d,0x185840783e4840783e38401cdd2c40783e1c4079380e6179780a60783e08402,0x1d55dc2a8a2db01bfe397bdd50a99a383bda504c1b0a20783e0940783e68412,0x1019cc08476c0c0250ffe80800e13fdc08001ad410a8ec1cdccdb0ca3e3ed93,0x1a4f4c401e5c484068fc384078ac2c401d0e1c40685a0e616ffb0a605ee80c4,0x183ed93d50ae6e1e3bcd36582c0d2d304b6e0a2078ac094078ac6c43fa5c405,0x18c80e615a3b0a6079dd0c40fa4c079b0c02573a39acdd50af3a39acdad0ca3,0x1a6c4039bb68401bea5840192b4c4068b9484079dd384079dd2c4018dc1c404,0x1ededad0bbee3ed93d50c90a087bcd302f8c0ee82d304c7e0a2079dd0940482,0x10ca0a4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![34537472,33521664,0,16760832,34537472,25141248,0,97517568,101580800],![50790400,67043328,16252928,33521664,50790400,50282496,25395200,101580800,105644032]⟩
private def d4 : Tree := packed [0x1a2c037f2802ed0c024148d808001ad03f080802814ac8080244314ac80800d,0x194c405c3938405c3928401b691c4048d81841386b0e61386b0a605c3908407,0x1cdcdd50aa1a2a8a3d504c4e0a205c3909405c396c4018b85c203b9e58205c3,0x18405d6c00cf4c00de38062804cb0c025068780800f14ac808001ea4109eec1,0x1019884c404bf948405d7a38405d7a28405d7a18413cbe0e613cbe0a605d7a0,0x101b74109bc839acdd509eca3ed93d503fd80a205d7a09405d7a6c403fd8582,0x18405afd18412f3a0e614dff0a60690e0840496c006e1804ea0c02b19f58080,0x180dddd02a190a20690e0940690e68445c241a5820690e4840690e38405afd2,0x19ec5afbcd501a6a3bfbcd307bec3bac3d507c3a793a502ede5fac2d501a5a0,0x11d80e3b3dd04a482e2add501a582ceada5048bb29ead8103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![34537472,0,0,33521664,34537472,0,0,97517568,101580800],![50790400,67043328,16252928,67043328,50790400,50790400,25395200,101580800,105644032]⟩
private def d5 : Tree := packed [0x18080244214ac80800d0ffe80800a07ff80800e17fd80800c0ffe808001ad41,0x1c402e29184138ad0e6138ad0a605c4b0c40794c06de0c02103f080802814ac,0x1c2a8a3d504c5e0a205c4b09405c4b6c405c4b4c405c4b3c405c4b2c402e291,0x1e4e0a606d8f0c471f0c02707ff80800a14ac808001ea4109f0e1cdcdd50aa3,0x1c41bd3c406f3a38404e392c402abe2840ec3c627b2c60291b1c407aee0e615,0x140898bfcd30caac3ed93d5718df8cad304cff0a2078ef094078ef6c4078ef4,0x104e4c005d38004928051b0c02501f3839acdd509fae39acdad09bb81c18cd3,0x1d9d4c405d9d38405d9d28405d9d18413d3e0e613d3e0a601eea0c403ebb084,0x1839acdd509f0c3ed93d503fed0a205d9d09405d9d6c401eea5c201e9c58205,0x10ad38011b2c022d28044d0c02703f080802814ac8080244214ac80800d09c0,0x102ef83c402d9c38439829c058fc284058fc184139980e6139980a605c8c084,0x1a3d501988f80a3d504d1b0a205c8c09405c8c6c403eee5c262c58205c8c4c4,0x18403e6c001e2c011c2804cf0c02814ac808001ea410a8a81cdcdd50991e2a8,0x1a4c405dca38404858668b48604f3f28404f3f18413dcf0e613dcf0a605dca0,0x19f83ed93d5048eb0a205dca09404dab6c40181f68402a485c201eaa58205dc,0x1802814ac8080244414ac80800d0ffe80800a09e5c39acdd501d0e0e3b3dd08,0x190c401eee08420c4c00a938055a0c02a0c8e808001ad148d808001a903f080,0x18ab3c402e7b38405f1e2843590ce19e2c60586f1c411ada0e61297a0a603b4,0x1c3f9d3ad01d58ee792d504e1f0a205f1e09405f1e6c403a6a58205f1e4c403,0x1ac808001ea4108fdc1cdcdd501c2a3a78dad01db89d9bcd309b2c2a8a3d57d,0x1b6c002e4c015b18067e0c0280c8e808001ad148d808001a94203f080800b14,0x1e894c406e8938406e892c436f2c602d4f1c409c380e614e3e0a606b1a0c401,0x1f9d3ad0194aee792d5088da1e3bcd304f890a206e8909406e896c47fc58206,0x1018780841a84c05a90c029049aa1cdcdd5088783a78dad0bb582a8a3d51fc3,0x18405d9f38405d9f28437b0ce05a691c418b18413c280e613c280a6049bc0c4,0x1a783b3ad7b9280c2d503f680a205d9f09405d9f6c40391858204f2b4c467c4,0x1244514ac80800d08cdc39acdd55186c18dad018790b3c4d50988a3ed93d554,0x13db0c0260c8e808001ad148d808001a903f08080281cab8080018114ac8080,0x1c3c28405c3c1841387c0e61387c0a605c3c0840e94c00db38014d2c029a280,0x1c580a205c3c09405c3c6c40193b5c203b1d58205c3c4c40599f3c429d38405,0x18003a2c006b28050a0c02914ac808001ea4109efa1cdcdd50aa1e2a8a3d504,0x1d48604e2f28404e2f18413d3d0e613d3d0a601b6b0c404a3908403d4c008a3,0x1d3bcd50484e0a205d9c09401b6b6c404a3968405d9c48405d9c38404d58676,0x18001ad18bb808002914201e0c39acdd501eda0e3b3dd07e5a3ed93d50889c3,0x1ad1c8c808001a903f080802814ac8080244414ac80800d0c9dc0800a07ff80,0x104a7e1c41192b0e611c2b0a6059be0c401c0842894c061a0c028048f808001,0x1a206879094068796c40384a582068794c4068793c4068792842db3c63cd2c6,0x183a78dad0295c6c58cd309b9e2a8a3d501d2e3f9d3ad01f9e9dadad304ebd0,0x1e61380a0a605bbd0c41cf4c05d80c02814ac808001ea4108ed81cdcdd501ec,0x1858205d2b4c415d48405e8838405e8828426d0ce03d881c401fcf1841380a0,0x193d53b8783b3ad54f2a3b0d751d38188d70480e0a205e8809405e886c403c7,0x18c808001a914ac8080244403f080800b0997c39acdd538e6c18dad09c6c3ed,0x120b6c024b4c001e3800592c00a928058d0c027048f808001ad14ac80802c1c,0x1c405c4e38405c4e2842ab1c4059aa184138bf0e6138bf0a6059aa0c42ab084,0x109f1c1cdcdd50aa482a8a3d504c680a205c4e09405c4e6c404c6858205c4e4,0x112e3f0a602f4d0c402f4d0840db6c020d4c00592c002928008b1805d90c028,0x105e9a6c4048b858205e9a4c405e9a3840b858605de928405de918412e3f0e6,0x109c3a39acdd50a8fa3ed93d5168080dddd048b80a205e9a094]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![34537472,0,0,0,34537472,0,25395200,97517568,101580800],![50790400,20824064,16252928,33521664,50790400,25395200,50790400,101580800,105644032]⟩
private def d6 : Tree := packed [0x17db0c02802b680801841068780800e03f080802814ac8080244214ac80800d,0x1c6078df3c405f6a2c40290d1c409ccf0e611d1f0a60793c0c40af480199180,0x1a503f1d3b0a3a50295c6a0d2d3058ec0a20793c0940793c6c40793c4c405d6,0x1cdcdd508deaeb0a5a502bac2c0ccdb05cd85daccd309f0a2a8a3d517e9b2eb,0x1e615c3b0a607b890c409c1800180c0c02702b680801841129580800f04b6e1,0x107b8909407b896c40198c5c407b894c407b893c405cab2c401eeb1c402c0a0,0x1b4a39accd30cbe82a8a3d56be2a8a3ad5ce0e3b2db02fee080dcdb0585f0a2,0x1c02901aac080184104fbc0800a01a1cdcdd50aa881cdcdad0382a4e7cda50a,0x1c784c42781ce079ff3c4079af2c402af80e614c090a607c780c410918078f0,0x15c90fceba55c819b82db0587b0a207c7809405b1e6c40295968401ce858407,0x1a4ecfdad06aec69da560badcdb0dd883d48cd30bf282a8a3d501cde2a8a3ad,0x104f5c1c412aed0e614adf0a604f5c0840d81805ba0c02d0b90e1cdcdad02af,0x10386d0a206c5f09402b3f6c40491f6842dd5c206c5f4c404f5c3c404f5c2c4,0x1d501e6878ff39501bad1d0839501a4af80a2d701fcad83bd8103eab29eacc1,0x1cdcd9502a8cfdca5950199ec99bcdb019eca80a4d707b4c2a8a3d536ef80a3,0x1918063d0c02e03f080800b14ac808001ea4105fbc1cdcdd54fa4ecfdad5ce6,0x1c405ccf2c42b80ce2c93c604c2c1c410c490e612ebe0a60590e0c419b58008,0x136efd0cd8104e5d0a2068a8094068a86c402f195c2068a84c40cd1ce05cce3,0x1e5daccd309f482a8a3d5018cc7a3cbad16eee7b39510e0e3b2df5ec2a8a2d7,0x190c02e068780800e0882a1cdcdd502c884ecfdad69d9cda501d9a1cdccd763,0x105b1e3c405b9a2c405b9a1c413dbf0e613d7e0a605b1e0c40df6c011b48072,0x1b2df0fe3ed92d76080dddd0480d0a205e4a09405e4a6c4038385c205d4e4c4,0x108cce39acdd501908bb3e595098183ed93d515a6a0d3951d8d80e39555a0e3,0x10c06ae98858926c4b3dccb44c982e4cb24b1b2ecc165859883a10aa7f3f2c3,0x1a1c40191a0e605f2f0a60891a0c41ba6c0019cb0c025098ac0800e07ff8080,0x148f19691ad04fcf0a20891a0940891a6c406c5b5840891a4840891a3c4058e,0x1a50cc2a48dccdb0397e3ed93d50d8ae6c8a3a5069ce4dbe2db04a5c7e692d3,0x180f1c40885f0c409d6c001ade0c0240cdbc0801e4103ffc0800c0f95e1c8a5,0x1e692d304f6d0a20885f0941ded860885f6c40885f5840885f4840885f3c406,0x1ada6f58d0fa493daa5850cb2e48dccdb108be488a3a50aa484dbe2db03a2c7,0x1c402f0a1c403cbb0e612d490a607bf80c422b6c00186d0c02948e3d4fda95a,0x1a207bf809407bf86c402baa58405c9c4c401f5c48419d6c607a5b3c403f0a2,0x149cdf8dba504ab8eb0a3a53284dbe2db05d5a6bbbcd301a4c780f2d304d1b0,0x1b0c028098ac0800e0bfec0800c0d8689b0a5a506eba48dccdb0a89c3ed93d5,0x102d7f48407acc384058fa2c42eb1c40a96f0e612a9d0a607acc0c429f6c077,0x1cdd2d303dae080dddd04e780a207acc09406e5d6c446f68445f5c404d4d4c4,0x199cbf0a5a56080e3b3dd0992e3ed93d504e6d0f0a3a508bae686acd3029fa6,0x107a0e384079592c40891c40598c0e615ddf0a607a0e0c41af6c074b0c02709,0x180dddd04d590a207a0e09404dba6c402c5c6840191f58403e9b4c403b7b484,0x130839acdd50bcdf3d8a5a50bd6c3ed93d502e3a0dd93ad0bdae4dfbcd317a0,0x1c401818204a0c0e6168ec0a606d0d0c45680841796c07390c026098ac0800e,0x107a6d09404c4c6c402e2868401aab58402bab4c404eca48407a6d38407a6d2,0x1d0c0260c95e0adcdad0bf8c3ed93d502b9a18ec3ad0ca784aaacd304d2f0a2,0x1068d948407b2d38407b2d2c412b18203f8f0e614c080a607b2d0c40c86c075,0x1d301ee83dab2d304c9e0a207b2d09402dfd6c404d3968401eea58401a5c4c4,0x10caca1cdcdad0b8983ed93d502dde2a8a3ad0ca8e383bc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![34537472,0,0,33521664,34537472,0,25395200,97517568,101580800],![50790400,20824064,16252928,67043328,50790400,25395200,50790400,101580800,105644032]⟩
private def d7 : Tree := packed [0x184c012e3805ca0c0271c8c808001a903f080802814ac8080244314ac80800d,0x1e4c405e1e3840184e2c404dd828405e1e1c4129790e612b690a604d5a0842e,0x1ccd709f7c2a8a3d562e2a8a2d704de80a205e1e09405e1e6c403f3b5c205e1,0x103f080800b14ac808001ea417de08095a96be08093a909b381cdcdd572c1cd,0x113e2c0a604dbb0840fd4c009e3800882c01682804bb0c0291c8c808001a941,0x1c402e085c27ce582068ba4c4068ba3840484f2c456c28404dbb1c411b7a0e6,0x1a8a3d55b80e3b2df0288c6f0cda102858080dcdf04df90a2068ba094068ba6,0x18427b4c008a38006cad0c02a04fbc0800a129580800f08ef81cdcdd50ae0e2,0x1e3840abee2c42d9dd28437dcc1c401a3b0d0e601cfbbf0a618f390c40be990,0x1cee7b493a12a9fa0a23fb4a0943fb4a6c415bfb5c23081e4c40fb2c4842f92,0x126cbe4b0a4d7658283ed93d50ee4a9b0a2d71e93859bbda906de86f0cda104,0x1e614abd0a605bf80840284c01d83800bd2c017a28032e0c02644e5a39acdd5,0x102bc968403ec85c202a0a4c4039ee48405bf838405bf828405bf818414abd0,0x1beb0845ae0c0280993c39acdd509c2a3ed93d503ec80a205bf80940382f6c4,0x1a0c48405ee838405ee828404b2f1c401bb918411cad0e61585c0a621a0c404,0x1bd9508e3a793a903cce0a205ee809404d6d6c40197b6841da58403cdd4c402,0x101fda39acdd5029ce39accd709a4c3ed93d5029ba2ceada905ddc693]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![34537472,0,0,0,34537472,25395200,25395200,97517568,101580800],![50790400,10412032,16252928,41648128,50790400,38092800,50790400,101580800,105644032]⟩
private def d8 : Tree := packed [0x1a607b8f0c4018fd0c02603f080802814ac8080244214ac80800d09f780800c,0x1c606d186c449e68403f2d58407deb4c407deb3c407deb2c401c3e0e60bb6b0,0x1a8a3ad02b8a4e793ad0187a8f3c3a905ab84a4e2d304d7f0a207deb09443dc,0x180800f14ac808001ea410e8ce1cdcdad0db8e3d48cd307d7a2a8a3d5049cc2,0x1c4028ab58404bac4c404d6f4840991b3c474f2c40991b0c40196f0c0231295,0x1a3ad0d90e5b283a50d90e0abe2db03a1e3b692d3059eb0a20991b0940991b6,0x17bb0c0261598c0800f0ea381cdcdad0dd1a2e18cd303edf198a4d303ffe2a8,0x10980868426a5840980848407ea83c40196938403b9a2c204cea1c404d780c4,0x107b6e2d3b2d70dcde4a3bda52ee4a3bda107bc84f493a104f0a0a209808094,0x14101aba1cdcdad0f85e0e78cdb019ba1faccd707b8a2a8a3ad09ed81c692db,0x1e4e38407acc2c203e7e1c403e7e0c420d6c016b18050c0c0241598c0800190,0x193a508d9c3d493a101a0c080dcdf04ecc0a208e4e09408e4e68408e4e48408,0x18080090efda2878cdb08d9c0e3b2df07aba2dff2db0ee282fccda506d7a3d4,0x12814ac80802414ac8080019d14ac80802c14ac808001f303f08080284914ac,0x108d2d1c437b0c478a0c02c30b880803530b88080560ffe808001a907e08080,0x107c680a208f9909408d7e6c421b68408f9948402f793c402d9d38408d9e2c4,0x1d502d5e080dcd70efec080dcab03958080dbd50eade080dad703ae8080daab,0x10ed1a3cba516cce8a2d321af80cd8121af80ccc10e9583b4a3a90edda080dd,0x1fe808001a94203f080800b2c87caadad13b1a3cda51e8ce8a4d32187caabad,0x1fce1c406c0d0e61590f0a60793a0c402c6c015818073d0c02714ac80802c0f,0x1a792d304cbb0a2079cc094079cc6c4079cc4c4079cc384079cc2c40ba0ce01,0x1d50ad6848dcdad14a1cdccd70c88c2a8a3d51582a8a2d70ab1e2ceacd354a3,0x107b3f0c402a4c079c0c02614ac80800d0f91c0800e0ef2c0800c02b0c1cdcd,0x1d6847dd5c407b3f4c428d3c4078ba38407b3f2c44b81c402c7b0e61693c0a6,0x1d52fa38b83ad0da582ceacd31dc3a792d304fa80a207b3f09404dfa6c402d4,0x1c404abd0e616c890a6079e90c40486c07880c0260da2c2b48dad0cecc2a8a3,0x19405a5a6c401f8f6840192b58405a5a4c401f8f484079e9384079e92c468a1,0x18dad0c97c3ed93d56ca38b83ad0c8182ceacd35ca3a792d304b7e0a2079e90,0x189b4840889b3840889b2c40889b0c40185e0c02011a8c08001aa410bffc2b4,0x1a1a7bcd30f99828792d30492a0a20889b09405aa86c402dfb6840595b58408,0x17af0c0251189c08001ad13a0c08001aa420d9aa3d48dad0dde84a4e3ad0ecb,0x18407bc848407bc838407bc82c45391c403d980e6139ab0a607bc80c40ab4c0,0x10cd380bcccd3048781a0d2d304afa0a207bc809404e9a6c402d2e6840296c5,0x10cccc5a18dad0acba3ed93d50185a5e9d3ad]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![34537472,0,0,0,34537472,38092800,25395200,97517568,101580800],![50790400,10412032,16252928,41648128,50790400,50790400,50790400,101580800,105644032]⟩
private def d9 : Tree := packed [0x1a914ac8080244303f080800b1295808001ea1295808001ce0de7808001a943,0x101d4f1c4098c90c40bd4c0019d90c023129580800f14ac80802c09f7808001,0x1db03bbe1f0d2d304ddf0a2098c9094098c96c402f4c584098c9484098c93c4,0x1cdad0beda1948cd305e3aeb0a4d301b1c4dbe3ad0e8586a0d3a50e8580abe2,0x18409c6f48474d3c406e9938408aea2c201e9a0c423e18054f0c0260dbce48d,0x1f493a10382c4f492c34fe080ddbd02d2e080dcdf04e5b0a209c6f09409c6f6,0x182c0e3b3bd0ce8c0e3b2df01de82dff2db0f9ca4a3bda502c4f493a50ce8c4,0x1c60687a1c4078480c40185c0c02406f3c0800c129580800f0efec2878cdb03,0x1d704a1e0a20887f0940887f68404cc95840887f4840887f3c401c3c60183f2,0x187cda51080d198a4d30cf286cbe3a505d2a0abe2db0a9483b5dadb29c1b9d2,0x198c08001d10ae3c08001a913bfc08024431598c0800d02a382edcdad09cda6,0x1e68406a0c58408b8e48408b8e3c4019b91c408acf0c415d4c0018bf0c02915,0x1a2d31187e8cda106a6afd0cd8102b1d0a208b8e09403939d8602bb8c8608b8,0x1f189b0a4d317aed1fcd303a8c3ed93ad0bb486f6f3a506e09ff2d710b2eeb0,0x1c47c80c0261598c08001ea410b92e39acdad0182c6b3fda505e9a1c18cd30a,0x1c402b2e58407bed48407bed38403dfb2c404d481c42ad0e608d280a606a1c0,0x1a4d301e8c5bae3a905d5a78793a507bfc1dae2d3048bc0a207bed09407bed6,0x1c0800c04c280e3b3dd02baa9b0a2d70ca884eccda90af6a0f8ccd3039f8ba0,0x1c40486e38408a3d2c203f1a1c403f1a0c42491805280c0241598c0800f06f3,0x106bae5e793a507cdc5e793a104bdb0a208e5909408e596840886d48404deb3,0x1410baea0e78cdb05d3a7e7ccdb07b181c692db09dfafceaadb0dc0a59bbda5,0x10abbc48405d1a38404eaa0841d82c010f28029918043d0c0281598c0800190,0x1e2cb5784c792c301808080ddbd0990a080dcdf05b5e0a20abbc09408fca684,0x1f4cda508bb83f4ccd30190e2fae3a908bcc4c793a508bcc4c792d307fde2fa,0x1bbf0c427b18067c0c02408d4c0e3b3bd0292c0e3b2df0985c29fbda908bb83,0x1d36f8080dcdf03f6d0a208cfe09408cfe68408cfe48408cfe38406bbf2c406,0x1ada90eb9a29fbcd309e6c49ae3ad01c5c49ae3a903b985e793a50c97a2fae2,0x103b980e3b2df0391a3c6adad0adda3c6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![34537472,10412032,0,0,34537472,25395200,25395200,97517568,101580800],![50790400,20824064,16252928,41648128,50790400,38092800,38092800,101580800,105644032]⟩
private def d10 : Tree := packed [0x1f580c41681807880c02803f080802814ac8080244214ac80800d09f780800c,0x193b58407d2d4c407d2d3c403aea2c45dd2c60398f1c4029890e612f9a0a606,0x101d680e3b2db01bff3c2aad306f2e080dcdb0597c0a207d2d09407d2d6c402,0x14106e981cdcdad06fb84e7cda50787e39accd30afee2a8a3d5028ae2a8a3ad,0x113b2c661c1c408fd90c4019290c02707b9a0800a0f91c0800f14ac808001ea,0x1a20990c09403a4d6c405ebf68401efb58403a4d4c405ebf4840990c3c423c6,0x1d482a8a3ad0ebcc090a2db26e09ff2d701ea839a82d30ebcc5add3a505bab0,0x103b7b0c404b4f08472a0c0210e8a81cdcdad0d8a82c4acd304e68fe4a4d302,0x1d5d0a207eca09407eca684018cd58407eca48407eca3c4029ab2c207eca184,0x1270f91c0800e0eeb80adccdb0fb7818ec2db0ce783d6cda50dabc4aab3a504,0x101e9f5840987c48407d4c3c402d8f2c401d6a1820987c0c40dd6c00188b0c0,0x1db0bb5a5b282d309a8a3b8cda50287c7b492c304e8b0a20987c0940987c684,0x19da509ede1cdccdb048be4e7ccd30287c09ff3b50eaac18ec3ad02efa2a8a2,0x1b8f38407efd2c204b1a1c404b1a08413b18051b0c024079180adcdad6d91a9,0x1e48dd3a506c0a69493a104ebe0a208d1c09408d1c68408d1c4840298d3c406,0x1c5c1cdccdb059087e7ccdb059f82a8a2db0b8debdafadb0dc5a3b8cda508b8,0x1d0c02a0f91c0800f0ffe808001a903f080802814ac8080244314ac80800d0b,0x1c426d3c63bf2c604c581c407a080e6149ba0a6059cf0c4019e808412c4c073,0x1dad305bce6b4cda5059090a2079da094079da6c4079da4c4079da38403ced2,0x18c98a4d301a2a9c2acd30ad7a2a8a3d566ef80a3d501abd198a2d301b2cdb5,0x1dea0a605bfa08408c4c005d1805f90c02d02fca1cdcdd504e3c48dcdad08fe,0x107c0c6843de58407c0c48407c0c3847c92c40193b2c606a891c40ac380e60f,0x1ad8101a8869493a902cb85dad3a508c08080dcdb05ada0a207c0c09401fc86,0x182a8a3d502bbcf80a3d502dc83f49adb0394f3c2aad307e1e58eada5058eaa,0x1fe808001a94103f080800b14ac808001ea4105ac81cdcdd538f29a94d5069e,0x182c403afd1c40b9790e6149680a605f7f0c464c001828016818067d0c02d0f,0x1dd0596e0a207a7b09407a7b6c4018df5c205a1b4c40286848407a7b38401e6,0x1a4dfbda5018886f0cda104bee2ceacd37ae7b493a108e3a792d304bce080dd,0x10f5bc1cdcdd503d0e7e7ccdb53e0e3b3dd0afec2a8a3d502a1ebdafadb06db,0x1e2860683f1840491f0e615c280a60791d08468b0c02707b9a0800a0f91c080,0x1add3a504e7d0a207abc09407abc6845af58407abc48407abc384018e82c419,0x193d502d4a090a2db33e09ff2d702cfc38aadad659bbda909dce4dfbda52d85,0x18406cf918403cc90e613e8e0a607c1d0846580c0240cb6afe4a4d30bcfa3ed,0x1d506e2de83ad028cc4aab3a504f3f0a207c1d09407c1d68407c1d48407c1d3,0x1ccdb03f3a18ec2db01dea281bdad0af1c3d6cda501df82ceacd30ad9e3d183,0x10887c48406bea38407eae2c406a481820887c0841ef1804c90c0230b9080ad,0x1acd30ee8e2c0d3ad06c1dae2db0ea7a3a792d304b5f0a20887c0940887c684,0x10deea1e3bdad33c3b8cda53380f8ccdb0dad82ce]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![34537472,10412032,0,0,34537472,25395200,38092800,97517568,101580800],![50790400,20824064,16252928,41648128,50790400,38092800,50790400,101580800,105644032]⟩
private def d11 : Tree := packed [0x1c0800e03f080802814ac8080244214ac80800d09f780800c12958080019041,0x1a3c405e9f2c40197b1c405cae0e614d2f0a607cdd0840881806ca0c02a0f91,0x102d1a6f0ccc3059af0a207cdd09407cdd68460f58406b6a4c40197b48405eb,0x1c0ccdb07a2c5daccd30be9e2a8a3d521809ff3b556818ec3ad02a7a5cebbad,0x1f5e0841a918047b0c02a01efe1cdcdd509ef81db8dad0288d1a99da50288e2,0x1909406e4968406e4948403eca3c403eca2c403eca1c411d590e611f8e0a604,0x1029eaf80a2d70184a5caacc309ee8eaaacc1029eada7938151869492c306e4,0x1cd9501c68c99bcdb45ca80a4d703aca2a8a3d50394a9b0a3b501a689c3b395,0x163a0c0231598c0800f14ac808001ea4102aaa4b0a5b57ee7e7ddad07e0c98d,0x1840897b4840897b3c40696f2c201b5a28606e281c406e280840386c016e180,0x182db0397b1e7cadb0e9fe292ada50eebe2edd3a504adf0a20897b0940897b6,0x1c016a1805280c02401f8808001b81598c0800190420eb4e2edccdb0b90c3c2,0x1d684089ed484089ed38405ccf2c20aa3860288b2860696a1c40696a08426b6,0x1e3b2df09bac4dbe2db0f9ae0ebbda50fec81cdd3a504d380a2089ed094089e,0x114ac80802c0ffe808001a914ac8080244403f080800b0e8be48dccdb0490e0,0x1049b92c44080e60cfc90a607fcc08402f6c020f1805680c0241790c08001c1,0x1eda2edd3a506c2e3a792d30588b0a207fcc09407fcc68407fcc48407fcc384,0x181804280c02607c2e0e3b3dd08b6a292adad06a0e292ada50eca82ceacd306,0x10695b38405c792c44ea28404cdd1840fcbd0e613cdd0a60695b08402a6c01a,0x1ccc104f1a294a3d51ae2edd3ad04c48794a3950695b0940695b6840695b484,0x102f4c292adad079fe6cfbd9502f8a3c6acd308ef8fd0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![34537472,10412032,0,0,34537472,38092800,25395200,97517568,101580800],![50790400,20824064,16252928,41648128,50790400,50790400,50790400,101580800,105644032]⟩
private def d12 : Tree := packed [0x1a914ac8080244403f080800b1295808001ea1295808001ce0de7808001a943,0x1acd0c40ff18075f0c02711cfa0800f1790c08001c114ac80802c09f7808001,0x1e3858407db948406a383c401b893845db2c206acd1c402aed0e614bcf0a606,0x101a8aaceaadb0c8384dfbda50283e6f0cda104f2b0a207db909407db96c401,0x127b18053f0c02707ea81b0ecdb068686dafcdb0bf082a8a3d501d9828ce2db,0x182d0940982d6840982d48402a3b3c404ebd38406f2f2c203d1f1c405c5d084,0x1ada50394a4a3bcc30aace38ab3a505ce8590f3a103918080ddbd04abf0a209,0x1c3d48cdb01c1b1e7ccdb56a0e3b3bd05ce80abe2df09db84a4e2db0beda2b0,0x1c0271598c08001d113bfc08024421598c0800d06f3c0800c129580800f0b99,0x18403d9858407f0d48407f0d3c401f3c60194d2c606d9a1c406dc80c40182c0,0x1db02a9a09ff2d70299cfd0cd8103b7f0a207f0d094018ced866e8c8607f0d6,0x1e7cda50ee180adccdb1fa3c7ccd302aee2a8a3ad0aabe5b283a50d91a18ec2,0x1c273d286059fb1c4059fb08456b0c0230f91c0800f1598c08001ea410cd9e4,0x1c78793a104ffa0a208a3809408a386840695c48402daa3c405c8e38406e892,0x110c681dafcdb10c685ceaadb0cb184b0cda53c86c2ada10b80a580d3a502d7,0x108cff68408aaf48408cff38407f2a2c20499e1c40499e08413e18050b0c023,0x1db8bdafadb0ddaa38aada508a4a3e0d3a506ede5e793a10588d0a208cff094,0x11598c08001f3481598c080090bcfc1cdccdb058c87e7ccdb04cdc2a8a2db0b,0x1df8080561598c08001d10ae3c08001a9068780802813bfc0802413bfc0802c,0x18be484098be3c439a2c439a1c4098be0c42ca1800181d0c02432918080352e,0x1c3a502c1a2a7d2d30ed6f2b3f2d305d580a2098be094098be6c401c7d58409,0x1e0c0230dfd81facdad03a882c8e3ad0bfea1d58cd305f4ace784d30dc0e5cd,0x1c09406efb6c402a596840994c4840994c38401cac1c40994c08414f4c00182,0x1d301cae4d4a3ad0e81c6a0d3a50e81c08de2db03e9e1dae2d304fe80a20994,0x108fbc0843896c027e1807c80c0270dc9a482adad0aa280f8ccd307d48ba0a4,0x104aad0a208fbc09408fbc68401afd58408fbc484039bd3844092c4039bd1c4,0x1accb06cae3e0d3a503c385e792d36ce49ae2cb05d5a5e792c302a7e080ddbd,0x105b6f39d98db0998a0e3b3bd0e84838aada50f8b83c6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![34537472,20824064,0,0,34537472,0,25395200,97517568,101580800],![50790400,41648128,16252928,16760832,50790400,50790400,46219264,101580800,105644032]⟩
private def d13 : Tree := packed [0x11ed58005d38058b0c02703f080802814ac8080244214ac80800d0c8e80800e,0x105d184c422a1ce05aee3c405bec2c405d181c412c090e612c090a605d18084,0x1f3c2a8a3d54df1d0839535e6a0d2db04c7d0a205d1809405d186c4048585c2,0x1b74303f080800b14ac808001ea4109b8c1cdcdd557afdca59533e5daccdb09,0x111e2d0a607c6e0c41ee6c0018bd0c0293e80801c1295808001c10ffe808001,0x107c6e09407c6e6c4279ac60285c5c4079fd4c407c6a3c407abb1c4029dc0e6,0x101d8c4dbe2db29e6a0d2d306d0b3e2cb0df0b3f4e1a50d8080dddd05abe0a2,0x1c0800f0da8848dccdb0aa982a8a3d504e4e7b3d50480c2e79ba55fc8e0a3a5,0x103cee0e615ebd0a60588c0c4029be08411d6c00180f0c02b0ef2c0800a1189,0x1a6c414abc601b1c5c4079084c418b7c60ac6c60781b3c403e9d2c403c2f1c4,0x1a6b3fcd30be5c3ed93d51eadf8dba502c4eeb0a3a504e1d0a207a4a09407a4,0x129c6c061b0c02812a98c8da50c9489b0a5a505f6e39accdb7ee6b3e4db05d9,0x11fe3c405fbf38403a382c4048dc1c402bce1840c8ff0e61593d0a606caa084,0x1e0bccda56da1a0d3a5049cf0a206caa09406caa6c47de5c206caa4c42ee6c6,0x1f2c08001b74104c0c39acdd506cec5a18cdb0acfc3ed93d567f280e39506c7,0x1e2c407a691c404d3c0e61492a0a607a6908421b6c078e0c02803ffc0800c0e,0x1d2cb04d480a207a6909407a696c43f8ac60197958406dbd4c4079293c401a0,0x10bfbe5a18cdb0eeac0e4db0b8fc3ed93d52aa880e3d50392c2cdcba549cfb3,0x190e615a2f0a606e9a0842186c001f58069d0c0262fe6b3e5d50c8af3daa585,0x1a09405da96c4018f968428c5c206e9a4c406e9a38402dbc2c406e9a1c40a87,0x1d5089bc5a18cdb0afaa3ed93d5088be0bccda501fc81a0d3a504a2a0a206e9,0x19d80800e14ac808001d103f080802814ac8080244314ac80800d03a9a39acd,0x1a3e2c4038a91c40399d1840fd8e0e613f6c0a606bf90840af18053e0c02c10,0x187b492c30398e0a206bf909406bf968420c5c20dc58206bf94c403eb83c406,0x1d501b784b0a3b501b688e0d39503dd859bbccb03908fd0ccc112e5e792cb28,0x1d0c02804dea1cdcdd51dea80a5d502bac8a78d9503f793e2b59508dea2a8a3,0x106dac2c402e481c403f6d1840aabe0e614f7a0a606dac08405e3801b928046,0x104efc0a206dac09406dac68401a6c5c2199582049eb4c402bc948402d983c4,0x1ea4104d1e1cdcdd507aba1cdcdb50be2c2a8a3d55882a8a3b507b5a3b8cccb,0x10683808410b18078f0c02503f080800b1189c0800f0ef2c0800a14ac808001,0x104e8b4c402cf948407b7c3c45e82c407b7c1c402c4a0e615f7d0a601b4c0c4,0x1c2a8a3d50daac2ceada534a3a793a504dcd0a207b7c09407b7c6c40189b584,0x1c0a6079da08402e6c077c0c0270cb4e0800a129580800e0db3839accdb0cdc,0x1a584059994c402848484079da3c46182c401c281c405db918404abe0e616c8,0x1f2db0bffc2ceada55ac3a793a504bfb0a2079da094059996c4028486840191,0x1e60cf6a0a607d8b0840ba6c071b0c0240bfcc297acdb0c97e3ed93d57be2ee,0x107d8b09407d8b68401a0858407d8b48407d8b3c401f2a2c207d8b18402bea0,0x19accdb06fda3ed93d506ace3ed92db0d99a1c5bda507b1c2a3f3a504ba90a2,0x194088a8684088a848407fde38407fde1c4088a80840ab6c06ba0c0230ce8c3,0x1accb0e99e3a793a50e99e3a792db14c4f492d304a080ddbd03f5a0a2088a80,0x1b0c02102e4c08001b84114c0e3b3bd0de382ceada501e1e2ceacdb0c81c2ce,0x10893b0940893b6840893b4840893b3846a82c20893b1840893b0842896c069,0x1a18cdb0cec85e9d2db0fa7a0bccda507b9c5d7bccb0ff8e1a0d3a503f080a2,0x10e9e90a607e4a08426a6c064c0c0231189c08001c102e4c08001b842058ee5,0x104a9b0a207e4a09407e4a68407e4a48407e4a3846592c207e4a18402dec0e6,0x10ce4e5a18cdb07ecc3ed93d504ae85e9d2db0dcc80bccda507b3a1a0d3a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![34537472,20824064,0,16760832,34537472,0,25395200,97517568,101580800],![50790400,41648128,16252928,33521664,50790400,50790400,46219264,101580800,105644032]⟩
private def d14 : Tree := packed [0x1f0c02503f080802814ac8080244214ac80800d0bfec0800e17fd808001ad41,0x1a1c4039e81841386e0e61386e0a605c3a08407c58023f3800dc2c01b92802d,0x1d504c4f0a205c3a09405c3a68404c4f5c205c3a4c405c3a38405c3a28402a5,0x1c10ffe808001b74203f080800b14ac808001ea4109eee1cdcdd50aa1a2a8a3,0x184138eb0e6138eb0a605c5c0840386c017d58013b3804ca0c0241295808001,0x105c5c09405c5c6c404c6d5c205c5c4c405c5c38405c5c2c4019dc1c404a7f1,0x10cf6c006a38055e0c0231189c0800f09f2e1cdcdd50aa5c2a8a3d504c6d0a2,0x1c3a4c405c3a38405c3a284038ce1c402b6c18414bbc0e614bbc0a605c3a084,0x101b741099ae39acdd509c9e3ed93d503ef80a205c3a09405c3a6c42af5c205,0x18405c3c18414bca0e614bca0a605c3c0841086c005b5805890c0250ef2c080,0x190a205c3c09403ab86c40298c68405b6b4c40d948405c3c38405a8e2c41ae2,0x114ac8080244314ac80800d02b3e39acdd508d3a3ed93d506fea5e4cd9503bf,0x1a0e614b3a0a605f5a0840784c008f1804da0c027148d808001ad03f0808028,0x1a6841685c202e894c4038d948405f5a38405f5a28403c3a1c402b2818414b3,0x1a8a3d504d0e7f6ad9505e0efd7bcc102d6e8b4a39501c980a205f5a09405f5,0x1a60884b08405c6c002c1806d80c02714ac808001ea4105a3e1cdcdd506f2e2,0x184b0940884b6841085840884b4840884b38418e2c418e1c40defe0e60dfca0,0x1bfbcd311c3bac3d50789a3a793a506e88493f2d307dbc080dddd05c780a208,0x107fbe0e3b3dd06edc2ceada506ce83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![34537472,20824064,0,33521664,34537472,0,25395200,97517568,101580800],![50790400,41648128,16252928,67043328,50790400,50790400,46219264,101580800,105644032]⟩
private def d15 : Tree := packed [0x101ad1c8c808001a903f080802814ac8080244414ac80800d0ffe808001ad41,0x184a0e61384a0a605c2c08405e4c01ea38017e2c02fc2802990c0260c8e8080,0x1a2d6c4049ff68404c4a5c204c3b4c47f948405c2c38405c2c28405c2c18413,0x1c0c02714ac808001ea4109edc1cdcdd50aa082a8a3d504c4a0a205c2c09401,0x1842ca18e05adf28405adf18413cfd0e613cfd0a605d8b08406b6c00db3804c,0x195558080dddd03f080a205d8b09405d8b68415b58279b4c404df848405d8b3,0x101cb839acdd558c0e3b3dd08e383ed93d507b5a4bead]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨2,0,false,34537472⟩,⟨10,1,true,67043328⟩,⟨9,3,true,67043328⟩,⟨2,4,false,34537472⟩] hb (by decide +kernel)
  rcases box_cases_on 6 25395200 hN with hL | hR
  ·
    rcases box_cases_on 3 33521664 hL with hL | hR
    ·
      rcases box_cases_on 3 16760832 hL with hL | hR
      ·
        rcases box_cases_on 5 25395200 hL with hL | hR
        ·
          exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
        ·
          exact check_sound hv b1 _ (rebox hR (by decide +kernel)) c1
      ·
        have hN := bounds_sound hv [⟨9,5,true,50282496⟩] hR (by decide +kernel)
        rcases box_cases_on 5 25141248 hN with hL | hR
        ·
          exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
        ·
          rcases box_cases_on 1 33521664 hR with hL | hR
          ·
            exact check_sound hv b3 _ (rebox hL (by decide +kernel)) c3
          ·
            exact check_sound hv b4 _ (rebox hR (by decide +kernel)) c4
    ·
      exact check_sound hv b5 _ (rebox hR (by decide +kernel)) c5
  ·
    have hN := bounds_sound hv [⟨10,1,true,41648128⟩] hR (by decide +kernel)
    rcases box_cases_on 1 20824064 hN with hL | hR
    ·
      rcases box_cases_on 5 25395200 hL with hL | hR
      ·
        rcases box_cases_on 3 33521664 hL with hL | hR
        ·
          exact check_sound hv b6 _ (rebox hL (by decide +kernel)) c6
        ·
          exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
      ·
        have hN := bounds_sound hv [⟨9,3,true,41648128⟩] hR (by decide +kernel)
        rcases box_cases_on 1 10412032 hN with hL | hR
        ·
          rcases box_cases_on 5 38092800 hL with hL | hR
          ·
            exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
          ·
            exact check_sound hv b9 _ (rebox hR (by decide +kernel)) c9
        ·
          rcases box_cases_on 5 38092800 hR with hL | hR
          ·
            rcases box_cases_on 6 38092800 hL with hL | hR
            ·
              exact check_sound hv b10 _ (rebox hL (by decide +kernel)) c10
            ·
              exact check_sound hv b11 _ (rebox hR (by decide +kernel)) c11
          ·
            exact check_sound hv b12 _ (rebox hR (by decide +kernel)) c12
    ·
      have hN := bounds_sound hv [⟨10,6,true,46219264⟩] hR (by decide +kernel)
      rcases box_cases_on 3 33521664 hN with hL | hR
      ·
        rcases box_cases_on 3 16760832 hL with hL | hR
        ·
          exact check_sound hv b13 _ (rebox hL (by decide +kernel)) c13
        ·
          exact check_sound hv b14 _ (rebox hR (by decide +kernel)) c14
      ·
        exact check_sound hv b15 _ (rebox hR (by decide +kernel)) c15

end HighSecondCell

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  HighSecondCell.fromMass HighSecondCell.closeModel