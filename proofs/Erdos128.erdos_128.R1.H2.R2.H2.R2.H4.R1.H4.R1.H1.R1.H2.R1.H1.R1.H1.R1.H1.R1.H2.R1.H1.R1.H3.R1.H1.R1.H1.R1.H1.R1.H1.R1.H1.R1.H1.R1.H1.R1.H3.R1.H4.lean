import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Adapted the rational certificate checker by @bigdegenenergy from PR #396623.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4404d864c65911bfd272b733014a32e7f69da60/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Changed the model, geometry, root and cycle bounds. The subdivisions,
-- selected inequalities and Farkas multipliers below are new for this branch.

/-! Cover the input region by axis splits and derived bounds. At each of the
499 leaves a nonnegative combination of linear inequalities contradicts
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

private def initial : Box := ⟨![0,0,93454336,0,0,0,0,97517568,101580800],![50790400,101580800,140181504,101580800,50790400,50790400,50790400,101580800,105644032]⟩

set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro a b z s L R
  dsimp only
  intro _aLo ab aHi _bHiWide hhalf hsum bHi s40 s0Hi s2Lo sp ak bk kup top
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
  have q1 : s 2+s 0 ≤ 69/200 := degBound 1
  have s2Hi : s 2 ≤ 69/200 := by linarith only [q1,sp 0]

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
    rw [show (initial.l 2:ℚ)/denom = 23/100 by decide +kernel, show (initial.u 2:ℚ)/denom = 69/200 by decide +kernel]
    exact ⟨s2Lo.le,s2Hi⟩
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
private def b0 : Box := ⟨![0,0,93454336,0,0,0,0,97517568,101580800],![11681792,25395200,116817920,12697600,23363584,23363584,23363584,101580800,105644032]⟩
private def d0 : Tree := packed [0x1801c05c9808001d130f680801605aa80801405c98080019d05c9808001f34e,0x180801e04ae80801a04ec80801836bf8080160af380801404ae80801204ae80,0x1dc03ddd19c0889808413b6c013b48013b0c02531958080222f9d80802004ae,0x1b4e1a901cd8cf3e9a9159eacb4e0cb14a3ecf3e8cb09b7809443b2c40589e1,0x1cedabc8509c4e88b83b504dfacc0d29507b6e7fec1eb0bb788a789eb04b18c,0x109a987cdddb502dc87cddcd70a93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![11681792,0,93454336,0,0,0,0,97517568,101580800],![23363584,12697600,116817920,12697600,23363584,23363584,23363584,101580800,105644032]⟩
private def d1 : Tree := packed [0x1e789ff26b4c7e690eb23c5a88db8eb62d0a207bdf0942bf0921a05c980800f,0x1b480801605c9808001d14205c980800d09d1b0e79d9506a6d0f6f3950ea480,0x10dd680e789ff25fec7e691ab2399888db9ab01a2e0a207b3b09448b0921a31,0x18db9ab62d0a207bdf0942bf0921a05c980800e09a08ec0ecd507c68edbe2d5,0x19180800b09d1b0e79cd506a6d0f6f2d50ea480e789ff26b4c7e691ab23c5a8,0x1ff24e788e6f0eb228ac993e8eb01b280a2088ca0944f90921a0383c0800a32,0x1a2088ca0944f90921c0383c0800c0a8faec0ed9508a0eedbe3950efaa0e789,0x1a0e789ff178088e6f1ab1084e993e9ab0de788e6f0eb1285e993e8eb01b280,0x18d838426c1dc038d80840295c00294801e0a8faec0ecd508a0eedbe3950efa,0x19dc5cb81eb15b1e5e789eb06e7929eac95038d809447f6c247f48226c3dc03,0x1921291f6c20988f5c20988f5821291f48201a6f5c001a6f48002acb1c02016,0x1f1fb02f38396f1ef0fb2e5cb81eb11fe85e789eb02cdf0a202cdf0940194b0,0x102f38396]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![11681792,12697600,93454336,0,0,0,0,97517568,101580800],![23363584,25395200,116817920,12697600,23363584,23363584,11681792,101580800,105644032]⟩
private def d2 : Tree := packed [0x18405f2f0c401bb81c001ea90c02430f680801605c9808001d14205c980800d,0x1b8eb05f2f094039493dc01b39c05ee93c405ee92c4039491dc04e1c405ee91,0x1becec0ec9509c5e789fb37e7fec1eb0ba4a8a789eb16e68a99d0eb0db0aacd,0x1828406bb818406bb80c401d3f1c001ede0c02405c980800e0bcfcc9abd9506,0x1b9ab0d84ea99d0eb098beacdb8eb74f0a206bb80940782f6c206bb83c406bb,0x1dbe2d502edb0f6f295068687fec1eb06efe8a789eb07c9ea99d1ab09f3eacd,0x1c184069ac0c418f6c018f5c001e490c025329180800b06d2cec0ed9505a08e,0x1cdb8eb069ac09401eff3dc16939c069ac3c4069ac28401eff1dc16919c069a,0x1baaec0ed9503dff0e79c9501a78edbe3953288a789eb18adaa99d0eb12918a,0x1dde18403dde0840196d6c001f5d5c002c791c00189b0c0240c8384b389eb0b,0x19eac8503dde0940edbc6c20edbc5820edbc48203b2b3c403b2b2842eb1dc03,0x156e5e789fb12da87fec1eb11c1e8a789eb07bbd29eac955cf2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![11681792,12697600,93454336,0,0,0,11681792,97517568,101580800],![23363584,25395200,116817920,12697600,23363584,23363584,23363584,101580800,105644032]⟩
private def d3 : Tree := packed [0x1c466b1dc049a81844f90c403caf08413a0c02005c9808001d14105c980800d,0x1e789fb1587c7fec1eb0f9f88a789eb049a809466b3dc0185939c4f93c44f92,0x1069c80c418f48001e4d0c024329180800b05c980800e0a80f0e79c950795e5,0x1ab069c809401f0b3dc16939c069c83c4069c828401f0b1dc16919c069c8184,0x1c0ecd503e0f0e79c9501a7aedbe2d55688a789eb18b3aa99d1ab1295aacdb9,0x19402d8e6c201a4a1dc07b7d08409f4801d098ac0800a0be2a4a799eb0bbd8e,0x184b0d1fb0cb6a4c789fb1fefe8fff1ab19e0e9adb9ab038d929eac8507b7d0,0x18201cda38201cda2825ec1dc0488e08440f38040f080220eaaf0e79cd502b9,0x1e8a789eb078790f7bc9502c7d0f7bc850488e0940aa6c6c203d5b68211d194,0x10c098ac0800a329180800b03f0a5cb81fb07bbc5e789fb11d6a7fec1eb0eb1,0x1f29eac8507deb09402e6f6c20294b1dc1ad19c07deb0840ab4801e0383c080,0x1a8eec0ecd501c98edbe2d50fbce4c789fb1ef9ca80d1ab16feaab3e9ab04a8,0x184820292e3dc06def3840292e1dc06def0841b86c00dc5c02008adc0800f0e,0x1eb0bde878789eb19c3ea8d90eb11e68ac0f8eb04f1d0f7bc9506def09403d5,0x12408adc08001d14108adc0800d08adc0800190410cf1eec0ed9501e086e4e1,0x1028b939c7293c472928402edf1dc52c19c079dd1847290c406abc0841ee0c0,0x1d784c789fb01e4a78789eb19e88b9b80eb12e68bd3e8eb079dd09402edf3dc,0x190842895c02e848068d0c0240ca8cc9abd9505dbf0e79c9503b7ecc0d3950c,0x1f495c204e9f58211de848245c3dc02ff938402ff928445c1dc02ff918402ff,0x183f4c9eb11d3c6e4e1eb08c0e78789eb0789b0f7bc9502ff909411de86c20c,0x1c2824cc1dc03a5d0840ae5c01ec4800187f3800187f080250383c0800c0fa6,0x1e7b0f7bc8503a5d0941180a6c20b97f5c205e8b5821180a48203d8c38203d8,0x105e3c5cb81fb0898e5e789fb0ed6a6e4e1eb0bf9a78789eb04fd90f7bc9502,0x18a948202feb3dc0781938402feb1dc078190842a86c012e5c02008adc0800f,0x189eb17d8eba6f0eb0f898be0f8eb0db1ad9ead9506cdcfd0cc950781909405,0x1b18403a6a08439a4800181c0c02a08adc08001904101cac7fec1eb0cb7e8a7,0x1c208e6f4820490d3dc03a6a3840adad2e60187c2a601bcc2840490d1dc01a3,0x1cd9508a1afd0cc9505b5e09403cf86c20adad5e60187c5a603cf85c201caf4,0x1fddcf706aea580c9eb0bdbc8a789eb03e5ecb4e0eb05c0acf3e8eb06cccc84,0x1822781dc0392f0840cf5c019c480018d8380018d808025098ac0800a049f81,0x1d29eac850392f09411b4f6c20ab5b5c206ffc58211b4f48203be838203be82,0x1e284b0d1fb07bfe4c789fb0eec86e4e1eb0d82878789eb0584b29eac9501ef,0x103a2f38203a2f28256b1dc03dca08409e5c02094800184c3800184c0802505,0x1f2f0f7bc9502f2d0f7bc8503dca09410d686c20bafa5c205a6e58210d68482,0x105c4e5cb81fb08b9c5e789fb0ee387fec1eb0c83a8a789eb05]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![0,25395200,93454336,0,0,0,0,97517568,101580800],![11681792,50790400,116817920,12697600,23363584,23363584,23363584,101580800,105644032]⟩
private def d4 : Tree := packed [0x1fab1c40afab0c4028380c02105c9808001d105c98080019d05c9808001f343,0x1f19be0cb07f8d1f3e8cb07afd09403cae1ce03e8e3c40afab2c403cae0ce0a,0x1c8a7cdddb502db888b83b50ee78cc0d29503a1ace691eb0bbe8da789eb0eda,0x10b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![11681792,25395200,93454336,0,0,0,0,97517568,101580800],![23363584,38092800,116817920,12697600,23363584,23363584,11681792,101580800,105644032]⟩
private def d5 : Tree := packed [0x188b1dc088f818401edf0c406a1a08448b0c02305c9808001d14105c980800d,0x1cd90eb0ed0cd8db8eb06d3afd0cc85088f80945ee3dc01edf3c401edf2c404,0x1cc9abd950281aec0ec950cc2c8a789fb0182cab281eb02d9aae789eb18f7ec,0x10193e3c40193e28401bea1dc05a7d18405a7d0842ac0c01f05c980800e0fda,0x1a789fb13a18ab281eb0ebbeae789eb0a808fd0cc9503cbefd0cc8505a7d094,0x186c01195c003d38003d0802c0f91c0800a329180800b01c6a7fec1fb06e1c8,0x1c4f09403edf68203aec5c4098384820ff28203ace1dc01c6f19c09c4f08450,0x1b0eb07e0cbedb8eb27adb690db12edfa98db05b28fd0cc950ac6cfd0cc8509,0x1a693d50dcacdcec1ab0d9b8e93e9ab088dc8fff0fb0ae289adb8fb0ac08bb3,0x19c09f480845386c016f5c02605f9a9f48dd51ac9f48db531cec0ed9506b3ca,0x1ac950ccbeeaaac8509f4809404add6c201fcc5c40896e48204b2b1dc01b5c1,0x1b3e9ab07bbca99d0fb099caacdb8fb09d7eccd90eb06d68d8db8eb068ceeaa,0x111f0c02a06f3a9f48dd505ebeaa693d5039088a789fb0db0aee8a1ab0c82ef,0x1abd1dc61919c029eb18402e6d0e606f7b0a605ea908421f6c010e5c032e380,0x105ea909401b0f6c417ffb5e613eec5a60df5c40df4c403e4d38201b0f28402,0x1b502c6a88b83f504c4a7fec1fb04ae88a789fb0183efd0cd9506bf8fd0cc85,0x107e58c9abd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![11681792,25395200,93454336,0,0,0,11681792,97517568,101580800],![23363584,38092800,116817920,12697600,23363584,23363584,23363584,101580800,105644032]⟩
private def d6 : Tree := packed [0x1f7818407f7808416c4804df0c029329180800b05c9808001d14105c980800d,0x1f6c40581f5c404fea3dc04d8939c02e7938203cd92c404fea1dc02b3f19c07,0x1eb039e8fb3e8eb02e9af9a98db0cdcf183b0cb09f9b1da98cb07f780940581,0x1ddb5058489f48d9509fccec0ec950889a88b83b505eac8a789fb06e5cee8a0,0x1a3d09406dcc6c203f2b1dc61e19c09a3d08418e480240f91c0800a07c8e7cd,0x105e2abedb9ab12c68dcec0eb0d9dce93e8eb04b08fd0cc9509acefd0cc8509,0x1950392eaa693d50b8be78789fb03bcc8fff1bb03ff89adb9bb07d6ebb3b1ab,0x1c382628404d7c1dc0189d19c09f0a08420f4802804a8c9f48dd506d7cc9abd,0x11baf9a98db06d5aeaaac950ca0aeaaac8531b180f08b09f0a09408f996c206,0x1bb0692cacdb9bb0acacccd91ab07c4cd8db9ab0dabaee8a0eb0ad1efb3e8eb,0x180800e07cca9f48dd529e9f48db504b7aaa693d507dd88a789fb05d4ca99d1,0x1dc01c9d19c09cac08410b48003e38003e080290f91c0800a329180800b05c9,0x1cc8509cac09408d8c6c2039bd5c4039bd4c2018284820d83820d828203adf1,0x1b3b1ab07ccabedb9ab0e8acdcec0eb0dc5ce93e8eb05e1afd0cc950ac4efd0,0x117848026069ee9f48dd506bf8aa693d508bfe8fff1bb0aefa9adb9bb0a8e8b,0x109fae094089cc6c201fdf5c404b0d48204b5b1dc01b6b19c09fae0841096c0,0x1ab06dacd8db9ab0db9cee8a0eb0c8bafb3e8eb06918eaaac950cd4ceaaac85,0x18dd505efeaa693d50392a8a789fb07c0ea99d1bb09a2eacdb9bb09decccd91,0x19c05e9e184179dd0e60e96a0a604c3808404a6c017f4806890c02d06f889f4,0x1a9e5c20187b48203d39c0187b382049eb2e60393e2a61fb28403a381dc4381,0x189fb01c7afd0cc9506c68fd0cc8505e9e0940187b6c203d585e602dd95a605,0x180800b01c1a0edadf7018ca0efa3f70389e580c9fb08c4ec9abdd5088b88a7,0x18203b5f1dc0883908407e48033b38033b080270383c0800c0f91c0800a3291,0x18fd0cc85088390940ed386c201b2c58202e584c205ca948201b2c38201b2c2,0x1a7ccf3e9ab08c38cb4e0eb05b6acf3e8eb05a4ed9ead950a86ad9eacd507c7,0x185c00d848021a38007b0c02e028cc6e4e1fb10dee78789fb1099ccb4e1ab0a,0x1c3843a92a604a891dc0bc19c76c1840fefe0e60efff0a606a4c08412f6c00d,0x1b180f0ab06b0f09401c0d6c204a5e63a95a601c0d48204a893dc0bc39c06a4,0x10381adcec1ab0381adcec0eb0ad88bf7bd950ad88bf7bcd5029180f1a9029d,0x19ba18408ed90842ca6c01695c01694801690c02718e1b9d3f70cc989c789eb,0x1cff1dbb8cb09cdb094089ea5e608d2d5a634a2e660a28406fcc1dc55919c02,0x111daa8a789fb12eea9c4cda50e8faeaaac9501cfd1dbb9a912a39180f0cb07,0x1ac918409d3f08426d6c011e5c011e48012e0c02b0980dacdf701b7c1b9d3f7,0x1c0ab09d3f09424f6c207aa95e607aa95a648c58424f48248c28405d4f1dc02,0x1d0cc9501daecf6a9ab01daecf6a8eb14ab8edac0cb08fbcfa8c8cb02a2eeda,0x1e8a789fb01918aebbdb510c1aaebbda501d5ed9ead9501d5ed9eacd509d4af,0x11296]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![11681792,38092800,93454336,0,0,0,0,97517568,101580800],![23363584,50790400,116817920,12697600,23363584,23363584,23363584,101580800,105644032]⟩
private def d7 : Tree := packed [0x105eaf4820895e3824ae2840893f1dc0197e19c07c6c18407c6c08460d0c027,0x183bc8506ed808de28b0fceb3a7a08b07c6c09405eaf5c202f5c58202f5c4c2,0x1eaa38183f52c87e8c9fb09bfc7cdddf50dcbcae789fb0195cda789eb10a7ed,0x1059781cbddf502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![0,0,93454336,12697600,0,0,0,97517568,101580800],![11681792,25395200,116817920,25395200,23363584,23363584,23363584,101580800,105644032]⟩
private def d8 : Tree := packed [0x1c02530b880801604ec80801405c9808001d105c98080019d05c9808001f345,0x1e3dc35c39c03c183c407b7b2c407a1e1dc35c19c07b7b1c403c180c4029590,0x1eb0acd8ee8a1a903f08fb3e9a909bceee8a0cb0580cfb3e8cb07b7b09407a1,0x106b9c7cdddb507ed87cddcd70ec3cc9abc9501b3c88b83b50eeeeae789]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![11681792,0,93454336,12697600,0,0,0,97517568,101580800],![23363584,12697600,116817920,25395200,23363584,23363584,11681792,101580800,105644032]⟩
private def d9 : Tree := packed [0x1c405ade0c401a7e1c001ecd0c02330f680801605c9808001d14205c980800d,0x1c2cacdb8eb05f5e0940396c3dc05f5e3c405f5e2c4039cd1dc0ec19c05ade1,0x1bd9506b9aec0ec952be5cb81ef64a5e789ef0adbc8a789eb1785aa99d0eb0d,0x1c406bb828406bb818406bb80c401d3f1c001ede0c02405c980800e0bdfcc9a,0x1f3eacdb9ab0d84ea99d0eb098beacdb8eb74f0a206bb80940782f48206bb83,0x105a08edbe2d502edb0f6f295068687fec1eb06efe8a789eb07c9ea99d1ab09,0x1dc16919c069c9184069c90c418f5c001e4d0c024329180800b06d2cec0ed95,0x199d0eb1295cacdb8eb069c909401f0b3dc16939c069c93c4069c928401f0b1,0x18884b3d9eb0bbdaec0ed9503e0f0e79c9501a7aedbe39530a8a789eb18b3ca,0x18403ddf28403b2b18403b2b0c40195a6c001f5e5c002c7a1c00189b0c0240c,0x1f29eac955cf29eac9103ddf0940edbe6c20edbe5820edbe4822eb3dc03ddf3,0x15785e789ef12daa7fec1eb11c288a789eb07bb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![11681792,0,93454336,12697600,0,0,11681792,97517568,101580800],![23363584,12697600,116817920,25395200,23363584,23363584,23363584,101580800,105644032]⟩
private def d10 : Tree := packed [0x1c28466e1dc018ce19c3691c43690c412c0c02005c9808001d14105c980800d,0x1e789ef158f87fec1eb0f81a8a789eb049bc09466e3dc3693c403e5b384049b,0x1d9d18405d9d0c401d1c0c024329180800b05c980800e0a84b0e79c9507cae5,0x1aacdb9ab06aad09401f8b3dc12c39c06aad38406aad28401f8b1dc2a819c05,0x103f0f0e79c95018c8edbe2d501a2a5e789ef4be8a789eb18ecca99d1ab12a5,0x190a0c435a48001add1c07ed0c0210383c0800a0ae7c4afa9eb0beecec0ecd5,0x1ac9555d29eac9103b8b09410c2a4822ae3dc03b8b38403b8b2840390a18403,0x192b0841194802b91c01e5085e789ef14a586e4e1eb1380a78789eb06f0f29e,0x189eb09e5b0f7bc950492b09404d486c2109ca48260a3dc0492b38460a1dc04,0x1b3840ab5c021098ac0800c0383c0800a329180800b14e1c7fec1eb13fbe8a7,0x1d0eb03918ab3e8eb04a8f29eac9107deb09402e6f4820294b3dc1ad39c07de,0x1c0ecd501c98edbe3950fbce4c789ef1cbd8a80d1ab13edaab3e9ab02bcca80,0x103d8c1c203d8c0c21ec5c00ae4800187f3800187f080250acec0ed950e9ece,0x1b0f7bc9103a5d0941180a6c205e8b5c20b97f5821180a4824cc3dc03a5d384,0x1e3c5cb81ef0898e5e789ef0ed6a6e4e1eb0bf9a78789eb04fd90f7bc9502e7,0x1dc06dff384029391dc06dff0840dc6c00dc5c02008adc0800f098ac0800c05,0x189eb19c7aa8d90eb11e8cac0f8eb04f2b0f7bc9506dff09403d5c482029393,0x101d14108adc0800d08adc0800190410cf3eec0ed9501e0a6e4e1eb0bdfc787,0x1c406b4e384079fb28402ee91dc028e819c6ad1846ad0c41ed0c02408adc080,0x101d5a78789eb19eecb9b80eb12edebd3e8eb079fb09402ee93dc53939c6ad3,0x127948068e0c0240ca9cc9abd9505dcb0e79c9503bbecc0d3950ce9c4c789ef,0x1d58211de948245d3dc02ffc38402ffc28445d1dc02ffc18402ffc0842d95c0,0x1d686e4e1eb07fcc78789eb078ab0f7bc9502ffc09411de96c20adec5c206ff,0x10783938402ffa1dc078390840e86c012e5c02008adc0800f0fe8e483c9eb11,0x1eb0f8dabe0f8eb0db5ad9ead9506cfcfd0cc9507839094058bc48202ffa3dc,0x10e94804780c02c08adc08001904101cb87fec1eb0cbba8a789eb17dfcba6f0,0x182e61fe2a601ace28403df81dc7fd18412f1d0e60cbfd0a605a9f0840ae5c0,0x105ddb0947ce6c2028485e61fe5a67ce5c204ab948203df83dc05a9f3840284,0x1eb09d8e8a789eb03e8acb4e0eb028decf3e8eb0ad3ec84cd9507be8d9eacd5,0x1c38402efd2841b95c00ee4806ac0c0240383c0800a6782b98cf703dbc580c9,0x19560929eac91038dc09413b6a6c2088385c20bb3958213b6a48226c3dc038d,0x1e1ef058582dc89ef09f8c3a789eb11f0e6e4e1eb0b83a78789eb0688929eac,0x1e38403b2e2844ef1dc03b2e18403b2e0841895c011b4807d80c0240196a2c3,0x10883b0f7bc9503b2e09410fed6c207c995c209b5b58210fed4824ef3dc03b2,0x10ea683eeb1eb0a8de7fec1eb10aee8a789eb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![11681792,12697600,93454336,12697600,0,0,0,97517568,101580800],![23363584,25395200,116817920,25395200,23363584,23363584,11681792,101580800,105644032]⟩
private def d11 : Tree := packed [0x181dc06cae18406cae0c401a981c001f1e0c02205c9808001d14105c980800d,0x1cd90eb0b938d8db8eb06cae09403b983dc06cae3c40581f2c401c8f28403b9,0x1c980800e0bfcac9abd95088bcec0ec9502a7aab281eb0aeeaae789eb1380cc,0x1dc04dec3c404dec28401a9f1dc04dec18404dec0c40188a1c001ae90c01e05,0x10a329180800b12a08ab281eb11c68ae789eb0c90efd0cc9504dec09401a9f3,0x1af93dc06ebc38402af91dc06ebc0841bb6c012a5c020098ac0800c098ac080,0x1e8a789eb18da8a99d0eb119daacdb8eb05e9afd0cc9506ebc09404fab48202,0x1d1dc018e919c07dfe0840ff6c010d5c0260ccc8ec0ed9502dca7fec1eb0afa,0x19507dfe094048f86c201db95c4069bd48203b7d3dc018e939c07dfe38403b7,0x189eb0bb1cdcec1ab0a9eee93e9ab0dcccbb3b0eb0c9dabedb8eb0ecf8eaaac,0x1dec0841fa6c010c5c026098ac0800c05b2a9f48dd504c9eaa693d5028da9c7,0x1b6c201daf5c4069ad48203b793dc018e839c07dec38403b791dc018e819c07,0x1ab0a9dae93e9ab0dcaabb3b0eb0c9babedb8eb0ecceeaaac9507dec094048e,0x1c00df3800df0802605b1c9f48dd504c98aa693d5028ce9c789eb0bafedcec1,0x1e09403e0e6c20acea48204c883dc07bae38404c881dc07bae0842ce6c019a5,0x1aecccd90eb08f2ed8db8eb06d28d83bd95029a8ad0ccd50c94ed83bc9507ba,0x1c001dea0c02c0384e9f48dd50bf0eae789eb0789eee8a1ab03bccfb3e9ab0f,0x1e7b28402f2c1dc3ed19c04e7b1840ee1e0e60980f0a603a2d0840ef6c01385,0x187f5a605d1f58202f6d48202f2c3dc3ed39c03a2d38404f782e602d2f2a604,0x10cb2e6c689eb05b6cc9abdd507f18fd0cc9504e7b09402f6d6c205d9d5e603,0x10282c0d9fdf7018781b983f7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![11681792,12697600,93454336,12697600,0,0,11681792,97517568,101580800],![23363584,25395200,116817920,25395200,23363584,23363584,23363584,101580800,105644032]⟩
private def d12 : Tree := packed [0x181840697808414e48001bce0c025329180800b05c9808001d14105c980800d,0x1c4069785c402e6e3dc0284939c069783c40697828402e6e1dc0284919c0697,0x105cdcec0ec9508afeaa693950caceee8a0eb1086cfb3e8eb06978094069786,0x1918403ffd08424e5c00184a0c023098ac0800a06c1e9f0b0eb0886c9f48d95,0x1c205d2d6820fd1c5820fd1c482018fa3dc03ffd38403ffd284018fa1dc03c6,0x10cae85cce9eb11b4a998a1eb09bfe9c789eb0a9defd0cc9503ffd09409fee6,0x1c205cfb5c2058bc3dc1cb3c4048bf384058bc1dc07d3a0841295c01d948025,0x104a58fb3e8eb0c91ceaaac9507ecd180f08b03ddd1dbb88b07d3a09402a4b6,0x10e06d689f48dd506d689f48db503e2cab281eb108ceae789eb0981aee8a0eb,0x1dc0b818406db90841af0c020098ac0800c098ac0800a329180800b05c98080,0x110f48acdb9ab05dbafd0cc9506db909402a9b3dc06db938406d0928402a9b1,0x104c48019e0c0250cadeec0ecd502d5e7fec1eb0ae0c8a789eb189f8a99d1ab,0x19405a8c48203c9c3dc63939c07c5d38404a4928403c9c1dc63919c07c5d084,0x1cbb3b1ab0aa8abedb9ab0b8b8dcec0eb08d1ee93e8eb0ed8ceaaac9507c5d0,0x1e4800ae0c026098ac0800c05f3c9f48dd50398aaa693d505ffc9c789eb0d9e,0x105aed48203cdc3dc64839c07cea38403cdc1dc64819c01e4b18407cea08412,0x1b4abedb9ab0b97edcec0eb08dbee93e8eb0ee9aeaaac9507cea0940299a6c2,0x1d48002c0c02505faa9f48dd5039c8aa693d50686a9c789eb0dadebb3b1ab0a,0x1b3909403c8b6c20bb0d48204fef3dc07b3938404fef1dc35e18407b390840f,0x10f88aee8a0eb07d98fb3e8eb0b93ead0cd9502e1cd83bcd50aeeed83bc9507,0x1c023098ac0800a01d9cab281eb0d8ceae789eb04b1accd91ab02dfcd8db9ab,0x1d3dc03ef838403ef8284018ad1dc03ef818403ef808407e5c007e480018eb0,0x1eb1099a9c789eb09f3afd0cc9503ef80940fdad6c20fdad5c20fdad482018a,0x18408eaa0e608eaa0a607c4c08416d48016d0c0230db5a580d1eb09c58998a1,0x1dac0ab06c38fa8c8ab07c4c094049283dc05d3b384078284049281dc03ddd1,0x19180800b02b5eab281eb0cd3aae789eb0de8abf7bd9509c4eeaaacd50eb0ae,0x102fee1dc078290841c96c012e5c02008adc0800f098ac0800c098ac0800a32,0x1e0f8eb0db3ad9ead9506cecfd0cc9507829094058ae48202fee3dc07829384,0x1e0c02a08adc08001904101cae7fec1eb0cb9c8a789eb17dcaba6f0eb0f8bab,0x1c0d3840a95a2e60187b2a601ad9284048cc1dc018e918403c0d08432e48078,0x1c2b09403b3f6c20a95a5e60187b5a603b3f5c276a4c209ebe482048cc3dc03,0x10be0c8a789eb04e78cb4e0eb05f1ccf3e8eb0781ac84cd9508998fd0cc9505,0x180a606c290840fa5c00af4801ee38006d0c0280483c28aecf7068c8580c9eb,0x1d6c201d5c402abe48204b4b3dc06c29384018ea28404b4b1dc0ecf80e60ecf,0x1c0eb6eae93e8eb0bb88bf7bd950ab5abf7bcd50388d180f0ab06c290940194,0x1a603a5a08403a6c012838028d0c02c0d81a9c789eb02accdcec1ab03eccdce,0x10286d2e605eca2a602ef828403c7e1dc0192919c04ef918412e790e60b9be0,0x186d5e605eca5a6019795c4028e958403a5a4c403c7e3dc0192939c03a5a384,0x1e0dacdf702bb81b9d3f707ff8bf7bd9507ff8bf7bcd504ef909403a5a6c402,0x102d181dc7a819c04d4d1841280d0e60bf4f0a6038480841ec38022c0c02b58,0x102e2a584038484c402d183dc7a839c0384838403d782e606dcf2a603f9c284,0x106cf8d9ead9506cf8d9eacd504d4d094038486c403d785e606dcf5a621e5c4,0x176c380fdf702aac3d4e3f7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![0,25395200,93454336,12697600,0,0,0,97517568,101580800],![23363584,50790400,116817920,25395200,23363584,23363584,23363584,101580800,105644032]⟩
private def d13 : Tree := packed [0x1a4b08475a0c02605c9808001d105c98080019d05c9808001f34305c9808009,0x195c406a7f4c403bba1ce09e383c409e3828403bba0ce09e3818402bed0c407,0x1a6939507d28aa692d50ccfe3be92ab0cef93cff0ab06a7f094059ba6c402ff,0x19580800a0587e7cdddd504c1a9f48d9502ff89f48cd501c9e88b83d504d8ca,0x1dc07c6e18407c6e0c45ad0c02305c9808001d14105c980800d05c980800f12,0x1b8eb0c86ed83bc9507c6e09401a7b5c404d6c3dc07c6e3c407c6e28404d6c1,0x19abd9509e58da789eb03cd8f80d1ab01dbcfcdb9ab10c58f80d0eb09a78fcd,0x1058df18449f0e602eff08409e6c001d5c00288b0c02902d9e9f48dd509da8c,0x1ea85c20598c58207f2f4820681c3dc01faa38407ccc2e6058df2840681c1dc,0x108e2cda789eb0fd8ad83bc9502d1edf5b489058df09406fda6c207ccc5e602,0x1800b05c9808001d14105c980800d05fe8d85c5f548cbaca5d70af7e882e9eb,0x18203f1828405dcc1dc03dcf19c06d6e18406d6f08421d4804580c024329180,0x1e28b0de2d3a7a08b06d6f09406d6f6c403e1a5c205dcc3dc03dcf39c03e1a3,0x1c48004c38004c080260a9e85a7adf50ad2c5eff3f50bb98d83bc950dade08d,0x1d1c09402bab5c209d883dc02bab39c02bab38217c28409d881dc02bab19c04,0x108d9d1dbb9a908d9d1dbb8cb05e3f180f08b028e91dbb88b0ce7d3a7a08908,0x109a6c037b0c0270ba1c380fdf704f4e7cdddf50681c3d4e3f713b08d83bc95,0x1cf938404cf928402b791dc0182819c04cf918415d2f0e61387f0a604cf9084,0x19505d180f0ab04cf909403e1f6c403e1f5c403e1f4c402b793dc0182839c04,0x1c017948018e0c02a01dacda789eb06e0cad0cd9504eead83bcd504c1eb80e3,0x1968409f2d3dc068a83840290d28409f2d1dc01acd184068a80841996c018e5,0x1f5b4a9089deab6ac9504d6edf5b4896ca08de2cb06ef808de2ab08e0d09436,0x176c1dfa3e90b9dcfe789eb0c998ab6ad950bc7cab6acd5518df5b4c90c94cd,0x105a78380fdf706a3d4e3f7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![0,0,93454336,25395200,0,0,0,97517568,101580800],![11681792,25395200,116817920,38092800,23363584,23363584,23363584,101580800,105644032]⟩
private def d14 : Tree := packed [0x1f8c1c403e890c40282d0c02205c9808001d105c98080019d05c9808001f343,0x107f791f3e9a907aeb09403ca91ce0af8c3c407b0b2c403c8a28403ca90ce0a,0x1d702dac88b82d70ee4ccc0d29503a0ece691eb0bbc8da789eb0ed8b19be1a9,0x10bc6a7cddc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![11681792,0,93454336,25395200,0,0,0,97517568,101580800],![23363584,12697600,116817920,38092800,23363584,23363584,11681792,101580800,105644032]⟩
private def d15 : Tree := packed [0x189b1dc02c4b19c01c581c401c580c443a0c02305c9808001d14105c980800d,0x1accd90eb0de7ad8db8eb07d2c0940489b3dc01c583c4068dc38407d2c28404,0x10ee9ac9abd9508cecec0ec950c9b88a789ef738ab281eb02978ae789eb17c4,0x1d09401bea3dc05a7d38405a7d2840193e1840193e0c42ac0c01f05c980800e,0x1e1c8a789ef13a18ab281eb0ebbeae789eb0a808fd0cc9503cbefd0cc9105a7,0x1dc0888838415c5c01d0f91c0800c0383c0800a329180800b01c6a7fec1ef06,0x189ef1e9eca99d0eb158baacdb8eb06aacfd0cc910888809405ebe48202e7f3,0x1a3841890ce1cc5c008b38008b080270fb58ec0ed95028be6e4e1ef0e84a787,0x18eaaac950bdbaeaaac9109b2a09402a196c20a81e48204b9d3dc7bb39c09b2,0x1e0ee93e9ab06a18a99d0ef0cf3eacdb8ef0af1abb3b0eb01a6cbedb8eb06ca,0x1260f91c0800c07ace9f48dd503fccaa693d507bbc9c789eb0de78dcec1ab0a,0x1d48203b8a3dc018ea39c07e1838403b8a1dc018ea19c07e1808436c010d5c0,0x1cecbb3b0eb0c9fabedb8eb0ed1aeaaac9507e18094048fd6c201dbb5c4069c,0x105b3a9f48dd504cacaa693d5028dc9c789eb0bb3adcec1ab0aa0ce93e9ab0d,0x1b48206d883dc50c39c089ca38406d881dc50c19c039fa08406c6c01dd5c025,0x1eb07dfad83bd950db08d83bc950981b3a7a0a903f9a080dba9089ca0940884,0x1c02c0896a5a7add701e3e5eff3d706becae789eb0ca68ccd90eb0ddced8db8,0x105e1d2e60db2a604b6928406c1c211cda0e60ee1d0a601a3a0c218d5c07b90,0x1940380e6c206d585e60fb5a606d895820380e482038fe3dc39b39c04bae384,0x18cc0d3d506c3c8a789ef03bb8ae789eb02b9cfd0cc95069fcfd0cc9105d7c0,0x102b9c0aeedf704f8a59599ef04fd8c9abdd502b2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![11681792,0,93454336,25395200,0,0,11681792,97517568,101580800],![23363584,12697600,116817920,38092800,23363584,23363584,23363584,101580800,105644032]⟩
private def d16 : Tree := packed [0x1d5f0c40485c012d48001c080c02a329180800b05c9808001d14105c980800d,0x1c48202f693dc028fa39c06a6d3c406a6d2840396e1dc02e0819c058fe18405,0x1d4cf9a99ad0ab7aee8a0eb0eddafb3e8eb06a6d09406a6d6c406a6d5c405e0,0x1eb08b2e9f48d9505ecaec0ec950797eaa6939501a1c88b82d759aecff1ad01,0x191099d809414a3848204c9c3dc19c3c40983c3841d0383c0800a088e8ae480,0x19abd955aa7fec1ef11dfe8a789ef1adacdcec0eb0fd5ee93e8eb09b78fd0cc,0x1e48205a493dc03aba38405a491dc03aba0841185c023e38023e0802512968c,0x19507edb180f189019191dbb98906d6c09404b8e6c202d0d6820795b5820ca9,0x1800e06d6c380fdf71581aae789eb09828ee8a0eb01a6cfb3e8eb119eceaaac,0x18401c3a18401c3a0c43890c0260f91c0800c0383c0800a329180800b05c980,0x1d0cc9505e48fd0cc9107dbd09401c2b48202f283dc09e39c07dbd3840782a2,0x1e8a789eb1aa0aa99d1ab11ee8acdb9ab03a6ecb4e0eb01f7ecf3e8eb0286af,0x1a3dc07d1c3841c01f1e9f48dd50baaeec0ecd528aaa693d50cb0e78789ef6c,0x1cec0eb0f90ce93e8eb11f98bf7bd950aa4eeaaac910984d09414e0a482058a,0x103d580c403e8e08428c0c0250f91c0800c28e7fec1ef11e0e8a789ef1ab08d,0x19507bdf09405a3948203c5e3dc62a39c07bdf3840587a28403c5e1dc62a19c,0x189eb0d918bb3b1ab0a9debedb9ab0affedcec0eb08c98e93e8eb0ec9ceaaac,0x105ccf1dc0786e0840784800780c02405edc9f48dd503958aa693d505f9a9c7,0x1638df5e48903c0f0a38907b8a09418860e9cb48205ccf3dc05f8b3845aa284,0x1f70e8dcae789eb1386aee8a0eb09b2cfb3e8eb0dc8cad0cd950bdeed83bc95,0x110d6e2a605e0f28469818405b3c0e60493f0a604b7a0c271a0c02b6380dacd,0x105e0f0943f96c23f96827eb5823f94840389f3dc3eb39c05e0f38419f6d2e6,0x19abcd706a2e8a789ef53eae789eb01faafd0ccd5048fd0cc950693efd0cc91,0x10383c0800a329180800b01e1a3dbcdd70199e3e0d3d703cd858199ef07c5cc,0x103b5f3dc0883938401b2c1c201b2c0c207e5c033b38033b080270f91c0800c,0x1a4ed9eacd507c78fd0cc910883909405ca96c202e5868201b2c5c20ed38482,0x108c38cb4e1ab05b6acf3e9ab1099ccb4e0eb0aa7ccf3e8eb0a86ad9ead9505,0x109bdd48206d993dc30c39c0abbe38422f5c024028cc6e4e1ef10dee78789ef,0x18eaaac95088eaaac9101facca0e3910ffdb180f1a907a7f1dbb9a90abbe094,0x1abecb4e0ef08d5cdcec0eb07f9ee93e8eb0693cbf7bd950dcae9c4ccd30daa,0x1e6a0e6048d80a601a7b0840394807bd0c02f12cbe8a789ef02abe9c789eb02,0x1b39c01e9a38409edb2e609f082a605b1e28404c2b1dc01feb19c05b1e18406,0x1d50aa6ceaaac9505b1e09435a6c208daa5e608cd85a633958204c2b3dc01fe,0x1e2f703d6e6b789eb03a780dacdf701bdc1b9d3f702b3abf7bd9502f68bf7bc,0x19c0abef38418e19c1c85c0225da6caa5d706a6caadb701d3adb983d779ef95,0x186afa8c9a909a6acb490eb05f48cf6a8eb0abef09407cd948205d4d3dc08e3,0x1ef05e2ad9ead950f85caebbcd30ba9afd0cc9527cb9ab2d314d9cedac1a90b,0x114fde8a789]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![11681792,12697600,93454336,25395200,0,0,0,97517568,101580800],![23363584,25395200,116817920,38092800,23363584,23363584,23363584,101580800,105644032]⟩
private def d17 : Tree := packed [0x191dc0789a1840789a0c454f0c02105c9808001d14105c980800d05c980800f,0x1bcad83bc950789a09402f6c6c402f6c5c4049e93dc0789a3c40789a284049e,0x1c0028690c0280e92cc9abd9508a5cda789eb12ee8f80d0eb0b88afcdb8eb08,0x1f7e38407e0e2e60590b2840680d1dc0590b1843c80e601efc08415f6c003f5,0x1d4890590b09407fcf6c207abf5e601fab5c20682c58206f4e4820680d3dc02,0x180800d06c1edbc95d70cb5c8ddb9eb07a3ada789eb0fe0ad83bc9502e2edf5,0x18406c3b0840184804990c025098ac0800a329180800b05c9808001d14105c9,0x103a5f3dc0292d39c059ca3c401a7938406c3b28403a5f1dc0292d19c059ca1,0x19510a7908280eb0fd6f0d3e8eb06cbed83bc9506c3b09406c3b6c406c3b5c4,0x18409cf81dc03bef19c05a184169084648020c02a08c089f48d9508ec8aa693,0x18df5b48907f4a0f08389088ac0940ed5c209cf83dc03bef39c0ed38201cad2,0x1d51aa88b83b507dad19be0eb099cd1f3e8eb19b58bdccc9508f18df5e48953,0x1039fe19c2108c780dacdf72fa7cdddd52fa7cdddb507a1c1b9d3f71aa88b83,0x10af3f1dbb8cb06c6b3a7a0a909d480940993f3dc039fe39c05d2840993f1dc,0x1e3f718e7ad83bc951af180f1a90af3f1dbb9a907b7d180f18907d2b180f0cb,0x1d0e614c7d0a659c0c403d5e08475c0238034b0c0290baea380fdf707f9c3d4,0x18401fff3dc01a6d39c04afa38404afa28401fff1dc01a6d19c04afa18414c7,0x1bcd505e4eb80e39504afa09404afa6c402e0c5c401ced58402c094c401ef94,0x105c78ad0cd9503ffed83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![0,25395200,93454336,25395200,0,0,0,97517568,101580800],![23363584,50790400,116817920,38092800,23363584,23363584,23363584,101580800,105644032]⟩
private def d18 : Tree := packed [0x1059bd19c06c2f1840de4b0e610c4a0a603e5c0840fa5c00f948001fab0c02e,0x1f09402c6c202c58202c482029fa3dc05a0939c03e7e38406c2f28402a681dc,0x102dfc1d6acc90e81d6ac8908d9cae7939508d9cae792d505d7aae7929506c2,0x1f9bdf302dfb090dde72db086cbf30790ca9f99eb618380fdf702dfc1d6ad89,0x1028d8f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![0,0,93454336,38092800,0,0,0,97517568,101580800],![23363584,50790400,116817920,50790400,23363584,23363584,23363584,101580800,105644032]⟩
private def d19 : Tree := packed [0x1c02905c9808001d105c98080019d05c9808001f34305c98080090c8e80800a,0x1d3dc04b9939c07d6e38407d6e28402ade1dc0681e19c03faf18414f5c05c90,0x1a904e7b3cff0ab02f1ed83bc9107d6e09405d886c405d885c405d884c403e6,0x193950994caa692d50994c1cd9aab03fdcae789ef02c78fb3e9ad0aecd3cff1,0x105c980800d05c980800f068780800a0ad287cddcd7028a81cd9ba90994caa6,0x1dc0e839c08d7c38408d7c28402eac18402eac0c468a0c02305c9808001d141,0x11497ef80d0eb0ca6efcdb8eb029d8d83bc950a85ad83bc9108d7c0940582d3,0x1c0280ee3cc9abd954aacc0d3950bda8ae789ef03bdece691eb0297ada789eb,0x183dc06f7c3840e89c2e60380a28401d7f1840e89c0a601ed80c221e5c02480,0x1bc9102e880f082a92693a7a0a906f7c09402b9a6c402b9a5c401e9d4820598,0x1e789ef02b5accd90ef0697ad8db8ef0783af80d0eb05a2ad83bc950bf38d83,0x1c03cb0c02e329180800b05c9808001d14105c980800d0789e7cdddd701f2ca,0x1b38417caa2e60583f2841dc1dc02cfa19c02c4b1840287f0a601f790c209a5,0x1dac08de38906daf09405d196c40591b5c403cfb4c405cd93dc02b5f39c04d8,0x1d708ad91da99ad02cd91f3e8eb0adfad83bc9101b9edf5e4894a8df5b48902,0x1cdddb501b6c5a7acf709f3a7cddcd70293c1b9d3f77fa88b83d503e6e88b82,0x18bf3a7a0890a81c09409bf93dc03af939c05f28401e981840898c0c2253b87,0x107f6b180f1890ba7b1dbb98901f591dbb8ab02d9b3a7a0a903889180f08b04,0x1f705cacee8a0ef0ae6cfb3e8ef02cdad83bcd102cdad83bc9514c28d83bc91,0x137e19c43d18407cc80a643d0c407e5c013c0c02b0be48380fdf7089fa3d4e3,0x10a80d09401a986c401a985c443d4840799f3dc02a2a38407cc82e601cfb284,0x1bc9501f8ed83bc910c9f9180f1a9089791dbb9a9068f9180f0ab1791dbb8ab,0x1e789ef01caeee8a0ef06b08ad0cd950599ed83bcd50dd1aad0ccd307a1ad83,0x1e9e1dc01a4b19c2fe18409d5b0a60490808418e5c008a48018e0c02d11af8a,0x1018ee08de28b088aa094029f86c408e9e3dc01a4b39c04908384028da28408,0x1acd505a6adf5b4c90a9fedf5b4a90da6eab6ac9502e2a08de2cb56c08de2ab,0x183d4e3f704a0c1dfa3e903b2cfe789eb4d93cff1e90aa0aab6ad9504f88ab6,0x1ebb1dc08b9919c019e918405e4a0e610f4d0a60ee3802404dec380fdf70396,0x192d502a1c2b492c90ca4c8a7929507a4a09403ebb3dc08b9939c019e928403,0x180fdf703e9a3d4e3f70af3a1d6ac8906efa8a7939502a1c2b4938906efa8a7,0x10adfc3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![0,0,116817920,0,0,0,0,97517568,101580800],![23363584,50790400,140181504,50790400,23363584,23363584,23363584,101580800,105644032]⟩
private def d20 : Tree := packed [0x1c4e5c001b7e4800397e1c0018fc0c022068780800a0c8e80800c0c8e80800a,0x1c6c205bce5c2079ee5820cdbc482039fe3c4039fe284039fe184039fe0c401,0x18ac0c025068780800c10a3a7fec1eb0fd3c8a789eb039fe0a2039fe0940cdb,0x191c3c40391c2842ee1dc03e1e18403e1e08401c095c001c2d48003ac81c001,0x1c3d29eac955dd29eac8503e1e0940ef696c207d0f5c207a5a5820ef6948203,0x181c001a1c0c02405c980800f01a0c5e789fb12ee87fec1eb11a1a8a789eb07,0x1019da3dc04b1e38404b1e284019da1dc04b1e18404b1e08434e6c034e5c058,0x1b281eb0aef8ae789eb0b9e8fd0cc9504b1e0940eabf6c20eabf5820eabf482,0x1808001d108bd80803f3da3808003a305c9808001904409d8e680d9eb10f3ca,0x1f2a604e0f28402e681dc76e19c04e0f18401b9d08404f5c001ea80c02b08bd,0x1f7f5a667a5c2038be58203f3848202e683dc76e39c01b9d3840cf8f2e608f7,0x1a7adf702d0a5eff3f70aad8fd0cc9504e0f09403ad86c24686820cf8f5e608,0x1c02105c980800f129580800c068780800a0382a2d3fdf70ad9a5c1c9eb7c85,0x1b5d09410a796c210a7958210a7948201c2a3dc05b5d38426b6c03c85c062b1,0x107f4e8a789ef12cfcab281eb0dfecae789eb09d5efd0cc95049a8fd0cc9105,0x12d08bd808001d108bd80803f3da3808003a305c9808001904402f6c7fec1ef,0x15be39c0190838405c6a2e607dac2a65fa18405ded0c201e48036a3800ef080,0x1cdf09401e4c6c209eed5e607dac5a601e4c5c201bdb4c204a1a48204bfc3dc,0x103d08fd0cc950986cfd0cc910294aedac1a90ae0eedac189058ecfa8c98907,0x180290383e5a7adf707f489f48cf70283e5eff3f712e7fec1ef0dcac8a789ef,0x105d0b58205d0b48207df83dc03b9e38448818405d0b0c214e5c014e38014e0,0x1ab05b1f1dbb8ab0ec8b180f08904d8b1dbb88909d2909402e896c202e89682,0x1cd83bd9106f3cd83bcd508cacd83bc912891dbb9892891dbb8c9088fd180f0,0x1b180f0890a90c09409d2a3dc09d2a1dc1a0cb0e7cdddf71294aae789ef06f3,0x10c8e80800c14a187cdddf713a4cd83bc9508d9b1dbb9a90e97b1dbb8cb17ea,0x1c1dc05b3a08451b6c03be5c06281c02105c980800f068780800c129580800a,0x1eb09d1cfd0cc9504988fd0cc8505b3a094109ff6c2109ff582109ff48201c1,0x1a305c9808001904402f5a7fec1fb07f1a8a789fb12c7aab281eb0df8cae789,0x1a606f7f0841ca48034b38014e0802c08bd808001d108bd80803f3da3808003,0x1b5a604bc85c26284c203da848204bc83820ef28403cfd1dc09aab0e609ff90,0x1c3ecb4918b05d7ecf6a98b06a6aedac08b06f7f09406c286c2038395e602ae,0x10dd1c8a789fb03cbcfd0ccd5018eafd0cc95079fafd0cc850286ccb491ab05,0x1b8cb17eab180f0890a90c09409d2a3dc09d2a1dc1a099689f48df547fec1fb,0x1f5c021f48021f0c02a14a187cdddf713a4cd83bc9508d9b1dbb9a90e97b1db,0x1dbb8ab1d91dbb88b0c9b909475f28406f6c1dc02e9b1840ba5a08443e6c021,0x1a1f180f18912c0d180f0cb0c90f1dbb8cb73b180f0c905ed9180f0ab02ef91,0x1fb0fddcd83bda503f38d83bd95049acd83bcd50ccccd83bc9565b1dbb9a901,0x1e7b3dc74f39c0ae7b1dc74f19c2201ebe7cdddf703cf8ab281fb12fbcae789,0x1b8cb0189d1dbb8ab02939180f0a902939180f08b1382d180f08909f4c0940a,0x18b83f701e9eab6ad9501e9eab6acd513e58ab6ac950ad3f1dbb9a90ad3f1db,0x110e0e7cdddf70388a8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![23363584,0,93454336,0,0,0,0,97517568,101580800],![46727168,12697600,116817920,12697600,14729216,14729216,23363584,101580800,105644032]⟩
private def d21 : Tree := packed [0x158d0a208f9e0940b96c21ad3c41ad28414c18414c0c475c00791c00790c025,0x1a789fb0181e3a789ef36a7f3e8fb2dc7f3e8ef23e7aa80d0eb1fffcab3e8eb,0x10defd280fd9504bb928b8395109b80e789ff6d83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![23363584,0,93454336,12697600,0,0,0,97517568,101580800],![46727168,12697600,116817920,25395200,14729216,14729216,11681792,101580800,105644032]⟩
private def d22 : Tree := packed [0x1e0e09406e0e3c406e0e284059bb184059bb0c421a5c001d1b1c001e6a0c025,0x188a789eb15da8a99d0eb14b8eacdb8eb029c92a792953af2a792912bc0a206,0x1e79280fd9504db928b839501c0c5cb81ef01caa5e789ef058ae7fec1eb05ac,0x106]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![23363584,0,93454336,12697600,0,0,11681792,97517568,101580800],![46727168,12697600,116817920,25395200,14729216,14729216,23363584,101580800,105644032]⟩
private def d23 : Tree := packed [0x1018df1c001d4c0c02403c1c08001d14103c1c0800d329180800b10db808009,0x19403e1e3dc30839c06b7a3c406b7a2c403e1e1dc6c919c04e881c404e880c4,0x1aaeff395039ec5e789ef09d088a789eb14de8cb4e0eb0ca5ccf3e8eb06b7a0,0x1b180c401bfe1c001d9f0c02703c1c0800e0bfcaac0fd9507c3cf8ddc9501d2,0x10ba18482038393dc19839c06c3e3c406c3e284038391dc43c19c05b1818405,0x1e789ef09c2a8a789eb1586ccb4e0eb0d8bccf3e8eb06c3e0944fe6c44fe5c4,0x135c040c0280383c0800a0cb8cbfacd950686b0c7ac9501818ca2839502a5e5,0x10494820285c3dc01e8939c0f93c40f92840286d1dc01ebb19c01c18401c0c4,0x1c5e789ef04ea80d0ef1f93cb9b80eb1cdcebd3e8eb08dea09403f6c403f5c4,0x120098ac0800c0b93adb49d95048b9280fc9509a1add4e395119ec0e789ff16,0x19506f1909402d4f3dc06f1938403b8d28402d4f1dc06f190840de5c00de0c0,0x1b49d954586e4e1eb0d9da78789eb189fcb9b80eb0fd0cbd3e8eb05c1b0f7bc,0x182038aa3dc079cf38402b4a284038aa1dc079cf08413a5c00ec0c0210dcb8d,0x1169facb4e0eb0e93ecf3e8eb0de6ad9ead9506e7efd0cc95079cf0940289e4,0x1d1c001ec80c02403c1c08001d14103c1c0800d01d0e7fec1eb0ce988a789eb,0x1dd83dc06d5e3c406d5e28402dd81dc31a19c05ac818405ac80c42085c001d6,0x1e789ef4da7fec1eb0a8ae8a789eb158f8cb4e0eb0d808cf3e8eb06d5e09402,0x103c1c0800e378cc0803b108dc08037420d8cece7ad9505d991b48c9502d3e5,0x1f4e1dc26f19c04bab1840fc180e60d8de0a604bab0c401bdd1c001c380c027,0x103ccecf3e8eb05c0b09401d886c20794b48201f4e3dc05c0b38405c0b28401,0x1950591d0f4acd5028be5e789ef03a587fec1eb098088a789eb07abecb4e0eb,0x1f58212cbc4822ec3dc03dfc38441c5c00188f1c0200383c0800a09d8cde0cd,0x1e4e1eb11afc78789eb06dbf29eac9501c0929eac9103dfc09412cbc6c20385,0x1dc0385f18403cbf0842ed5c07fb0c02502e3a5cb81ef04dbe5e789ef13e7c6,0x1a8eb03cbf094108896c21088958210feb48259a3dc03cbf38403cbf28459a1,0x1b2a7fec1eb08cf88a789eb52aec4cd9507f890f7bc95018babe7a0eb618ca6,0x101d680c02403c1c08001d14103c1c0800d3291808003a3410ea6e4b389eb10,0x1e5c406d3e3c45f82c405f4e28473d1dc04ecc1c404ecc08404a5c001a591c0,0x1ceca80d0ef12c58cb4e0eb14d0ecf3e8eb01b6b0a206d3e09406d3e6c406d3,0x1c02903c1c0800e31c3c0803b15d6c080374207f5ece7ad95089ecd8b839503,0x1dc018e919c01f9b1c401b4c1841af9e0e619d8b0a603adf08474b1c0018eb0,0x1ef04c6c09403c486c403adf4c401a893dc68a39c04c6c38404c6c28401b3a1,0x1cde0cd9502d0b0f4acd503f8accd93d548edfff3950284e5e789ef2cca80d0,0x18201f8d3dc07e4b3840ab5c01f098ac0800c0383c0800a03e8eca7cdd502b3,0x11f9eca80d0eb179ccab3e8eb03f1b29eac9107b0a207e7d09403a09204bcd4,0x1c48202d8a3dc08ae938410e5c01d0f9eaf9a9d953fcfb283950fc8e4c789ef,0x1ef1dc88b9b80eb14d4cbd3e8eb10c8aec4cd9505c4f0f7bc9108ae9094079a,0x18409aae0e606e480a6058ff0840385c0019dc0c02c4885cb81ef1094a5e789,0x12f85c42f84c401f8a3dc3cc39c0189b3c4058ff28401f8a1dc3cc19c03a2a1,0x1eec4cd9502e6efb6acd50189f0f7bc95058ff09441b68415cd95e611de85a6,0x12585f3cdf5098a84c789eb05a18ca7cdb502c78ccd93b512e8a789eb038b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![23363584,12697600,93454336,0,0,0,0,97517568,101580800],![46727168,25395200,116817920,12697600,14729216,14729216,23363584,101580800,105644032]⟩
private def d24 : Tree := packed [0x1e3c43eb2c4068db284068db18406cbe08401c9f1c001e4a0c02205c980800f,0x1e8a789eb14ea8a99d0eb13caeacdb8eb02e792a792952ab0a206cbe09406cb,0x10d329180800b10db80800906d0b280fd9504b5928b839506b6e7fec1eb06e0,0x11ee19c06a5818406a580c4019dc1c001cfe0c02303c1c08001d14103c1c080,0x1e0eb0bb48cf3e8eb06a5809403e393dc1ee39c06a583c406a582c403e391dc,0x1c0800e0c80eac0fd9507c6af8ddc950186eaeff3950cca88a789eb14a3acb4,0x1c42ed2c4068db2840392c1dc06bc818406bc808401bdd1c001d980c02303c1,0x189eb14edacb4e0eb0bfeacf3e8eb06bc809419b6c419b5c40392c3dc06bc83,0x1e18407e0e0841f80c023098ac0800a0cf88bfacd9506a590c7ac950cc5a8a7,0x114e2cbd3e8eb04d3d29eac8507e0e09474c3c474c28402a9e1dc48819c07e0,0x180fc9503c6add4e3950dd8c4c789fb7d86e4e1eb6ca78789eb1b8c8b9b80eb,0x101b69284038a91dc0ae19c088ad184088ad08430c0c0210ce18db49d952ab2,0x1eca8a789eb1a87ecb4e0eb119f8cf3e8eb0694b0f7bc85088ad09401b693c4,0x12103c1c08001d14103c1c0800d0fe78db49d9543edd4e3950da985e789fb02,0x1d3a3dc06c5f3c406c5f28402d3a1dc06c5f18406c5f08401cdb1c001e7c0c0,0x18c95018a87fec1eb0c81e8a789eb14b4ccb4e0eb0cc8ccf3e8eb06c5f09402,0x101abb0c02503c1c0800e378cc0803b108dc08037420cd4ece7ad9505ddd1b4,0x1e5e38404eae28401c5a1dc048cf18411a1e0e60ecbe0a604eae08401b7d1c0,0x1d2e8a789eb028eecb4e0eb04eae09404a5b6c205ace48201c5a3dc0583c404,0x1c2f184029aa0840184f0c02307848de0cd9505dc90f4acd506cdc7fec1eb0b,0x1d8a5e61af4e5a60187e5c40187e4c404e9e3820187e28401c8e1dc66f19c03,0x1e38ed9fb07b78ca7cdb504ac8ccd93b50391d29eac85058ad0940187e6841e,0x18401aba1c001dde0c02503c1c08001d14103c1c0800d3291808003a3410885,0x1c40589d5c43993dc06a783c406a782c401d591dc018e919c06a7818403a2e0,0x102bae8a789eb14aa8cb4e0eb11fbecf3e8eb02b7f29eac8506a780940589d6,0x1800e31c3c0803b15d6c080374208d3cce7ad950686cd8b83950182f1c0d295,0x154b19c04bab1841af480e617e6e0a602fef0840180d1c001a4a0c02703c1c0,0x104bab094039bf6c4039bf4c401b1d3dc54b39c04bab3c404bab2c401b1d1dc,0x1cdd50297ede0cd9502e3b0f4acd502f0cccd93d56c8dfff39502bd88a789eb,0x1838202ddf28401a091dc7ef19c04e9a1846ea08430a1c043c0c02904a9cca7,0x1e9a09404a796841aafc5e61a9085a604a795c402ddf4c43a93dc2c939c02d0,0x105adcccd93b50184a5e789fb01e8ca80d0fb01aa8ab3e8fb02c0b29eac8504,0x105aecca7cdb574af9a9d95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![23363584,12697600,93454336,12697600,0,0,0,97517568,101580800],![46727168,25395200,116817920,25395200,14729216,14729216,23363584,101580800,105644032]⟩
private def d25 : Tree := packed [0x1068de1843ec0c405cf908401c7b0c025329180800b10db80800905c980800f,0x18de6c4068de5c401c183dc0196e39c068de3c4068de28401c181dc0196e19c,0x19d9507b6edd4e3950dc6accd90eb12d2ed8db8eb03828fd0cc95068de09406,0x184019ba1dc04aac18402da90840aa5c001a3b0c022099ce7fdf0eb0792adb4,0x1cfd0cc9504aac0940ee5d6c20ee5d5820ee5d482019ba3dc04aac3c404aac2,0x1c1c0800d3291808003a3410db786aea9eb10d7cab281eb0891eae789eb0b8b,0x1a7d19c05cff184068ec0840285c00189a1c001b890c02503c1c08001d14103,0x1c094068ec6c4068ec5c401ddf3dc01a7d39c068ec3c4068ec28401ddf1dc01,0x1a3ace7ad9503bbef8ddc9507c8ed8b839513b4cccd90eb12d5ad8db8eb068e,0x119c990a6049e90841585c06dd1c0018e90c02531c3c0803b15d6c080374207,0x1c401a1b3dc7e839c049e93c4049e928401a1b1dc7e819c03f2e18419c990e6,0x18009058faca7cdd505a9accd93d502c2efd0cc95049e9094049e96c4049e94,0x19184069c908401cab0c02503c1c08001d14103c1c0800d329180800b10db80,0x195c402bff3dc01f1c39c069c93c4059ce2c47fb28402bff1dc01f1c19c069c,0x18ddc9508a28aeff3950be28ee8a0eb10948fb3e8eb069c9094069c96c4069c,0x1e08436a0c024098ac0800a03c1c0800e07a98a98b0eb07f9aac0fd9504ffef,0x1d7d5c402ef93dc61e39c06e3e3c406e3e28402ef91dc61e19c06e3e18406e3,0x1a9c789eb13f6cdcec0eb0efeae93e8eb05deafd0cc9506e3e09403d7d6c403,0x1841499e0e61485f0a60596808433e0c0250b928bfacd9503f98ca283950698,0x1e6c402e7e4c402ead3dc60c39c059683c40596828402ead1dc60c19c059681,0x1d503a78aeff3d504dccae789eb05d5aeaaac950399efc7a0ab0596809402e7,0x10384d1dc06c7d184078fe0841cc0c020098ac0800c098ac0800a08c68ac0fd,0x18cf3e8eb0dcdad9ead9506dbafd0cc95078fe0940384d3dc078fe384489284,0x1b9b3840491f1dc0ef5c01e01cde7fec1eb0cd1c8a789eb15f6ecb4e0eb0dfa,0x10bfeee93e8eb0e9ccbf7bd9508fa8eaaac9507b9b09406b5f4820491f3dc07,0x180a604dfc0840dd3802fc0c02c01bbe998a1eb0db789c789eb14f3edcec0eb,0x1dc01af839c02def3c404dfc28402a7b1dc01af819c04dfc18411c9b0e60fdd,0x1ab04dfc0944f96c403f6968406a395e6088fd5a602c4d5c402c4d4c402a7b3,0x1a88b83f534cae789eb059babf7bd9504ceece8ccd50380cca0e39524cfc7a0,0x1f3f1840ddac0e609d9e0a60584e08404b5c001c4b0c02c01b087cdddf502d1,0x1c274e5820383d48202c8a3dc44839c028793840584e28402c8a1dc44819c03,0x1ad950590cfd0cc9535edc0e3950584e0940686c20ddac5e609d9e5a6028ef5,0x18003a3411bc5a6ddf501a7e5efa3f50a95c5e5e9eb04b8a9f48df504e0cd9e,0x19c04c4b184049ff0841af1c03f90c02603c1c08001d14103c1c0800d329180,0x104c4b5c404c4b4c401c7f3dc019c939c019c938204c4b28401c7f1dc019c91,0x105ef8bd8a3b5038fefd0cc9504c4b0945aa6c403eaa68418d6d5e618d6d5a6,0x104f6808404e5c012b1c038a0c02a31c3c0803b15d6c080374205d28badddb5,0x18d839c04f6838404c3d28401b4c1dc018d819c04f6818415fbb0e615fbb0a6,0x1f08da0f0ab03dcade7b8ab04f6809404f686843495c404f684c401b4c3dc01,0x103ce8ca7cdd505b5eccd93d502b4cd9ead9502e98fd0ccd54e8dc0e39503]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![23363584,0,93454336,0,14729216,0,0,97517568,101580800],![38092800,12697600,108183552,25395200,29458432,14729216,23363584,101580800,105644032]⟩
private def d26 : Tree := packed [0x1948203b4838403b4828402e6c18402e6c0c401c391c07490c022068780800c,0x1d685e789eb05978a80d0eb04adeab3e8eb02a2f0a203b480940ca0d6c21183,0x1a1c001a590c02405c980800f02cbd1c0cd95019ae396f1ef0eb8a5cb81eb0f,0x1b6c20fe5f48239c3dc04a1e3c404a1e28404a1e18401e1f0c402bff08401cc,0x189eb03c18a99d0eb02fa8acdb8eb06ded29eac9573929eac9104a1e0940cc8,0x10ed3c0800903c1c0800e0ac4c0800d01e591c0cd9510f187fec1eb10e3a8a7,0x19da384069da284019ec1dc1de19c05b6c18405b6c0c401bbb1c001d4a0c023,0x187fec1eb07a088a789eb17c189b0d1ab12b6a9e0d9ab069da094019ec3dc06,0x10193c0c0293089c0803b410b82d0a7bcd503f591e18c9501cdc5e789ef03cd,0x101b481dc0187919c01ff81c401d4c1841baef0e619c7a0a603d3b0847aa1c0,0x1e8a789eb04a9f09403b7d6c403b7d4c401b483dc6e939c04a9f38404a9f284,0x1d502a3ed94ad9502e890a7bcd503d4ac83b3d565cdb6939501ad85e789ef37,0x1e18405c8e0c401d9f0c0250383c0800a3089c0800b0ed3c0800903d2cbdadd,0x1e7d6c20ae584820288b3dc27b39c05fe83c405fe82840288b1dc36f19c05c8,0x1e18c9501efcdb693956ac5e789ef15aecb9b80eb0fa7cbd3e8eb05fe809401,0x1c38402dbb1dc06f0c08422098ac0800c0ee0e3e889eb0adbcd94ad950490f1,0x1eb0e9a8bd3e8eb05c8b0f7bc9506f0c09401efa6c205f7948202dbb3dc06f0,0x1edecd53386e4e1eb0dae878789eb0297a9c9d1ab01c7c9faa9ab16b9eb9b80,0x18c81dc6fc19c0efbf0e60efbf0a606b1b08426b0c0280ccaad94ad950185ce,0x19506c88e8dd0ab06b1b09403bca6c4038c83dc6fc39c06b1b38406b1b28403,0x1a789eb04c4cb9aa9ab04d08cb4e0eb06ececf3e8eb15ee8fbcd50682afd0cc,0x12fd08438d1c04ca0c02807e18aa18dd503858d94ad9503dc8ad0d3d501a688,0x196c38404f5a28401dfa1dc01b6819c01eeb1841de6f0e619bea0a601bed0c4,0x1068de5e789ef5ceb9ab0eb04f5a09401eeb6c401c084c401dfa3dc44d39c03,0x1283089c0803b4104a9abdaddd503f2cecdfd9503bed0a7bcd502d88c83b3d5,0x18401f6c1dc01b4819c01f381841d8280e61aa7c0a601f3808436e1c04aa0c0,0x1288ab3e8ef04f1e09402d496c401f384c401d083dc56e39c02d7f38404f1e2,0x1d503ed8ecdfd9503a090a7bcd503b38c83b3d504bba5e789ef019a8a80d0ef,0x10184b0c40181c0843ac1c04de0c0283089c0803b0ed3c080374203f18bdadd,0x149e39c02b6c38404e6b28401d7f1dc01b0819c028681841eadd0e619a790a6,0x1ec83b3d54feee8a39505c185e789ef04e6b094028686c4028684c401d7f3dc,0x104deabdaddd502f4cecdfd9503aff0a7bcd502bd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![23363584,12697600,93454336,0,14729216,0,0,97517568,101580800],![38092800,25395200,108183552,25395200,29458432,14729216,23363584,101580800,105644032]⟩
private def d27 : Tree := packed [0x1dc03efd18403efd08407d6c001bed1c0018ec0c02205c980800f068780800c,0x1b29eac9560929eac8503efd0940f9bc6c20f9bc48203d783c403d782843081,0x1800903c1c0800e0ac4c0800d31a5e789fb13b3a7fec1eb12b288a789eb07df,0x190a3c40690a284019bb1dc0690a1840690a08401c6c1c001df80c0210ed3c0,0x1e7fec1eb08b8e8a789eb16f389b0d1ab11f989e0d9ab0690a094019bb3dc06,0x19084019581c001aa90c0283089c0803b410addf0a7bcd503f9b1e18c9503e7,0x1d0e3c45392c403fdd284028291dc18819c04d0e1841da4c0e6148990a603be,0x1b693950782e8a789eb04d0e0946ab6c4258684018fb4c4028293dc18839c04,0x13089c0800b0ed3c08009059dabdaddd503a2ed94ad950484b0a7bcd50191cd,0x1f0940490e6c202bb93dc0297e39c02bb91dc3ab19c07ccf08422098ac0800a,0x199e4c789fb03d0a9c9d1ab04d1a9faa9ab1884ab9b80eb1099cbd3e8eb07cc,0x1938023b0c0280ce2cd94ad9504f6b1e18c950184edb6939502a7af86f2d50f,0x19c7cb3c47cb28402f2d1dc3d819c05f2c184179ef0e6179ef0a605f2c08418,0x14fcae3b1ab01a9ab9aa9ab04d08e8dd0ab05f2c0947cb4c402f2d3dc01f3e3,0x12704cacaa18dd505e5ad94ad9506908eedecd50284cad0d3d509eca5e789fb,0x181c28401d981dc49819c04aca1841eb6d0e619a5b0a652b0843cc1c04df0c0,0x105cce5e789fb04e7f0940281c6c40281c4c401d983dc01b0f39c0281c3c402,0x13b4104e1abdaddd502f6cecdfd9503b290a7bcd502b9cc83b3d550aee8a395,0x181dc4be19c04ccf1841ea4e0e619b4b0a657a0843b91c04dc0c0273089c080,0x1fb04e580940290d6c40290d4c401d683dc01aeb39c0290d3c40290d28401d6,0x1daddd502f1aecdfd9503ac90a7bcd502c88c83b3d54faee8a39505a8e5e789,0x1a4b0a604e480840cb6c037b1c04db0c0293089c0803b0ed3c080374204d8eb,0x101aee39c028aa3845db2c401acf28401d6b1dc4ac19c04e481841e9ec0e619,0x1ec83b3d54faee8a39505b3c5e789fb04e48094028aa6c4028aa4c401d6b3dc,0x10e0ac4c0800d05c980800f04da8bdaddd502f28ecdfd9503acf0a7bcd502c1,0x193c406ea928402a9e1dc06dea18406ea908401e1e1c001f8d0c02603c1c080,0x1eb0be6cd8db8eb07cbafd0cc9506ea9094019d86c20ddc948202a9e3dc06ea,0x1fd9502fdeab281eb09a58ae789eb02ad8be4e1ab01becca0d9ab1183accd90,0x1c403fe808402e5c07181c00193d0c0260ed3c0800901b1ad94add509abaecd,0x19c04aab38404aab28401b591dc018dc19c04aab18418c990e618c990a62cb0,0x105c5cc83b3d502eaafd0cc9504aab09404aab6c404aab4c401b593dc018dc3,0x1819c06a8d18406eef08401b5a1c001ea80c0273089c0803b4105aaabdaddd5,0x19406eef6c405b984c40298b3dc01db839c06eef38406eef2840298b1dc01db,0x1efd0cc9501d5eb9ab0eb0195ebd6a8eb149dccd480ab13e78d97b8ab06eef0,0x1263089c0803b0ed3c080374207d28bdaddd577eecdfd9508ca8c83b3d504b0,0x106d8a2840297e1dc01dad19c06c8c18434e0c406a3c08401bec1c001f3c0c0,0x197b8ab06d8a09406d8a6c405d4c4c40183e4840297e3dc01dad39c06d8a384,0x19ed0c026089debdaddd508c7ec83b3d504afcfd0cc951593acd480ab14a6ed,0x104d3f28401d091dc37c19c04a1f1841ab4d0e615d4f0a604bfd08402f48001,0x1cdc0e39504d3f09401a7b6c401a7b5c401a7b4c401d093dc37c39c04d3f384,0x106d8e580c9eb07c18d9ead9503a0afd0ccd502d5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![23363584,0,93454336,0,14729216,14729216,0,97517568,101580800],![38092800,12697600,108183552,12697600,29458432,29458432,23363584,101580800,105644032]⟩
private def d28 : Tree := packed [0x1c421b28423918423908401f1c6c001a885c001fbd1c00a90c02905c980800f,0x10680a5cdb8ef14b6c7e690eb158ae88db8eb7eb0a2078090942285b48221b3,0x1950789c5cb81eb06e7a5e789eb07aac5b280fb0683e5cdb8fb07aac5b280ef,0x101d1410ac4c0800d01dd81b1af9501dd81b1a79506ac80b0b795029dc18987,0x101bd93dc01b5d39c01bd91dc01b5d19c1d3089c0800b0ed3c080090ac4c080,0x19adc9508adcee8a39510daa0e789ff21b4aa80d0eb1eeb8ab3e8eb08ad9094,0x1838203f8828203f2f1c203f2f08209a5c00198c080250ac2aecdfd9502fab3,0x1eb01ace0a203a98094079bf0920bd5e6c205ae85c206a7e58214caf48203f8,0x187cd950aa396f1fb0694a5cb81eb09a7a5e789eb0a88e9e0e0eb07e1aa94c8,0x182048ab382048ab28203e691c203e690820194d080253089c0803b4104f4b0,0x1ea94c8eb018ef0a20496e09406f8f09208f6f6c208f6f5c204a7e4c212bcc4,0x102c2a396f1fb0ec3a789fb02888396f1ef07d0e5e789eb0fd389e0e0eb0c87,0x17ba1c0200383c0800a0ac4c0800e3089c0803b0ed3c080374207d0d087cd95,0x1ab13fec8e6f0eb0fb78993e8eb78a0a207e2c09435b09210dfc6c211dae482,0x187cd9563f0a7bcd507a190b9d2d50edaa0e789ff0fe1c8c8a1ab11ddc8f3f9,0x1108bc6c21181f48247c1ce02b5f38202b5f28276b080250383c0800c08e5d0,0x1a1ab0eb1a8f3f9ab12ffc8e6f0eb0f84a993e8eb64c0a207a2d09405bed092,0x19b839507c2d0b9d2d503c880e789ff0384e7aec1bb02f687d3f9bb0beb88c8,0x198f1dc019ac1820cbfa0e60cbfa0a6019ac0c25bb0802807fbd087cd953e90,0x105add0920c8c96c218d5c21dd5820ce594820198f3dc019ac382019ac2c201,0x1a9e281ab05bf8febbd9505998f9bbcd50394a9e0e0eb648a94c8eb04939094,0x121b8e482028fd6c001e8e5c0028fd1c01e05cd85cb81eb0dcfe5e789eb02c6,0x1cd93950df3a0e789ff22e4c8a790eb208da8d3b8eb4db0a2079c809422b092,0x109d591c0cd9505b6b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![23363584,0,93454336,12697600,14729216,14729216,0,97517568,101580800],![38092800,12697600,108183552,25395200,29458432,29458432,23363584,101580800,105644032]⟩
private def d29 : Tree := packed [0x1cf90c0273089c0800b0ed3c080090ac4c08001d1410ac4c0800d05c980800f,0x1c405d89284018591dc70c19c05cbf18445d0c40586b08416e5c001b8b1c001,0x199d0eb15aeaacdb8eb05d8909405cbf6c405cbf5c4018593dc6d839c05d893,0x101d290c02806c2cecdfd95028ab0f4ac9506c88ee8a39518c5e789ef16a98a,0x1d2846bc1dc4ba19c05afd18405a8a0e603dca0a605afd08417d5c001beb1c0,0x1eb12ffaa94c8eb05b6d09405afd6c405afd5c46bc3dc49a39c05b6d3c405b6,0x1803b4105fbd087cd9501d78e818cd50684b09b83950ea5e789ef12e8c9e0e0,0x1058ef18405e3a0e60485d0a6058ef0841995c001b5b1c001c890c0283089c0,0x1bff094058ef6c4058ef5c474f3dc43d39c05bff3c405bff28474f1dc51f19c,0x19501e9ee818cd505c9b09b83956285e789ef12e889e0e0eb12da8a94c8eb05,0x1c0841486c04795c05aa1c04e90c0263089c0803b0ed3c080374206bdf087cd,0x1c4c401d793dc5ff39c04e9a38401c1c284028fc1841ebf90e619c590a6028f,0x1e0cc83b3d505b3a5e789ef03aeb29eac9104e9a094028fc6c403b9c582028f,0x1800a3089c0800b0ed3c080090ac4c08001d1410ac4c0800d07b1cbdaddd503,0x107ded09402d5d482029193dc17d39c07ded3840cb5c01e098ac0800c0383c0,0x19501b6aee8a3950fbda4c789ef1efaaa80d0eb16ff8ab3e8eb04a2b29eac91,0x102ae93dc079a9384028dd1c2028dd0820b95c04dc3804dc080260eb6aecdfd,0x1f4ccd505bbf0f7bc9110898b9ab0eb079a9094099a96c2028dd5820fe0d482,0x185e789ef08c18afbe1ab05d88bb3f9ab0b9d8bd3e8eb09808ec4cd9504d58d,0x104cbf18469c0840ab5c00ab480018da0c024098ac0800c02d5e5cb81ef0ffa,0x18fc6c21b9cf5e60dfae5a6048fc582048fc48202e1d3dc04e6a28402e1d1dc,0x1c02409fb83e8d9eb09cccaa18db507f0c78789eb05c3b0f7bc9504e6a09404,0x19401f9a6c20287d5c405b5848204a9f3dc07f8c38404a9f1dc0795b0840a85,0x18ca6a9ab08a18b9ab0eb06d8abd6a8eb0ca3ae8dd0ab06d38ed8c8ab07f8c0,0x1840cd5c01d0be1e8a789eb0da3ed9ead950ba18cceacd504b4ebe7a1ab03cd,0x1b29eac911ef1a9e0e0eb17bd8a94c8eb07f0e09402dbf48201e0c3dc07f0e3,0x1840cd5c01d3089c0803b4102c385cb81ef0d9ec5e789ef0f87afebbd95049b,0x1b29eac911ef1a9e0e0eb17bd8a94c8eb07f0e09402dbf48201e0c3dc07f0e3,0x13089c0803b0ed3c080374202c385cb81ef0d9ec5e789ef0f87afebbd95049b,0x1a38404c2e2844dd1c21c9cc0e617d880a64dd0820fb6c01cc5c001a980c028,0x1eb02b18a94c8eb0594a0944dd6c203eca582039cd48201ddf3dc41b39c0594,0x1a9ef03f5cbdaddd502c7ec83b3d504ee8febbd9503bbef9bbcd102eda9e0e0,0x10bc3e2e7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![23363584,12697600,93454336,0,14729216,14729216,0,97517568,101580800],![38092800,25395200,108183552,25395200,29458432,29458432,23363584,101580800,105644032]⟩
private def d30 : Tree := packed [0x189c0800b0ed3c080090ac4c08001d1410ac4c0800d05c980800f068780800c,0x181f2c437f2840188d1dc6a819c05dac18405dac08401a791c001d280c02630,0x1eb15a0eacdb8eb05dac09405b9d6c405b9d5c40188d3dc73c39c05b9d3c405,0x1f0c02506d8aecdfd950291b0f4ac9506b0eee8a39541e5e789fb16b2aa99d0,0x1fcc5c424a3c404fcc2840198c1dc018b819c04f9b1842fe084018c91c0019f,0x1ac8505cf89e0e0eb04aa8a94c8eb04fcc09404fcc6c416e585e618bfd5a604,0x1b0c0253089c0803b4103f7cbdaddb502ded087cd9505b98c83b3b502b1929e,0x180d5c424c3c40580d2840199c1dc018bf19c04fac1842d80840181c1c00195,0x1ac8505d3c9e0e0eb04adea94c8eb0580d0940580d6c416f7f5e618d485a605,0x1c0803b0ed3c080374203faebdaddb502e0f087cd9505bdcc83b3b502b3929e,0x101b8d1841eb5f0e619c2f0a604e7e0842786c046d5c059e1c04df0c0263089,0x104e7e0940291f6c403b685820291f4c40291f3840291f28401d6a1dc60919c,0x1d1410ac4c0800d07adebdaddd503e28c83b3d505abe5e789fb03acd29eac85,0x1a1dc17e19c1b0383c0800c098ac0800a3089c0800b0ed3c080090ac4c08001,0x1950fc4e4c789fb1f89ea80d0eb178aaab3e8eb04a4d29eac8507e2b0940292,0x1f1dc76b19c059ec184059ec0841cb3801fb0c0280ebdcecdfd9501b78ee8a3,0x1b185e617b185a60288f5c40288f4c402b4f3dc76b39c76b382059ec28402b4,0x1b506abc78789eb04e9f0f7bc950395ee8dd0cb059ec09463d6c401a5a68417,0x1fee09408fc8382028fb2840584c1dc018cd19c1e08b0eaa18db503f98ad0d3,0x10fdee5e789fb049ee8a789eb0a8990f7bc851cabae8dd0cb12ccaed8c8cb09,0x1e9e0e0eb17c8ea94c8eb07f4e09401e1b1dc1a11beeaa18db504d8aad0d3b5,0x189c0803b4102c4a5cb81fb0da5a5e789fb0f8f8febbd95049db29eac851f80,0x1d5e606abd5a64da5c4018e83824da284028ad1dc2bd18408d1c00a80c02530,0x18517b4a9e0e0eb11e5ea94c8eb029fccd480cb07b5e09422b0924da68406ab,0x1803b0ed3c080374203b6cbdaddb50d8ca5e789fb0bb4efebbd950495b29eac,0x19c04c181841c83d0e617d390a60595808426a6c01da5c001aae0c0283089c0,0x1ca94c8eb0595809447e6c203e5858203a7e48247e38247e28201dcc1dc42c1,0x1edabdaddd502cdac83b3d504f4cfebbd9503b98f9bbcc50380c9e0e0eb02bf,0x104b1f1841ca9f0e612c7c0a6039aa0840795c00198f0c0260bb9c2e2a9fb03,0x1ff809462d68462d5c402a6a3dc09c39c04ff838404b3e28402a6a1dc09c19c,0x108b8e683e9eb04cccfd0cd9509dbecceacd535ccf3f2d501c5abd6a8eb04]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![23363584,0,93454336,0,0,0,23363584,97517568,101580800],![35045376,12697600,116817920,12697600,14729216,14729216,35045376,101580800,105644032]⟩
private def d31 : Tree := packed [0x102c2819c0791c40790c402c0c02503c1c08001d14103c1c0800d329180800b,0x119efccda98eb1ef0a208d1d09402f4c3dc02b7b39c47e3c447e2c402f4c1dc,0x18c950aa5eaeff3951093e0e789ff0181a3a789ef0ea5e789eb1ca5ac9be0eb,0x120c39c05a3c405a28470e1dc21b19c2103c1c0800e0bd78ac0fd9505e991b4,0x1a789ef03f6c5e789eb24d7c6fd91ab1ed8e7a0d9ab06b2c09409948270e3dc,0x1b0946fb0921a0383c0800a0ce591b48cd501e1d2eddc950cdac0e789ff0ac3,0x1950a97cdd4e395118a80e789ff2297ab8280eb1fd6cbba98eb01fac0a209b4,0x107fdf09476b0924eb6c24eb5c20787c08407b4801f0383c0800c0beeedb49d,0x1d4e3950e8f83a789fb019ce4c789eb1d80cb8280eb17aaebba98eb028ab0a2,0x1b1dc55f19c06ea818407afa0840ee0c0230df6c0800f0ccfcdb49d9504f3ad,0x1898bc7a8eb04a4f29eac9507afa0940292b3dc01e6939c45a3c445a2840292,0x10bed8db49d95049dadd4e3950dd483a789fb018ac5e789eb1ac4cb8ec0eb15,0x106a4800f90c02505a2a08001d14105a2a0800d2facc0800b0df6c080019041,0x1c402edf3dc02c3f39c4df3c44df28402edf1dc01b6c19c06f6f18407a6a084,0x1cb94e3950db0e3a789fb17f4ac9be0eb13c1ccda98eb07a6a0944df6c44df5,0x1dc01d9e19c028b818404fde0c204e0c0260b808ae78d9505dbf1da9c9506b9,0x12785c42784c4029893dc01ffb39c2783c41fb392e61dd782a6278284029891,0x1bcd706d2c9e282d703c883a789fb04b0b29eac9505af809403a480922786c4,0x1d794820287d3dc01f0a39c0287d1dc018ea19c04d2908443b0802707bf89ad,0x1abe7a0eb11a7aca6a8eb07c8c09402f6b092068ab6c20184c68209d794c209,0x18fb29eac9504dbecc7c39502fb90edc2d506d3c7c0d1ab07caa7e8c9ab15b5,0x1c582129bc48201c995c072a480029dd1c01f09a4a3a789fb09d6ec9fbd9504,0x1ef0fbb85cb81eb1287c5e789eb02cfa0a202cfa094019580920fc2f6c2129b,0x102f4c396f1fb02f4c396f1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

section
private def b32 : Box := ⟨![35045376,0,93454336,0,0,0,23363584,97517568,101580800],![46727168,12697600,116817920,12697600,14729216,14729216,35045376,101580800,105644032]⟩
private def d32 : Tree := packed [0x1afb09479f0921a0383c0800a03c1c08001d14103c1c0800d3291808003a341,0x1ad950ab8cd8b839510eb80e789ff2285ab8280eb1fc7abba98eb0292b0a209,0x11896c41895c442c3c442c2c441d1dc0894b1840894b08412b0c0230bf4cce7,0x154e5e789eb1add8c9be0eb15b6ccda98eb0183b3c4cc8501e680a20894b094,0x1800e31c3c0803b15d6c08037420ce28ce7ad9505b7cd8b83950fa483a789fb,0x101fab0a208db80946fa09205e2e6c21bbbd4823fe1c0230383c0800a03c1c0,0x189eb07fde2a0d9bf2e83c0d9bb039a85e3b1ab1dfbeb8280eb18fbcbba98eb,0x1c2ede0cd9505d7cdfff3957b939ec2d507ac828789fb07d9e3a789ef51e4c7,0x1cc8501f9f0a208dc80946f809205e2c6c21bbac4823fe1c0250383c0800c0c,0x1e4c9d1bb018383c0d9af038fe5e3b1ab1dfbcb8280eb1981abba98eb0593c4,0x1d505d5edfff39578939ec2d5089fc3a789fb07b2c28789ef07a4c2a0d9bf15,0x1c8c18405c8c08401d691c001e1b0c0240df6c0800f0cbeede0cd95088ccd93,0x19501ead2a792950191d0a206cea09406ccf48206cea3c406cea28415a1dc05,0x181eb06a8a5e789eb14e58b8ec0eb13dcabc7a8eb06f7edb8cd9506ddeddab3,0x1fbb39c10e3c410e28402d081dc60f19c07b8e08423028bc396f1ef04e8c5cb,0x19fbd9505a0929eac950488acc7c39507b8e09401acd6c21cf48202d083dc01,0x183c0800a0ed083a789fb02fae5e789eb18b0ec9be0eb12a5acda98eb0caaec,0x1e58214f3a4820488d3820488d28203b6b1c203b6b08229d5c0018ad0802503,0x1eb0aae8b8280eb07c98bba98eb01a1f0a203b7a09406ca80920bf7e6c20bf7,0x1c0800c05da8f9a9d9501ebe28789fb4783a789ef05a6c4b0d1eb09f0e4c789,0x185c203ec95821988d48203d9938203d9928201b7b1dc09d5c07e8080250383,0x1dfcedfbd9502eeeedfbd850398b3c4cc9505bbe09405bbe09208cd96c204e1,0x107b2a3a789fb01bea4b0d1eb08a9e4c789eb13a2eb8280eb0dd4abba98eb07,0x19482029793dc01fab39c0ea3c40ea284029791dc5be19c15c0220df6c0800f,0x1c0eb15fd8bc7a8eb0c8f8db8cd9504aeb29eac9504c6eddab39507cf909408,0x19cb38401d481dc01aee19c078ca084260f81e3a789fb1cc5e789eb1bb7ab8e,0x1a6a8eb078ca094019fc6c2068682069cb5840caaf4c201d483dc01c1a39c06,0x1ccc7c3950390b0edc2d50783a7c0d1ab0880c7e8c9ab13caebe7a0eb11c3ec,0x101dfe3a789fb07e4ac9fbd9503a8929eac950681]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c32 : check b32 d32 = true := by decide +kernel
end

section
private def b33 : Box := ⟨![35045376,0,93454336,0,0,0,35045376,97517568,101580800],![46727168,12697600,105136128,12697600,7364608,14729216,46727168,101580800,105644032]⟩
private def d33 : Tree := packed [0x19282019c91c2019c90c235f080260383c0800c0383c0800a03c1c08001d141,0x1b0940398c0920390b6c25ae68203eb85c204fb84c2179be48201d9938201d9,0x1ff059de28789fb04a4828789ef19ecec83b0eb16eaccc0c8eb01f5f0a207e2,0x109f9c094018ad0921a13bfc0800f0ad6ace7ad9507b88d8b839507a8a0e789,0x1e789ff20ebac8ff0eb1eb9eccdd8eb0cddccaccd950baaccd4839502b7f0a2,0x150c02801e0e08001d14101e0e0800d2facc08003a313bfc08001904211dde0,0x1a2d5e621ebe5a605a5c401f4c407bad38228c28401b1dc619c01f18401f0c4,0x146c3a789ef04cc83b0ef02acc0c8ef028680a205e8b09404d8a09205a6c422,0x1a6038ca0c220c02e07e1c9bdddb502ea9a9d9507e4c9f1d3b501cfa0e789ff,0x187f3dc7fe39c1383841ca3f2e61be6c2a613828401c7c18406c3e0e6078190,0x1fdb9ab268ceac0eb20aceac0ab62f0a205e0e0940499b09203868403858401,0x102e9828789fb01dbab93bd9501d6eb93bcd30185abc1939562ebc192d32084,0x1c0800f0383c0800c04a5aa9a9cd7028ff3b4acd5208acb83d50582aacb82d7,0x1b6c441b5c441b3c441b28466f1dc088dd184088dd08406d48010a0c02313bf,0x1accdd8eb0cb08caccd9501cdf3c4cc850688ecd4839501cad0a2088dd09441,0x105e0c02c2facc08003a313bfc0800190420f98e3a789fb1ae18c8ff0eb15e0,0x1d5842ed4c406a1a38252f2c401d9d1dc01d3f19c029cc184029cc08402a480,0x1850ee5c1818b0ce5dea98b05b4b0940397e0922386841ef5a5e61ef5a5a630,0x1cbe396f1fb01c7c3a789fb23a4b0d1eb21a4c789eb07f3c4cc9503d3d3c4cc,0x1c0800b13bfc0800913bfc0800f06e0ca9a9db50491fadcf50783cacb83b501,0x181c403e2a184078da08406a4801ae0c02601e0e08001d14101e0e0800d2fac,0x1c401bab5c403b3f3dc02f4f39c01bab3c401bab2c403b3f1dc01fdc19c03ab,0x107c3a9bd93950ba5e3a789fb15aaada9d0eb11e98dedd8eb078da09401bab6,0x11bb3b0e613c5f0a604e4e0842ed48068b0c02a0ad2a987ad9506e7f18dfc95,0x1f483dc01d0e39c02d883c401ccc38404a4b28401f481dc01c6919c04e4e184,0x193d505afaaeff3950180c3a789fb04e4e09404a4b6c4018ad5c401e7d4c401,0x105f0c02c04f9cab6a8eb0597a987add572cac0fd9503e8918dfcd5019cc9bd,0x1dc01e0c39c05ebd38263c28401e181dc01caf19c029581840295808401e480,0x1f7b98b0599c0940384c09225f6841dcef5e61dcef5a631f5c42fd4c401e8b3,0x183b55d8396f1fb0285e3a789fb63a5cb81eb03ecd29eac950da6d3f18b0ae6,0x1a0a63081c041b0c02a2facc08003a34106bcaa9a9db504d0e79cf506ddeacb,0x1bff3dc01aef39c01aea38204a9b28401bff1dc01aef19c04a9b1840480e602,0x19eac9504a9b09404a9b68419bfa5e619c185a6049585c413d58404a8d4c401,0x1904201a8e0cdf505c7aa9a9db52998a3f505e6cacb83b501ab86ad9502fff2,0x1b0e609efe0a60591f08405948028838014c0c02d2facc08003a313bfc08001,0x1c402b9a3dc018cf39c01ad93840591f28402b9a1dc018cf19c0591f1840ebe,0x1c7d0cb588dc7d08b0591f0940199a684099895e60de6e5a601ad958401ad94,0x1a998a3f504f4a9eccd9504f2d29eac9504d2c5dea9ab039f85dea98b02d38d,0x103c0a8e0cdf50489]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c33 : check b33 d33 = true := by decide +kernel
end

section
private def b34 : Box := ⟨![35045376,0,93454336,0,7364608,0,35045376,97517568,101580800],![46727168,12697600,105136128,12697600,14729216,14729216,46727168,101580800,105644032]⟩
private def d34 : Tree := packed [0x183c0800c0383c0800a03c1c0800e15d6c080019d31c3c0803b15d6c0803743,0x195c2158dd48204e1e3c204e1e28203bac1c203bac0c212b5c00197a0802503,0x1a0d8eb079ecdd3bd950193a0a203cfb0940789f09209aab6c201cce6820af7,0x11398e0800f02cec28789fb01e396f1eb0ca9a3a789eb0ca4ebe4e0eb0888ac,0x1058bd5c21af2d48201f9838201f9828201c1f1c201c1f0c201e48042a08025,0x1bdb8eb0acaecaccd9505ea8cd483950283b0a20791b09403e3c092058bd6c2,0x18001904303ba80e789ff0793c28789fb06a5c3a789ef17e5ac80a0eb13e8cc,0x1c3dc03b9f39c1ce2840198c18402b9c0c22605ffa0803f2f85e0803b1398e0,0x1a916a3ccdec9a902b18c9dd0eb0ed2ac9dd0ab0ecaecdec8ab0cba809403e7,0x1ccd509c48ba4acd302d4abd0e39501c3ebd0e2d302b184bea9ab17dbec9dd1,0x1c0800c02b18b9b83d507a3eb9b82d716c380e789ff07c3cba4ad9507cf93c4,0x18201d6a38201d6a28201d8a1dc0493908405e480398080261398e0800f0383,0x1c4cc95039f8cd483954ca0a206f1f09402dee09204d9c6c204d9c5c218cb84,0x1e4c789eb16fcac80a0eb10e6ccbdb8eb08ad8caccd9503b0ccaccd8503b0d3,0x1808408b4802205ffa0803f2f85e0803b1398e0800190430bd2e3a789fb0686,0x1a3cc9dd0ab18fdccdec8ab01cca0a209c7e0945ae09253f6c201d2e1dc08ed,0x1ad955baba4ad855bb3c4ccd502cab3c4ccc507cfabd0e39501a7e4bea9ab1f,0x1f1841fafd0e61defe0a601e9e08401f48001f0c02811da83a789fb0dfdaba4,0x180920ef5840ef4c401dab3dc01cac39c1283c412828401dab1dc01a6f19c62,0x189eb06f7cb86ad9503beb29eacd50688cbb483951de6ade1ab059df09403b4,0x1c235b5c009f380019f8080260383c0800c0383c0800a03afc3a789fb06a5e7,0x109e7d6c201d7a6820bbef58214cfa482058183c20581828203d1a1c203d1a0,0x1eb0b82ebe4e0eb079deca0d8eb06bf8dd3bd95018fa0a203aaf09406fc8092,0x1b28202bfb1c202bfb0826580802802dfc28789fb018e8396f1eb0bede3a789,0x194058ad09204f9c6c202a3c68202fbb5c205fb94c211c1a48202fbb38202fb,0x10491c6ade1ab04b1e6cfb9ab15b4ebe7a0eb13cd8ca6a8eb01c9c0a206fce0,0x1802808e380e789ff78828789fb089cccaccd9506fcecd4839501b9f28dc2d5,0x1c5c204cce4c211a5e48202d5c38202d5c28201f291dc75819c02fec0845af0,0x1b9ab15a4abe7a0eb1195eca6a8eb06f7d09403f9909206a0f6c254d68202d5,0x1accd9503e4b3c4cc8504ccecd4839501b9b28dc2d5049086ade1ab04b086cf,0x10ba883a789fb09d3ac]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c34 : check b34 d34 = true := by decide +kernel
end

section
private def b35 : Box := ⟨![23363584,0,93454336,12697600,0,0,23363584,97517568,101580800],![35045376,12697600,105136128,25395200,7364608,14729216,35045376,101580800,105644032]⟩
private def d35 : Tree := packed [0x1dc61e19c6791846790c420d0c023098ac0800c0383c0800a03c1c08001d141,0x1eb17ebcc9be0eb16c48cda98eb02a0b0a20893b0940893b3840893b2846fe1,0x1fd9509a9caeff39501ffb1c0d29507fda4b0d1ef06dba4c789ef01cea5e789,0x1c4c3dc0891a3840891a28401bfa1dc019ab184019ab0c430e0c02409beeac0,0x190eb13ccedfa98eb038990f7bc9101d1d0a20891a09403d3d6c403d3d5c401,0x1c0800c0cafcac0fd950796aaeff39508fba5e789ef04f2cc9be0ef13e5edb6,0x1a38406d3a28402fcd1dc0191919c06d3a18406d3a08403c48027f0c025098a,0x1fa98eb05f9b0f7bc9506d3a09402dcf6c402dcf5c402fcd3dc0191939c06d3,0x1f6c0800f0acdaac0fd9504fbeaeff39507ece78789eb13e9edb690eb0f8d8d,0x1839c06c5e38406c5e2840385e1dc01a5819c06c5e18406c5e08434b0c0240d,0x1eb0fc3ce87a8eb068bcfd0cc9506c5e09403f5d6c403f5d5c40385e3dc01a5,0x1250df6c0800190410a82cac0fd9505d38aeff39505a0a8a789eb13b0adc280,0x19c06c9f38406c9f28403a0a1dc01d3f19c06c9f18406c9f08401b48034d0c0,0x106c0cfd0cc9506d48a87c39506c9f09404b8f68404b8f5c403a0a3dc01d3f3,0x104a288a789eb11ffcecff0eb0efdaf9a98eb09e7c9d2ad95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c35 : check b35 d35 = true := by decide +kernel
end

section
private def b36 : Box := ⟨![23363584,0,93454336,12697600,7364608,0,23363584,97517568,101580800],![35045376,12697600,105136128,25395200,14729216,7364608,35045376,101580800,105644032]⟩
private def d36 : Tree := packed [0x1dbf3dc06e693840386b28426d18426d0c40ca0c023098ac0800c0383c0800a,0x187a0d9ab089acc9be0eb04dbecda98eb03b7f29eac9106e6909406bb948201,0x10581cbfacd9508caf1b48cd50cff84c789ef4da5e789eb18cfe6fd91ab14cd,0x1079890f7bc9108bdf09415f8948203cc83dc4ac39c08bdf3841d0df6c0800f,0x1410f8febfacd9503818ca2839510fbe5e789ef1bc8aca8a0eb12e8cce7a8eb,0x1820481d3dc75939c08d7d38424e28405c18405c0c401e0c0260df6c0800190,0x1910883b0f7bc95688ba7c39503b2eba7c39108d7d09410c6c410c5c415dbf4,0x1e789ef16ac9be0ef19ddedb690eb11e4edfa98eb08e3eaf8cd95069b8af8cd,0x1bfb2840394f1dc1ba19c06fef0840e80c0220df6c0800f098ac0800c118ea5,0x192ace7a8eb06a9f0f7bc9506fef0940683b4820394f3dc1ba39c06fef38403,0x1f6c0800190410da7cbfacd95018ceca283950dfde78789eb16dbeca8a0eb0e,0x1828402dea1dc0194a19c05fb81844690c40281b08423e0c0292facc0800b0d,0x19402d6d6c402d6d5c402dea3dc0194a39c05fb83840dfca2e60dfca2a605fb,0x1a9e282d706c8e78789eb0aa38db690eb06c88dfa98eb05bcd0f7bc9505fb80,0x107d7c08406e48008d0c027069aeae78d9503ab89adbcd7019ccb94e39503bc,0x1c403e4f3dc3bf39c0292e3840292e28403e4f1dc3bf19c03ada0e603ada0a6,0x19501c787e8c9ab01c78de7b8eb15c28da0f0ab0b958de7b8ab07d7c09463c5,0x1a0c0230df6c0800f0de7e78789eb0e93aaf8cd9507c9f0f7bcd50293cba7c3,0x1820489b3dc19939c0798e3840199c2840489b1dc19919c0798e08407a48007,0x1eb0bfd8e87a8eb0df1caebbd950892efd0cc9572ab9ab3950798e0940fc0b4,0x180a605ede08402a48024c0c0290df6c0800190410eb1c8a789eb15a68dc280,0x183dc0186c39c05ede38405ede284039781dc0186c19c56f1840ea180e60ea1,0x1a9ab04f9ef80c8eb0991eeb4b0ab05ede09402ba96c40387e5c44af4c40397,0x105cc88a789eb09cbe9d2ad9506ae8fd0ccd5049cea87c395019ba982]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c36 : check b36 d36 = true := by decide +kernel
end

section
private def b37 : Box := ⟨![23363584,0,93454336,12697600,7364608,7364608,23363584,97517568,101580800],![35045376,12697600,105136128,25395200,14729216,14729216,35045376,101580800,105644032]⟩
private def d37 : Tree := packed [0x18202c783dc3e839c088db3840ae5c01e0df6c0800f098ac0800c0383c0800a,0x1109ae4c789ef1d97ab8ec0eb15d6cbc7a8eb058e929eac91088db09404d494,0x1d14105a2a0800d2facc0800b0df6c0800190410e8fcdb49d950387add4e395,0x1a48203a1c3dc0191939c07dab38403a1c1dc02f1c19c0cb5c02005a2a08001,0x1950590ab94e3950fb4e4c789ef199f8c9be0eb12dfecda98eb07dab09405a8,0x1e28402a5f1840492d0c203a5c02ae38015f0c02b0cc6eae78d9506c391da9c,0x1a6c401b2a5c45994c402b9c3dc01a0939c05bae384199dd2e6199dd2a605ba,0x1da98eb44cc9fbd9144d29eac9504aed29eac9102c8edd7a1a905bae09401b2,0x107ffc9adbcd704f1c9e282d706a9c4c789ef01e7c5e789eb70ac9be0eb428c,0x1c5c26df4c21387e48202d0f3dc33f39c07b1b38401b0c0ce3cf3803cf08029,0x1cda7e8c9ab16bbcbe7a0eb0eceeca6a8eb07b1b09404cbb6c2018ea68201b0,0x1bd9105a1f29eac954becc7c39569acc7c39101e6b0edc2d50485a7c0d1ab04,0x1a39c08c3a3841185c0200df6c0800f11c3e4c789ef0ab0cc9fbd9501fecc9f,0x191078d90f7bc950bccbab39502de8cbab39108c3a09407ace48203c6c3dc44,0x190411186c5e789ef1bdaaca8a0eb12f4ece7a8eb09f2cc92ad9505b3ac92ad,0x1b8eb09fa809408caa4820586b3dc01b1c39c09fa838413f5c0210df6c08001,0x1f7bc9505bc89edf2d311c2ceb4b1a90dc3ef80c9a90ba0acfae0eb05f4adbf,0x10df6c0800f098ac0800c13f485e789ef07a4eaf8cd9509f6a9b7bcd30a8cf0,0x1dc4e839c06dcc38406dcc28402d3f1dc4e819c02e9a18406dcc08420c0c024,0x1ec92ad9505a7f0f7bc95039d8cbab39506dcc0940289d6c40289d5c402d3f3,0x123d0c0280df6c08001904109a5e78789eb15ecaca8a0eb0ff1ace7a8eb0bb7,0x183c3840683c28402c0e1dc0197f19c05e1c1840df5e0e606cc80a60683c084,0x109dccdbfb8eb0683c09402c886840683c58404a2e4c202c0e3dc0197f39c06,0x19501e8afb6acd503b1cba7c395048ccfcdc2d506f78982a9ab0af08cfae0eb,0x184019dc7c0e66f9ab0a624def0843cd5c00281a3800293c0c02d0a92aaf8cd,0x1dc09bab39c3883d38432cab2e660f7c2a62deef2841ed081dc09bab19c16b1,0x1d0eb09a5aed8c8eb3883d09401b9c6c419a3f68404f8e5c415e4d5841ed083,0x1a789eb5cb2caebbd9501d689aaacd73da08e8fbcd524f3e9e0e2d72c95ee8d,0x13accc8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c37 : check b37 d37 = true := by decide +kernel
end

section
private def b38 : Box := ⟨![23363584,0,105136128,12697600,0,0,23363584,97517568,101580800],![35045376,12697600,116817920,25395200,14729216,14729216,35045376,101580800,105644032]⟩
private def d38 : Tree := packed [0x1c060b48001f0f1c022098ac0800c0383c0800a03c1c08001d14103c1c0800d,0x19eac91038490940d8bf6c212f8a58212f8a48225d3dc03849384128401d195,0x184b0d1ef048ba4c789ef149785cb81eb11d9c5e789eb05d0f29eac950182d2,0x15193dc03bfb3840195d0ce01a4a1c201a4a0c25885c06ca3806ca0802401fd,0x199a78789eb08a1b0f7bc9503bfb09405f1b6c205f1b68211e4858211e48482,0x168938068908021098ac0800c03eae5cb81ef0887e5e789ef11bb86e4e1eb0d,0x1e6c204f4868210d1b58210d1b48250e3dc03bd838450e1dc03bd80844fc5c0,0x12b83800680c02b14c0a6e4e1eb13dca78789eb089bb0f7bc9503bd809406e5,0x1d3840180a28403b9e1dc19e19c098ea0e60fe5d0a60681d08413e5c0068480,0x1c0ab0681d0940a83f5e603acc5a6019f8582019f848203b9e3dc19e39c04e2,0x1a8a789eb0983eaebbd9505edcfd0ccd501868fd0cc9574eb9ab39506e58eda,0x10a03c1c0800e108dc080019d378cc0803b108dc080374302be89f48df50c83,0x1acd502b8f29eacd102b3f29eac9506b6e0944fe3dc1d098ac0800c0383c080,0x1c5e789eb11a5e3b1af07b6c680d9af21b8c6fd91ab17a2a7a0d9ab09a0d29e,0x1d5820380f48204caf3dc57c0ce01b19c1e93801e90802705a684b0d1ef07c7,0x1e7b9a91283ada0f0ab0ac0ade7b8ab09eff09402b9f6c247868202d7a5c229,0x1f8ec92ad9508c8b0f7bcd507e78c92acd34dd0f7bc950be3cda0f1a906eecd,0x116fec0a60489908411d48024c1c03cf0c029158ec5e789ef04d2e78789eb0b,0x184019983dc6e839c0489938404899284019981dc6e819c0489918417e5b0e6,0x1b3954dc8d491ab0195e982a9ab048990940397c6c4048995c403c1a4c447f4,0x1caa28406abb0e605c5c001c7a0c02a05868c92ad9502d3d0f7bcd504c6ccba,0x1018bd68266e58209dfc48202b3f3dc18839c06a0a3840ec392e60ac1e2a605,0x17beca0e2d303f2c982a9ab09bdabe7a0eb08b4aca6a8eb06a0a09401d4b6c2,0x1ef01cdc3ada9eb07d8edb8cd95028cf0dcccd5049c8bf7bcd302db929eac95,0x10cc0c2f6f9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c38 : check b38 d38 = true := by decide +kernel
end

section
private def b39 : Box := ⟨![35045376,0,93454336,12697600,0,0,23363584,97517568,101580800],![46727168,12697600,116817920,25395200,14729216,14729216,35045376,101580800,105644032]⟩
private def d39 : Tree := packed [0x1c026098ac0800c0383c0800a03c1c08001d14103c1c0800d3291808003a341,0x1c40cb6f4820281d3dc08c0a38401a5c2841381dc15d18415d0c402a1c007c0,0x1ef1baecc9be0eb14ffecda98eb0483b29eac915da0a208c0a0943886c43885,0x132d2841f0df6c0800f0e9fece7ad95049bad8b83951090c4c789ef44eb8280,0x1bc9102eaacbab39508c5f09417aeb48203c7d3dc44b39c01bba3c4078ac384,0x1e0c027118be5e789ef1be2aca8a0eb12faace7a8eb0faa8c92ad95078fb0f7,0x18416e58415e784820483c3dc76f39c08dda3845582840581840580c415c001,0x1cd9506a9eaf8cd91088790f7bc9574eba7c39503adeba7c39108dda09416e6,0x18ac0800c118da5e789ef23cc9be0ef19e2cdb690eb11f5cdfa98eb08dc8af8,0x1c8d28402bad1dc62f19c06c8d18406c8d08409a1c030d0c0250df6c0800f09,0x195048becbab39506c8d09402edc6c402edc5c402bad3dc62f39c06c8d38406,0x1c02407b6a78789eb15abcca8a0eb10b78ce7a8eb0acb8c92ad9504f5b0f7bc,0x1dc018b939c06d5e38406d5e28402e8a1dc018b919c06d5e184069dc0842880,0x1eaf8cd9505d0d0f7bc9504ffeba7c39506d5e09402ffb68402ffb5c402e8a3,0x1840ae3800cb1c02ee0c02907ace78789eb13f18db690eb0fb4cdfa98eb0ac1,0x104a5f38404a5f28401c9f1dc0199919c04a5f18409baf0e616bfe0a604a5f0,0x19ab39504a5f09403c0a6840d8585e603c0a5c403c0a4c401c9f3dc0199939c,0x115d6c080374267c7fec1eb63c8a789eb059ccaebbd9503bd8fd0ccd505b8ab,0x1f1c004f0c0240df6c0800f098ac0800c0383c0800a03c1c0800e31c3c0803b,0x181addab3953cd0a20893c0940e8784820285c3dc0893c3840fb1840fb08404,0x1c0eb15e3cbc7a8eb0df9edb8cd9525adb8cd9125b29eac9503e5f29eac9103,0x10eb8c48202fdd3dc68839c08b093841f1088a4c789ef1ee5e789eb1dadab8e,0x19fbd950492ac9fbd9105fbb29eac9501bbacc7c39502f3acc7c39108b09094,0x1d0e61a95d0a64383801e10e0a4c789ef1bb7ec9be0eb14b0acda98eb09efcc,0x1f7bcd10282ecbab39505ac8da0f0ab068db09402c5c3dc30f39c11a2841a95,0x11881a0a606e480338025a1c03d90c0280c9ae5e789ef0af9ec92ad95058b90,0x184018fb3dc79b39c03fd838403fd8284018fb1dc79b19c03fd81841881a0e6,0x1f0f7bcd50583acbab39503fd80942ee6c403cea68403fd85c403b6e4c446a4,0x180a601f6e08207e5c01c90c02d098ac0800c0383c0800a04e9cc92ad95029e,0x185a605a9a5c2148ec48202abd3dc0ec39c05e3b38401f6e1c202a480e601b8,0x18ed29eac9511fa8be7a0eb0bd0cca6a8eb06a2b09404eab6c202a485e601b8,0x1ef0a99a4c789ef7ae5cb81eb04ecc5e789eb06c0cdb8cd9504ecadb8cd9105,0x14c939c09c183841385c02254e4d8cdf52985efa3f505b9a2cdd9ef5fe4b0d1,0x1eb0b87aca6a8eb0d8feda0f0ab09dbade7b8ab09c180940899948204acc3dc,0x192ad9507a2ac92ad9108d98fb6acd56dccbab39502a5ccbab39111beebe7a0,0x1c28401f491dc01af819c01e1e0e604ddb08404c0c027138285e789ef09e4ec,0x1a8eb07879094568682078795840a9c84c201f493dc01af839c078793840190,0x1bab3950496efcdc2d50697c8d491ab09a2e982a9ab12b28be7a0eb1094aca6,0x108b8ec92ad95039dd0f7bc9504e7cc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c39 : check b39 d39 = true := by decide +kernel
end

section
private def b40 : Box := ⟨![23363584,0,93454336,12697600,0,0,35045376,97517568,101580800],![46727168,12697600,116817920,25395200,14729216,14729216,46727168,101580800,105644032]⟩
private def d40 : Tree := packed [0x10c0383c0800a03c1c08001d14103c1c0800d3291808003a310db8080019042,0x101e0e08001d14101e0e0800d2facc0800b13bfc0800913bfc0800f098ac080,0x1c401c283dc07fbe38407fbe28402b7d1dc01a5f19c60b18460b0c41ff0c025,0x1ac8ff0ef15958da9d0eb13a1cdedd8eb0286f0a207fbe09402a2c6c402a2c5,0x18019b0c02c0c9ec987ad950384918dfc9507e6c9bd93950bb2c4c789ef0384,0x1839c4dd3c404c2c3841abac2e61abac2a60590928402b5a1c403f3a0c22ab3,0x19eac9504be929eac910590909401fbe6c401fbe58401c7e4c401fe83dc01d9,0x1b0d1ef0388c4c789ef3da5cb81eb35e5e789eb45ada9d0eb238dedd8eb1192,0x1f284039ac18407e4f0c2252e8ac0fd950698e987acd706b8a9bd92d702ada4,0x11497ae8fb9890991a09401fcc58409b1a4c204a7e3dc029cc39c029cc3823e,0x1ef02bc85e789eb08cfd29eac910297c6d3f18b01e1c6f7b98b19f1adc7d189,0x1c0292facc08003a3410de2a8e0ccf75d90e79cf5089cc998a2f70bedc4c789,0x1f4c40282c3dc01c9d39c5fb38205e8c28460f18460f0842bb38008e1c02080,0x1eb86ad9104d1929eac9105e8c094028de6841db7e5e61db7e5a6028de5c460,0x106d8cacb83b502dae4b0d1ef04dae4c789ef01e1ec8ff0ef788ccdd8ef0188,0x1c0c261b08214f3800fd0c02d2facc08003a313bfc08001904206b7aa9a9db5,0x18402a484c202b5c3dc01cd839c0ee192e60f80e2a603f3e28401cfe18401c2,0x1a98b01e3edc7d18905cd909401d9b09201aab6840ee195e60ec1b5a601cfe5,0x102f5a9eccd9533a9eccd9133b29eac9504b7f29eac9103a4aaa193954b85de,0x1c5d0a605c980c02c13bfc0800f04ec88e0ccf702fbc998a2f704c884c789ef,0x10fe1839c2eeba38401ad80f2e60186f5d2a63ae9f2840bfed1843cf2c0e633,0x1951f88aa9483913ae9f0941ffcb6842cd0a5e6419fe5a61ffcb5841ac2c3dc,0x1d8ef22faa9dfbd9516b0d0f7bcd534c8e9dfbcd31ed4d0f7bc9506cdca9483,0x10190421692a3e8d9ef17fda998a2f71fc8e5e789ef16fbeda9d0ef10ffeded,0x1d584039fe3dc04cfd38404cfd28478d1841be0c02e2facc08003a313bfc080,0x109d0ce8fb8cf0fadc7d0af0fadedc7d08b02dad0a20bdfc0940293d6840293,0x1ed0abdcdc7d1e904d58e8fb9c907ff8dc7d1ad1397e5dea9ab0885ee8fb9a9,0x18193d502d8c981939101f0c98192f3058dc98192b75badc7d1ed0393ee8fb9,0x199c8c6ad9107a1e8c6acf706bfd0f7bcd5019ca8c6acd301afe8c6ac9716a9,0x1f9e1dc0198f19c04b9e184189cb0e6098cc0a604b9e08404c48077f0c02909,0x1e5a601ffb584028284c401f9e3dc0198f39c0187a3c403b2c38404b9e28401,0x1a9dfbd9503f3d0f7bcd505aa9483d504e7ea94839504b9e094028286840cd1,0x104f0c240c02915d6c080019d31c3c0803b15d6c080374304efa3e0c9eb06b8,0x1e3dc01d0b39c0ec38416c0f2e60cdd92a60ec28404b1840c9ac0e615b4f0a6,0x18bb4839512cbb482d705dff09403eba0920396c401a68404b58404b48401e7,0x103ccc0e789ff14a5e789ef03cfd29eacd507afeb86acd3078c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c40 : check b40 d40 = true := by decide +kernel
end

section
private def b41 : Box := ⟨![23363584,12697600,93454336,0,0,0,23363584,97517568,101580800],![35045376,25395200,105136128,12697600,14729216,14729216,35045376,101580800,105644032]⟩
private def d41 : Tree := packed [0x182a1840882a0840ec4802090c025098ac0800a03c1c08001d14103c1c0800d,0x182a09401a8a6c401a8a5c415b39c018383c40183828403a2f1dc01bad19c08,0x1950db484c789fb4acbba98fb17f3adb690eb1291cdfa98eb06c5f29eac8508,0x1dc01abc19c089881840898808416a4803190c0250cc8aac0fd9506b1caeff3,0x1b2f0f7bc85089880940281e6c40281e5c424939c01c8f3c401c8f28403d9b1,0x19505efaaeff3950cacc5e789fb71ccda98fb16b3cecff0eb108bef9a98eb07,0x169919c089bf0840d9480210383c0800c098ac0800a03c1c0800e0d97eac0fd,0x1ab19f9ac9be0eb12f6ccda98eb05f3f29eac85089bf09401e4d6c202f9f1dc,0x1facd9504838ca2839556f1c0d2d510b7e4c789fb01da86fd91ab01efc7a0d9,0x1018492840383a1dc5cc19c06ffb18407c1c0841e80c0230df6c0800f0db08b,0x1a8a0eb11dcece7a8eb0686d0f7bc9507c1c0940383a3dc0299a39c018493c4,0x1800190410cddcbfacd9503deaca283950cfae4c789fb0288a78789eb18b4ac,0x1848203cb83dc15a39c06f5838403cb81dc15a19c06f580840e9480230df6c0,0x10db38af8cd95079690f7bc9561cba7c39506f58094019cf6c2019cf5c205fb,0x108e1f08414c480250383c0800c10a4878789eb14cecdb690eb0bcccdfa98eb,0x1d0f7bc9507b4f0f7bc8508e1f09402f3f6c22ff5c47284c203dab1dc3e919c,0x183c7a0d9bb039a8896f1ab02cde8c0d9ab1896edb690eb0ff8adfa98eb01a7,0x1ffe08413d4802113eac0fdd50ef4cbfacd9502908aeff3d50ec0a5e789fb03,0x1cc9506ffe0940283b6c20283b5c206849482048083dc06ffe384048081dc06,0x1fec1eb10abe8a789eb129bcecff0eb09beef9a98eb0da8aaebbd9508d7afd0,0x1f18407f1e0840fe4800fe0c0240df6c0800f0383c0800c098ac0800a01dac7,0x1018fd29eac9503f0d29eac8507f1e0943ba3c43ba28402bff1dc3a919c03f8,0x1e3950eed84c789fb76c5e789eb1cb4ab8ec0eb15808bc7a8eb018fcdb8cd85,0x181d1dc46c19c0881808411f480220df6c0800190410cd9edb49d9502eeedd4,0x10683b29eac95019eecc7c39501dc8cc7c3850881809401a4e6c201a4e5c203,0x1fb02c9c5e789eb1a9dac9be0eb12a7acda98eb099b8c9fbd9504f9ac9fbd85,0x190a1dc16919c03bbd1840782a0840e84800e80c0230df6c0800f108284c789,0x19506a0d0f7bc95758cbab3950782a0940390a3dc16939c0782a3840b928403,0x12c0df6c0800190410e84c78789eb16e6eca8a0eb0e998ce7a8eb0dbbcc92ad,0x18403c0e28402dca1dc0192919c069fc18406abd0e6069fc08406a4802080c0,0x101b8b6840694a5e60cbff5a605b1b58403e4a4c202dca3dc01ab939c0391c3,0x1edf3b502a5a8d491ab05cce982a9ab0ae7ecfae0eb07c3cdbfb8eb069fc094,0x183c0800c01dca4c789fb09a4caf8cd9503a38fb6acd50394d0f7bc9504c089,0x113a1d482038df382038df282028081dc05a3e08410c5c014f4800b80c02803,0x19502ae8c92ad8504ecf0f7bc9502acb0f7bc8505a3e0940ac986c20ac985c2,0x189fb07ac86e4e1eb07cac78789eb0afd8db690eb06b4adfa98eb0580ec92ad,0x1a605afa08409f4800e83802a90c02c03e1c3e0d1fb03bea3e0c9fb09c3e5e7,0x102f893dc018dd39c04f8a28402f891dc018dd19c05afa184059480e603d1f0,0x19502eeefc7a0cb05afa09402d7d68410dde5e6129ff5a602d7d5c402d7d4c4,0x1aaadb501deeaebbd950280ce8fbcd503efefd0cc9503f4e9e0e3b53ccb9ab3,0x105afa8a789eb06e9e9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c41 : check b41 d41 = true := by decide +kernel
end

section
private def b42 : Box := ⟨![23363584,12697600,105136128,0,0,0,23363584,97517568,101580800],![35045376,25395200,116817920,12697600,14729216,14729216,35045376,101580800,105644032]⟩
private def d42 : Tree := packed [0x1039190844ba5c073b38073b08023098ac0800a03c1c08001d14103c1c0800d,0x10391909408a7e6c204f3e68211a1d58211a1d48203a0c38203a0c28226f1dc,0x1270ce3a4b0d1fb0a9ee6e4e1eb11e3c78789eb03bcd29eac9503b3d29eac85,0x103ab848205f3938209c282038491dc0691d08408b5c01094803ea380109080,0x188b0f7bc8506edaedac0cb0691d09403ab86c211ffb5e611ffb5a603ab85c2,0x1430bd3abadddb50cb6a5e789fb01c887fec1eb04fae8a789eb5090f7bc9506,0x101a4808024098ac0800a03c1c0800e108dc080019d378cc0803b108dc08037,0x18210a5c5c23eb58210e3f48204d0b3c204d0b28224c1dc02f9808401a48380,0x1e4e1eb0badc78789eb04b2929eac950289929eac8502f980940ff9a6c26ac6,0x103a9d6c204c6c1dc09fce08418c4802006eda4b0d1fb08a5c4c789fb0cf9c6,0x1f7bcc501a988d491ab05aaa982a9ab1d9fada0f0ab1185ade7b8ab09fce094,0x17481c02313f9c5e789fb0baf8c92ad950881ac92ad8508cad0f7bcd5018bf0,0x189aca6a8eb07fbb094089bd6c210d5f48202c191dc07fbb08426d5c03cc480,0x103f8f0dcccd50585b29eac85098f88d491ab07a8a982a9ab14a2cbe7a0eb0d,0x10ae5cb81fb0fec85e789fb0bfb8db8cd95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c42 : check b42 d42 = true := by decide +kernel
end

section
private def b43 : Box := ⟨![35045376,12697600,93454336,0,0,0,23363584,97517568,101580800],![46727168,25395200,116817920,12697600,14729216,14729216,35045376,101580800,105644032]⟩
private def d43 : Tree := packed [0x1c0210383c0800c098ac0800a03c1c08001d14103c1c0800d3291808003a341,0x1ac8507fae0940180a3c40180a28402d9f1dc4bc19c07fae18407fae0841ff0,0x18b83950df584c789fb0280c5e789eb1a898c9be0eb1395acda98eb05b3f29e,0x1f1dc61b19c07f2f18407f2f08421e0c0250df6c0800f0dd8ace7ad9503b4ad,0x1ac850483ecbab39507f2f0941ef6c41ef5c42ea3dc018df3c4018df28402f1,0x1878789eb19d4eca8a0eb12f2ace7a8eb0da4cc92ad955cd0f7bc950587d29e,0x1c7928402f4f1dc01b2e19c07a0f18402d490842290c0240dca84c789fb01de,0x106b68ba7c39507a0f09402c7968402c795c402f4f3dc02bbd39c02c7938402,0x12a09b3c4c789fb15d18db690eb11deedfa98eb0af1aaf8cd9505e9f0f7bc95,0x1d38201bfe2840296d1dc7c919c05cd81840197a0a602b690841ed38021d0c0,0x198eedac08b05cd809402cbe684198ba5e617f495a60293d5c40187d4c404c2,0x1b50682c5e789fb01e88c9be0fb308cda98fb018dec92ad8504adb0f7bc8501,0x1c1c0800e31c3c0803b15d6c080374270a9f48df506bfabadddb504d5abd8a3,0x1d1dc4ce19c05aad1841e9f90e617b780a605a090845dc0c029098ac0800a03,0x1b39505aad09405e68401e1f5e602caa5a664d5c249948249938205e28401dd,0x182c2b9fb36eccd93d5069584c789fb08e0cdb8cd9503bbb29eacc501b9edda,0x1ab15a58de7b8ab0aacd09404a7e1dc52e19c1d33c5e7ddf56ac5f9a3f504b5,0x192ad9506c78c92ad8508cfd0f7bcd50e8cbab39503a8ecbab3851f9eada0f0,0x1a1840280a0e602f680a60587a0840295c001cab0c02714d9a5e789fb0c818c,0x1950587a0941cc3c5e617ddd5a650d5c216a48250d38201e0a1dc7aa19c0587,0x18593f50a8ec2c5c9fb0798cbf7bda503c0d29eac9502cdaca0e3a57c8ddab3,0x133e5ce8df56da6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c43 : check b43 d43 = true := by decide +kernel
end

section
private def b44 : Box := ⟨![23363584,12697600,93454336,0,0,0,35045376,97517568,101580800],![46727168,25395200,116817920,12697600,14729216,14729216,46727168,101580800,105644032]⟩
private def d44 : Tree := packed [0x10c098ac0800a03c1c08001d14103c1c0800d3291808003a310db8080019042,0x1aea1dc0191819c0496818408ac908410e48010e0c02413bfc0800f0383c080,0x186ad856cd29eac9505eff29eac8505a2abb4839508ac909443a3c443a28403,0x1d1c4c789fb0186c5e789eb1987ada9d0eb12c2adedd8eb0cebab86ad956ccb,0x18e8fb88b0b86d09404ffd1dc0282a19c232facc08003a313bfc0800190420f,0x1658dc7d0db0ff4edc7d0cb0b868e8fb8cb0ff4edc7d0ab0b868e8fb8ab0284,0x1cda5098a89eccd9509ffb29eacd504fa8aa193a503aa8aa193956585dea9ab,0x1e0a602bef0840584801983801ce0c0286588e0cdf515a8a4c789fb07fee9ec,0x1a393dc7fd39c04e4838404e4828402a391dc7fd19c04e4818414fbe0e614fb,0x1bcd50486aa94839502c3cedac0ab04e480940292f6840292f5840292f4c402,0x1c88b0bac809405ebd1dc01d3e19c2105a2a78789eb07c189dfbd9504c6b0f7,0x19483950efcaedac0cb088fefa8c8cb0ff28edac0ab08efcfa8c8ab0485efa8,0x1aba9dfbda50af8a9dfbd950b80d0f7bcd556f0f7bcc505a0ca9483a501bbca,0x12be1c03e90c02a15d6c080019d31c3c0803b15d6c080374316d885e789fb08,0x1fad28401d3c1dc78919c04cce18418b3d0e618b3d0a604ce80841f94802380,0x1e6cfb9bb01dbada0f0bb04ce809402e8a68403fbd58403fbd4c401fad38401,0x102e0eb86ad9503fccb86ad8503a7929eacd503c6abb4839568ebb4838502a6,0x101a4e5e789fb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c44 : check b44 d44 = true := by decide +kernel
end

section
private def b45 : Box := ⟨![23363584,12697600,93454336,12697600,0,0,23363584,97517568,101580800],![46727168,25395200,116817920,25395200,14729216,14729216,46727168,101580800,105644032]⟩
private def d45 : Tree := packed [0x18ac0800a03c1c08001d14103c1c0800d329180800b10db80800910db80800f,0x1828403a5e1dc0192b19c06e4818406e4808409e48036a0c025098ac0800c09,0x1cbcfd0cc9506e4809403aaf6c403aaf5c403a5e3dc0192b39c06e4838406e4,0x10aebcac0fd950581aaeff39506f2a8a789eb12c78ecff0eb0e8acf9a98eb06,0x1d39c07b4e38402bca28405a0c1dc1cd19c07b4e0840ef5c00ef4800ef0c024,0x1eb0eb0e9c4cd950ac18eaaac9572a9fab39507b4e09406b1f48205a0c3dc1c,0x1cdb0a605b780840fc48036a0c02c0ee9c9c789eb12deefe9d0eb09b5b0ba98,0x183dc0283839c0180f3c405b78284038d81dc0283819c05b781840acdb0e60a,0x18b01d1d1dbb88b05b78094058886840acdb5e60acdb5a651f5c451f4c4038d,0x18b83f55deae789eb02fc89c4cd95069a8eaaac95038be9fab3950295f180f0,0x1c0230df6c0800f098ac0800c098ac0800a03c1c0800e04d4e7cdddf50497c8,0x10486b3dc19839c0793d38403c9e2840486b1dc19819c0793d0840ea4800ea0,0x10bf4ce87a8eb0de7caebbd95088cefd0cc9571cb9ab3950793d0940695a482,0x1e60797e0840bb4801ce0c0290df6c0800190410ea7a8a789eb1596edc280eb,0x1cda5c404a3b3dc5db39c0797e38451c28404a3b1dc5db19c06c6a1840b9d90,0x1aeb4b0eb0597af80c8eb0ea8ceb4b0ab07828f80c8ab0797e0940183d6c402,0x1099588a789eb0cf389d2ad9508c6efd0ccd502f7aa87c3950393a982a9ab03,0x18402c6828405b5a1dc1dd19c05fc80e605fc80a607d280840fa4800fa0c024,0x175e9fab39510d5cfc7a0ab06ff909aa8ab07d2809405b5a3dc1dd39c02c683,0x1e0a604d8a0840e94802ef0c0290fa489c789eb0ee9c9c4cd950aeaceaaacd5,0x1dc01c4c39c04d8a3c404d8a28402a8b1dc01c4c19c04d8a18412a8e0e612a8,0x102bdd09aa8eb02c3efc7a0ab04d8a09404baf68404baf584038494c402a8b3,0x190c02f3aeae789eb06aba9c4cd9504d0eeaaacd5068e89fab395308fc7a0eb,0x1038b81dc018a919c05829184109ae0e60a91d0a60490908403c4800ee38028,0x104909584028dc4c4038b83dc018a939c039ed3c42ab2e604cae2a605829284,0x1b4c9ab02b58e8dd0eb01d0aed8c8eb0582909403d7a68404f2a5e606db85a6,0x1e481b9d3f701e389aaadb507ae8aebbd9506a6ce8fbcd501938b9ab39571eb,0x19c049ac18409d4c0e614e2a0a6049ac0840ef4800cf3800cf1c02de0c02a01,0x103e8c58403e8c4c401c9b3dc019db39c03e8c3840484c28401c9b1dc019db1,0x1ebbd950392efd0ccd504dceb9ab395049ac094049ac6840d9eb5e60290d5a6,0x1c4d0a656b0840ca3800cf1c02ed0c0293291808003a34164aaa693f505aeea,0x1d3dc019dd39c03f0e384049c828401c9d1dc019dd19c049c81841681d0e608,0x104ed8b9ab395049c8094049c86847985e60eb685a603f0e58403f0e4c401c9,0x1273291808003a310db808001904256caa693f505afeaebbd950393afd0ccd5,0x104e6e3dc01dbc39c07eef38401ec928404e6e1dc01dbc19c0682e1841fc0c0,0x1eb03be8fa8c8eb0d80eedac0ab0bdeefa8c8ab07eef09402ece68402ece584,0x1ccd502e68fd0cc95069788f483d503ed8890c9eb06978890c9ab08b2eedac0,0x10cfde8b8cd9506e7cfd0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c45 : check b45 d45 = true := by decide +kernel
end

section
private def b46 : Box := ⟨![23363584,0,93454336,0,14729216,0,23363584,97517568,101580800],![38092800,12697600,108183552,12697600,29458432,14729216,38092800,101580800,105644032]⟩
private def d46 : Tree := packed [0x1840295d1840295d0c47fa1c059f0c01f03c1c0800e0ac4c0800d0ed3c0800f,0x181eb1297c5e789eb02d1c0a202d1c09404e0f6c2108de48202d1c38402d1c2,0x180d0942ed0921a0383c0800a3089c0800b0ed3c08009788396f1ef12af85cb,0x1a7bcd5069ef0b9d2d50da480e789ff278bc79691ab2496e7baa9ab6980a207,0x1278bc79691ab2496e7baa9ab6980a20780d0942ed0921a0383c0800c08f0d0,0x18404d4f0840e8480019ef0c02508f0d0a7bcd5069ef0b9d2d50da480e789ff,0x107ffd6c207ffd5c213d8948201cbb3dc04d4f38404d4f28401cbb1dc049de1,0x1cb81eb06a3a5e789eb0ea9abb3b0eb0987cbedb8eb04abf29eac9504d4f094,0x104a881c204a880c221d38001b2e080250eefe2f0d9eb0894ed94ad950496a5,0x1c2e09406eae0920ff0b6c203b386820cbdc5820cbdc48204f4c3c204f4c282,0x1f1fb06e6c5cb81eb08abc5e789eb07abc887a1ab06a0c8b2a9ab019af0a202,0x196c216f9d4826ac1c0200383c0800a3089c0803b4102fab1e18cd50198e396,0x10bb5c7baa9ab18b6ca99d0eb15bd8acdb8eb0197a0a2088fd09443a0920b80,0x10c08e18ecdfd9504feaee8a39504a0d1ebe2d50f9980e789ff0acae79691ab,0x104f4c0920acba6c2168ba4823581ce02a8838202a8828266c080250383c080,0x1b7c79691ab08a4e7baa9ab1791ca99d0eb15858acdb8eb018580a207d2b094,0x105c3eee8a39503f5b1ebe2d505bbe0e789ff02e485fbe1bb02d6a69aa9bb07,0x1dc02ecf38402c491dc1081e0e6049380a602ecf0843190802507d9eecdfd95,0x19ab0eb0bf2ebd6a8eb06e1a09403f4b09205d4a6c24bb5c40be7848202c493,0x185e789eb0ca4adb8cd9506a6b0dcccd50388e887a1ab09b6e8b2a9ab0cf28b,0x1c204bda2820495b1c20495b0c201a38080243089c0803b0ed3c080374204c3,0x1ab77e0a203a9c09407bef09209c8d6c209c8d68209e6858209e6848204bda3,0x1e18cd54fe396f1fb0497e5cb81eb06b9e5e789eb0daf8887a1ab0bb288b2a9,0x182a18404f9e0c214f3801e0ac4c0803f3089c0803b0ed3c08001904305b0f1,0x1a396f1fb01fda3a789fb01caa0a205dbc09403d9a092238e82e6238e82a602,0x106eacbdadcd7078dcc83b2d70287]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c46 : check b46 d46 = true := by decide +kernel
end

section
private def b47 : Box := ⟨![23363584,0,93454336,12697600,14729216,0,23363584,97517568,101580800],![38092800,12697600,108183552,25395200,29458432,14729216,38092800,101580800,105644032]⟩
private def d47 : Tree := packed [0x1220383c0800a3089c0800b0ed3c0800903c1c0800e0ac4c0800d0ed3c0800f,0x1b09401acf3dc06d2b38406d2b28401c2d1dc01c6f19c5781845780c41ad0c0,0x19bc5cb81ef0adbc5e789ef01ae86e4e1eb1ec7a896f1ab17f9e8c0d9ab06d2,0x19c058c918404eb80e603f8d0a6019680c0290cbed0a7bcd503c091e18c9501,0x1e4c4029fc3dc7cc39c058c9384188992e613ecc2a604a5b284029fc1dc7cc1,0x14dcc83b39503d1cad0d2d702e590f7bc95058c90940190e6c40190e5c40190,0x12b91c031b0c02607f6e4c789eb01abebdadd9506c6eaa18cd701dab0a7bcd5,0x1dc0186a39c07d3841ebbb2e61ccdc2a601c5e28402c7e18403a780c212d480,0x189ef02f9929eac9104e8d094019f909202c7e6c402c7e5c402c7e4c401bcc3,0x180843b91c04ed0c0243089c0803b4106bccbdadcd705a18c83b2d70283a5e7,0x101dac3dc5dd39c03d9838404eda28471c40280a1841ed8d0e619bcd0a60281,0x1d503d58c83b3d505d8a5e789ef03b5929eac9104eda094028186c4028184c4,0x1b38037b08029098ac0800c0383c0800a3089c0800b0ed3c0800907c0cbdadd,0x103a0968212b8a48202a5a3dc2fe39c07c5b38420b0ce0190e1c20190e0c237,0x1d1a8daa9ab169aabb3b0eb0ed6abedb8eb04cad29eac9107c5b09403a096c2,0x102fad0b9d2d50f8ae4c789ef01b4c79691af01ade7baa9af04cd88aff1ab05,0x19c19c2b2e619c2b2a671d18402d9d0c241b380220c9aad94ad9555cdb69395,0x1d0ccd306a290f7bc9501f48b80e2d305b7ce8dd1a906b4f094039183dc5ea3,0x183e0c02905eeeaa18cd701a7ead0d2d70b86c5e789ef01e3a78789eb059bea,0x1b992a603f3f284029591dc77f19c03fff1840ca4c0e609bcb0a601b8f0c401,0x1f9b09401d396c401d395c401d39484029593dc77f39c04f9b3840fe5a2e60e,0x103f7aaa18cd70389ead0d2d703cfac92ad9504aaafb6acd50192acbab39504,0x11391d48201d6d3dc61a39c01d6d0ce7cf1c27cf0c272c0802806ccc4b9a9eb,0x1fcab9ab0eb0e808bd6a8eb07a3909404fc809207eec6c2059b868202d3c582,0x103adb29eac9501f4addab39504d490edc2d509dfa887a1ab0b8d88b2a9ab12,0x1ddc0a632e080233089c0803b4104cea0e789ff05a785e789ef09a8edb8cd95,0x1a8eb07a3c0940493d092059fb6c20dd1b48202e393dc038ff38411c5d0e605,0x1b8cd9106b1d0dcccd5028ac887a1ab08b4a8b2a9ab0ecaeb9ab0eb0cd88bd6,0x1c02a90c0293089c0803b0ed3c0803742069fe5e789ef0895cdb8cd9505c6ad,0x1a39c03a893841ea6c2e61cf4c2a603a8928402c4818403acc0c208d4801cf1,0x120e8b2a9ab04ed809401c4f09202a0c6c402c485c402c4848401b8c3dc018b,0x1dadcd70fd1e18cd505ba8c83b2d701c8a5e789ef02f1929eac9126c887a1ab,0x182a609d8a0e608ead0a6200ac4c0803f3089c0803b0ed3c08001904306a78b,0x1a0e39505acaca0e2d305c8a09403f4c09201c493dc01b2e39c19c082e619f8,0x103a7c0e789ff02918bf7bd950388b29eacd504e58bf7bcd301c2ec]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c47 : check b47 d47 = true := by decide +kernel
end

section
private def b48 : Box := ⟨![23363584,12697600,93454336,0,14729216,0,23363584,97517568,101580800],![38092800,25395200,108183552,25395200,29458432,14729216,38092800,101580800,105644032]⟩
private def d48 : Tree := packed [0x10a3089c0800b0ed3c0800903c1c0800e0ac4c0800d0ed3c0800f068780800c,0x1e1b09401cb96c201c6c3dc01b0939c01b2c1dc06e1b0840bd4801f098ac080,0x1038d91e18c9501b6a4b0d1fb0c8cc4c789fb20a9a896f1ab19aae8c0d9ab06,0x1d6c20986c5c2018db3dc0597e1dc3fb19c09d4d084258480240d9af0a7bcd5,0x1eb04aba7a0d9bb0894f0f7bc851bb3ee8dd0ab0fe6aed8c8ab09d4d0940295,0x18dd5029aebdadd95029af0a7bcd5028eaad0d3d50efde5e789fb04aba8a789,0x1f1841efff0e616fca0a647c0c404cbd08411e4804aa1c04fb0c0290ffeeaa1,0x19094029784c401f2d3dc019fd39c029783840297828401f2d1dc31b19c01a1,0x1a4f1e18cd501f7ac83b3d505f8a5e789fb019de887a1ab0390c8b2a9ab0593,0x1a603b7a08441b1c04f80c0273089c0803b4104ed8bdaddd503e5ad94ad9504,0x1dc019f839c029683c40296828401f1e1dc31919c03b7a1841ef180e616f1b0,0x1b3d505f5a5e789fb019d8887a1ab038f88b2a9ab0590e094029684c401f1e3,0x189c0800b0ed3c0800904eacbdaddd503e3cd94ad9504a2f1e18cd501f6cc83,0x190e1dc24919c07a6808403848046c38046c080290383c0800c098ac0800a30,0x1eb04a1d29eac8507a6809409fdf6c20f97e4822bd1ce01c2f38201c2f28202,0x191bb01e9e7baa9bb07f5c8aff1ab08a9a8daa9ab12cdabb3b0eb0be2abedb8,0x1d0c02b0acd8d94ad9501b1b0a7bcd5039690b9d2d50ecc84c789fb01f38796,0x101d1d28402f9d1dc01a0918410dec0e60cf3f0a60497b08408d5c00ba48043,0x1cd95e601adf5a602bbc5c203f2e48202f9d3dc0497b3840589d2e601bfe2a6,0x1e78789eb0189accd90eb08aeec92ad9505f3afb6acd50589f09402bbc6c204,0x1a0c1dc0985a08412c48024b38024b0802804dea3e7b9eb01e585f49cf70aac,0x10c88ce8dd0ab0792aed8c8ab0985a09407b9d6c207eaf4827ff3827ff28204,0x1d507daefb6acc50784e9c0f1ab07eee9f3b9ab09ed8cd480eb03e98d97b8eb,0x1808026128ac5e789fb01ffebedb8fb0df8cc92ad9566ac92ad8504928fb6ac,0x1f7c09403ccf092098eb6c201d2968211f0b48201fec1dc47919c04aad08453,0x1d565f0edc2c50a86e887a1ab0bba88b2a9ab158dab9ab0eb0ed3cbd6a8eb07,0x189fb08c1edb8cd9502c4cdb8cd8503fd929eac950190addab385048190edc2,0x18202f0d1dc06e3d0e606e3d0a60596a0842de080273089c0803b4108d5a5e7,0x1a8eb05dbccd480ab07f4d09402deb09206eea6c201bda5c4038af4c208a7f4,0x1dcccd505dcc887a1ab0afae8b2a9ab02facbd6a8fb0dedeb9ab0eb08f7ebd6,0x189c0803b0ed3c080374207b285e789fb07e1adb8cd9505e1adb8cd85088890,0x19da887a1ab1bbb88b2a9ab0792e09401d6e6c26ec1dc0792e0840cb4801d30,0x1d3c0800190430cfcf1e18cd504dce5cb81fb09c8e5e789fb0385f29eac8520,0x19401ead6c20497e1dc26f19c09f7e08411e480210ac4c0803f3089c0803b0e,0x1f29eacc501c8eca0e39503d5a6f0c9ab1fb58cd480ab13bfed97b8ab09f7e0,0x1c024f0c02a13efc5e789fb0ef4ebf7bd9503ffebf7bd8503fff29eacd504af,0x18402b5c1dc55d19c01a18415a5f0e615a5f0a604fce08412c48011d3801181,0x1eb04fce09402c1868402fca584039f948402b5c3dc55d39c04fce38404fbb2,0x1bdd507a3caebbd9504eb8fd0ccd503858b9ab3d504f7c9f3b9ab03bbae8dd0,0x17beaeb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c48 : check b48 d48 = true := by decide +kernel
end

section
private def b49 : Box := ⟨![23363584,0,93454336,0,14729216,14729216,23363584,97517568,101580800],![38092800,12697600,108183552,25395200,29458432,29458432,38092800,101580800,105644032]⟩
private def d49 : Tree := packed [0x189c0800b0ed3c080090ac4c08001d1410ac4c0800d0ed3c0800f068780800c,0x1a382049ba28203f5e1c203f5e0c213e5c018a4800199b080280383c0800a30,0x1b6cacdb8eb0197a0a203a1c0940797a0920daba6c20bb4f5c21399d482049b,0x104a384b0d1eb0a9084c789eb0294a8c8a1ab01d8c8f3f9ab09938a99d0eb06,0x1948005a38001a6c080280383c0800c04d58ecdfd9576b0a7bcd54b828789fb,0x10dc2b5c21490a48204c9b38204c9b28248a1dc04a0e1c204a0e0c21ab5c01b,0x1eb05b9eacdb8eb01c393c4cc950190d3c4cc8502dee09406ffc0920dc2b6c2,0x1a0c02603facecdfd9551c3a789fb06fbc4b0d1eb0af6c4c789eb07e1ea99d0,0x1b4c226d3dc02c3e38402c3e28426d1dc02a5f18402c3e08471b5c017f48056,0x195059df29eac9562cb9ab0eb3fcbd6a8eb02c3e09412aeb6c212aeb58212ff,0x1c064b48001e8b1c0221586c3b2a9eb10cae5cb81eb0492e5e789eb37adb8cd,0x1d889e0e0eb12afaa94c8eb6d90a207f7909430c0920dd196c21483c4825cf5,0x10f8da0e789ff08cfb086ad9502b5909ab3950d918887a1ab0e91a8b2a9ab15,0x1b38203d1b28203b181c203b180820184b080273089c0803b4105f6f1ebe2d5,0x1c8eb5080a205e780940682f0920b87b6c203d1b5c204bec4c21083848203d1,0x186ad9502fcd09ab3950793a887a1ab07d988b2a9ab11f4a9e0e0eb0fec8a94,0x13089c0803b0ed3c0803742039d91ebe2d506aac0e789ff40e3a789fb06a9d0,0x1e58201da94c20db48482048ae3c2048ae28203e6b1c203e6b0c20194d08028,0x1c9e0e0eb09f7aa94c8eb41f0a205aaa09406d790920ca096c2048ae682048a,0x1ff48e3a789fb059af086ad956ed09ab3950be6c887a1ab0cd9e8b2a9ab0c8f,0x18001d10ac4c0803f3089c0803b0ed3c08001904405aa91ebe2d504f380e789,0x1bdd4c21189a48203a0f38203a0f28203a0f1c203a0f0c201878080270ac4c0,0x1e0eb10b5aa94c8eb66b0a205dda094069bb0920acbb6c268d68203a0f5c203,0x1c4cd95048baee0e39502f3b1f3f2d507eec6cdd1ab08b7e6f0c9ab1296e9e0,0x10ed3c080090ac4c08001d1410ac4c0800d0ed3c0800f05c5e0e789ff05ecce,0x1b1c204dfb0c242e5c013f4800cb0c028098ac0800c0383c0800a3089c0800b,0x10199ebd6a8eb02ddb094119086c21190858212d4848233b3dc02ddb38404df,0x181eb0c83c5e789eb0185cdb8cd9104ccb29eac9550929eac9101eecb9ab0eb,0x10790802c06a482b991ef0685a2c889ef38e4b0d1ef0297c4c789ef0cddc5cb,0x1947cd6823ea58406d8e48205b8b3dc7da39c09fab3845ee0c214b5c0079380,0x1ae8dd1a90cb0eed8c9a907dacb9ab0eb06d3cbd6a8eb02f9ae8dd0ab09fab0,0x1d308e6f0f7bc957ba9c792d702e4c9c792d37cce8dd1ad02f5e9f3b9ab1299,0x1802712f885e789ef06b2cc92ad9501bee98fbcd7028a8df4ccd50a9ea98fbc,0x1e3d3dc01c0e39c61f3c40699e38401e3d1dc01c0e19c06fbd08409e38009e0,0x1b9ab0ec1cb9ab0eb10faebd6a8eb06fbd094039c968206fbd58408e2c4c201,0x192ad9505e78df4ccd503c7b0f7bc9507fd8cbab3950c9be9c0f1ab0893e9f3,0x107efc09405d7d09206ede6c206ede6820a89b4c20a89b48274f080220394cc,0x1b3f2d50c9ae887a1ab0f9c88b2a9ab169ac9e0e0eb128b8a94c8eb01b0c0a2,0x176d080253089c0803b4104afe0e789ff08b3edb8cd9503c4eddab39506b18f,0x194c8eb07d3b0940592f0920ca096c20a9cd4c20a9cd48201bef3dc01ae839c,0x1afb3f2d501bdefb3f2d10af48887a1ab0dcca8b2a9ab16b0e9e0e0eb12c1ca,0x181a0e789ff06b98db8cd9501ebedb8cd9102fdf29eac9503eacddab395049c,0x1d7d48201b3b3dc01a3c39c03ede38456d080283089c0803b0ed3c080374205,0x10dfbca94c8eb07cfb09403e1c09201e0c6c209bc968203ede58406d1b4c207,0x1d50db6c887a1ab10dea8b2a9ab05bfa9e0e0ef029caa94c8ef0ed6c9e0e0eb,0x1904702a78db8cd9505bdedb8cd9102e6f29eac9502fecddab3950782cfb3f2,0x1d10bef80800b0ac4c0803f0af38080073089c0803b04ec8080030ed3c08001,0x1c6c207b2968202dea5840d8ef4c206b5a48202dea3845ed080260ac4c08001,0x1abea94c8ef15d3c9e0e0eb11b4ea94c8eb01d1a0a207c8d09404eab09201f5,0x101d9aca0e39104ccafb3f2d50adcc6cdd1ab0dafc6f0c9ab029189e0e0ef03,0x1088cebf7bd950481cca0e395]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c49 : check b49 d49 = true := by decide +kernel
end

section
private def b50 : Box := ⟨![23363584,12697600,93454336,0,14729216,14729216,23363584,97517568,101580800],![38092800,25395200,108183552,25395200,29458432,29458432,38092800,101580800,105644032]⟩
private def d50 : Tree := packed [0x1c080090ac4c08001d1410ac4c0800d0ed3c0800f05f7c0800c0bef80800741,0x19c01e9c0a606a2c08409d48052b3802ca0802c098ac0800a3089c0800b0ed3,0x1e60d87b5a6019bc5c201c084c205adc482019bc382019bc282029681dc4cd1,0x1f1ab03b789f3b9ab07c3cb9ab0eb03e0cbd6a8eb06a2c0940695b6c20ef0f5,0x1b6ada5049bedb8cd950389ef9bbcd504ac929eac9502cd8ae793a506bce9c0,0x18205f6d1dc4ec19c0a88c08417f4800783800780802c0efc84c789fb03ebca,0x1cb0b8beed8c8cb05b7ee8dd0ab0a88c09404c086c23d958401c284c20181b3,0x1e9c0f1ab079bc9f3b9ab03feabd6a8eb1eae8dd0db5c8ed8c8db1584ce8dd0,0x1f3a98fbda503eaec92ad950591adf4ccd50882f0f7bc9502ace9c793a502de,0x19784c2099784826191dc02ca80846ac080281396e5e789fb02fd898fbdb50a,0x180a9e0e0eb0f97ea94c8eb72b0a207ccc0940582b09208e396c204aa968209,0x1059485afb9eb03d0a8b2a9bb0bd5a887a1ab0af588b2a9ab01c489e0e0fb14,0x14107b38db8cd9502a1edb8cd8501c2b29eac95019caddab395068cefb3f2d5,0x1e695840ed294c201b7a1dc01a7819c04e6908401b1c042d080283089c0803b,0x1b2a9ab15aa89e0e0eb11c6ca94c8eb07d8909402f2809208dbf6c22fd68204,0x1afb3f2d505ab8fb3f2c5038ca887a1bb06c088b2a9bb09a2c887a1ab08f4e8,0x13089c0803b0ed3c080374207faadb8cd9502eed29eac9503c8eddab3950190,0x1c5f68203f1958408cfa4c204f5d48201b1c1dc01a1e19c03f1908455d08028,0x104aea9e0e0fb0f90a9e0e0eb0fadea94c8eb07ccf09403dbe09205bce6c206,0x18502cfcddab39507b3cfb3f2d503b488b2a9bb0e94c887a1ab0e9fa8b2a9ab,0x1803b0af38080030ed3c08001904705ca8db8cd950290adb8cd8502e3929eac,0x152938046f080280ac4c08001d10bef80800b0ac4c0803f04ec8080073089c0,0x1018e80a2078ce09406e3a6c201ecf68203d4a5840fa1c4c25da1dc078ce084,0x1ab0dd1a6f0c9ab029e89e0e0fb058aca94c8fb13bec9e0e0eb0b84ea94c8eb,0x19eac9502f8eca0e38503dccfb3f2d57bcfb3f2c506f183eea9fb0af7c6cdd1,0x10b0cfac0800932bfc080050bfec080031189c080014608e4ebf7bd9501bad2,0x1dc0195f39c0782b38403a2f1dc0195f19c0782b084271189c0800d0cfac080,0x1a8eb04f2ae8dd0ab0782b094018e96c2028eb68206f2d58405f6f4c203a2f3,0x1aba0d3951fa6f0c9eb09eca9c0f1ab0ab2a9f3b9ab0ac6eb9ab0eb0f8ccbd6,0x106accaf2ad950890acd4ccd5038cafd7bc9505ad]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c50 : check b50 d50 = true := by decide +kernel
end

section
private def b51 : Box := ⟨![23363584,0,93454336,25395200,0,0,0,97517568,101580800],![46727168,12697600,116817920,38092800,14729216,14729216,11681792,101580800,105644032]⟩
private def d51 : Tree := packed [0x1c479c1c001bff0c02403c1c08001d14103c1c0800d329180800b10db808009,0x19403f9b48204f3f3dc06d1b3c406d1b28404fff1dc6da19c04aca1c404aca0,0x187fec1ef048ea8a789ef08d8cae789eb14e38ccd90eb0abeed8db8eb06d1b0,0x1e28401a4a19c01c4818401c480c43e80c0240d8aeac0fd9509ffece7ac953c,0x105c08fd0cc9107dfe09403fa86c403fa85c402e083dc49b39c07dfe38407df,0x19503ceedd4e39507cbc8a789ef04ec8acdb8ef18cd8ccd90eb0ef6ed8db8eb,0x107c5d58210abd48201c2d3dc05b793840182841be5c03c91c0210d83cdb49d,0x1d4eab281eb0e82cae789eb09d8cfd0cc95049bafd0cc9105b7909410abd6c2,0x1c1c08001d14103c1c0800d3291808003a34102f7c7fec1ef07f788a789ef12,0x1d8a3c406d8a2847ad1dc04e7f18404e7f0c424b5c001a8d1c001d4c0c02303,0x1d0ef1299eccd90eb14b6cd8db8eb01b7b0a206d8a09406d8a6c406d8a5c406,0x144c0c02b31c3c0803b15d6c080374207fbace7ad9508a4ad8b839503e18a99,0x1a3d2847791dc61a19c01d8e1841ae380e61ae380a601d8e08420c5c032b1c0,0x1d0cc9105aee09404f9f6c441d5c201d8e4c401c9e3dc0187d39c05aee38402,0x105c9accd93d5208fb2839569e8a789ef03d3ca99d0ef02ef8acdb8ef0393cf,0x105ae8ca7cdd501d5cf9a9d95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c51 : check b51 d51 = true := by decide +kernel
end

section
private def b52 : Box := ⟨![23363584,0,93454336,25395200,0,0,11681792,97517568,101580800],![46727168,12697600,116817920,38092800,14729216,14729216,23363584,101580800,105644032]⟩
private def d52 : Tree := packed [0x139c0c0250383c0800a03c1c08001d14103c1c0800d329180800b10db808009,0x1bab3dc01b5839c0797838407978284059f91dc02ce819c01b5d18401b5d0c4,0x105e1acb4e0ef0fed8dcec0eb10f5ae93e8eb0797809404a6a6c404a6a5c403,0x1d1d08442b0c0250aff8ac0fd9506f4ef8ddc9506998aeff39505e1c8a789ef,0x183dc01b8839c03a8f3c403a8f38406d1d28403a281dc01b8819c06d1d18406,0x1f78ee8a0eb0ef3afb3e8eb06c48eaaac9506d1d09404fc86c404fc85c403a2,0x1800c0383c0800a03c1c0800e09edaac0fd9506a6aaeff39503abcae789eb11,0x18aa4820487e3dc2ae39c08bab3840286e28433f18433f0c410b0c0240f91c0,0x1a789eb1afbccb4e0eb1199acf3e8eb17efd0cc95088fcfd0cc9108bab09416,0x1dc04eaf3841c0fd5cbfacd9501dd8ca28395108d878789ef3ba7fec1eb2cc8,0x1c0eb0f98ce93e8eb1282ebf7bd950aaaaeaaac910989c09414ebb482058d83,0x1e617baa0a604cb90840df3802e90c02b28e7fec1ef11eaa8a789ef1abe8dce,0x101fdb3dc01b1839c04bdb38404cee28401fdb1dc01b1819c04cee18417baa0,0x104828eaaac9521b1a38907d3a7a18904cee09404bea6c401bab5c204b9a4c4,0x107a0dacdf705e9eac0fdd50687caeff3d519eae789eb09eee8a0eb2fb3e8eb,0x19108e3a0940a8b848203e583dc08e3a38417b5c01d0f91c0800c0383c0800a,0x1e1ef118fa78789ef1c878cb4e0eb11ed8cf3e8eb11b3ed9ead9507dcefd0cc,0x1bd950aabaeaaac91098aa0940d85f482058dc3dc098aa3841ea5c01d37a6e4,0x12fd0c02e28e7fec1ef11ebe8a789ef1ac0adcec0eb0f99ee93e8eb1284abf7,0x104e292840394b1dc0198d19c04e291841392d0e60ca1f0a60398c0840d9380,0x18595c4038594c40394b3dc0198d39c028193c40197b384028cf2e605abc2a6,0x1ece8ccd542aca0e39504b1edd1a904e29094038596c402beb5e60690c5a603,0x1d14103c1c0800d6680dacdf702adc1b9d3f726eab281eb07908bf7bd9507b8,0x18402c3c28402c18420b4b0e614fd80a602c0c42ee5c053a0c02903c1c08001,0x1cfd0cc9105fcd09402c6c40ce5e60895a6069dd5820389e3dc25f39c05fa83,0x1f50b868badddd504ece7ad95018aa693f501b58bd8a3d507bce8a789ef0693,0x193dc0482d3842095c01e378cc0803b108dc080374204b7a58389ef04a9f48d,0x19ead950ae8afd0ccd120bbada0f0ab14848de7b8ab0b91d09404afa5820583,0x1c0800d3291808003a34108decca7cdd501f5c7fec1ef14ade8a789ef0ce2cd,0x1f0c403fbc006a5c00b80c0280f91c0800c0383c0800a03c1c08001d14103c1,0x1cdd09452c6c452c5c416a1a48203e7f3dc15f39c08cdd38471a2841ff1841f,0x180ef27cbd3e8ef1ba7ecb4e0eb11daacf3e8eb22ed9ead9107cfefd0cc9108,0x18414a0c41285c00780c02a10a68ce7ad957ecd8b83950ff6c78789ef3e8b9b,0x1a0943ce6c42deb8a2de28e14c1e4820580b3dc0f839c08eb938473a28414a1,0x119eeedcec0eb0f9fae93e8eb10f1abf7bd95208bf7bd910a88ceaaac9108fa,0x13bc9f48df53e8aa693f513c7fec1ef10e7a8a789ef33ccb4e0ef1dccf3e8ef,0x1028be1dc01a0819c01d0e1840da7e0e60cd190a604f2908419e1c04490c02a,0x1a7e5e60cd195a601a1c5c401a1c4c4028be3dc01a0839c01dcc3c404f29284,0x18ae789eb039d8bf7bd950497ceaaac9502dc8ca0e39504f2909404b796c40d,0x111d1c024a0c02931c3c0803b15d6c080374203ade9f48df502fdcaa693f576,0x14cb39c05e9e38402aab28472e1841c80d0e61c80d0a672e0842095c023b380,0x18d9ead9506cced9ead9104c8efd0ccd505e9e09402c4a6c472e4c4028eb3dc,0x101ebeca7cdd5039ceccd93d56ea7fec1ef05dcc8a789ef03a3acb4e0ef6b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c52 : check b52 d52 = true := by decide +kernel
end

section
private def b53 : Box := ⟨![23363584,0,93454336,38092800,0,0,0,97517568,101580800],![46727168,12697600,116817920,50790400,14729216,14729216,23363584,101580800,105644032]⟩
private def d53 : Tree := packed [0x1dc01b3f19c7c91840582a0c264e0c030329180800b10db80800905c980800f,0x1c204b095c205e4b4c27fa482099aa3dc04fcc39c01ed938208b2f28401a081,0x1ef04a5ad8db8ef1598ed83bc910be8e6fae4890a90cab8b28908b2f09471d6,0x1e7f5a503dee1b9d3f7028caaeff3d503c5e492bbad49cae789ef03fc8ccd90,0x18edaede705c2afdf93f508d1c0dacdf701bfa7cdddf501aeaac0fdd502c093,0x1b4820895e3dc048e93840582842cd1840185f0c213d5c02a29acdab5f50189,0x1a8c8ab02f293a7a0a912ac8edac08b07bbafa8c88b0aeda09405abf58206b2,0x147ed83bd9107d4cd83bcd108d6ed83bc9136e0b8b3a906d0aedac0ab05faaf,0x1fdf70ad989f48df512f48ae789ef728ccd90ef019b8d8db8ef07d4cd83bd95,0x18206bac48207b3f3dc04bd83847bd28417e5c0243291808003a34102e58380,0x10ab88edac0ab06c3afa8c8ab0790cedac08b01e9efa8c88b0af7c09406bac5,0x1ef13b3cae789ef07d6ad83bd95108bed83bc910ab88edac0cb06c3afa8c8cb,0x104b190c225d38010802d329180800b10db8080090cf589f48df502bbeab281,0x104a5f482078d93dc02dff39c01d3c38406eed2e60194e28401d281841ae0a6,0x1e0b8b3a903adf3a7a18907d6d09403b68207e5c5e60eb9b5a605b5c40ba4c2,0x1b58ee8a0ef01b88fb3e8ef02a08ad0cd9103a88d83bc9511b98d83bc9106a3,0x19409e883dc28d39c06928426068fe0dacdf705f6c1b9d3f7039caae789ef07,0x16db1dbb98d32d1dbb98906a1cedac0cb1a9deedac08b10b38fa8c88b0d8df0,0x1cd83bcb50194ed83bcb17d8d83bc910ef180f1ad50f180f1a901ffd180f18d,0x1410298a380fdf763c3d4e3f717a0aae789ef15c78ad0cdb513a4ad83bcd144,0x1fcb38402d7c284018ad184018ad0c40fdbc02ff5c02ff0c02b3291808003a3,0x1a8c88f02d3aedac08b04cc8fa8c88b0b9cb094039ff6c407d4c3dc57b39c07,0x1ad83bc9102efaedac0cf01bbcedac0cb17c68edac0ab0c81afa8c8ab01bbaf,0x1e88aa693f50ff8eae789ef0f99cad0cd95028e8ad0cd910e8fed83bcd10199,0x103d889f48df502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c53 : check b53 d53 = true := by decide +kernel
end

section
private def b54 : Box := ⟨![23363584,12697600,93454336,25395200,0,0,0,97517568,101580800],![46727168,25395200,116817920,50790400,14729216,14729216,23363584,101580800,105644032]⟩
private def d54 : Tree := packed [0x1fdc18420a08401eeb0c02b329180800b10db80800905c980800f129580800c,0x1b4c203d7d48207c4b3dc02f8d39c02f8d38205fdc28407c4b1dc02f8d19c05,0x1950bfb86fae4890884cab8b28905fdc09404bd96c201d485c20682858203fe,0x193f509bae8a789eb059de0dacdf70298e7cdddf502c3a88b83f50f88ed83bc,0x102b8a39c06928409f481dc02b8a19c2403b3cf8bb5f543a49df3f503fbf2b8,0x106d1cedac0ab0493afa8c8ab0feedac08b0ee293a7a08909ce909409f483dc,0x1f504f0cd83bd9504f0cd83bcd50ef7cd83bc950882e0b8b3a90abd8fa8c8cb,0x106fbe0841bf0c0263291808003a3410d96e380fdf705ef83d4e3f716caa693,0x1b8f5a602b6a5c20594e3dc0180838403bdf2840594e1dc05b8d0e601b8b0a6,0x103ebefa8c8ab0dc1cedac08b0397cfa8c88b06fbe09403c5c68405b8d5e609,0x185c001b4e0c02e0bf7a9f48df506eccda789eb02808d83bd950aa9cd83bc95,0x15082e605a9828403fac1dc43f19c05a9818413c2a0e60ceea0a604dbc0840c,0x1c473a68404e7f5e603bdf5a601b6f5c401b6f48403fac3dc69f39c04a6e384,0x1c9eb09faead0cd95089bed83bcd501aee0b8b3a916a0b8b38905a980945096,0x1a19c26d08401e5c001e0c02c30cfefb5f55d8fefb3f577879a8bf305dfe7c0,0x10984b0940ac6c40ac68409b083dc04e3a39c26d38401d9c28409b081dc04e3,0x1950be4a6fae48908b4aae79395069baab8b2c909a8eab8b2a902a98ab8b289,0x1b6add501b5cab6ad952a86fae4e905d0eab6acd505fae6fae4a90d8faab6ac,0x10ac1a380fdf706faa3d4e3f723afe789eb2a8a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c54 : check b54 d54 = true := by decide +kernel
end

section
private def b55 : Box := ⟨![23363584,0,93454336,25395200,14729216,0,0,97517568,101580800],![46727168,25395200,116817920,50790400,29458432,29458432,23363584,101580800,105644032]⟩
private def d55 : Tree := packed [0x105c980800f129580800c068780800a078380800e33cb80803b129580803742,0x10784a28405edb18405edb0c401dba1c001f2d0c02403c1c0800e0ac4c0800d,0x1fdcfd0cc9504ddafd0cc910784a09410aa948202aed3dc01a1a3c405e38384,0x102ade8a789ef03e8aab281eb07f2cae789eb1397eccd90eb0dbccd8db8eb01,0x18419d6a0e619d6a0a601d780c415f1c041e0c0280ed3c080090c8b8ecdfd95,0x1f6c401d784c401e7b3dc0193f39c04c0a38405bd828479f1dc59819c01d781,0x1d5019ea8a789ef03de8a99d0ef02cfeacdb8ef03ceefd0cc9105bd809404ed,0x19fd09405b8b3dc1a3089c0803b4105c98bdaddd501f3eecdfd9505e5ac83b3,0x1d50187fec1ef14bea8a789ef0af18fd0cc9120b2acd480ab1299ad97b8ab0a,0x11299ad97b8ab0a9fd09405b8b3dc1a3089c0803b0ed3c080374214beebdadd,0x1c01d14beebdaddd50187fec1ef14bea8a789ef0af18fd0cc9120b2acd480ab,0x19ead9505a4efd0ccd10681e09402ccc3dc02f8f28421ee90e616b3c0a656d0,0x1c8ab0bbd8094069393dc1a04d2e58199ef1dc7fec1ef0793a8a789ef0bf7ed,0x1b281ef11facae789ef14ae8d83bd950ef2ad83bcd11cf08e8dd0ab1286ced8,0x1ab0ab78ed8c8ab0989e0940aa0e3dc03d7c39c0aa0e1dc03d7c19c2204ffca,0x1bc9504fdab84f48907f2e6fae48903e3d0c7938905fecab8b2c906c6ee8dd0,0x1f0c0280ae4c19cc5f707af81fce3f707af8d83bd9507af8d83bcd50d92cd83,0x1dc05fbd38446e2e60685928404e1841cd8b0e6128b80a60be0c20fa5c001d1,0x117cbd6a8ef02e4cb9ab0eb03ddebd6a8eb068590943685e603a5f48202e683,0x1c2e5d70be9a5e599ef07a68fd0cd956fd0cd9104c3acceacd505cbacceacd1,0x1218b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c55 : check b55 d55 = true := by decide +kernel
end

section
private def b56 : Box := ⟨![23363584,0,93454336,25395200,0,0,23363584,97517568,101580800],![35045376,12697600,116817920,38092800,14729216,14729216,35045376,101580800,105644032]⟩
private def d56 : Tree := packed [0x1f6c0800f0f91c0800c0383c0800a03c1c08001d14103c1c0800d329180800b,0x1be93dc79939c08c0e384028bc2844281dc34f18434f0c405a5c010e0c0260d,0x180eb10f7ae87a8eb08fcafd0cc9108c0e09401a096c401a095c413f0c48204,0x10190410ee18ac0fd950492eaeff3950ec1878789ef01d6cca8a0ef17d3edc2,0x1a3dc01aaa39c08d2838402e9b28447b18447b0c403f5c016d0c0270df6c080,0x19501b5afd0cc9105acca87c39108d2809401d8b6c401d8b5c412af948204eb,0x198ef17d2aecff0eb0e9b8f9a98eb0982e9d2ad9505c9a9d2ad9108a1afd0cc,0x1838404a0b2840186c1840186c0c407b5c02ac0c0270df3a78789ef02a28dfa,0x184e9fab39108ce80940397c6c40397c5c40fcbe482059be3dc01be939c08ce,0x1eb0bc2b0ba98eb0ea3c9c4cd9502c0eeaaac9507f6ceaaac916fe9fab39505,0x134f0c0250df6c0800f0f91c0800c0aed88a789ef04a28f9a98ef15e2afe9d0,0x103bae3dc01ee839c06c9d38406c9d28403bae1dc01ee819c13d18406c9d084,0x1e9c4cd9506f5ceaaac9507b3a9fab39506c9d0943ee6c404e4f68405a3e5c4,0x12c90c0280df6c08001904102cbe9c789eb11f08edbe0eb0fc8efa7a8eb09bb,0x105a3938405a39284038fe1dc01eaa19c7ba184119e80e6119e80a601dba084,0x188e7c39505a3909404b6968401bd85c402f995842794c4038fe3dc01eaa39c,0x1d9e9c789eb04d9efe9d0eb03c4b0ba98eb07d5e8abbd95069fceaaacd506c5,0x1dc01aae19c15c18410e290e60c9ab0a6059ca08408f5c001d4802bb0c02f01,0x1a6039095c404c2f3dc01aae39c059ca38415f2e602aef2a604a6e28404c2f1,0x1a8dab39504819180f0eb73f180f0ab0b9180f08b05dcd094039096c402aef5,0x198aae789eb029fb1da98eb09fbc89ead9507fbed83bcd50193ad83bc950389,0x193a3841f0df6c0800f0f91c0800c0383c0800a03c1c0800e0180e1b9d3f704,0x1d0cc9501d7cfd0cc9102d78b9ab39108ea9094159ac48204ded3dc4bc39c06,0x1a78789ef1a928dc280eb10a2ee87a8eb09eeeaebbd9506a5caebbd9107e5ef,0x106b9ef80c8ab0ba4f09406d4b3dc019dc39c2da284220df6c08001904111d4,0x1ccd166afd0cc9504f9ca87c29311b2ceb4b1a90d86af80c9a90df8aeb4b0ab,0x1a6e4e1ef16c6c78789ef0a8589d2ad950bddafd0ccd50a8589d2acd366afd0,0x19aa9a90daa8fc7a0ab068cd09aa8ab0bbcf09407d183dc7c939c33c2842203,0x1c9c4ccd303a4aeaaacd103a4aeaaac9503eea9fab2930fe6afc7a1a90aeed0,0x1e4802bb0c02960e7fec1ef169988a789ef0aaec9c4cd950980aeaaacd50aae,0x183840593828402bd91dc01e3919c018ce18410f9a0e610f9a0a60593808404,0x1c7a0ab05938094059386842695c404ecf58479b4c402bd93dc01e3939c0593,0x1e489c4cd9504faaeaaacd50788a9fab39503e9afc7a0eb04ca909aa8eb798f,0x18419c182e619c182a605b3828401bfe1840ad0c209e5c01693802ba0c02906,0x1d305b38094039de6c4039de58479a4c402a4c48402afb3dc01e0d39c05b383,0x189ef0289a9aaacd704c0c9aaacd305cfcfd0cc9504c7c9e0e2d702a5a9e0e2,0x1c6c284018fe184029fd0c20495c03183800cb0c02d029ae7fec1ef028fe8a7,0x18085a6018fe584029fd48203dcd3dc4a839c03afb3841497f2e60cffd2a601,0x104a4cfd0cc91018bab9ab39106ac8edac0cb06def094018fe6c403e7e5e60b,0x1f70b9e88a789ef04a0eaebbd950199caebbd9101adcaebbcd303958fd0cc95,0x105aca9f48cf701b2eaa692]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c56 : check b56 d56 = true := by decide +kernel
end

section
private def b57 : Box := ⟨![35045376,0,93454336,25395200,0,0,23363584,97517568,101580800],![46727168,12697600,116817920,38092800,14729216,14729216,35045376,101580800,105644032]⟩
private def d57 : Tree := packed [0x1c02b0f91c0800c0383c0800a03c1c08001d14103c1c0800d3291808003a341,0x1d38403a2f2845fb1840edac0e6199580a65fb0c406ebc00ee5c01fc38020f0,0x19ab39505ded094029ea6c40abac5e6029ea5845fb4c402cb93dc7fc39c05de,0x1fdcdb690ef02988aebbd9506c3aaebbd9104c3afd0ccd570efd0ccd104c3cb,0x1a8c88b0ce5d09408d893dc74f39c019ba284215786e4e1ef06a9e78789ef02,0x18edac0cb03a5cfa8c8cb019eaedac0ab02b1cfa8c8ab16b3cedac08b0defcf,0x1cba8a789ef17e3e9c4cdb511b0aeaaacd101e7c9fab3b501e9e9fab3950b96,0x1c3dc02b5f39c0782e3840782e28403b0c1dc02b5f19c058ba0843890c02519,0x1eb118a8edac0ab06a9afa8c8ab0782e094069ff684019ca5c405e6c58403b0,0x13742099fe9c4cd9506e18eaaacd509d1a9fab39502838edac0eb0c82afa8c8,0x1ab1292ede7b8ab0adab0940687f3dc25b39c28b2841c31c3c0803b15d6c080,0x115b4e8a789ef14d5caebbd950c8fefd0ccd101aa8b9ab39520a8ada0f0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c57 : check b57 d57 = true := by decide +kernel
end

section
private def b58 : Box := ⟨![23363584,0,93454336,25395200,0,0,35045376,97517568,101580800],![46727168,12697600,116817920,38092800,14729216,14729216,46727168,101580800,105644032]⟩
private def d58 : Tree := packed [0x1a2a606aca28401dce1840ddb80a632e0c02c3291808003a310db8080019042,0x1eb06aca09404ccd68404ccd584039ad3dc02c0f39c06aca38413eaa2e6068f,0x1a8c9ed019bcfa8c9ad40aedac1a90297eedac0ef05e3afa8c8ef04d58edac0,0x19702f6c8b8cc9324cfd0cc9140a8f483d502f6c8f483d105cdc8f4839108cf,0x10181e8b8cd910690efd0ccd504ddc8b8cc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c58 : check b58 d58 = true := by decide +kernel
end

section
private def b59 : Box := ⟨![23363584,0,93454336,38092800,0,0,23363584,97517568,101580800],![46727168,12697600,116817920,50790400,14729216,14729216,46727168,101580800,105644032]⟩
private def d59 : Tree := packed [0x10ca4e2e60197a2a6048fe28401d7918405cff0e60ef1f0a616f5c031c0c02f,0x1dcc09406dcc68401b5b5e603a185a603cec584049793dc02dcb39c0683f384,0x102b988dab39101eeb1dbb9ed0496d180f0ef048691dbb8ef01fd9180f0eb06,0x1d502acad83bc9505c38d83bc9101b1a8dab3f502fce8dab3d102eac8dab395,0x10484889ead91059cc89eacd73fad83bc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c59 : check b59 d59 = true := by decide +kernel
end

section
private def b60 : Box := ⟨![23363584,12697600,93454336,25395200,0,0,23363584,97517568,101580800],![46727168,25395200,116817920,50790400,14729216,14729216,46727168,101580800,105644032]⟩
private def d60 : Tree := packed [0x1c1dc029e919c019c91841094a0e60ce4e0a671908401e5c001e4802ab0c028,0x1e09405c2e6843485e605c2e58403b7c3dc029e939c05c2e38404d8c28403b7,0x1cce89ead9506ef8d83bcd507f588dab39504daf180f0eb06aaf1dbb8eb05c2,0x107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c60 : check b60 d60 = true := by decide +kernel
end

section
private def b61 : Box := ⟨![23363584,0,93454336,25395200,14729216,0,23363584,97517568,101580800],![46727168,25395200,116817920,50790400,29458432,29458432,46727168,101580800,105644032]⟩
private def d61 : Tree := packed [0x180a60fc3802dc0c02c12958080019d0ceb80800b33cb80803b129580803744,0x1dc01d2e39c05d883840aaba2e60be0d2a605d8828401c5f1840dbdb0e60c88,0x18dd0ef0487ced8c8ef05d8809464b6c404f3d684059ad58401c5f484028de3,0x1eb9ab3d501f6ab9ab39501beab9ab3910198cb9ab2d701f6ab9ab2d3049d8e,0x105a4caebbd9101f3aaebbcd7049bcfd0ccd57a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c61 : check b61 d61 = true := by decide +kernel
end

section
private def b62 : Box := ⟨![23363584,25395200,93454336,0,0,0,0,97517568,101580800],![46727168,50790400,116817920,25395200,29458432,29458432,23363584,101580800,105644032]⟩
private def d62 : Tree := packed [0x14480c02205c980800f068780800c129580800a0783808001d141078380800d,0x1850780efd0cc9508bfc09401ffa3c401ffa28402b0c1dc08bfc18408bfc084,0x189eb0288ca99d0fb15decccd90eb11cbad8db8eb08f7efd0cd9505e7efd0cd,0x103c1c0800d329180800b10db8080090af888a789fb04aa8ab281eb01dd8ae7,0x1c404a381dc76b19c01f991c40697e1840890f0845290c02303c1c08001d141,0x10eed8fb3e8eb08c68fd0cc850890f09402a8c6c402a8c5c402a8c3c402a8c2,0x1c02603c1c0800e0e87eac0fd950486eaeff3950bd0c8a789fb15fbaee8a0eb,0x1f3c401d2e2c403b881dc5d819c06af918416bdd0e614ada0a605d6d08439c0,0x1e8a0eb06f08fd0cc8502ad9180f08b06af909401d2e6c40290b5a62684c452,0x12f90c0250981aac0fdd501ffe987adb50397aaeff3d509b8e8a789fb02d9ce,0x1c402a5f4c404b6838202a5f28402fcd1dc6ae19c05f1918403e2e0840ae380,0x105f9afd0cc8503eaafc7a0cb05f1909402a5f6c416ce85e616ce85a602a5f5,0x1fff1dc41b19c2593802590802409e4aac0fdb503d3caeff3b50796c8a789fb,0x1c88b08a3b0940cb684089485c244b5825884c20880b48208d8b3820cb28404,0x1f48df5028daaa693f510ae88a789fb09ffefd0cc8516c2aedac08b0ce0afa8,0x108d2a38213c28404fac1dc48d19c23d38023d080263291808003a3410fbca9,0x18516b8eedac08b0cedefa8c88b08a5e0942aa68408bbb5c27bc4c207d6e482,0x19feaa693f50ff788a789fb12ecb4e0fb1aecf3e8fb09f58fd0cc8511adc0e3,0x105dca18412ccc0e60af1a0a604fbb0840985c001d8a0c02a0fabe9f48df502,0x1c402eec5e6068bb5a666d58266d48204d083dc03f9f38405dca28404d081dc,0x1eb07f3ed83bd9506d88d83bcd502c88d83bc9502a986fae48905dca0941af6,0x110f6c0a63c938020089dc89b99eb01be83d5adf50286eedf85f501a3cda789,0x1e0ed83bcc503939180f08b07dc909403e6d5e606c9c5a60491b1dc13d9c0e6,0x105acaab281fb0a8c8ae789fb04a5ad83bda508afcd83bd9504a5ad83bcd506,0x105c980800f068780800c129580800a078380800e33cb80803b129580803742,0x108c19c0692a18417c8d0e617c8d0a605c2e0840ba3803190c0240ac4c0800d,0x18505d2ae8dd0ab0692a09401acf6c401acf4c401acf3c401acf28402d0f1dc,0x1c0803b0ed3c08037420c81ed94add5348db693d509cb88a789fb05a1efd0cc,0x189fb0af18fd0cc8520b2acd480ab1299ad97b8ab0a9fd09405b8b1dc1a3089,0x102f4d1dc18bde0e618bde0a63ed3801c14beebdaddd50187fec1fb14bea8a7,0x1fec1fb0c8f88a789fb0d85cd9ead9506b88fd0ccc506a1ae8dd0ab06ea9094,0x18404a1e3dc07fad38415c28404a1e1dc0593a184059e808429f0c02401c5a7,0x116c9ae8dd0ab1095aed8c8ab07fad09404f5c684019ce5c4029594c402e0b4,0x18094069391dc1a068a8da789eb07b1ed83bdd508c3cd83bd9508c3cd83bcd5,0x1facae789fb14ae8d83bd950ef2ad83bcc51cf08e8dd0ab1286ced8c8ab0bbd,0x124919c05f6c184138be0e60cc2b0a6049af08401cdc0c02204ffcab281fb11,0x1ecceacd501a6ecf3f3a524ecf3f2d505f6c0940ec495e60bada5a602c7f1dc,0x10bed85e789fb04a4acceada5058fefd0cd9506c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c62 : check b62 d62 = true := by decide +kernel
end

section
private def b63 : Box := ⟨![23363584,25395200,93454336,0,0,0,23363584,97517568,101580800],![46727168,50790400,116817920,25395200,29458432,29458432,46727168,101580800,105644032]⟩
private def d63 : Tree := packed [0x1db80800910db80800f068780800c129580800a0783808001d141078380800d,0x1d18406cad0841a948034d0c02c03c1c08001d14103c1c0800d329180800b10,0x1a61ba5c413d4c407f3dc03c39c05cfc382029f828403faf1dc01abe19c06ca,0x1efd0cc850587d180f08b01edd1dbb88b06cad09402aeb6c414c995e612dec5,0x1d506b9e987adb5058ce9bd93b508b8a8a789fb15cecff0fb09af9a98fb07f5,0x1bdd0e616bdd0a605e3b08411d4800bb3802ea0c0290496e7cdddf50fe987ad,0x1b1c68402b1c5c402b1c4c401add3c401add28402e6f1dc64a19c05e3b18416,0x1ccd501fdcfd0ccc503c7eb9ab39502888fc7a0bb01c7afc7a0ab05e3b09402,0x1dc0afff08423a4802406e3e8a789fb04aa8aebbd95059dcaebbd8503d0afd0,0x1c0cb02e08fa8c8cb11b4eedac0ab0afeefa8c8ab0afff09404e496c20687a1,0x1d0ccd50697afd0ccc503dfaa8de1ab03818ac3b9ab02e8aac3b98b0980ceda,0x18003a34101dcc7fec1fb14a3a8a789fb06cfaaebbda50ce6caebbd9508c1af,0x1aedac0ab09aa8fa8c8ab048fefa8c88b0bd2809406cbd1dc28d19c20329180,0x1a5afd0ccd504f28fd0ccc501b8eb9ab3a50ddeeedac0cb04abafa8c8cb11f7,0x191808003a310db808001904217a488a789fb09a5aaebbda50d97aaebbd9508,0x1b5afa8c8bb01da8edac09b1496cedac08b0b9af09407c1f1dc01a8c19c2532,0x1cb14ddc890c98b51efa8c8fb05a5afa8c8eb0385cfa8c8db08cfcedac0bb08,0x1cd8504a9afd0ccc5029ccfd0cca508bdefd0cc9504dfa8f483f501d8a890c9,0x1bc81dc02f4b19c05a581843190c0260bdfe8b8cde5049ec8b8cdd504a9a8b8,0x1e09406d6a68406d6a58404bc83dc02f4b39c058c93c4028bd38401d9e28404,0x1a6c8dab3950598b180f0eb0997b1dbb8eb0bdbf180f0ab078691dbb8ab0797,0x10bbad0940a8ba1dc30e19c210183889eadd508ef889ead9508f88d83bcd50a,0x1b39575a8dab38507f59180f0cb1385b180f0ab07d9b1dbb8ab049ad1dbb88b,0x1c89eada513cbc89ead950391cd83bcd50d86cd83bcc503fecd83bca537c8da,0x12912958080019d0ceb80800b33cb80803b12958080374416f5aae789fb02de,0x1c0d28403dbd1dc11f184148580e613a0c0a606b4e08433a48033a1c033a0c0,0x18dd0fb06e8ce8dd0eb42ee8dd0ab06b4e09405d695840287c48401c0d38401,0x107ddafd0ccd501bdc9f3b9eb5089c0f1bb08e3c9f3b9bb01f8c9f3b9ab34ee,0x104c1aaebbd950882aaebbd85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c63 : check b63 d63 = true := by decide +kernel
end

section
private def b64 : Box := ⟨![23363584,25395200,93454336,25395200,0,0,0,97517568,101580800],![46727168,50790400,116817920,50790400,29458432,29458432,46727168,101580800,105644032]⟩
private def d64 : Tree := packed [0x18401d7b28409be91dc04dbe19c318410c0840185c00180c02c12f280800d41,0x1b2c908bceab8b2a903808ab8b2890985d09412868409be93dc04dbe39c2183,0x198eab6ac950be5e6fae48939eab8b3a907f9aae79395428ab8b2e905d2eab8,0x1f7078983d4e3f7428ab6add501be8ab6ad9505e3cab6acd506a5c6fae4a90d,0x10ac0a380fd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c64 : check b64 d64 = true := by decide +kernel
end

section
private def b65 : Box := ⟨![0,0,93454336,50790400,0,0,0,97517568,101580800],![46727168,50790400,140181504,101580800,46727168,46727168,46727168,101580800,105644032]⟩
private def d65 : Tree := packed [0x10aa7b3dc06df928406a3e1dc68f1845a90e616f990a66bf0c02337da80800b,0x10becc1d6ac8d01a181d6ac895aaae793955aaae792d54ecae7929506df9094,0x1030b928080039f4815a099d3f70791d3b391f70697c380fdf713f3cab6ac91,0x10b92808001d112f280800d12f280800b0b92808003b92b8e80800712f28080,0x1cfd180f0890cbb90940d8ac3dc01cfb39c019d828a749184220b928080019d,0x103e89180f1ad0dd291dbb9ad0bde91dbb8cb02f1d180f08d02e2f1dbb88d16,0x113bea7cdddf705b8888b83f7039eeab6acd1039eeab6ac9316f6aab6ac91]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c65 : check b65 d65 = true := by decide +kernel
end

section
private def b66 : Box := ⟨![0,50790400,93454336,0,0,0,0,97517568,101580800],![46727168,101580800,140181504,101580800,46727168,46727168,46727168,101580800,105644032]⟩
private def d66 : Tree := packed [0x1c0e612de80a604c6e08424b6c012a5c012a48002b2b0c02a189c8080029541,0x1c507f0cae7929507dd80942d83dc55828402d7a1dc06aaa19c07dd818411d8,0x1d6ad9970e1d6ad8901cee1d6acd909e1aae7938501e8eae792d508958ae792,0x105f0c08b9df73c80edb3f702f3ac81b9fb069aaa80c9fb03b3c1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c66 : check b66 d66 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨23,0,true,46727168⟩,⟨24,4,true,46727168⟩,⟨11,5,true,46727168⟩,⟨8,6,true,46727168⟩] hb (by decide +kernel)
  rcases box_cases_on 1 50790400 hN with hL | hR
  ·
    rcases box_cases_on 3 50790400 hL with hL | hR
    ·
      rcases box_cases_on 0 23363584 hL with hL | hR
      ·
        have hN := bounds_sound hv [⟨13,4,true,23363584⟩,⟨8,6,true,23363584⟩,⟨11,5,true,23363584⟩] hL (by decide +kernel)
        rcases box_cases_on 2 116817920 hN with hL | hR
        ·
          rcases box_cases_on 3 25395200 hL with hL | hR
          ·
            rcases box_cases_on 3 12697600 hL with hL | hR
            ·
              rcases box_cases_on 1 25395200 hL with hL | hR
              ·
                rcases box_cases_on 0 11681792 hL with hL | hR
                ·
                  exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
                ·
                  rcases box_cases_on 1 12697600 hR with hL | hR
                  ·
                    exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
                  ·
                    rcases box_cases_on 6 11681792 hR with hL | hR
                    ·
                      exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
                    ·
                      exact check_sound hv b3 _ (rebox hR (by decide +kernel)) c3
              ·
                rcases box_cases_on 0 11681792 hR with hL | hR
                ·
                  exact check_sound hv b4 _ (rebox hL (by decide +kernel)) c4
                ·
                  rcases box_cases_on 1 38092800 hR with hL | hR
                  ·
                    rcases box_cases_on 6 11681792 hL with hL | hR
                    ·
                      exact check_sound hv b5 _ (rebox hL (by decide +kernel)) c5
                    ·
                      exact check_sound hv b6 _ (rebox hR (by decide +kernel)) c6
                  ·
                    exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
            ·
              rcases box_cases_on 1 25395200 hR with hL | hR
              ·
                rcases box_cases_on 0 11681792 hL with hL | hR
                ·
                  exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
                ·
                  rcases box_cases_on 1 12697600 hR with hL | hR
                  ·
                    rcases box_cases_on 6 11681792 hL with hL | hR
                    ·
                      exact check_sound hv b9 _ (rebox hL (by decide +kernel)) c9
                    ·
                      exact check_sound hv b10 _ (rebox hR (by decide +kernel)) c10
                  ·
                    rcases box_cases_on 6 11681792 hR with hL | hR
                    ·
                      exact check_sound hv b11 _ (rebox hL (by decide +kernel)) c11
                    ·
                      exact check_sound hv b12 _ (rebox hR (by decide +kernel)) c12
              ·
                exact check_sound hv b13 _ (rebox hR (by decide +kernel)) c13
          ·
            rcases box_cases_on 3 38092800 hR with hL | hR
            ·
              rcases box_cases_on 1 25395200 hL with hL | hR
              ·
                rcases box_cases_on 0 11681792 hL with hL | hR
                ·
                  exact check_sound hv b14 _ (rebox hL (by decide +kernel)) c14
                ·
                  rcases box_cases_on 1 12697600 hR with hL | hR
                  ·
                    rcases box_cases_on 6 11681792 hL with hL | hR
                    ·
                      exact check_sound hv b15 _ (rebox hL (by decide +kernel)) c15
                    ·
                      exact check_sound hv b16 _ (rebox hR (by decide +kernel)) c16
                  ·
                    exact check_sound hv b17 _ (rebox hR (by decide +kernel)) c17
              ·
                exact check_sound hv b18 _ (rebox hR (by decide +kernel)) c18
            ·
              exact check_sound hv b19 _ (rebox hR (by decide +kernel)) c19
        ·
          exact check_sound hv b20 _ (rebox hR (by decide +kernel)) c20
      ·
        have hN := bounds_sound hv [⟨23,2,true,116817920⟩,⟨3,4,true,29458432⟩,⟨11,5,true,29458432⟩] hR (by decide +kernel)
        rcases box_cases_on 1 25395200 hN with hL | hR
        ·
          rcases box_cases_on 3 25395200 hL with hL | hR
          ·
            rcases box_cases_on 6 23363584 hL with hL | hR
            ·
              rcases box_cases_on 4 14729216 hL with hL | hR
              ·
                have hN := bounds_sound hv [⟨11,5,true,14729216⟩] hL (by decide +kernel)
                rcases box_cases_on 1 12697600 hN with hL | hR
                ·
                  rcases box_cases_on 3 12697600 hL with hL | hR
                  ·
                    exact check_sound hv b21 _ (rebox hL (by decide +kernel)) c21
                  ·
                    rcases box_cases_on 6 11681792 hR with hL | hR
                    ·
                      exact check_sound hv b22 _ (rebox hL (by decide +kernel)) c22
                    ·
                      exact check_sound hv b23 _ (rebox hR (by decide +kernel)) c23
                ·
                  rcases box_cases_on 3 12697600 hR with hL | hR
                  ·
                    exact check_sound hv b24 _ (rebox hL (by decide +kernel)) c24
                  ·
                    exact check_sound hv b25 _ (rebox hR (by decide +kernel)) c25
              ·
                have hN := bounds_sound hv [⟨3,0,true,38092800⟩,⟨3,2,true,108183552⟩] hR (by decide +kernel)
                rcases box_cases_on 5 14729216 hN with hL | hR
                ·
                  rcases box_cases_on 1 12697600 hL with hL | hR
                  ·
                    exact check_sound hv b26 _ (rebox hL (by decide +kernel)) c26
                  ·
                    exact check_sound hv b27 _ (rebox hR (by decide +kernel)) c27
                ·
                  rcases box_cases_on 1 12697600 hR with hL | hR
                  ·
                    rcases box_cases_on 3 12697600 hL with hL | hR
                    ·
                      exact check_sound hv b28 _ (rebox hL (by decide +kernel)) c28
                    ·
                      exact check_sound hv b29 _ (rebox hR (by decide +kernel)) c29
                  ·
                    exact check_sound hv b30 _ (rebox hR (by decide +kernel)) c30
            ·
              rcases box_cases_on 4 14729216 hR with hL | hR
              ·
                have hN := bounds_sound hv [⟨11,5,true,14729216⟩] hL (by decide +kernel)
                rcases box_cases_on 1 12697600 hN with hL | hR
                ·
                  rcases box_cases_on 3 12697600 hL with hL | hR
                  ·
                    rcases box_cases_on 6 35045376 hL with hL | hR
                    ·
                      rcases box_cases_on 0 35045376 hL with hL | hR
                      ·
                        exact check_sound hv b31 _ (rebox hL (by decide +kernel)) c31
                      ·
                        exact check_sound hv b32 _ (rebox hR (by decide +kernel)) c32
                    ·
                      have hN := bounds_sound hv [⟨8,0,false,35045376⟩,⟨23,2,true,105136128⟩] hR (by decide +kernel)
                      rcases box_cases_on 4 7364608 hN with hL | hR
                      ·
                        exact check_sound hv b33 _ (rebox hL (by decide +kernel)) c33
                      ·
                        exact check_sound hv b34 _ (rebox hR (by decide +kernel)) c34
                  ·
                    rcases box_cases_on 6 35045376 hR with hL | hR
                    ·
                      rcases box_cases_on 0 35045376 hL with hL | hR
                      ·
                        rcases box_cases_on 2 105136128 hL with hL | hR
                        ·
                          rcases box_cases_on 4 7364608 hL with hL | hR
                          ·
                            exact check_sound hv b35 _ (rebox hL (by decide +kernel)) c35
                          ·
                            rcases box_cases_on 5 7364608 hR with hL | hR
                            ·
                              exact check_sound hv b36 _ (rebox hL (by decide +kernel)) c36
                            ·
                              exact check_sound hv b37 _ (rebox hR (by decide +kernel)) c37
                        ·
                          exact check_sound hv b38 _ (rebox hR (by decide +kernel)) c38
                      ·
                        exact check_sound hv b39 _ (rebox hR (by decide +kernel)) c39
                    ·
                      exact check_sound hv b40 _ (rebox hR (by decide +kernel)) c40
                ·
                  rcases box_cases_on 3 12697600 hR with hL | hR
                  ·
                    rcases box_cases_on 6 35045376 hL with hL | hR
                    ·
                      rcases box_cases_on 0 35045376 hL with hL | hR
                      ·
                        rcases box_cases_on 2 105136128 hL with hL | hR
                        ·
                          exact check_sound hv b41 _ (rebox hL (by decide +kernel)) c41
                        ·
                          exact check_sound hv b42 _ (rebox hR (by decide +kernel)) c42
                      ·
                        exact check_sound hv b43 _ (rebox hR (by decide +kernel)) c43
                    ·
                      exact check_sound hv b44 _ (rebox hR (by decide +kernel)) c44
                  ·
                    exact check_sound hv b45 _ (rebox hR (by decide +kernel)) c45
              ·
                have hN := bounds_sound hv [⟨3,0,true,38092800⟩,⟨3,2,true,108183552⟩,⟨8,6,true,38092800⟩] hR (by decide +kernel)
                rcases box_cases_on 5 14729216 hN with hL | hR
                ·
                  rcases box_cases_on 1 12697600 hL with hL | hR
                  ·
                    rcases box_cases_on 3 12697600 hL with hL | hR
                    ·
                      exact check_sound hv b46 _ (rebox hL (by decide +kernel)) c46
                    ·
                      exact check_sound hv b47 _ (rebox hR (by decide +kernel)) c47
                  ·
                    exact check_sound hv b48 _ (rebox hR (by decide +kernel)) c48
                ·
                  rcases box_cases_on 1 12697600 hR with hL | hR
                  ·
                    exact check_sound hv b49 _ (rebox hL (by decide +kernel)) c49
                  ·
                    exact check_sound hv b50 _ (rebox hR (by decide +kernel)) c50
          ·
            rcases box_cases_on 6 23363584 hR with hL | hR
            ·
              rcases box_cases_on 4 14729216 hL with hL | hR
              ·
                have hN := bounds_sound hv [⟨11,5,true,14729216⟩] hL (by decide +kernel)
                rcases box_cases_on 1 12697600 hN with hL | hR
                ·
                  rcases box_cases_on 3 38092800 hL with hL | hR
                  ·
                    rcases box_cases_on 6 11681792 hL with hL | hR
                    ·
                      exact check_sound hv b51 _ (rebox hL (by decide +kernel)) c51
                    ·
                      exact check_sound hv b52 _ (rebox hR (by decide +kernel)) c52
                  ·
                    exact check_sound hv b53 _ (rebox hR (by decide +kernel)) c53
                ·
                  exact check_sound hv b54 _ (rebox hR (by decide +kernel)) c54
              ·
                exact check_sound hv b55 _ (rebox hR (by decide +kernel)) c55
            ·
              rcases box_cases_on 4 14729216 hR with hL | hR
              ·
                have hN := bounds_sound hv [⟨11,5,true,14729216⟩] hL (by decide +kernel)
                rcases box_cases_on 1 12697600 hN with hL | hR
                ·
                  rcases box_cases_on 3 38092800 hL with hL | hR
                  ·
                    rcases box_cases_on 6 35045376 hL with hL | hR
                    ·
                      rcases box_cases_on 0 35045376 hL with hL | hR
                      ·
                        exact check_sound hv b56 _ (rebox hL (by decide +kernel)) c56
                      ·
                        exact check_sound hv b57 _ (rebox hR (by decide +kernel)) c57
                    ·
                      exact check_sound hv b58 _ (rebox hR (by decide +kernel)) c58
                  ·
                    exact check_sound hv b59 _ (rebox hR (by decide +kernel)) c59
                ·
                  exact check_sound hv b60 _ (rebox hR (by decide +kernel)) c60
              ·
                exact check_sound hv b61 _ (rebox hR (by decide +kernel)) c61
        ·
          rcases box_cases_on 3 25395200 hR with hL | hR
          ·
            rcases box_cases_on 6 23363584 hL with hL | hR
            ·
              exact check_sound hv b62 _ (rebox hL (by decide +kernel)) c62
            ·
              exact check_sound hv b63 _ (rebox hR (by decide +kernel)) c63
          ·
            exact check_sound hv b64 _ (rebox hR (by decide +kernel)) c64
    ·
      exact check_sound hv b65 _ (rebox hR (by decide +kernel)) c65
  ·
    exact check_sound hv b66 _ (rebox hR (by decide +kernel)) c66

end HighSecondCell

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 :=
  HighSecondCell.fromMass HighSecondCell.closeModel