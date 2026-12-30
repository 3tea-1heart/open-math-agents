import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Adapted the rational certificate checker by @bigdegenenergy from PR #396623.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4404d864c65911bfd272b733014a32e7f69da60/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Changed the initial intervals and model membership proof. The subdivisions,
-- selected inequalities and Farkas multipliers below are new for this branch.

/-! Cover the input region by axis splits and derived bounds. At each of the
352 leaves a nonnegative combination of linear inequalities contradicts
the enclosing box. The kernel checks all splits, bounds, and sums over ℚ. -/

open scoped BigOperators

namespace CycleMassBox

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

private def initial : Box := ⟨![0,0,0,0,0,0,0,101580800,130785280],![31744000,72376320,72376320,72376320,72376320,72376320,72376320,105644032,131420160]⟩


set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi _s0mid s0Hi hsum ak kb cover top sp qb rLo rHi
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
  have el (j : Fin 7) : ev (CycleMassBox.L j) v = L j := by simpa only [CycleMassBox.L,ev_V] using vl j
  have er (j : Fin 7) : ev (CycleMassBox.R j) v = R j := by simpa only [CycleMassBox.R,ev_V] using vr j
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
  have ePL (j : Fin 7) : ev (ST CycleMassBox.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST CycleMassBox.R j) v = R j+R (j+2)+R (j+4) := by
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
    rw [show (initial.l 0:ℚ)/denom = 0 by decide +kernel, show (initial.u 0:ℚ)/denom = 5/64 by decide +kernel]
    exact ⟨(sp 0).le,s0Hi⟩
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
private def b0 : Box := ⟨![12380160,0,33648640,0,16824320,0,0,101580800,130785280],![31744000,72376320,53012480,18094080,36188160,18094080,31744000,105644032,131420160]⟩
private def d0 : Tree := packed [0x180144107c8e0800f0cd1e88001f20ac2c88001ea4214d4d8800b11a0e0800a,0x18403a3d1c46ac1840de7d0a6048e90c4018bfc803bb6c001bac0c02302eaa8,0x1048e90941789f0921181b098048e96c4048e94c4048e93c401b292c402dc82,0x1c028e6c001dbf0c02c08d0b0800a04a898800c06a5c0defdd507fec4eae3d5,0x19804e3b6c44dd5c404f194c404dcc6c60e83c21893c604eca2c650fc8030cb,0x1e080ddc929e080ddb50dc080dba7078fa080dadf0591e0941bf7c09219afc0,0x19cc541aaafbcc1089ca7d7b3b501b8a8cce3b501d9c3eba2d75dedf5d2d729,0x1f9a48001f20cea848001ea4212ad9c800b08dec0defdd571c49ebd9530a7ad,0x18401b5828602fc81840aebd0a602fc808418ac8004d6c013d4806bd0c0280e,0x113e5809804b186c401b58ac603c3a5c202fc84c401b5868602fc838402b1f2,0x1b4e0fdcdd505c9c4edf3d502ea8080dbdd02ea8080daf704b1809418cd9092,0x197a0c42cac8006e6c01194800192a0c02b0bcf848001ea1094a48003b94207,0x1a4c40196d6860180b3840397a2840289838602a0e2860397a1840bae80a603,0x1adb0bfc2d704adf09418bbf0920de0b09804adf6c40196dac603c3e5c20397,0x10a07b5e0fdcdd504928ab6fc8505abe4edf3d502c1f2dec3d54090bfc3d502,0x18003b50cea8480019d0ef9a48001f212ad9c8001ee4b0cea84800908d0b080,0x185e08001f213b9d88001ee0289b880140cdbc08001ea1094a48003b913c89c,0x1affc804db6c001ddf0c02c0bad90800f1c801330c6c48001f90289b8801c10,0x1cdd4c40ae6c601f3e68602c4a3c402c4a2840284a2c602bec1c402bec0c401,0x1ad04daa080daf70582e0941c98b092129fe09804c2d6c402c89ac622c5c402,0x1eac1ccc10398e4d0c3d504fd83b7f2db1bcbc9d2d712e080dbb70588c080db,0x101b1d0c02b12ad9c8001ee410ef9a4800d05baa09c8dd503ece3e19d9503ec,0x104bcb28403b2c604b98184109190a604bcb0c407bc806e9bc012b6c033a480,0x1df04bfe09419a0c09209ace09804bfe6c476dac640a5c204b8f4c404bfe3c4,0x1fee3f2dd9504feeaf2acc107f1a4e6b3d50dea88b2e306e080dbad06e080da,0x19fa0a671e0c4699c8034c6c001a5d0c02a13c89c8003b541028ee0ea9dd504,0x1909ac603dd85c201b494c40390968601b4938401b4928403d2c2c671e1c403,0x1dbdd01858080dbad05f7c080daf704c4a09419b9d09217ead09804c4a6c403,0x1f9a4800d08c0a084add502bd84c793d501adcf9ac2d728e080dbf5059ca080,0x1d5c08418bc8033bbc022d6c001aca0c02a12ad9c8001ee0cea848001ea420e,0x1c6c4039bf5c203eaf4c401fac6c604c0c3c404d5c28404cdc1841185f0a604,0x1d501d5a080dde52a8080ddb5108080dd8d04d5c09414ce90920784b09804d5,0x103b542059ea1e4ddc539aeb4d4c30783ccbcec9101c5e087fc8b08efa4bcc3,0x1c28604e1c18408d590a604e7b08430a6c07180c02b0bcf848001ea13c89c80,0x150f58202b6d4c4048fc78602ab868602b6d3c405f48602b0e28405f8938656,0x1c080dbf50be080dbdd04e1c080dbdb04e7b0941aff809202b6d6c40496c5c2,0x1e880039f5b02d088f4cc9505cf8cbcec9109a0aad8dc8509cef480d1d504e1,0x1ece880019d09a7c88001f214deb08001ee09a7c88001ea0dece88003b90dec,0x114f1e08001ee09baf88001ea0de3908003b91999f88003a30de39080039f0d,0x1ea0dcfe08003b91986c88003a30dcfe080039f0de39080019d09baf88001f2,0x103a30da98080039f0dcfe080019d09e1d88001f21598c08001ee09e1d88001,0x180019d0aaf988001f215e6808001ee0aaf988001ea0da9808003b918dfe880,0x18001f20ac2c88001ea4214d4d8800b0df9ec800df9ebc00df9e6c0150da980,0x1e38676d2860490d1840defe0a60490d08429ac8039d6c0018390c0250cd1e8,0x1941797c0920c97a0980490d6c401cda5c201bf85820490d4c402e983c402d6,0x18003b90dece880039f5b06abe0bd9dd505adc6f69c85088e84ddd3d50490d0,0x19080039f0dece880019d09a7c88001f214deb08001ee09a7c88001ea0dece8,0x1baf88001f214f1e08001ee09baf88001ea0de3908003b91999f88003a30de3,0x109e1d88001ea0dcfe08003b91986c88003a30dcfe080039f0de39080019d09,0x1b918dfe88003a30da98080039f0dcfe080019d09e1d88001f21598c08001ee,0x1c0150da98080019d0aaf988001f215e6808001ee0aaf988001ea0da9808003,0x10df9ec800df9ebc00df9e6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![22062080,0,33648640,0,26506240,18094080,0,101580800,130785280],![31744000,36188160,43330560,9047040,36188160,36188160,15872000,105644032,131420160]⟩
private def d1 : Tree := packed [0x1b8f2c6029cf1c4029cf0c401a4fc8041f6c02be5c001e3d0c02b08d0b0800a,0x190941ce9809214ffa09804ab86c401aac5c403d5e4c403d5e3c402dbf2c401,0x106e780fdcdd503a2a2ecfcd566a4edf3d501f3e080dae704b9e080dadb0591,0x1800d03a2ab808d8101b9a080a3b73ad0d493b505b7e0c5c3ad02a8a8eb82d7,0x1c013d6c001b880c02a0ef9a48001d112ad9c8001ee0cea848001ea430ef9a4,0x1b5a4c404b5a3c404b5a28403828604b2a1841085c0a604b2a0c433ac803f9b,0x190d2d7068080dbad04b8b09418f6e0920ad5909865dcc604b8b6c470a5c204,0x102d6c0b89dd504adcb85dd8104adc3c58cd507f2c4d883d508aef7c3d50c8a,0x1c41b8084429c800ad6c01385c00190a0c02a0bcf848001ea13c89c8003b542,0x103c0d4c40191b68602afa384028ee2840191b28602afa18408bad0a6029490,0x1f502a2e080dbbd04c1909419a7e0921889d0980191bcc602afa6c404a4f582,0x10982a0fdcdd504a3e080a3d702a591c5f3d502818080db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![22062080,0,33648640,0,26506240,18094080,15872000,101580800,130785280],![31744000,18094080,43330560,9047040,36188160,36188160,31744000,105644032,131420160]⟩
private def d2 : Tree := packed [0x186c00186c0c02b0ef9a48001d112ad9c8001ee0cea848001ea430ef9a4800d,0x103e0f6c62f93c42f92c403e3f2c62c91c401a1a0a62c90c41ecc801fabc03c,0x18080dbad059180941ce8d0921bc6f098089cc6048886c40198b5c2049094c4,0x1b50294d3e9d3b507b7eefad2d70a93c0d5cdd50282808093f53da4dea3d506,0x1d0c02e04a898800a02948c800c0bcf848001ea13c89c8003b54205adaeeab3,0x1d9d38403e7a2c401f6c3c601eb92c602c5c1c402d9d0c43dac8019b6c001b0,0x19f90941db7d09212a9a09803f3f6c40293f5c403eaa4c40182c7c61d86c602,0x1d504f5a78a9cd52084edf3d502efe2f3e2db05b3a080dbad02e9e080daf705,0x19d9501e887d3fd850188a8f6bd8102a1a080a3b702c3d1c0a2c305c180fdcd,0x1ca92c60391a1c40391a0c41ccc800cf6c001c0b0c02d0cf8c8800e0285878a,0x1e09804dbb6c402a49ac67c85c402f4d4c402d7f6c66393c42792c479b28401,0x1c080dbf501c6a080dba753c080daf702c0e080dacf05bec0941ee7d09212d1,0x104a3aaa5e3b506a2c3e7a2db05db80fdcdd505a1c5f18d9502c4edf3d503a7,0x1b480c40195ac805bf6c001e9f0c02d0bad90800f0f8cd4800e05a1c9c3fcc1,0x1f5c404b6e4c40295d6c623f3c439b2c401e282847d82c602d191c462f18403,0x1e080dbb704b6e080dbad05cfa09414d9909213a1e0987d8cc603b486c404c2,0x1d1e2dcf4c903c0e780c4c3058c88e2bcc106e880c7d2db02998080dbf504b6,0x197c0a6019680c4499c801ee6c001b7c0c02b07a1c5f49d9503fd93b9959502,0x10492b6c4059dd58404db948403bbc3c403f8b2c402fcb2c65df1c438818404,0x1dbb704cb8080dbad0184e080daf779e080dacf059dd0941daf80920798e098,0x19fad9508b386c2fd850abba8d29cc10198ced1a3b503faad87c2d701a6e080,0x1804696c001b280c02c0be2b48001ea13b4ec8003b50f8cd48001ce430288a6,0x18484019493c401b2d38404acb2c47b828401d1c2c602e4c1c402e4c0c44afc,0x197e080daf705a7b0941de5f09206a7c09801e6cc8603b0b6c40591e58404c2,0x1b505c9809bf2cb04d5a787dd9505f9cae1bd812ba080dbf50585e080dbad01,0x1baf0c02f04a898800a0cf8c8800e05f9c5d6ecc504d5a7eeecc103feb3aea3,0x1c603e8a6c601c3a38401c3a2c402acf3c605df92c603c1c266fc8034b6c001,0x1dadf04ffe0941ad7b09212d0c09804ffe6c403babac615d5c401c3a4847997,0x1c78ac4c343c4edf3d504d6d0d4e3d50386c080dbad06f98080daf70386c080,0x1cdd53ee29ec5a504f686998d9502b185defcd524c4bf94c902a8e6faccc536,0x102bcb2c601dec1c4058de0a601dec0c42dec8015c6c00190e0c02d04baa0fd,0x115b0d098049af6c428d4c4049af48401af96c601b4d68601b793c401b792c4,0x105c6eda9a3b55291a5f3b501c2c080daf703b6a080dadf05a6a0941de08092,0x1add502f2aa94ccc101d584e3a3d54ee0e7c2db02f2a5e3ad9501d08080a3d7,0x1c67cd1c403bd80a67cd0c40cfc801ee6c00182d0c02d0f8cd4800e07a7e0e3,0x1f5841e88860587848462c7c603b7f78604c9b6c601e4a3840282a2c403fcb2,0x180dbad01cfa080dadf058780941cb0b0920bccf0980394ecc601e4a6c401d2,0x1a0fdcdd508b4e6998d9508b4e7e9ecd1058f91b583d506c5c080dbb7028ba0,0x1a6c013e5c0018f90c02d0be2b48001ea13b4ec8003b50f8cd48001ce4301d9,0x1d0878603cf86c601fef38401fef2c4038181c40793a0a60391a0c440cc8032,0x1dbbd059d80941dac809204fce09801f2cc860391a6c40395a58404de848401,0x18882ecc10391c080a3d701868080a3b702a4f1e3f2d37e8080dbf504b88080,0x102dbe69edd9507dea9e6ad9103a08790bcd1079a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![22062080,18094080,33648640,0,26506240,18094080,15872000,101580800,130785280],![31744000,36188160,43330560,9047040,36188160,36188160,31744000,105644032,131420160]⟩
private def d3 : Tree := packed [0x133d6c05bd0c0250ef9a48001d112ad9c8001ee0cea848001ea430ef9a4800d,0x10497d4c402948384028493860184a2860497d1840fa490a60497d08429fc80,0x185088de4e5e3d50497d09417bf90920bc180980497d6c401c0a5c201cab582,0x1800a02948c800c0bcf848001ea13c89c8003b54206b6e0e8fdd50488aa95ec,0x1048891840ceea0a6048890842c9c801ab6c0018ca0c02d0bad90800f0cf8c8,0x19eb6c41ceac602f1a5c40381a4c44be4841ce68603cd938402b982843b8386,0x1810bc080a3d70195f1edf3d503c4a080dbf505afa0941e92a09204abc09805,0x1a9aced810adec5bfdcd5768aa3cc8576a3e2b2db02c2ccb6f2d7098aab80dd,0x18662b286038381840ae5f0a60383808438fc8015e6c001e4804180c02901d4,0x1c40ec0d5e60e97f4e601b694c401ccf48462b6c802bee3840383828401b8a3,0x1dc9503838080a3d703838080dbf503838080dbdd04c4d0941592e098038386,0x1c401fbd3c404bdd184088080a604bdd08416bc801fd6c021b0c02102f0cad8,0x1dbf504bdc080dbdb04bdd0941994b098029ee6c40eaab5e60e91d4e6029ee4,0x18601b9b286049cf1840f8ba0a6049cf08424ac802cb6c06ae0c02604bdc080,0x1920995a098049cf6c457e5c202b2d582049cf4c4049cf384049cf28402e3d3,0x106bd80fdcdd505c7aab6fc850891a4edf3d5049cf09417dcd0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![22062080,0,33648640,9047040,26506240,18094080,0,101580800,130785280],![31744000,36188160,43330560,18094080,36188160,36188160,31744000,105644032,131420160]⟩
private def d4 : Tree := packed [0x18001d112ad9c8001ee0cea848001ea430ef9a4800d08d0b0800a07c8e0800f,0x1c404b8f1c4109dd0a604b8f0c402cc80018a8bc01fc6c001dfe0c0280ef9a4,0x1079ea0980194ccc604b8f6c447a5c404b8f4c40297c666c604b8f3c404b8f2,0x104a7b9dd91069c8b80dd81078fe390ccd507e3a4c5f3d504b8f09418f9f092,0x101d6c0c41cac800ef6c005b5c00182c0c02b0bcf848001ea13c89c8003b542,0x1c47fb484019f96c64a868601d6c38401d6c2c401e992c601d6c1c405fde0a6,0x180dbf503d2a080dbbd04f5d0941bcee09218e2b09804f5d6c479f58202c094,0x1430ef9a4800d08f380defdd578aae6bd8178a3e7bcd506bea8e2e2d702ec80,0x1f08442ebc020f6c0019ce0c0250ef9a48001d112ad9c8001ee0cea848001ea,0x1c405aed78603a7e68604a4a3c404a4a28404a4a1840fd2b0a602dcb0c401c7,0x10addacaccc9108c8c4c5f3d504a4a0941886909204a4a6c403a7e58204a4a4,0x1e08409dc800bd6c078f0c0280bcf848001ea13c89c8003b54206cfc08095d5,0x18204a5e4c404a5e38404a5e28402e9b38601bcb28604a5e1840fab80a604a5,0x1b6fc850898c4edf3d504a5e094188ed09208b0d0980b8cc604a5e6c402ecd5,0x1ea430ef9a4800d08d0b0800a068cc0fdcdd540eaedfd8140e483ccd505d2ea,0x175d0c02b0bad90800f06bca4800c0ef9a48001d112ad9c8001ee0cea848001,0x1a2e60282d28401b3a2860282d18407b0a0a601df80c423cc8001b6c019f5c0,0x1c080921a81909803b5e6c402e4a58203b5e4c401b3a6863d83c401c5c38476,0x180a3d703d5afa3f3d547a080dcd702e6c080dbbd02e6c080daf704e9809419,0x1c0a603d7b08408dc802d8bc03ad6c002e5c06ab0c02c098ae0ea9dd502e6c0,0x1d5c4048594c41397c603fea78601c7d6c6048593c4048592c4048591840cbc,0x1a3a963ab969af30187b3dcf2d704b6e09418edf09204b5909803e7e6c40297,0x17180c02508a2e7c69d9108a2e8d48cd102b9e4e3a3d57f8fd293d501a08389,0x19a868604a6938404a692840fd990a602abd0c413f0841c9bc021a6c00ea5c0,0x108b4c4e2d3d504a690941890c09204a696c4039a858204a694c405d6a78603,0x10e06bca4800c0bcf848001ea13c89c8003b54206cbe0c98dd50baccba5cc91,0x18402e7d2c601a3f1c404c980a601a3f0c41cbc801cb6c06f90c02e0cf8c880,0x1f9f09218829098048bc6c43285c27c8582048bc48477f686038dc3840393d2,0x1ddb501efe080dbb703dfc080dbad01efe080daf703dfc080dadf0583b0941b,0x1cdd516e68ebd9508c480d4c90ac789f4c31088e38cc103f9a4edf3d50ca080,0x1f2c6029cd18407f880a6029cd0c41096c0018990c02b0f8cd4800e08e9a0fd,0x1a6c402a9d5c404c9b484049e87c658c7860484f6c6029cd384029cd2c402ab,0x180dbb75aa080daf7478080dadf04f6c0941bd3f09208d3f09801dbacc602ed,0x1d48001ce4309ed86f1ecd10599f0c3f3d509ed86ee8d95478080dbbd0492e0,0x1f2f0c43a8c801ad6c001e5c001c0e0c02e0be2b48001ea13b4ec8003b50f8c,0x1f6c404a6a58404c7948401b5968601c4a38402ece2c403e1c1c405c0e0a603,0x1dbf502f9e080dbbd01e9c080dadb05b8b0941ec5e09207cdc0986ffc8603f2,0x1c5928cd108a0a7dfecc141eff093d5038cb3f9f3b502f3d291c2c301e2c080,0x1c6c0019ab0c02c0cf8c8800e07b9c6ee8d9566e898dd9102d0cae6bd8102d0,0x19386c603b3f38403b3f2c402a0a2c61fb1c401c3e18406aad0a601e380c41f,0x1c080dadf059090941ce3f09204adb6c475958204a2948430c7c607abb78605,0x1ed8bb7dc9104bec4e5e3d501dcd19fd3b503a1e0aeb3ad01dc8080daf703b8,0x190842ec6c007c5c04e80c02b07cca0a9edd501cae8a7dd9101cae68bacd10d,0x101ed86c6039483840df2e6039482c448f1c402cb81840ba2a0a644f0c402cf,0x180daf704bda09418faf09206f8b09804bda6c402d795840394848404b997c6,0x108f2a8aaed9108f2a68ebcd102fdf1dea3d54ec290c2d74ec080dbf50284a0,0x104a1a386018fc2860491f1840df4a0a60296f0c401fb90841eb6c075c0c02b,0x1c403f8d68460f58403a7f4c46a948405e387860286f6860491f3c40491f284,0x1e4c8e2bc950383ccaa8c9106e284c983d50491f094179ef0920390909819b6,0x106dea4abcd9506dea4c09cd501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![12380160,0,43330560,0,18094080,18094080,0,101580800,130785280],![31744000,36188160,53012480,18094080,36188160,36188160,31744000,105644032,131420160]⟩
private def d5 : Tree := packed [0x109a7c88001f214deb08001ee09a7c88001ea0dece88003b90dece880039f5f,0x1ea0de3908003b91999f88003a30de39080039f0dece880019d0dece88001d1,0x1039f0de39080019d0de3908001d109baf88001f214f1e08001ee09baf88001,0x18001f21598c08001ee09e1d88001ea0dcfe08003b91986c88003a30dcfe080,0x1808003b918dfe88003a30da98080039f0dcfe080019d0dcfe08001d109e1d8,0x1a98080019d0da9808001d10aaf988001f215e6808001ee0aaf988001ea0da9,0x10df9ec800df9ebc00df9e6c0150d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![12380160,36188160,33648640,0,18094080,18094080,0,101580800,130785280],![31744000,72376320,53012480,18094080,36188160,36188160,31744000,105644032,131420160]⟩
private def d6 : Tree := packed [0x190908429ac806cb6c05bc0c0250cd1e88001f20ac2c88001ea4214d4d8800b,0x130ba86049094c430b6c802feb3c4038f838601bc9286049091840deea0a604,0x1b5fcd5069e8780ec8508a0a4eae3d5049090941794f09209a98098049096c4,0x18001f214deb08001ee09a7c88001ea0dece88003b90dece880039f6006a1a2,0x1908003b91999f88003a30de39080039f0dece880019d0dece88001d109a7c8,0x1e39080019d0de3908001d109baf88001f214f1e08001ee09baf88001ea0de3,0x11598c08001ee09e1d88001ea0dcfe08003b91986c88003a30dcfe080039f0d,0x103a321cda080030da98080039f0dcfe080019d0dcfe08001d109e1d88001f2,0x18001d10aaf988001f215e6808001ee0aaf988001ea0da9808003b918dfe880,0x10df9ec800df9ebc00df9e6c0150da98080019d0da980]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![12380160,0,33648640,18094080,16824320,0,0,101580800,130785280],![31744000,54282240,53012480,36188160,36188160,36188160,15872000,105644032,131420160]⟩
private def d7 : Tree := packed [0x1b0c0290cd1e88001f20ac2c88001ea4214d4d8800b0cf8c8800a08d0b0800e,0x1a2c401e3c2c60db1c401fef1840785a0a6028ca0c40aec8005cbc00fd6c07f,0x11a88c09218eac0981accc603d5a6c403efe4c47be6c667d686028ca384028c,0x1039f5709a4e0f9edd503c78b80a3b5039289e8d2d705dad1edf3d504d2b094,0x180039f09a7c88001f214deb08001ee09a7c88001ea0dece88003b90dece880,0x1f88001f214f1e08001ee09baf88001ea0de3908003b91999f88003a30de390,0x198c08001ee09e1d88001ea0dcfe08003b91986c88003a30dcfe080039f09ba,0x10aaf988001ea0da9808003b918dfe88003a30da98080039f09e1d88001f215,0x14214d4d8800b0df9ec800df9ebc00df9e6c0150aaf988001f215e6808001ee,0x103faf1840da6e0a603faf0c44ea6c07bc0c0270cd1e88001f20ac2c88001ea,0x1019ce58203faf4c401e4d78606b8968603faf3c403faf28466838605f4c286,0x18ad8dc9107f5e4bcc3d50be988cfe29503faf094169dc09203faf6c40d85c2,0x1b08001ee09a7c88001ea0dece88003b90dece880039f5702d3a08095d501fd,0x1baf88001ea0de3908003b91999f88003a30de39080039f09a7c88001f214de,0x10dcfe08003b91986c88003a30dcfe080039f09baf88001f214f1e08001ee09,0x1b918dfe88003a30da98080039f09e1d88001f21598c08001ee09e1d88001ea,0x1f9ebc00df9e6c0150aaf988001f215e6808001ee0aaf988001ea0da9808003,0x101f20ac2c88001ea4214d4d8800b0cf8c8800a08d0b08001ce410df9ec800d,0x1f9a48001f212ad9c8001ee490cea84800906bca4800a03e4b0800f0cd1e880,0x11085e08001f213b9d88001ee0cdbc08001ea1094a48003b913c89c8003b50e,0x1c40184bc802ae6c025f5c001b280c0271c801330c6c48001f91094a48001d1,0x1d58202fcb4c402fcb38401ced2c401adf28461c402fbd1840ab3b0a602fcb0,0x1d502dbf480c9f502dbe080dbdd04aaa09418a7e09217c5809802fcb6c40498,0x191840eb4f0a604a590c4069bc01ed6c077f0c02508d4c0d1edd502fa92b393,0x19804a596c40394e58204a5948404cde78602b1d68604a5938404a5928404a5,0x1800a06c8c0defdd5099bcaafbc9108aba4eae3d504a59094188af09204acd0,0x1a48003b913c89c8003b50ef9a48001f212ad9c8001ee490cea84800906bca4,0x1c6c48001f91094a48001d11085e08001f213b9d88001ee0cdbc08001ea1094,0x10499c0c40af6c00ce5c0018dd0c0250ef9a48001f24112ad9c800b1c801330,0x198d582029db4c40281848404fde78602cdc686049ec384049ec2c40fbd80a6,0x1edd509fbcabbac9108aca4d9f3d5049ec09417e5a09203a5e098049ec6c403,0x1069bc01b96c031e5c001ad90c02a1094a48001d11094a48003b94206c280b3,0x102d7958204a6e4c404a6e38403eec28403eec1840fb3a0a603cbf0c472bc80,0x1d545a080dda9019fe080dcd704a6e09414d3b092128990980b8cc6049be6c4,0x1c07680c02b05aea2d2b5d55ae4eccda1168080a3d7089d84edf3d51ad0bfc3,0x1c40485d38404c9b2840384e3860199b28604c9b1840faec0a604c9b0c423d6,0x1b09419d6a09204c9b6c460a5c401c0c4c40388f4840384e7860199b68643e3,0x189c7f2cc9502dd87a092d5028ba0b0ddd5059eecc8dd8105c6e4eae3d504c9,0x109a7c88001ea0dece88003b90dece880039f5b3d8b80dd8104dda3c0dcd506,0x1b91999f88003a30de39080039f0dece88001d109a7c88001f214deb08001ee,0x1039f0de3908001d109baf88001f214f1e08001ee09baf88001ea0de3908003,0x18001f21598c08001ee09e1d88001ea0dcfe08003b91986c88003a30dcfe080,0x1988001ea0da9808003b918dfe88003a30da98080039f0dcfe08001d109e1d8,0x1ec800df9ebc00df9e6c0150da9808001d10aaf988001f215e6808001ee0aaf,0x1a3c403e0a28405a9e28603e0a1840afbb0a603e0a0c47bc6c03af0c0270df9,0x188809228b09803e0a6c403e0a5840286e4c401d9c48463978605dee68603e0,0x101a485acac9501c6aad8dc9107c0c4dfc2d50aa7e8cfe29503e0a09415]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![15872000,0,33648640,18094080,16824320,0,15872000,101580800,130785280],![31744000,54282240,53012480,36188160,36188160,18094080,31744000,105644032,131420160]⟩
private def d8 : Tree := packed [0x1a4800a0bad90800f0cd1e88001f20ac2c88001ea4214d4d8800b0cf8c8800a,0x1bef18406a8c0a63af0c0270ef9a48001f20cea848001ea4212ad9c800b06bc,0x133f8c602d384c401d7d6c66c968601a9c3c412c6a2e601ddb2c401e2a1c402,0x1d38080dbb30587c080dadb05cad0941fabe09804a196c4019aaac601a9c5c4,0x1cf848001ea1094a48003b9420b95a080dcd705efa080dbf502d38080dbdd02,0x10280c28602b4e18408cec0a602b4e0c41cfc80249bc009c6c001a2c0c02c0b,0x1cef6c401ba8ac6029b95c202fba4c40280c6860190d3c401a4938402b4e284,0x104f6cff093d5018d8986b3b504b4af80b2d704cef09419f5809213d8b09804,0x186c00be3e0c02706dbc0defdd5028489a29d81028485abdcd50282a4eae3d5,0x1b6862aaef3842aaef2842aaef184018eaad0a62aaef08401c4ac803cbbc067,0x101edeca0924a80c0982aaef6c416dbf5c20a83d5822aaef4c42586b78613c8,0x1800a0bad908001904141bfa08095d54a8ceac8bc9154dde4c5f3d52aaef094,0x1d6c021f48001cfe0c02212ad9c8001ee0cea848001ea420ef9a4800d06bca4,0x1c6c403f9c4c403f9c3c403f9c28403f4b1840eb6a0a603f9c0c401c79bc046,0x19c8003b54207f384c5f3d5068dd480d1d503f9c0941696a0921191e09803f9,0x14782c80183e28602f1c1840aa7b0a602f1c0846fe0c02a0bcf848001ea13c8,0x1bcb6c401cafac603d0d5c202f1c48402c4878602f3e68602f1c38402f1c284,0x101f3e080dbdd01f3e080daf701a1e080dadf04bcb094198db0920cfcb09804,0x114b48043d0c02a07d180fdcdd505888ab6fc9105b3a4edf3d501a1e080dbf5,0x186048aa3c4048aa28401998386589286048aa1840df4a0a6048aa0c436b6c0,0x1f4809204ada098048aa6c458e5c403b1c58432a4c403d8848401d5c78671e6,0x19f5b05d0a3a3fd9503ab8ad4ac9102b28bc2fc85079ec780f395048aa09416,0x1019d09a7c88001f214deb08001ee09a7c88001ea0dece88003b90dece88003,0x18001ee09baf88001ea0de3908003b91999f88003a30de39080039f0dece880,0x1e08003b91986c88003a30dcfe080039f0de39080019d09baf88001f214f1e0,0x1a98080039f0dcfe080019d09e1d88001f21598c08001ee09e1d88001ea0dcf,0x10aaf988001f215e6808001ee0aaf988001ea0da9808003b918dfe88003a30d,0x1f08404cc807e86c02990c0280df9ec800df9ebc00df9e6c0150da98080019d,0x1968603f0a3c403f0a28474c386028fe28603f0a1840bc280a601cbc0c402a4,0x19fc8ca929503f0a09415e2a09205fb809803f0a6c403ce84c401f0a78602d1,0x105c6828cdd9501f7cac8bc910796a694e39504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![15872000,0,33648640,18094080,16824320,18094080,15872000,101580800,130785280],![31744000,54282240,53012480,36188160,36188160,36188160,31744000,105644032,131420160]⟩
private def d9 : Tree := packed [0x10f0cd1e88001f20ac2c88001ea4214d4d8800b0cf8c8800a08d0b08001ce41,0x19c8003b50ef9a48001f212ad9c8001ee490cea84800906bca4800a0bad9080,0x194a48001d11085e08001f213b9d88001ee0cdbc08001ea1094a48003b913c8,0x1a601ade0c464d0c0250ef9a48001f24112ad9c800b1c801330c6c48001f910,0x104ef96c402fba4c401f3f48404ef93840ac5e2e604d8b2c403a391c411e3b0,0x1dea4eda3d52da080dcdd0782e080dcd704ef909407cfa092149890980becc6,0x105f5c07fe0c0291094a48001d11094a48003b94256a9be85a12daaacad8109,0x1c405f1e7860388f68604a3b38404a3b2840fcf80a602f5e0c4288bc031d6c0,0x1c3d507b0bfc3d5068e8792d704a6b0941891d09204a6b6c402fdd58204a3b4,0x106b1e0fdcdd51fa9aafd811fa5c6ccd50be3cab6fc91088d84edf3d50292de,0x18404a38284019ba3861b928604a381840eadf0a604a380c44486c05980c029,0x19417ff909202e4e09804a386847fc58404a3848405f9c78602a0e68604a383,0x1b6c3beecd504ce86e8bcd104eecaae9c9106c784cfa3d55dc7afe39504a380,0x103a5c0840bbc8016ebc050b6c05ce0c02b0bad908001904106e283de8d9502,0x1adc58403c3d48401e9d78601d2c68603c3d38403c3d2c402c1c1840b9d80a6,0x18cd1039d91edf3d503a4d1c682d704fc80941bf2e09204e0909804f7e6c403,0x1c0a5e0ed9506a4e9b2bd813ca2ea83ad029ea8f7e3952ae8ffa39109f886f3,0x1a7c88001f214deb08001ee09a7c88001ea0dece88003b90dece880039f5f02,0x10de3908003b91999f88003a30de39080039f0dece880019d0dece88001d109,0x19f0de39080019d0de3908001d109baf88001f214f1e08001ee09baf88001ea,0x101f21598c08001ee09e1d88001ea0dcfe08003b91986c88003a30dcfe08003,0x18003b918dfe88003a30da98080039f0dcfe080019d0dcfe08001d109e1d880,0x18080019d0da9808001d10aaf988001f215e6808001ee0aaf988001ea0da980,0x10aecf6c00aecf080140df9ec800df9ebc00df9e6c0150da9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![12380160,0,33648640,36188160,16824320,0,0,101580800,130785280],![31744000,72376320,53012480,72376320,36188160,36188160,31744000,105644032,131420160]⟩
private def d10 : Tree := packed [0x1e4c066c0c0220cd1e88001f20ac2c88001ea4214d4d8800b11a0e080029141,0x188c48402d8b786028ad6860488c3840488c2840dd4c0a60488c0c43286c006,0x19f5f0bd9a790bc91089184bcc3d50488c09416e9f092068490980488c6c404,0x101d109a7c88001f214deb08001ee09a7c88001ea0dece88003b90dece88003,0x18001ea0de3908003b91999f88003a30de39080039f0dece880019d0dece880,0x1e080039f0de39080019d0de3908001d109baf88001f214f1e08001ee09baf8,0x1e1d88001f21598c08001ee09e1d88001ea0dcfe08003b91986c88003a30dcf,0x10da9808003b918dfe88003a30da98080039f0dcfe080019d0dcfe08001d109,0x1150da98080019d0da9808001d10aaf988001f215e6808001ee0aaf988001ea,0x10df9ec800df9ebc00df9e6c0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![0,0,53012480,0,0,0,0,101580800,130785280],![31744000,72376320,72376320,72376320,36188160,36188160,31744000,105644032,131420160]⟩
private def d11 : Tree := packed [0x104d8d08001f21dfca08001ee04d8d08001ea099df08003b9099df080039f47,0x11bc013099df080019d099df08001d1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![11110400,0,15554560,0,36188160,0,0,101580800,130785280],![21427200,33966080,36188160,18094080,54282240,27141120,15872000,105644032,131420160]⟩
private def d12 : Tree := packed [0x116c0131696b88003b90dc6888003b514fbb88001f20cab888001ee44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![21427200,0,15554560,0,36188160,0,0,101580800,130785280],![31744000,16983040,36188160,18094080,54282240,27141120,15872000,105644032,131420160]⟩
private def d13 : Tree := packed [0x1cbf1c404cbf0c403dafc8001aba6c0039ae0c02901f688801c4103e4b0800f,0x19856ecc604cbf6c404cbf4c403c2d3c40189a38404cbf2c457c3c675f2c604,0x1c4d108d6a4edf3d502c3c080dda90997e080daab04cbf09412d8a0920da2a0,0x1f69480165706bca4800e41c0fdcdd50485a98fbd8503f2c2c0ccd502d6b2f3,0x1099bf880162dc4801419cbac8003b910fafc8003b511c6c4801a25e4801808,0x11809c1dc8016798c801419a5c88003b910d5988003b511eca8801a71ac8018,0x109e7c0801601c4d4801418ffe48003b910afb48003b512928c801a01bcf480,0x108f0b6c008f0b0c01518da808003b91089d08003b512b7f0801a0288bc8018,0x18003b91080f48003b512c0cc8001f209f09c8001ee4f0cd6d4800911e0ec80,0x1c08001ea17b1b88003b90ee1888003b513e0b88001f20b90888001ee18d1a4,0x103b90dc19c8003b51580a48001f201a3dc80180caff48001ee5ff480140aa5,0x1e1c404d8e0c403a8dc800183d6c0039180c02a04a898800c16c0131691cc80,0x1019fdcc604dbe6c463f5c404dbe4c404dbe38404dbe2c41cd3c60df2c604d8,0x182b7a2d76080dda9068080dbad09b1c080daab04dbe0941abbc09205ce8098,0x1c02b0486a4800a39a7ccbd8507898aedfd8107c2a483ccd507efe4edf3d506,0x1afe38404afe2c403a3e3c605b5f2c63ca1c43ca0c40390fc807b96c0039a90,0x11690909207eaf09801a5ccc60487f6c404afe5c404afe4c454e7c61fb6c604,0x1f183fcdcd507e781ccc3ad0797a2b4e2d76ee080dda978c080daab04afe094,0x1c402ffec8078e6c00384a0c02c09dab6800e01a9c7b5ad9106c7c9a1cd8507,0x1c4298ac601d285c404fde4c40281e3c402fc838404fde2c404e381c404e380,0x106c080dda935c080dbad09c68080daab04fde0941beaa0920288a09804fde6,0x1fd850281a3e4fcd506a5c9f7ecc10296eb808c9106d7a4ea93d535c2b4e2d7,0x1d0c0270bddc88001ee4115c8f8800d028dc4d4ed950281a7f89d91049887c4,0x1b38401b4d2c402add28403f3e1c40ca790a603fbe0c401b1ac803fc6c001dd,0x1f532e080dbb70495909417b1909211f4c09803fbe6c403fbe4c419b68603e2,0x1c88003b54106dae0fdcdd506d7e4edf3d543b3f5d3a57691a182d332e080db,0x1aac2c47fd2c602b6d1c40486c0a602b6d0c470cc803ae6c001aad0c0290cf8,0x1a0941aaf909217cb809803b6a6c402f0c58204c49484018be68602aac38402,0x102a7a4edf3d502d2e298fbad02c5e080dbdb378080dadf048ea080dab704d9,0x108eae0fdcdd501bbc4bfb3dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![21427200,16983040,15554560,0,36188160,0,0,101580800,130785280],![31744000,33966080,36188160,18094080,54282240,27141120,7936000,105644032,131420160]⟩
private def d14 : Tree := packed [0x1c404a6f28404a6f1c404a6f0c402dbac800189e6c002cab0c02206bca4800e,0x1b3d508cde080daab04a6f0941894b09211d1a09804a6f6c404a6f4c404a6f3,0x1cc8001f209f09c8001ee4d0cd6d4800906bde0f7fdd50fc3a0edc508a4c4eb,0x1e1888003b513e0b88001f20b90888001ee18d1a48003b91080f48003b512c0,0x10dc19c8003b51580a48001f20caff48001ee0aa5c08001ea17b1b88003b90e,0x1ecec8001b586c003a0e0c02b0c92ec800a04a898800c16c0131691cc8003b9,0x194809804cf96c404cf94c404cf93c404cf92c42ee2c604c791c404cf90c403,0x14ba7bab2c501f9e080dda910a080dbad098ea080daab04cf909414b9c0920d,0x1dd8501e6a2c0ccd501f9e1a69cd301bcc49f8cc507b284edf3d540e689c2d5,0x180018fb6c002ffd0c02809dab6800e01ecc0fdcdd501d8cad2bd9101f9e7be,0x104ddc6c404ddc4c404ddc3c401b6a2c40386f28404ddc1c404ddc0c403988c,0x1e3d5029cc685e2d540e080dcdb09bb8080daab04ddc0941991e0920af7a098,0x1e9a0f5bdd52285fdeda136cb9df58504ac8cb3bd8103ee82b8bcd506d1e4ea,0x182c184039e80c474ac8045d6c001a480c02a0bddc88001ee4115c8f8800d02,0x1469cc602d886c403ddd582039e84c401c2e6c601d8c3c403848601bfe2c403,0x1c30290c080dbf50385c080dbab03b6c080dab704f9a0941be3a0921ab5d098,0x103b54109f2c0fdcdd503ede28583dd01bda382d3db01c8a4aec2db3191e0f2,0x1838440a2c45dc1c4038fd18403ed90c47fcc803ff6c001d1e0c02a0cf8c880,0x1a704fc80941bf2c09218f6b09803ed96c4029ea58203ed94c4029e96c601cf,0x1f3d503b3e58bc3b504b486f8c2db0180c080dbab0188e080dabb029dc080da,0x18001ee4115c8f8800d09ab80fdcdd501aee58493dd019da5ed93db02bdc4ed,0x1928465d2c603b691840c81c0a603b690c471ac8027b6c001b780c0270bddc8,0x19dd09417e0f09212ca8098049be6c40ef582049be4c465d68603b6938403b6,0x1b54106efc0defdd575a0d2a3dd59e0eb83dd06cbe4eae3d501cba080dab704,0x1bcf1c401d581840ec3c0a60491f0c472ec8025a6c001b890c0230cf8c88003,0x191f094179ee09210f8c0980491f6c403d5820491f4c40491f3840491f28402,0x106aca0fdcdd507fc84edf3d504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![21427200,16983040,15554560,0,36188160,0,7936000,101580800,130785280],![31744000,33966080,36188160,18094080,54282240,27141120,15872000,105644032,131420160]⟩
private def d15 : Tree := packed [0x18b80c461ec8035a6c0018e90c02706bca4800e0bddc88001ee4115c8f8800d,0x1038b84c40189c6c60281c3c41ca48601d0b2c414f28402eed18406e190a603,0x182cbdb0390a080dbf502938080dab704d390941a8d909218ea8098038b86c4,0x1cc8001f20e98b48001ee480cd6d4800909a6a0fdcdd50383e2f3b3dd02d884,0x1e0b88001f20fb8a08001ee0c8e808001ea14a98c8003b91080f48003b512c0,0x18016f6c001a2e0c02b0df1d48001ee4113b4ec800d1c80133180d48001f913,0x194a4c408d78603c9838403fc828408d38603fc81840ebfb0a6048bc0c45c8c,0x1a080dcd760e080dbdd30a080dbb704acb0941694c09212c6f0980494a6c404,0x1c8c8b4c92be4daac8b06e884edf3d538f181f3d530a6d592c366a080ddb511,0x1b0a604aae0c4569c8010b6c001a2c0c02c0f8cd48003b541069f80fdcdd53a,0x1d4958204b094c405a68603ce938403ddc28405a2c601ab81c402b2d1840fc0,0x10aa692f2c301a2c080ddb504b28094158ac09212d2809805acc604aae6c402,0x1bfa3dfd5d561a2ccbcc33ea9f8e4c325a28583dd08a884edf3d521c8cce3b5,0x188c0a602b1f0c46b8c804086c0019090c02606bca4800e0cf8c88003b54105,0x19804f996c401f582039484c434968602b1f3c402b1f2843492c602b1f1c402,0x1cdd5058ea08fbbb503c6c080daeb058ea080dadf04f990941be2a0921ab4e0,0x18003b90bd8dc8003b516e8e48001f209f09c8001ee480cd6d4800909f2a0fd,0x10d1c80133180d48001f91888d08001f20b90888001ee0c8e808001ea18d1a4,0x1c40aeeb0a60380c0c458fc8024b6c0019dc0c02d09c9bc8001ee4117dd8480,0x104a7e6c403ae9582049cc4c4019fe68602fce38401c5e284019c82c602e981,0x1adcadb2f8080dcdd04c080dcdb02bfc080dab704b5d09417d6e09213fff098,0x1eda125ec82dd812f9089f483028183f6f3dd5aa693d3dd05e8c4eae3d516ed,0x1049ca0c45dec801796c001a4e0c02a0ae4bc8003b541078480b0ddd50de6d2,0x104a5d6c402e7b582049ca4c403f6f3847982840291e1c401e591840fa180a6,0x1e080dcb50b8080dbbd12c080daf512c080dadf04a5d09416daa0921194f098,0x103e2c0e4cdd502afc49ab5d53febd5dd813fe3b99cc3088884ebb3d53f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![11110400,0,15554560,0,36188160,27141120,0,101580800,130785280],![21427200,33966080,36188160,18094080,54282240,54282240,15872000,105644032,131420160]⟩
private def d16 : Tree := packed [0x116c0131696b88003b90dc6888003b514fbb88001f20cab888001ee44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![21427200,0,15554560,0,36188160,27141120,0,101580800,130785280],![31744000,33966080,36188160,18094080,45235200,50949120,15872000,105644032,131420160]⟩
private def d17 : Tree := packed [0x101ee490cd6d4800903e4b0800f088cc8800a15c8f88001d10bddc88001ee42,0x18001ee0c8e808001ea14a98c8003b91080f48003b512c0cc8001f20e98b480,0x1ee4213b4ec800d1c80133180d48001f914a98c8001d113e0b88001f20fb8a0,0x1d0a601f8d0c43cec8011e6c00585c0019cf0c02a13b4ec8001d10df1d48001,0x1c40482b58203e9948402a196c601c8938401c892c401f0c2c601f8d1c405da,0x1dd04a5c080dbbd618080dadb04cfe09419fab09218d8909801f0ccc601f8d6,0x1280f8cd48003b541099fc0fdcdd501ea91c68bb505aed480c9d701898080db,0x1838402cf82c402f9e1c409c7d0a602f9e0c41aed805ffc802796c00197d0c0,0x1bc8094198bc0921895809802f9e6c402e4d5827b84c401fed4842ad68602cf,0x10908f880defdd50384e3a6d3dd02c4d480c9d70384e080daf555a080dabb04,0x101ea14a98c8003b91080f48003b512c0cc8001f20e98b48001ee490cd6d480,0x11c80133180d48001f914a98c8001d113e0b88001f20fb8a08001ee0c8e8080,0x190c42ddc8006b6c0019e80c02b13b4ec8001d10df1d48001ee4213b4ec800d,0x1c404b7a4840294b68602a2f38402a2f2c4028ea2c602a991c408a6a0a602a9,0x110b480c2d704a8e080dbbd0cc080dadb058490941ca0b09212d2e09804fc86,0x1bd8102f3e3ffecd503d584eda3d502f5a89fb2d702b0e9a3e2d76a8cd8ad81,0x113cd8047ec8007c6c001a9e0c02a0f8cd48003b54106a380fb8dd50289eaf0,0x1cce6c401dae58204cc948402e8d38403cec2c403cec1c4109b80a603cec0c4,0x1fdb2d701d3c080dcdd01d3c080dcd704cce0941597d09210abf09839ccc604,0x103e780adcdd501d3c3e38da108d7a4e8f3d501d3cb80dd8110c1bd93dd298b,0x103b91080f48003b512c0cc8001f20e98b48001ee490cd6d4800903e4b0800f,0x18001f914a98c8001d113e0b88001f20fb8a08001ee0c8e808001ea14a98c80,0x1d5c001dc90c02b13b4ec8001d10df1d48001ee4213b4ec800d1c80133180d4,0x103fca2843cb2c602a481c401d8a1840ec090a603fca0c40187cc8013f6c012,0x19419a2b09208cbb09801c28cc604c096c468d5c404b8d4c43cb68603fca384,0x18107adc1c8ccd507af84bcc3d54ca3f392d73ba58292d778e080dbbd04c090,0x10486a0c420fd80018e8c8032d6c001b890c0240f8cd48003b54105ef8cd8ad,0x186a6c4038185820486a4840486a38403a2a28402b681c401d0a1840ee4b0a6,0x1490cd6d480090695e0c0add507f8e4edf3d50486a09416dd909210f1b09804,0x1ee0c8e808001ea14a98c8003b91080f48003b512c0cc8001f20e98b48001ee,0x113b4ec800d1c80133180d48001f914a98c8001d113e0b88001f20fb8a08001,0x1f5a0a60295c0c451ac8013b6c001b0d0c02913b4ec8001d10df1d48001ee42,0x182d58204ca948402b4e68601ec93840295c28401d2a2c662c2860295c18407,0x1c5a7a0b2d703c5a080dbbd04ca909419dae09215a4a098529cc603f886c402,0x1018cf0c0210f8cd48003b54107efe0defdd505aa84eae3d501a4a080a3b703,0x1c40388e5820494e48402fbd3840494e1840f99c0a60494e0c43dac8002c6c0,0x106afc0defdd5088bc4eae3d50494e09417aee092119cd0980494e6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![21427200,0,15554560,0,45235200,27141120,0,101580800,130785280],![31744000,33966080,36188160,18094080,54282240,50949120,15872000,105644032,131420160]⟩
private def d18 : Tree := packed [0x101f209f09c8001ee480cd6d48009088cc8800a12cf90800e0cf8c88003b541,0x18001f20b90888001ee0c8e808001ea18d1a48003b90bd8dc8003b516e8e480,0x190b0c444bc8018b6c001a690c02e0486a4800a1c80133180d48001f91888d0,0x1a582058ce4840295a6c60290b3840290b2c402b4b2c602d2e1c409a4f0a602,0x18080dbb702ba8080dadf058ce09419dbf092119880980197bcc603efe6c43f,0x1e3c8e4acc10184e080ddd90184e080ddb50184e080dcd702ba8080dbbd02ba,0x1410a96fc800b03e7c0fdcdd501dee7b79d9506abe4edf3d50184e9b0cd8502,0x1a2c6019bb1c40881f0a602b9b0c44afc802096c001b7e0c02b178fc48001f2,0x104cb96c401cbb58204cb94844fd6c65ef686039cd38401aec4c65da2c40281,0x1c3a504de90fdfadb20e080dcd702dd8080dbbd04cb909419849092169fe098,0x1c0c03018aac48003b94107d5e08095d520f2fa94d904b8a4bcc3d5028182c7,0x102e7c38402e7c2c442e2c603b5d1c40cdc90a6039690c442ec8003d6c001a5,0x1e09417dad09212d5e09820dcc604bf96c4019ca58204bf94841187866ae686,0x1d901a2c080ddb563c080dcdd01a2c080dcd75da080dbdb028d8080dbbd04ed,0x194bd8501c78ae6bd810180c8cfdcc106a484eae3d5028d86f7f2d73f8080dd,0x116e8e48001f209f09c8001ee480cd6d4800903e4b0800f04d480defdd51d89,0x1f91888d08001f20b90888001ee0c8e808001ea18d1a48003b90bd8dc8003b5,0x1c462e1840f9ee0a604aee0c479fc801896c001bf90c02a1c80133180d48001,0x19210d7c09824dcc604aee6c402a7958204aee48403ed938403ed9284038ac1,0x1a4e3a3d57dc0f6dcc37dc080ddb576c080dcdd05e080dbbd04aee09415e0f0,0x1f209f09c8001ee480cd6d4800904b680cafdd52ea385d5d576ccb0fd8108c7,0x101f20b90888001ee0c8e808001ea18d1a48003b90bd8dc8003b516e8e48001,0x1c001b0a0c02909c9bc8001ee4117dd84800d1c80133180d48001f91888d080,0x1948402e8938402b5d2c401e482840499d18410ce80a604c690c46b9c800ba6,0x1dcdd04c690940fe6909212a8e0981bbcc604c696c403fbb5e601b2c58204c6,0x102e9a09f9dd5598ca5dd817985a1b4c3098884d4a3d503bc8080ddb5598080,0x18404a3a1c40fceb0a604a3a0c435fc801bd6c0018c90c02b0ae4bc8003b541,0x16a809871dcc604ccb6c45fdb8617da8601ebe5c404b5d48404a3a384048092,0x1c5f3d52792e6b3d524e080dbbd52a080daf552a080dadf04dee0941acea092,0x117dd84800d088cc8800a089e8cc8dd81089e8590ecc501bfa8e4acc105bee4,0x1c001ac80c02a16df8c8003df17dd848001d109c9bc8001ee0be2b48001ea44,0x1c5d48402e3e38403fb82c403fb81c410a8a0a603fb80c416ad80389c800a96,0x1a080dcd704c5d094169e80920ecad09852dcc604c5d6c418ba8601d3d58204,0x19da69afcc10984a4e6b3d5019db381c59502aaeb88ed810195a080dcdd0195,0x1019b80c02a16df8c8003df0be2b48001ea0ae4bc8003b54303aea0aabdd501,0x10399f686018db384018db2c402bbb2c601ebf1c403fbe0a601ebf0c4118c80,0x1ecf0941b9de09214b4b0980288dcc6029ee6c401deeb8602c0858204ecf484,0x104d3e4edf3d503dfc08093bd01bd8080dbdb03dfc080dbb702a2c080dadf04,0x1840d94a0a603f5b08404dc8009c6c057b0c02408c9a0c0add503bdc6a0ccc1,0x10dd4d09803f5b6c403f5b58403f5b48403a3a38403f5b28402e591c40190a1,0x10294e2b6ccd503b082b6ccc50794e6b5a2d503f5b09415fec092]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![20157440,0,24601600,0,36188160,0,15872000,101580800,130785280],![31744000,16983040,36188160,18094080,45235200,27141120,31744000,105644032,131420160]⟩
private def d19 : Tree := packed [0x102b5cc806686c002d5e0c02569cc801825e480144206bca4800e0bad90800f,0x1c401bffac659a5c404f4e4c404d8d3c41c838404f4e2c404f4e1c404f4e0c4,0x1cba69cc108b784edf3d509e9c080daab04f4e0941bc9d09205cbe09804f4e6,0x1da948003b512e7ac8001f20ebf948001ee440caff4800907e3c3cbad9507e3,0x102e5e0c401d6dc806186c001ea90c02c04a898800c16c0131482ac8003b90f,0x19803c4e6c402f9f5c403e9f4c474f3c403ab8384028ff2c45ef2c602e5e1c4,0x180dbf5049fe080dbad03b48080dba76be080dae7059ee0941db5c0920fd7c0,0x19506a6e6bbbd8506a6e8938cd119a9f2ecc105a7e59d92db768df5badb4ca0,0x102b4a0c4019ebc804ee6c001b9e0c0290486a4800a03fdc0defdd519a4dbdd,0x1f09803e4d6c42185c403ecb4847c968602e8c38402e8c2c477a3c601dd92c6,0x1f3b3ad0287e080dbb302e0e080daf304e8c080dadf059ce0941daac09217b5,0x1baf8800f0893e0fdcdd501eec6998d9501eec7c0ccc501e484edf3d505d182,0x18401dfa2c403a2e1c403d9a0c401deac805fc6c0028ed0c02b09dab6800e09,0x1941c93f09211de809803efd6c402c2e5c404a1e48401c986c631968601dfa3,0x198a6ecb3b506c5c2ebc2db0199e9c7c2d76d8080dbb303bec080dbad058280,0x104fec0a7add503f3a4a7ed950192aaa2fd810192a494bcd503f3aa8fccc104,0x18402f1c2844cc2c603e7d1c40a89d0a603f0f0c44edc801fa6c001bbe0c02e,0x1059cb0941da8809205fef09804e9a6c403e6b5c404c7a48401c0d68602f1c3,0x1850388eaedfd81049ac7b4dcc501a8a4edf3d501b38bb5b3b501f0e080dadf,0x1fcd101c3f1b2d3d501f8c9dbb3b501fef2c7a2d3049ac5ec8d9501db899d9d,0x18006a6c0019bc0c02e0df1d48001ee4113b4ec800d0191ea93fd8105f5a7ab,0x1a2868602a1b38402d2f28443f2c65e928602d2f1840a82f0a602e1a0c42dbc,0x1dd66e080dadf04d9a09417c8d09217a4c0980483b6c402a2c5820483b4c401,0x1d09ecbb5029cac8b83b501ddcafc82d77fe080ddb51ce080dd9d028fe080db,0x10f8cd48003b54107b7c0fdcdd52fe7f5a4c96d89b3b4c30384a4edf3d501d3,0x10191828403d582c6019181c4048ed0a6019180c439ec8009a6c001adf0c02b,0x1db90921787909804f7f6c436eac63bd5c201c58204afa48403d586867bd384,0x1dcd502ccc4e9c3d506bcc7ce83b502bba99ac2d70592c080dadf04f7f0941b,0x1b0c02e06bca4800e0bad9080019041089dc0db9dd50182aa84ad810182a4c7,0x1c4019692c40bf2c6038de1c40482d0a603d2d0c416dcc04c9c802af6c001a6,0x1941afec092199ac09803ded6c403dac601e6b58203e5d4c402c8b6c60185e3,0x1953feaa7e59528eba69cc1059f8585f3b520e080ddcd02a4a080daf704f7e0,0x1b4ec800d028a82ed93dd04908a95e2db6986a1f2d3098580fdcdd509e3cbad,0x1cbb0a6018080c41ebc801286c07dc0c02b0df1d48001ee0be2b48001ea4213,0x119d58203fbe48436d6c602c5a68601808384018082c402fbe2c6018081c403,0x18eeddac3b505f7c080dadf0584b0941ca1d0921aeec09803fbe6c401cf95c2,0x1b54309f3e0d6edd57ca085b3dd5984dea3d502efeeed8bb5028a8b99b3b503,0x1800be48001b7e0c02c09dab6800e0be2b48001ea0f8cd48003cf0f8cd48003,0x18403abe68601cfb38401cfb2c403abe2c601cfb1c405e8d0a601cfb0c426dc,0x193dd04fb90941bedc09210e8a09804fb96c46bfbc60292bac655c58203e0b4,0x1eda3d504a283f8d3b50380aebee2d703d7b480c8df02e8e3fbbd950294e2a1,0x10dcdf0a603a3a0c41b9c8001cdf0c02f06bc80fbddd504c0aae4ccc102d0c4,0x1aac601a9f5c204a6e48443b6c630c68602af838403e592c473f2c603e591c4,0x1eca080ddb504faf09413edc09201d6809804faf6c403e2abc603a89b8603f6,0x1c90e9589fcecc14aa085b3dd06a184edf3d502abab9ecbb502abcf85a2d702,0x104b680fdcdd5019189aafd8101919299c4d502ecace1a4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![20157440,16983040,24601600,0,36188160,0,15872000,101580800,130785280],![31744000,33966080,36188160,18094080,45235200,27141120,31744000,105644032,131420160]⟩
private def d20 : Tree := packed [0x18003b512e7ac8001f20ebf948001ee440caff4800906bca4800e0bad90800f,0x1a990c44ecc8021a6c0019ea0c03004a898800c16c0131482ac8003b90fda94,0x1820490b4c40396f6c666b3c45ed28401d492c601fc81840581c602e5a0a602,0x102bae080dabb03af8080dab704f780941baae092189380980480d6c403d4d5,0x1a69cc105e6c2f3b3dd6aa086b3b50180f480bb974ae6eb82d301cda080dbf5,0x190c02b08e1c0fdcdd563a3cbad9519cc9ff5850ec9aafd810fc1bc84dd63ab,0x11aa486029ba28401e7c286029ba18408b8c0a602b5d0c429cc800ff6c00181,0x113def098049d96c401dde5c2029da582049d94c45c978602a0b68602b5d384,0x103ab84edf3d501b8acaccc9157c080dbf503cf8080dab704c8f09419d3b092,0x1b512e7ac8001f20ebf948001ee440caff4800908aa80fdcdd504db82f3b3dd,0x1019ee0c02c0df1d48001ee4113b4ec800d16c0131482ac8003b90fda948003,0x1e68602f8c38403c0a28444e28603c0a1840dabd0a603d6a0c459ec8019a6c0,0x10193e080dadf04c7b09415bcf09214bcd09804a096c40295a582049b84c444,0x1cca4edf3d56bd0c0abb576ed9ae3b501bbc080ddb536a080dcdd448080dbdd,0x1c001b1b0c0290f8cd48003b54105d080c0add536a3e6ed8901bbc8b5e4c306,0x194c403f9e38404a1f28402b3e1c401ee918410a280a604c490c45bac800ee6,0x1ddb50dc080dbbd04c49094189ed0920c96e09830ecc604c496c47cf5c204c4,0x182e2ec85d503d7c9affd8103d7c59eccd53784f79cc307ffa4eae3d5378080,0x10df1d48001ee0be2b48001ea4213b4ec800d06bca4800e0bad908001904103,0x184028de2c602a9818408aab0a602a980c42edc800bb6c00a9480018af0c029,0x19804b6e6c4028deac603ea95c202a984c4028de6861cb3c401fcf38402a982,0x1bdd503aec4ecd3d5058e90c0a3d5049bc080dadf04b6e09418edf09215bfe0,0x102e4800184b0c02f0be2b48001ea0f8cd48003cf0f8cd48003b5430885a0fa,0x1c6a38402d8e2c404c2c6038e81c409d5e0a6038e80c422ccc0198c8010d6c0,0x191abdb04d2e0941990a09217c390980392c6c40287f5c204d2e4c439e68602,0x1c340aba69cc10188e080a3d703f482cf93b573c4e3f2d702fcc3a6d3dd77a2,0x14213b4ec800d08b8a0fdcdd551c988b5951bc4eac58908f1b194c908d1abd4,0x10cfce0a603cec084259c800694800181d0c02b0df1d48001ee0be2b48001ea,0x1d5f5820b84c403c3c4841ca6c825b68603c4c38403cec28479f28603cec184,0x1e080dbdd01f3e080daf704c8b09419d180920dffd09804c8b6c401a5eac601,0x1d48003b54304b7e0fdcdd5039ac5bd9d85039ac9dfbcc1069184edf3d501f3,0x1b0c401af908440fc8016b6c0018ea0c02c0be2b48001ea0f8cd48003cf0f8c,0x1e4e603a6e4c401b4d48403aef38404dbb2841af28604dbb18410f6c0a603ac,0x19cc107cde4edf3d504dbb09418e9f09204bc809804dbb6c41aeac65685c27c,0x1cc8dc4c92ecc8dd4c303eaeaf18c85039580fdcdd503eae8d98d8103d8cba6,0x12e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![20157440,0,15554560,0,45235200,0,15872000,101580800,130785280],![31744000,16983040,27141120,18094080,54282240,27141120,27141120,105644032,131420160]⟩
private def d21 : Tree := packed [0x19c802986c071f0c02605b8c4801c4104a898800c0190ac801c410486a4800a,0x1e5a6c40399f5c404cec48404ff938404ff92c40399f1c404ff90c41accc06f,0x1cac080dbad02e9a080dba361a080dae302e9a080daab04ff90941c84b09801,0x1e6c004b5c0c02d0784ba800e09fea080dda509fea080dccb03cac080dbcb03,0x1e6c601f6e38401be92c40db3c603ddd1c403eec0c4029afcc002dafc8001b6,0x1dda504ecb09403eec6c4048cdbc645bac603f6c5c404ecb48405b1c7c606d6,0x18deaa3a56ba080b2df05f1c6a192db0180c493f2d701ebf190e2a309d8e080,0x117dd84800d07fee7d28cd109d8f3c994c90ca2cabf8c9105eba0b793b50282,0x1aef0a6029ac0c432ec801096c0019f80c02c09c9bc8001ee0be2b48001ea42,0x1c67fb5c224c4c403c2a48402dba6c60286d3840286d2c467a2c603fad1c407,0x1d701ecf480c8df03c0a080dbb904f180941bb4e0921389b09804f186c47b9a,0x1fdcdd501f1c8d98d8101f1c6998cd5058fa4edf3d527e3e182db03c0ac80d2,0x18029e6c0029cd0c02c0be2b48001ea0ae4bc8003cf0ae4bc8003b54306d1c0,0x1c60584f48401afd68603cdf38403acd2c403ec92c601abe0c424ccc00182ac,0x18692d342c080ddd902ee8080dab70584f0941ab9b0921689909804fdb6c47a,0x187e7e8ccc502a184e8a3d5079be0a9b3ad67e2dff2d703cdcfefc2d702d7c4,0x145b6c001dcf0c02c06bca4800e07a6a0efedd553e49185a10187e5aeed9501,0x18202c7c4c407d6c602f4c38403ecd2c4049ac1c40497a0c429ecc00182ac80,0x1dbb501a1c080dbad04eba0941ab7809217aaa09803ecd6c401a9bac601c3b5,0x1c4edf3d501a883fc92d706b18ea4c2cb21a080dda501fdc080dbdb03edc080,0x1f20a96fc8001ee460caff4800908d2c0fdcdd521a3f9cd8921a99cccd1028d,0x1c0130bb1fc8003cf18aac48003b90bb1fc8003b50caff480019d178fc48001,0x103ff90a602f4d0c401c4cc803de6c001f5b0c02c04a898800c0aa0d4800f16,0x195c40491d48428a7c63fd6c610f3c403d1a38403ab92c4019d82c602f4d1c4,0x1c1a2d703c4a080dbdb058db0941cd3f09207bf8098028fdcc60396e6c403ab,0x150c884dd9109caa9e39d810a9ae58eacd55ee8cce3b5059fd0dcf3a50488e9,0x1b2c404a0f1c40aaca0a60485f0c40181bc801ed6c001f1a0c02d0689b6800a,0x1920cc8f09804e1f6c40189a5c404a1d4c401a6a68601e9f3c40191c38402fb,0x19bb54ae49ed3b50294e390b2db01b88fed82d7368080dbb904e9e0941b8ca0,0x1abad8504aac9e3ed8104aac58becd501a387c4acd103c3e4eda3d502b0c6d1,0x1a0c443fc800193a0c02909c9bc8001ee4117dd84800d0398c0fb8dd501a387,0x1e4e601c3c4c40382c4843bf686048a9384029db284048a91c40ee7f0a602d9,0x1b310a080dadf04ce90940fbfe09214e1f09833ecc60492a6c401e4d58205e7,0x18003b54177e2dcc3dd0894a4bcc3d503d9c080ddd903d9c080dcd777e080db,0x1a28452e2c604dad1c4118c90a6049fe0c401fcc0479c80019fa0c02e0ae4bc,0x19804dad6c452eac640b58206b2a4e67494c403e6c48452e68604b7838402d2,0x1c7f8a2d547a080ddb10490e080dcdb75e080dcd704dad0940ae8809212c8c0,0x1cb420183a0b0ddd5708be7d58961cee5c58547b2b6a4c909b2e4eae3d501a5,0x1c409b7b0a602cfe0c41decc020ac800189e0c02a0985d48001ee18a0ec8003,0x10181d58205f584e604bd84845df6c61eb68602cfe38461c2c47ca2c602cfe1,0x1c2d2d704dda6afe3dd03dce080dcdb04feb09411c5f0921ac5d09803cc96c4,0x105f6a0d3ddd501acc4ec83d503dac6f3f3b501f8ca]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![20157440,16983040,15554560,0,45235200,0,15872000,101580800,130785280],![31744000,33966080,27141120,18094080,54282240,27141120,27141120,105644032,131420160]⟩
private def d22 : Tree := packed [0x18880a6038980c4289cc059cc803786c001a2b0c02906bca4800e0c92ec800a,0x1dbd582028ce4c4028294840196f6c601f2938401f292c427b1c402e1d18404,0x1b2df05e4e080dbb501abc080daeb04e4d0941aef909219f0a098038986c401,0x18001f20a96fc8001ee460caff4800909c9a0defdd503b7a6a1bbdb02ade080,0x10f16c0130bb1fc8003cf18aac48003b90bb1fc8003b50caff480019d178fc4,0x1d1b0a604a790c46acc80019880c02909c9bc8001ee4117dd84800d0aa0d480,0x1def4e61194c404c7f4844a86c604a793843192c402c2c647b28604a791840f,0x1dcdb01948080dadf04f1909405b3a0921682a09804f196c4189ac631e5c40c,0x11596c00199f0c02d0ae4bc8003b54108cea4bcc3d5019486c48bb507ec8080,0x1848453868603d6f38403b8d2845382c603b8d1c40dadd0a603dcb0c44fcc80,0x1dab704afb09416eac09211f3d09804afb6c40d8ac602e1b582028eb4c402a1,0x14de2f0dcc33a88fdacc101a6828aa3dd079484edf3d50ba080dbbd01a68080,0x10985d48001ee18a0ec8003cb42048fa0fdcdd501d8a5cbf5d50187ebba8585,0x103a3928401fce1c402a2a1840be380a6049f80c42cdc8005e6c001a7b0c02e,0x1df04edd0941ba280920e94a09804a5b6c41ed5c204c094c424968603a39384,0x1a3a884dcc501dd8ba69cc179e6b9e3dd04bc84edf3d517afe5e2db1fb480c8,0x18502a3a8f59d810ca79283b502adc5e2a3b501e0c88f92db04d0a0fdcdd502,0x180019d178fc48001f20a96fc8001ee460caff4800906bca4800e01dd85a68d,0x1b6c00184b0c02716c0130bb1fc8003cf18aac48003b90bb1fc8003b50caff4,0x1d3840684c602a6d2c401f081c436c1840899a0a603c0b0c412ccc04c8c802c,0x1dbb504be90941996f09218a0809803c0b6c40297c58203d584c469948402ac,0x18001f20a96fc8001ee460caff4800908fca0defdd504af898083dd04a2e080,0x12c16c0130bb1fc8003cf18aac48003b90bb1fc8003b50caff480019d178fc4,0x1eac28403eec1c40dafe0a60298b0c401d6908409dcc0318c802986c07de0c0,0x1e0941bdb809203baa09803eac6c401929a8601dbe5c40488948403eac38403,0x1b509eacbbaecc1098294bbdb0282cc98b3d5029b92e6b3d50b89c1c2c504f7,0x109eac6808d8505aaf68d810291c4e883dd3ba2c9c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![15872000,0,15554560,0,36188160,27141120,15872000,101580800,130785280],![31744000,33966080,36188160,18094080,45235200,54282240,31744000,105644032,131420160]⟩
private def d23 : Tree := packed [0x180090bad90800f088cc8800a15c8f88001d10bddc88001ee09cea88001ea43,0x116c0131482ac8003b90fda948003b512e7ac8001f20ebf948001ee440caff4,0x1f0c430cc800796c001a580c02c13b4ec8001d10df1d48001ee4213b4ec800d,0x1948406968801e2968602b0f38402b0f2c401e8a2c602b0f1c408d380a602b0,0x1c080dbf503d0c080dbbd0596d0941d87f09210f2909804e0a6c44195c40499,0x18102b284edf3d50283ca9d92d704cd8599ccd502dbceb9d2d76cf480c9d776,0x1c0c43cdc8025d6c00198e0c02b0f8cd48003b541059680fdcdd504cd8a84ad,0x103dba4840ea68602e0c38403a0a2c43b92840ea2c603dba1c40ca8a0a603b7,0x1fd81039ce28583dd05a9d0941df2e09205e0a09805a4a6c40eaa860399e5c4,0x1c9a29d810ad3a5abdcd501838f8183d552a2ccd3a903e4cba0b2d70ab1eaed,0x1b4ec8001d10df1d48001ee0be2b48001ea4313b4ec800d0bad908001904121,0x1f2c6029ba1c407f8f0a6029ba0c42dbc8035b6c0019e80c02b1096da800e13,0x1a09204bca6c402c3ab8604d4d58405a4e484028df686029ba384029ba2c413,0x1ec8503f6ad95f2d704adcef2c3b5028892ba83b54be080dadf05b680941eb8,0x1aee0c02a01c2e0edadd509a9a9ae8d8109a9a8dc9cd10586c8dc9cc125aad6,0x18605b4858402f8948402f5968621c38402f592c66dc0a6789c80018096c001,0x18080dbbd118080dadf05b480941d81e092028fbc8603b5e6c402e49b8665da,0x109efa9c8ad810491f39aa3b5069dcd85d2d70ffae7c9acc13d91c5bc970692,0x1c02c0be2b48001ea0f8cd48003cf0f8cd48003b5433be2b5ada13d80b0c59d,0x1b2938402db928403b0a1c409edc0a602ede0c410ccc03b8c803de6c0019ce0,0x1fd90941bebd09204ecb6c401a68b8601ebba8601f7b5c476b58403b2948403,0x10488efccd3d5049a8f8c92d703c9e9b4fd850695c9b8dd8101a5c485d3a904,0x1948001ee450caff4800916839af5d504e4f4b5a105b2a184d50cab88d98cc1,0x1c02a16c0131482ac8003b90fda948003b50caff480019d12e7ac8001f20ebf,0x184048392840ab3867381c403b591840ec0e0a604a8808428fc8038e6c055e0,0x180dbf527c080daf704cd809419eae09204c996c403ebb58404948484049483,0x1a6dcc52fa3a6d3dd49a69cf3c5288aadd38542e7fe8adb0584a8d1d2c54ac0,0x108eecb80dd8106ed85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![15872000,0,15554560,0,45235200,27141120,15872000,101580800,130785280],![31744000,33966080,36188160,18094080,54282240,54282240,31744000,105644032,131420160]⟩
private def d24 : Tree := packed [0x10a088cc8800a18f3988003df09cea88001ea0cf8c88003cf0cf8c88003b544,0x1f480019d178fc48001f20a96fc8001ee460caff4800912f5f0800e0486a480,0x184800d0aa0d4800f16c0130bb1fc8003cf18aac48003b90bb1fc8003b50caf,0x1e2b1c408ecb0a601bcc0c426fc8007a6c00187f0c02c09c9bc8001ee4117dd,0x1f6c401bbfb8601b2e5820589f4840280a6c602b7f38401e2b2c40280a2c601,0x1dbbd02d28080dbb702d28080dadf0589f094178be09214d5b098579cc603e0,0x1fdd5d501f6e692c5a102f7e8dbccc1069e84edf3d501f6e080dcd702d28080,0x1c4840385a6c608bdf2e63fa0c410ac80018d80c0260ae4bc8003b54106dba3,0x1c09413ec90920be8d0980385a68401ef85dc07888b8677e59c02c68584068a,0x1ee88f4ccc1068ad480ba9f058c8080dcd7068ac080dbbd068ac080dbb3068a,0x19d80c4088c8001b6c0c02a0985d48001ee18a0ec8003cb4207899480bd9511,0x1d58405d2f48401dba6c6019d8384019d82c401dba2c6019d81c404b4c0a601,0x180dbbd04b5e080dbb705d2f0941fda909203b7f6840995cb86019f859c0288,0x19fc9d2fd81049fc4fafcd512ab88cfdcc112e4eae3d504b5e080b2df04b5e0,0x1c401c4b1c4058cf0a601c4b0c41adc800ac6c001cae0c0290781e0defdd504,0x1980182ac8604c8e68401edab860596e58435a9860497f4840384b38401c4b2,0x1c7a3a10e88868d9cc102dfe08093bd0688eefba2d70596e0941d88e0922fb0,0x196fc8001ee460caff4800912f5f0800e09c38adcbd8101c58fecf3b5038085,0x10bb1fc8003cf18aac48003b90bb1fc8003b50caff480019d178fc48001f20a,0x1f2c41aa2c603f6f1c40d9fd0a603f6f0c41b9c8018e6c00180f0c02b16c013,0x1b704fde0941bfc90920491a6c4019fcb860388f58404d6a48403e5f38403e5,0x114868c93dd01a4a4eae3d57bcce4d3d5018080dbdb01c3e080dbbd1d8080db,0x149d6c001b2c0c02d09d3e98abd8556ecafaadb01b4f480c9d70c92e8d7ecc1,0x1ba8604f1b5840597e48403dae3843fd28404aaf1c44e90a604aaf0c42cbc80,0x180dbbb0597e094198ed09202c79c860396c6c41ba68402a1f5e604989b862d,0x150a1a3a3ad06b6a4b893a504ebe0b1cadb01c8ecc2e2d74ce080dbdb02fa80,0x1804986c05c90c02912f5f0800e08f9aaf49d8108f9a3dbccc508b0a5e0ecc1,0x18604e9a58404d5c4840488a384049ab284049ab1c40dfde0a6049ab0c42dcc,0x1d50fa8cfe2c55ee080dbdf019de080dbbd0598d0941d93a09204e9a6c425fb,0x1ab90ad8107d9c5acacd54be8f4ccd145a5acacc5019dec80d2d704ede8cfe2,0x1afb58201fb9484029bc1c413f18407f0c0a602afb0846ba6c00ed080210ab1,0x1ddd504dee080dbdf04dee080daf504dee0941ace80921ace809802afb68402,0x109bdc080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![11110400,33966080,15554560,0,36188160,0,0,101580800,130785280],![31744000,50949120,36188160,18094080,54282240,27141120,15872000,105644032,131420160]⟩
private def d25 : Tree := packed [0x103b90dc6888003b514fbb88001f20cab888001ee440a9be8800903e4b0800f,0x1c434dc8013c6c00188b0c0290bddc88001ee4115c8f8800d16c0131696b880,0x1d58203aea4c475968601fdf3847cc48601bce28402b1f184089ca0a603aea0,0x1d702cbf0dd8bb501b3eea6e3b504d6e0941aa1c09219a5d09802e9b6c403cb,0x103b54102dfe398f3dd01eaa58ca3db01eaa89c82dd09adc0defdd5388080a3,0x1e5c1c409c6c0a603a9b0c4699c802296c001a1b0c02806bca4800e0cf8c880,0x1a9b6c403ddd58203ed94c43dc6860183d3c401e8a38401c3f48601a8828401,0x1dd0299e080a3d70187c080dbb57b8080dabb04b6a09418eb909217f5f09803,0x1840b91a0a603a8a0c42aac8001c6c00190b0c02808ecc0defdd505a1c4acd3,0x1d0982d9cc603a8a6c403a2b58203a8a4c402bac3843ac48602ede28402ede1,0x1dd8dd501ececbafd8101f884cf9cc503dcaddf93d504cbf09419e4909214c7,0x1888001ee17d8988001b7450a9be8800903bca7aaf3dd01a4b480c9d7079fc0,0x101b7420cab88800b16c0131696b88003b90dc6888003b514fbb88001f20cab,0x1c42ccc801cd6c07ce0c02906bca4800e13f8d4800a14fbb88001f217d89880,0x1cdf4c401d496c601e4e3c449e4c64a84865192c402a5a18405f8c0a603b8f0,0x1e080daf502e5c080dadf04ebd0941b96f0921a80c0980397c6c402e7f58203,0x1a6c063c0c02b09d7a0ef9dd502a7a4c4b3dd03a8a8c9f3db03d2a080dbb542,0x101839384018782c402cac28403d1c1840c8bc0a67780c402dab08416cc802b,0x1059ed0941db5809204d7e098059ed6c433fa8602e6c58403d1c48402ceb3c4,0x1c103e3ccd8ad9102e6a59dad8503f3ccd8ad8104f0ad93c3d5039ac080dadf,0x12c07c3f48001c108cbc48001b80bb1fc8001b44307d784abccc502e6ab839c,0x193841ee48601f8928403d7b18407d1c0a603f6908426bc8033958001ab80c0,0x1aafaf2db78e98cb28504d780941a8ff09214c1e09803c586c402e794c402c9,0x101ffa4f4c3dd5bc6b2c3db02a2adc9f3d501ceb2e6b3d5019a80f0c3a502dc,0x18003b941058fdfe5d902db80b0ddd5038ce5e5d30695a4989d852facb6cd81,0x1c60bb7d0a603b5d0c4569c8011b6c001a5800194f0c02b06bca4800e1696b8,0x1d6c414eac603a1b58203af94c403af93840180d48602aec28402aec18419a1,0x19f8ba69cc102948080a3d701dde080dbf504bfd094199fc09214d1e09803b5,0x1ee480cd6d4800904a2a2bc83dd07ae80fdcdd501d1a5edfd8532c59a9cc301,0x101ee0bc0c08001ea14f6cc8003b91080f48003b512c0cc8001f20dcaf48001,0x1d0842afc801fa6c076a0c0291c801331ce948001f913e0b88001f20eeae080,0x1c40393c4c401e3948404ece3840197a48603dfa28403dfa18411bdb0a604f6,0x1d5048ee7eac2c508c5acd8ad9104fed0941c8180922ae09804f6d6c4038095,0x10189eaedfd810880e4dbdcc501b9e1dd83dd0184e2b4f3dd01bec4edf3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![11110400,33966080,15554560,0,36188160,27141120,0,101580800,130785280],![31744000,50949120,36188160,18094080,54282240,54282240,15872000,105644032,131420160]⟩
private def d26 : Tree := packed [0x103b90dc6888003b514fbb88001f20cab888001ee440a9be88009149fb4800a,0x1c08409dc803486c051a0c02612cf90800e18a5d88003df4116c0131696b880,0x1d584029ce4c401d3f484039c9384039c928403f0d1840aa090a603cd90c423,0x1d5059685eff2c501a99299a9bb03f0d09415e490920eb0e098039c968403f0,0x185b6c028f080210ff2b08003b512cf908001ce4205d181e7ecc5028a85eff2,0x18af09802b4968404d2e58215d49c029ec48402b4918407d8f0a602b4908401,0x12de0c02609a5c080ddd504e8a080dbf504bd8080dbdf04d2e0941a8af0921a,0x1a48401f38384029d9284029d918406b9c0a60290d0c40cb08405ec8035e6c0,0x104baa080dadf04ba90941980e0921980e09804ba96840384958401a0f4c47c,0x102ec8080ddd50688a080dcd504baa080daf5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![11110400,50949120,15554560,0,36188160,0,0,101580800,130785280],![31744000,67932160,36188160,18094080,54282240,54282240,15872000,105644032,131420160]⟩
private def d27 : Tree := packed [0x1800a0cccfc800e1999f8800b19ada88003b90994988001b80784f88001b444,0x1bc8003b50486a48001c1148c848001f20d9abc8001b8450b8b9c80091cabfc,0x1a601fdc08604f1808401fc8062858001a7f0c02616c01315a7848003b90eb5,0x1dbc09859dcc80290e4c459d6863683c401dae3840290e48604ddf18406f9f0,0x1d2a49ccd9526a2f9a3dd09bbebc5a3db0888a7dff28504f180941bb580920e,0x1a7848003b90486a48001c10695c48002950d9abc8001b80b8b9c8001b44506,0x1838604d481840583d0a601b7e08604d4808404f6c00192b58001c2e0c02515,0x1d480941a92a0920ffba09801b7e4c42bd6c81ec68601b7e38401b7e486019e,0x10aecf6c00aecf0801409a882bedc9509a88deb83db08948687d28504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![11110400,33966080,15554560,0,36188160,0,15872000,101580800,130785280],![31744000,67932160,36188160,18094080,54282240,54282240,31744000,105644032,131420160]⟩
private def d28 : Tree := packed [0x1800f0ceef0800e19dde0800b08d0b08001b818e9c08001b707c8e080019044,0x1b08003b513ea908001f20cb4e08001b81585908001b7450bad9080090bad90,0x1800e14adf88001f214c1a88001b7420cf8c8800b16c013168ce08003b90ed7,0x185d2840285d18407c8e0a604be90842ffc801786c001e58079b0c02706b7b8,0x11997c09217bae09804be96c401ec858203bce4c43c9484029ad3c415848602,0x180c02707e3a0fdcdd5019983f78d8504f184b7a3dd03bcc080dbb504be9094,0x1c404aeb38404b0f28404b0f1840f82b0a604b0f08415fc8018a6c017c58054,0x1e3c504b0f09418cd90920594f09804b0f684018cca8639858404b0f48402c3,0x1d0c02615c8f88003b9413ca1d0ddc5069fc49ebd85069fcba1ecc107b3e5c4,0x1c40380f38403a7928403a791840bc9f0a604a7e084229c802ef6c00285805b,0x1f5e39555e080dbf504a7e0941899d09210dfa09804a7e6c40287b5c403a794,0x18001b70bad908001904507d5a4b8dd950281a0e4b3dd01ea8de8c3d502b587,0x1b6c0509580019fa0c027168ce08003b91794b08003cb0cb4e08001b8158590,0x101b3a4842cd3c40186e38401b3a28404da818404ee80a604da80842f8c8028,0x1cdcebb82db01eaa080dbf504da80941ab3f092128aa09804da86c403e4f584,0x10aecf6c00aecf0801407a3c2a6fd9511a6a9b39506cdc6a9b38506]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![11110400,0,15554560,18094080,36188160,0,0,101580800,130785280],![31744000,27141120,36188160,36188160,54282240,27141120,15872000,105644032,131420160]⟩
private def d29 : Tree := packed [0x103b90dc6888003b514fbb88001f20cab888001ee440a9be8800903e4b0800f,0x1c46cec802eb6c001b590c0230bddc88001ee4115c8f8800d16c0131696b880,0x10492e4c40492e38401c4a2c402ceb284038ff1c40182f1840df780a60492e0,0x103b54106ada0fbddd507fea4edf3d50492e09417a3b09210fda0980492e6c4,0x18450c2c603be81c40c92f0a603cef0c44adc801db6c001a8d0c0290cf8c880,0x1d1809850ccc603cef6c403a8f582049fb4c450c68603cef38410f48603be82,0x17ea6c1f3dd069ce4edf3d577f4809bd301a188bf93b5049fb09417eaa09212,0x1b90dc6888003b514fbb88001f20cab888001ee440a9be8800906fda0fdcdd5,0x12d039e92800a06bca4800a0bddc88001ee4115c8f8800d16c0131696b88003,0x1840289f2c401e192c60289f1c406fda0a601f880c42b9c8019d6c00188a0c0,0x11a84c09218d2e09803ef86c402c9c58202a5f4c401c5948401e196860289f3,0x188dc82d708ffa0fbddd501e5828393dd03cea2f0f3dd23e080dcd704e3c094,0x1800e0eeaf0bd8123ebebc4c901d283b5c3b51690caabb501ecce8bf3b503ca,0x102d492840488a1c40dd3e0a60488a0c401b6cc8044f6c001dce0c02306bca4,0x188a09416e8c09210d180980488a6c40488a4c401b493c402d4938401b492c4,0x112c0cc8001f20e98b48001ee480cd6d48009069dc0fdcdd507e9c4edf3d504,0x1f913e0b88001f20fb8a08001ee0c8e808001ea14a98c8003b91080f48003b5,0x107ec800e86c0019480c02712e7ac8001f2410ebf94800b1c80133180d48001,0x1e995c204c084c404c083840395e2c401aaa28404c081c410a080a603a7f0c4,0x1f4d508e9a4ec83d5018dc080dcd704c0809412cbe09212e2e09804c086c401,0x1c0291482ac8003b94103e980f8cdd501a3e9c7b5a101e28cb8a58901f8ad8e,0x1f2c401cec28601b4a1c401bc818406d1a0a602f090c44d8c8017c6c001abf0,0x19215f3e09801ceccc602f096c402e9958204bed48402d8e68601e5f38401e5,0x1039d8080a3d70398c4edf3d505b1cbfdb3b50294c080dadb04bed0941999f0,0x1e28404a6e1840ebaa0a604a6e0c408ec8002c6c0018e90c027089a80fdcdd5,0x1e6c429d5c202e9d5820293b4c40293b48403ccd78601efd68604a6e38404a6,0x1cbe0f1ddd50799aab4bc9108a8a4ecd3d504a6e0941893e0920796909804a6,0x197f0a603aaa0c441ec8019f6c0019790c02c06bca4800e0cf8c88003b54106,0x1c1e58204a4a4c4018ca68603aaa38453848602ce82840189a2c602d7a1c40b,0x1f4a080dbb50292c080dadf04b3b09418a790921480f09804b3b6c40f9ac602,0x1fdcdd51eec86a5850ca9fafc9101a683d3a3dd059fa4edf3d512c080dcdb01,0x1c602a0b1c406fc80a602a0b0c41dec801186c07db0c02b06bca4800a07a5a0,0x1d6c44aaa8602c9f58203d3b484029496860289c38443f2c401c5d28401fda2,0x1b5449480c9d72de080dbdb04a8a080dadf04d6c0941aa0909217a9a098049d,0x101ee480cd6d4800908d2c0e3fdd502f6c4ec83d50493e9eefbb50186aa8e83,0x18001ee0c8e808001ea18d1a48003b90bd8dc8003b516e8e48001f209f09c80,0x1a0c46b9c8023e6c001c3e0c0251c80133180d48001f91888d08001f20b9088,0x1820490a48402e1878601b9f6860490a3840490a2840490a1840ebdd0a60490,0x105c28ac4dc91089fa4c793d50490a0941795a09209dca0980490a6c40397c5,0x106b0a084add5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![11110400,27141120,15554560,18094080,36188160,0,0,101580800,130785280],![31744000,54282240,36188160,36188160,54282240,27141120,15872000,105644032,131420160]⟩
private def d30 : Tree := packed [0x103b90dc6888003b514fbb88001f20cab888001ee440a9be8800903e4b0800f,0x19084099c802bf6c04c90c0290bddc88001ee4115c8f8800d16c0131696b880,0x18602ebd686048493840297848601ed928401e3d28601ed91840dc5f0a60484,0x1f3d501e588ca92950498c09417c3e092088b8098048496c4048494840281d7,0x103b54106e3859cdc950483aac8bc9102e082a8d3dd01f6e3a6d3dd03daa4c5,0x10490f2840490f1840df0e0a60490f0c46f9c802de6c001c2f0c0270cf8c880,0x1d0980490f6c4039ae58203e0f4c430848401a5e78658c6864883c403c8f384,0x1e8800906b5c08095d502cbcad8dc9108a1e4bcc3d50490f094179980920e90,0x1b88003b90dc6888003b514fbb88001f20cab888001ee17d8988001b7450a9b,0x1802296c073f0c02714fbb88001f217d8988001b7420cab88800b16c0131696,0x1f78601ac868604aee3c404aee28404aee1840ec1c0a603fb80c433d08402ec,0x1cea4edf3d504aee09418c0c09208d1e09804aee6c401baa4c402f4c48402c9,0x1c042c0c02c1696b88003b941018fa0fdcdd505e1e3d98d950593eab6fc9107,0x191b38401fdc4860293e28468c2860293e1840e85a0a60491b08414dc803ac6,0x1f094188fa0920987c0980491b6c401cec5c40491b48401cfe78601d7c68604,0x1c682c3c3dd01dea3d9f3dd018ac4edf3d501a887b49395029fe8cfe29504a5,0x106f083e4ad957c8cd8ad81039fcad8dc9102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![11110400,0,15554560,18094080,36188160,27141120,0,101580800,130785280],![31744000,54282240,36188160,36188160,54282240,54282240,15872000,105644032,131420160]⟩
private def d31 : Tree := packed [0x18003b514fbb88001f20cab888001ee440a9be8800903e4b0800f0cf8c8800a,0x10bddc88001ee4215c8f8800d18a5d88003df4116c0131696b88003b90dc688,0x103b512c0cc8001f20e98b48001ee490cd6d4800906bca4800a15c8f88001d1,0x18001d113e0b88001f20fb8a08001ee0c8e808001ea14a98c8003b91080f480,0x101d10df1d48001ee4213b4ec800d039e92800a1c80133180d48001f914a98c,0x13792840296a2c602a3b1c408a880a602a3b0c41ddc800198e0c02b13b4ec80,0x19213d9b0980c8cc604eed6c443d58204b9c4840296a68602a3b38401eca2c4,0x1d501e1e3ffd2d703b584ee92d73d8080dbf504acc080dbbd04eed0941ba7b0,0x1240f8cd48003b54106e9a0fdcdd50287ecb0fd810287e2c0ccd503be84edf3,0x1de92c42aa2840488b1c40eecc0a60488b0c424cd8074cc802ec6c001b5d0c0,0x1e3d50488b09416e9d09210e9d0980488b6c402ffd5820488b484039d938403,0x1f1840ae690a60389f0c4079c800386c0018be0c028069cc0defdd507f3c4ea,0x1f6c404a8d5820389f4840389b78601cd96860389f38446e2c402c392840389,0x1e4f480c9d702f6a0f893dd02f6a080dbf504c5809419bde0920f9fa0980389,0x19ee1840e9fc0a6049ee0c428e6c07780c028098a80fdcdd50692eab6fc9102,0x19ee48404bfe786029fa686049ee3840982c40495e28402e1b38601b1b28604,0x1dc910390ebcabc8508a984edf3d5049ee09417e79092049ee6c40393a58204,0x11796c001a6b0c0290cf8c88003b54106bb80c0add502b28882ec9506cdcad8,0x102feb78601ca8686049a838403d0f2c403d0f1840c99e0a603d0f0c43a9c80,0x1e590d3dd04b3a09418daa0920a97f09803d0f6c403cfd5821db986049a8484,0x1bea0d3ddd501c4e080a3d705bde4e6b3d50192a88492a105fceac8bc9101c4,0x11696b88003b90dc6888003b514fbb88001f20cab888001ee440a9be8800907,0x1a4800a15c8f88001d10bddc88001ee4215c8f8800d18a5d88003df4116c013,0x1a98c8003b91080f48003b512c0cc8001f20e98b48001ee490cd6d4800906bc,0x13180d48001f914a98c8001d113e0b88001f20fb8a08001ee0c8e808001ea14,0x1039092c40195f28403e6a1840f8aa0a604a680c40685c00180c0c0271c8013,0x19205e6f0985cccc604a686c46db5c404a6848402ffd78601a5868604a68384,0x12805ffa8cded91788ca6ad8106f7a4f7ecd106f1a4eae3d504a68094189080,0x1e284028fc3860180b28604e3e1841087a0a66490c403ffd0841886c069e0c0,0x1f885e0a2d504e3e0941aeac09204e3e6c402b5858404e3e48403c4f38404e3,0x1078cacc8dd8105fbc1c8ccd501b1e68ebcc502edabbaec8504ddc4c5f3d503,0x1d3c1840dd4e0a60488c0c443e6c04ab0c02a0cf8c88003b54101b1e5acad95,0x102e5b5840488c48401d197865ed6860488c384038cc2c47c828402b581c401,0x1c7a3f3d102aea8bfc2d1019ae080dadf04d5f0941a9ca0924cad8604d5f6c4,0x18467c6c02303a2a987ad9106c38ccb9d8107ccc5a7acd101dcce84d3d50284,0x1c402e8d58202b4a48402b4a38402b4a28402b4a18406fce0a619a0c4029b80,0x18080dcd504e8c080dbf504e8c080dbdf04e8d0941b85c0921b85c09802b4a6,0x105d1a080ddd50480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

section
private def b32 : Box := ⟨![15872000,0,15554560,18094080,36188160,0,15872000,101580800,130785280],![31744000,6507520,36188160,36188160,54282240,27141120,31744000,105644032,131420160]⟩
private def d32 : Tree := packed [0x1b90ed7b08003b50bad9080019d13ea908001f20b99e08001ee490bad908009,0x1801331aca08001f916b3c08001f20de3908001ee0ab8f08001ea17a7e08003,0x1f20caff48001ea420ebf94800b06bca4800e0bddc88001ee4115c8f8800d1c,0x104a691c40fb780a604a690c4268cc056bc801fb6c001c8d0c02612e7ac8001,0x11890a0920ca2a09804a696c45cdac601be958204a694c404a6938404a692c4,0x103b94103baa091bdd503a7c2e68d9503a7cbc5bcc1088e84c2e3d504a69094,0x1039ea2c6019af1c404ae90a6019af0c430ac801cd6c0018ab0c02a1482ac80,0x104b996c401a8fac602b885c20390a4c402f7a68601c1f38440c2c40181b284,0x1ebb501c6c5d283b54e85d3a3ad06bcc080dadf04e090941ad6b09218b9b098,0x18001f20caff48001ea420ebf94800b08fde0ce8dd5029384edf3d504f68d99,0x1c4048df384048df2c402eba1c40edff0a6299c8008a6c00196c0c02212e7ac,0x19be4c5f3d5048df0941788809211e9e098048df6c409f5c2038cc582048df4,0x103dc92840fc2f0a602b1a0c4018b90c0241482ac8003b94106ace08095d508,0x104a7b6c401a8b5c201efa58204a7b48405d187860381a68604a7b3844ba2c4,0x1b54206cfc0e28dd508aec4e3a3d50ba28ad8dc9104a7b0941897e0927da098,0x1c42e8cc055ec802886c001c3d0c02806bca4800e0cf8c88003cf0cf8c88003,0x101bb848401e5e68602d2f38402d2f2c401e5e2c602d2f1c40989a0a602d2f0,0x1df03cbc080dbb504b8d09418f8b09214c4c09804b8d6c401eeb58202fdd4c4,0x101ee0be2b48001ea4217dd84800d07d8c0fdcdd504f5c4edf3d503cbc080b2,0x1c40488a2840ee4c0a6039580c4048cc05a9c800b96c001a280c02309c9bc80,0x1a3d5048f9094178f809211e0b098048f96c40394e582048f948431a38406f2,0x1c02b0be2b48001ea0ae4bc8003cf0ae4bc8003b54306b0e0978dd5089784c5,0x1acf2844393c6018692c604acf1c40fcfb0a6038bb0c42bdc800986c0019eb0,0x1aeb09875fcc604acf6c401869ac60296d5c204acf4840186968602fcc38404,0x1b3abb5850186a4ed9cd50ab7a4e7d3d502c38080dcd704acf09411abd09210,0x102cfe0edadd502c38bfb85890186]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c32 : check b32 d32 = true := by decide +kernel
end

section
private def b33 : Box := ⟨![15872000,6507520,15554560,18094080,36188160,0,15872000,101580800,130785280],![31744000,13015040,36188160,36188160,54282240,27141120,31744000,105644032,131420160]⟩
private def d33 : Tree := packed [0x1b90ed7b08003b50bad9080019d13ea908001f20b99e08001ee490bad908009,0x1801331aca08001f916b3c08001f20de3908001ee0ab8f08001ea17a7e08003,0x1f20caff48001ea420ebf94800b06bca4800e0bddc88001ee4115c8f8800d1c,0x1c44db18408ea80a601f6d0c44490840ebcc002bc800186e0c02a12e7ac8001,0x101f9aac603e895c202bae4c401f9a68602bae38402bae28401f9a2c601edb1,0x1edf3d501a0ef9083d503f2cebe92d704b4809418dea09215b4b09804b486c4,0x1c001a480018190c02c1482ac8003b9410882a0fdcdd503f2c0d2f3dd03a2e4,0x1c7e38402c7e2840280b28602c7e184099ce0a6018190c401c6d08414cc8016,0x1cee09213a7b09804c886c4029bcac60399e5c201e894c45fd4840280b68602,0x1dd95018caba88cc104cdc4ebb3d50480e080dbf50480e080dadf04c8809419,0x1a0c02412e7ac8001f20caff48001ea420ebf94800b06f5a0f7add5018ca3c5,0x182f786038fe6860495838404a4b28404a4b1840fb0e0a604a4b0c432d6c060,0x191089fc4edf3d504a4b0941886a09204a4b6c467b5c202a8b58204a4b48406,0x192f08433bc8046c0018ed0c0231482ac8003b94106c8c0fdcdd50c85eab08c,0x1f6c401a4f5c201e885820492f48402c3d3840492f2840492f1840ef8f0a604,0x1c88003b54206a980b0ddd50896c4eae3d50492f09417a4b09211b4b0980492,0x103dde0c42b8cc037ac802086c001a8f0c02906bca4800e0cf8c88003cf0cf8,0x10280b58203c1b4c47e94840190f68602ccf38402ccf2c403dde1c408f4f0a6,0x180c8df01978080dbdb03e58080dbb504bfc094199ee09215f1a09803dde6c4,0x1b48001ea4217dd84800d0899a0fdcdd503a3a4edf3d5018ae6b1b2db01c3b4,0x1840e85e0a60382d0c472808401ccc002cc8001a2c0c02c09c9bc8001ee0be2,0x103f0e58203c3f48403c7c78605a1b68603f4e38403f4e28403dac28603f4e1,0x161c080dde101a3a080ddd303f4e09412b1809202eebcc603a396c4039dda86,0x14301a3a885e58902e1a5acacd50284e9acec9505ebead2bc910dc6a4bcc3d5,0x1d0c41accc041dc80019680c0250be2b48001ea0ae4bc8003cf0ae4bc8003b5,0x19804d3e6c401f8958204d3e48402eae3840380d28404d3e1c410dba0a60380,0x1a3d503a6a080ddd903a6a080dda503a6a080dcd704d3e09410efc0921492e0,0x14ac08fcdd509a7a4ca]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c33 : check b33 d33 = true := by decide +kernel
end

section
private def b34 : Box := ⟨![15872000,0,15554560,18094080,36188160,27141120,15872000,101580800,130785280],![31744000,13015040,36188160,36188160,54282240,54282240,31744000,105644032,131420160]⟩
private def d34 : Tree := packed [0x1c40487f28403d581840c9090a60293d0c401c1b0841bac8051d6c07bc0c029,0x1dbf505ad80941e85a09204cab6c404eaa5840ab98604eaa48404eaa3842fe2,0x1a8ca92d101c58ee4b9af0ac58b86fd8537a7c2c3a501eaf08a88df0185c080,0x1088ce59cdcd10689]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c34 : check b34 d34 = true := by decide +kernel
end

section
private def b35 : Box := ⟨![15872000,13015040,15554560,18094080,36188160,0,15872000,101580800,130785280],![31744000,26030080,36188160,36188160,54282240,54282240,31744000,105644032,131420160]⟩
private def d35 : Tree := packed [0x180019d13ea908001f20b99e08001ee490bad90800909a7c8800a0cf8c8800e,0x1c08001f20de3908001ee0ab8f08001ea17a7e08003b90ed7b08003b50bad90,0x1802a96c05c80c0290bddc88001ee4115c8f8800d1c801331aca08001f916b3,0x18402b1a78601a1a68603bff38403bff28403bff1840bfee0a603bff0840cfc,0x1f3d5029be080dbf504cde09419ef80920dafe09803bff6c401d6e4c401e994,0x180adc501ed9480c9d707a4a4c0ed9504e2cac8bc91029be3a6d3dd01a584c5,0x1bc801896c001acc0c02706bca4800e0cf8c88003cf0cf8c88003b54201d1f4,0x101d0d48430968603bae38403bae28404a3b1c40bedb0a604a3b0c426ecc03e,0x1db01d1a080dbb504a3b0941880f0921393a09803eaf6c402cc85c202d2e4c4,0x1840ed6a0a604a48084019480c02b079680fdcdd505d7e4edf3d501d1aae5e2,0x18404a4848404fbf78601f9e68604a483842cb48601fcb2c401fbb28403f7e1,0x1a1e4c5f3d521f2e6b3d504b3f09418ddd0920681c09804a486c44dea865685,0x1beed95278790bd912783b8ccd5078ae78a9cd102c68ac8bc9178a5a293dd06,0x1b08003b50bad9080019d13ea908001f20b99e08001ee490bad908009078ae3,0x1aca08001f916b3c08001f20de3908001ee0ab8f08001ea17a7e08003b90ed7,0x1a604b690840dbcc055c6c02cc0c0290bddc88001ee4115c8f8800d1c801331,0x184038ed48401b1978601dab686038ed3c4038ed28451f38604b691840ad690,0x102cf8080dbf502cf8080dbdb04b6909418ea80920ccec098038ed6c401e795,0x10cf8c88003b5420888e3dced9501becad8dc91028ea7adf39502cf89e4c295,0x1840dcf80a603f4e0c407f08419acc002cc802fe6c051e0c02a0cf8c88003cf,0x102abb58403fcd48401f3f7860180e68603fcd38401d194c602abb2c402abb1,0x1bab3dd01b9879cc3dd03b0c7a9c395049e809417e380920b80d09803fcd6c4,0x10aecf6c00aecf08014079de3cccd9503e7eac8bc9102aca4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c35 : check b35 d35 = true := by decide +kernel
end

section
private def b36 : Box := ⟨![15872000,26030080,15554560,18094080,36188160,0,15872000,101580800,130785280],![31744000,52060160,36188160,36188160,54282240,54282240,31744000,105644032,131420160]⟩
private def d36 : Tree := packed [0x182b2840482b1840c80c0a649d0c403b8e0844286c046a0c027168ce0800b41,0x1dff0980482b6c40482b5845894c403a8b48402c2878601ac86860482b3c404,0x1f2c1c2ad9505848ad8dc9107cbe5d393950492bee8eb0482b09416c7f09207,0x105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c36 : check b36 d36 = true := by decide +kernel
end

section
private def b37 : Box := ⟨![11110400,0,15554560,36188160,36188160,0,0,101580800,130785280],![31744000,67932160,36188160,72376320,54282240,54282240,31744000,105644032,131420160]⟩
private def d37 : Tree := packed [0x1f20cab888001ee440a9be8800907c8e0800f11a0e08002ab11a0e080029142,0x14115c8f8800d19f190800c16c0131696b88003b90dc6888003b514fbb88001,0x184049ef384049ef2840ea080a6049ef0c418cc800185f0c0210bddc88001ee,0x195c4edf3d5049ef09417e8809211aeb098049ef6c44ab5c202c1c582049ef4,0x1f0a60490a0c45e9c8018c6c001b080c0220cf8c88003b54106c0a0fcfdd508,0x1f09211ffb0980490a6c4039aa5820490a4840490a3840490a28427d1840dee,0x108d0b08002ab08d0b08002914206b4c08095d508a0c4bcc3d50490a0941795,0x18e80941cd7a09201a7a78608c2d686058e8384058e828402c8f6c007d0c01d,0x1c02cd0c02607c8e080019041039783c8ec911ad8c79ea2910a9c8080dbef05,0x1a48401c3f78644d686049fa384049fa28403ead1840cdca0a602cba0c458a6,0x1efe7c583d14187c58391049fa09417e9c09209f3f098049fa6c44be582049f,0x102e683f0edd102f4c3f0ed910387e780ecd106]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c37 : check b37 d37 = true := by decide +kernel
end

section
private def b38 : Box := ⟨![11110400,0,0,0,54282240,0,0,101580800,130785280],![31744000,24919040,18094080,18094080,72376320,30632960,9047040,105644032,131420160]⟩
private def d38 : Tree := packed [0x103b904f5d88003b502c3c8801c1dcbe88001f203dad88001ee450a9be88009,0x105ed8c80028ae6c004cdb0c02c0297fc80144107a6ec800e16c0131ee6e880,0x104c8b4c403eaf7c60bf6c602eda3c401db838404c8b2c404c8b1c404c8b0c4,0x105acb385b8ab0990e080dca904c8b09407a2e09804c8b6c404c8bbc628eac6,0x1d50990e1b3acd301bb86979cc50693c4eda3d50284e69e92d50485d0ecb2a9,0x1018686c00394f0c02605f8bc800a02fda0fbddd504d4cc968d8102c8a2da9c,0x1c40489f4c44eb4843fe3c40498c38404d8a2c404d8a1c404d8a0c403aabc80,0x1eae3d509b0c080daab04d8a0941aaa909205c7d09801e28cc604d8a6c43ab5,0x1fc8001f2019fec8001ee4d0cd6d4800907ab8c8f9d8107ab82bedcd508bc84,0x190d88003b51cb0e88001f202bfd88001ee21a1d48003b907b0c48003b51b90,0x104f0ec8003b51dd0d48001f203dfc48001ee0aa5c08001ea2081e88003b906,0x103f2b0c402bbdc80018b86c002a790c02602948c800f16c0131ee1fc8003b9,0x103f2bcc603d3b58203f2b4c407e3c403ead38401a3d4c602cee2c402cee1c4,0x1c3dd058384e1b3d575a080dbdf07e4e080dbab04ad809418b7a09214bfd098,0x1e8b0c02704a898800c798c8001ee20adb48003cb4207c1a0c79dd502c7a796,0x1ebf4c401d083c40387c38404d7c2c404ebf1c404ebf0c402caac806cf6c002,0x1f2c6a8bb09b28080daab04ebf0941b98b09207b2809801d0ecc604ebf6c404,0x1800e6be0d9add506dacc93cd8106dac2b6ccd508c6a4e8f3d525e5b5e3c528,0x1a8a38404a8a2c402a9d1c402a9d0c402ceac80019ea6c0029ee0c02b0afaa2,0x1ab04b3e09417ee909216cd909814fcc60295d6c4109bc613d5c404b3e4c404,0x194a1b0f2d724e080dda902e080dca5178080dbb50494a080dbad04bca080db,0x195a0c02e0ce3fd800e08c080defdd502ec8f9d8120a9d68cc11782adf2db04,0x1ab8b860597b4840597b38403c3f2c402d881c402de80c401bedc805ca6c002,0x1bbc080dbab0387c080daa70597b0941cb3e09208b0909873bcc601c496c405,0x1cc82a3dd0384c5f3d501ec92a5bba97785f692d51fc080dddd1fc080dda505,0x1c502c784c3ad9523acaccd811fc0b5dcd30784e6d5dcd10698c9cdacc10387,0x14fb4c601f6a2c44e91c403e4f0c401828c8026d6c002a4b0c02b0784e2f89d,0x102b6e09805f2bcc603f0db8603fa8602b4d58405cbb484019fa68602c5d384,0x1adcbaae3dd03cd85b5bbad058ee080dbb302bb8080dbab05cbb0941fb0a092,0x101a4a5a49d9508a08caccd8109f2c1e4dcd50985c8ed8cc106]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c38 : check b38 d38 = true := by decide +kernel
end

section
private def b39 : Box := ⟨![11110400,0,0,0,54282240,0,9047040,101580800,130785280],![31744000,24919040,18094080,18094080,72376320,30632960,18094080,105644032,131420160]⟩
private def d39 : Tree := packed [0x1250297fc80144107a6ec800e038d988001ee09cea88001ea1e99a88003cb43,0x18402af92c402af91c407efe0a602af90c4229cc00187cc8049e6c001a7f0c0,0x1c080dbb504c2809419ad9092188ed09802af96c40292f58204c2848402ebc3,0x1c001f4c0c02705f8bc800a098480fdcdd501cbc88fdba504a5e080dbdf02da,0x1858204e9c48403bbe384039392c4038491c401cee0c439bcc00193cc8055a6,0x1e3a503ace080b2df02dbc080dab704e9c0941b8ad09218d1f098038496c476,0x106bca4800f0987e0d0cdd502b7a4eae3d51e82e7c3ad0688aad3f3a951aa8f,0x1131cd2dc8003b90789e48003b51bb7dc8001f205eee48001ee440caff48009,0x1c410e5d0a604e390c451ec80019af0c02b05a1a48001ee411c859c800d16c0,0x1f582089bb4e603b3d4c401afd48410e68604c5e38401cfb2c410c3c604e391,0x1a080dcdb14a080dcb526a080dabb04e3909409f7b0921487a09804e396c440,0x1b541018a80c0add57aeed0f58507ecbced8114a4e0dcc509be84edf3d50681,0x195b1c40ac590a60495b0c425acc001a1fc804086c001d7a0c02506bca48003,0x1d0921295d0980495b6c4039ea5820495b48401a1f68602f3c38402f3c2c404,0x11c859c8003cb4306bcc08095d508aae4bcc3d502c3e080dabb0495b09417b2,0x1a6048dd0c41becc043ac8016b6c001ae90c02d05a1a48001ee0be2b48001ea,0x1920d91c09804fc96c4048dd48427868603d0e38403ccb284048dd1c40d84c0,0x1d502faabd9a3d503cfabbaed8101dd90868acf79e080dabb04fc90941ae0c0,0x1aae9b58501d6cab6fd8122d2f3c4d905bce4baccd513f289b4d303f1e4edf3,0x1038cc0fdcdd517808095a136]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c39 : check b39 d39 = true := by decide +kernel
end

section
private def b40 : Box := ⟨![11110400,24919040,0,0,54282240,0,0,101580800,130785280],![31744000,49838080,18094080,18094080,72376320,30632960,9047040,105644032,131420160]⟩
private def d40 : Tree := packed [0x1b904f5d88003b51dcbe88001f203dad88001ee12ec988001b7450a9be88009,0x10fd5a8800a1cfea88001f213b9d88001b74204a898800b16c0131ee6e88003,0x10c93c0a603e9e0c40cccc00299ac806886c023d580028ab0c02907a6ec800e,0x19803cf86c41f95c202d5958203fd84c407b6c603e2b38403e2b2c403e9e1c4,0x1cebf9bdb078f84eae3d526e080dbab35c080dab503fd809416a9e0921196a0,0x181c408bcf0a602ddd0c447bc8021d6c01ad5800197b0c02b069e80b0ddd535,0x1c2f6c403c78b8602c5a58204f3f4841ad6c602c2f3840ed4c602b4a2c402cf,0x1e5a3dd0391a080dbdf04e1e080dbb504f9d0941be4f0920fcc80981adcc602,0x1e88001b80bad908001b44409f3a0f9edd501dc8f93cbdb078e8af49cc11da7,0x19d80c4018ffc8029d6c022b58001c4c0c02a21fdd88003b903e4b08001c143,0x18201dcf4c401da94842d968602f0838402c194c62ef2c45bf18409f980a603,0x18fe3db018e8080dbb504b7b09418f1909217fbe0982d9cc602f086c40488c5,0x1a6ec800e1e99a88003b94108eee0defdd504b687e483dd0380f085a3dd5aa8,0x1c672e28472e1c40acd80a6038bc0c401838c802ff6c013b58001a8c0c02707,0x104afc09418c4e09217d1809803cdf6c402faa58203e9d4c4038bc3840298d4,0x10a08df80defdd503b0a6bbf3dd02c4cc84e3dd01bca080dbb50184e080dadf,0x17fe1c408d7c0a603c3e0c46cdc8020f6c001b3b0c02a02948c800f11e9b480,0x1980ffcc603b3f6c404a4a58201acb4c40297b4846ff68602d3e38402c3f4c6,0x1f2abdb01abd480c9d71ff480c9a501dfe080dabb04bec0941999a092188680,0x105c8848001ee480cd6d4800908fd80f5bdd506b2868193dd03cc97c3dd67ed,0x1f206e7f08001ee0c8e808001ea1cf9bc8003b907b0c48003b51b90fc8001f2,0x1a603edc0c40184ac802586c001b6e0c02b1c80133180d48001f91cb0e88001,0x19803edc6c4038c958203eee4843a9686039e938401bac48602b091c40c9280,0x103d2b29385058080dddd788080dbbb788080dadf04a9c0941895b092149df0,0x1e0f6ddd50ac9b0b5850583ccccc305e9d6dcc102f686a4e3dd04b5c4ebb3d5,0x1c48601c98284028bb1840aa3f0a603c1f0c441dc8022a580019fe0c02a07ba,0x1c0b09215eb90980390a6c442ca8601dea58202ffc48410e68602ffc38401b6,0x1ec80bbdb039daba2f3d502ed8698a3dd0aa981c3db21c080dadf04aed09418,0x103d2c0f9edd5058ae387ecc502b2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c40 : check b40 d40 = true := by decide +kernel
end

section
private def b41 : Box := ⟨![11110400,24919040,0,0,54282240,0,9047040,101580800,130785280],![31744000,49838080,18094080,18094080,72376320,30632960,18094080,105644032,131420160]⟩
private def d41 : Tree := packed [0x109cea88001ea1e99a88003cb0187d08001b813b9d88001b707c8e08001b446,0x18001ee0be2b48001ea421c859c800d07a6ec800e0fd5a8800a038d988001ee,0x1abf1c40bcb80a604abf0c427ccc044cc802186c002f580019eb0c02705a1a4,0x1e2e09804abf6c40386b5c20ee58204abf4c4018ee686039d8384039d82c404,0x18003b54306d480fdcdd508ae84edf3d5029dc080dabb04abf09418b0b09211,0x19cc07bdc8037f6c00ee58001cdf0c0280be2b48001ea06bca48003cf06bca4,0x1b5c2029d94c40188e686029d9384029d92c403a5f1c407ffc0a603a5f0c42c,0x1e6a3d50291d2efeadb04a6f0941894d09217dac09803a5f6c40188eac603a5,0x1eee48001ee440caff4800906bca4800f08cde0b0ddd5028286e3a3db06b78a,0x18001f24105eee4800b16c0131cd2dc8003b90789e48003b51bb7dc8001f205,0x185c1c40ec280a60485c0c41efcc0779c8029a6c003e58001baa0c0251bb7dc,0x1a09211d0a0980485c6c40391f5820485c48402d0c3840292f2c401f2d28404,0x1c001d2e0c02a1cd2dc8003b94106a3f480adc5088b84bcc3d50485c09416d9,0x184049fe384049fe2840187d1c40398a1840fcdb0a6049fe0c40193ec802286,0x1e09417ed80920b91909833bcc6049fe6c40fcac601a0b58202fca4c401a3d4,0x1d56da5b9bd8502c3ebbaed8102c3e58ddcc56dab8ebcc107cfa4c5f3d5049f,0x1ee0be2b48001ea1c859c8003cb039bdc8001b809dcec8001b44503b1a08095,0x10499b1840f89c0a60499b0c41b9cc0358c8007d6c0018ae0c02305a1a48001,0x199b09417c980921197b0980499b6c40387e5820499b48402a9d3840499b284,0x18cc88001c104ec808001b80bad908001b44406b7e0fdcdd5088ac4edf3d504,0x102d0b0c40184b08401fe8c804496c0018cc58002cdd0c02a1dd5c08003b908,0x1c603a396c401b5f58202afa4c401a5c48403d4e3840ff28403d4e1843880a6,0x15fa48692db04c6c9dfa2db01818ef3dadb04e2d0941aaea092199fa09831dc,0x109b280c48dd502ff89e6cbdb078a80b783a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c41 : check b41 d41 = true := by decide +kernel
end

section
private def b42 : Box := ⟨![11110400,0,0,0,54282240,30632960,0,101580800,130785280],![31744000,24919040,18094080,18094080,72376320,45949440,18094080,105644032,131420160]⟩
private def d42 : Tree := packed [0x103b904f5d88003b51dcbe88001f203dad88001ee440a9be8800904a898800f,0x1c4048c8007f6c0019fa0c0291cfea88001f24104a898800b16c0131ee6e880,0x1039dc58204b7a48401cab68602ecf38402ecf2c404b7a1c409c9f0a604b7a0,0x104b7a09418f0b0920ac6909801cabcc602ecf6c478dbc602b6fb8601ad8ac6,0x11e99a88003b94106e5c0fdcdd506df8882ecc108c484edf3d50394e080dbbb,0x103dde1c40dfbf0a603e280c40c8d8072fc801cc6c001b280c02b05f8bc800a,0x1bcb094168ac09211fcb09804b896c40283858204bcb48403e2838403c492c4,0x180dddd08c080ddd30181a080ddb50181a080dcd733a080dadf33a080dabb04,0x102948c800f03ece0defdd50181a7f9bcc107ffe4eae3d533a3a5f3a50189e0,0x182c4028ec28442c604a2d1c40beec0a604a2d0c476cc8028d6c001b4c0c029,0x1fcc09211a1909868ccc603bac6c40382e58204a2d48463d68603bac38401ac,0x1e0ef9dd517a8b4ed85089984e8a3d517a7cfccc101d0a080dbbb04a2d09417,0x197c0c47c9c8001b8a0c02a05a1a48001ee0be2b48001ea421c859c800d06b1,0x10588a6c401da86059bc48413a6860584a384019982840597c1c41297d0a605,0x1088080dcdd07d6c080dcdb26c080dbbb059bc09407c780921680b09822bcc6,0x1ad85ad8126a49bc4d508889cbcc10ab784bcc3d5088080ddb507d6c080dda5,0x1c414edb0a605d6e0c472dc8001ae90c0280be2b48001ea06bca48003b5422e,0x1fe9cc605d6e6c401a6db8615ea8605d1e4846ca78605d6e3844492c405d6e1,0x10badc4edf3d50aa5c080dcdb07d1a080dca505d6e09402fe90920c85e09801,0x1ee09cea88001ea1e99a88003cb4302d487a1cda105f8edaecd8174e7b9dcc1,0x1dc8001f205eee48001ee440caff4800906bca4800f05f8bc800a038d988001,0x190a602fa90c448ec8001b580c02b16c0131cd2dc8003b90789e48003b51bb7,0x11a8cc6058ec6c447c584058ec484058ec38402fa92c41c82c602fa91c40df2,0x1a2dd4eb2fef2d70286e080dddd0286e080dcd7058ec09416f8b0920cd7a098,0x1c7ada103f687d3acc106b3e4ebb3d50293a5b9c3a103f689f0ad8501d7f3d1,0x1e090c02b05a1a48001ee0be2b48001ea1c859c8003cb4353a0e4cdd501bbe1,0x18605c6b48473e68605c6b38401f292c44dc2c60298c1c40b99b0a645fc8001,0x1d74ce080dbdb05c6b0940bfbf09216f6909847edc6019a9cc605a096c473ea,0x193dd07f2e4c5f3d504eec4d0c3a104a1f3a5d2d702ba8080dddd06eb8080dc,0x1eee48001ee440caff4800906bca4800f02c7c0daf5a104a3aee1958913a29b,0x1c4259c8001a9e0c02e16c0131cd2dc8003b90789e48003b51bb7dc8001f205,0x1d4e604adb48404adb3840bb4c603e6b2c40c928403f2c1c40f99a0a604b1e0,0x104e0f09418cf909203b3e09861bc8604e0f6c401dedb865d8a866ee5840197,0x1bddcc55f81ececc303bda7fbacc105d484e7d3d501b18bd193d55f8080dddd,0x1b48001ea1c859c8003cb43019eabfead9105b7abfead817dceffc2dd06d5c4,0x102efe1c40ea5d0a602efe0c418fcc036ec8001aaf0c02a05a1a48001ee0be2,0x1920e9eb09829acc604ea86c459958403b4c4e602bef48402edf38402efe284,0x101d8e1e8c3a501ce9480d1d501d8f480c8df029bc080dcd704ea809414f1a0,0x104868bc7fd81029bc3bdc4dd029bc69ffcc106a2c4bcc3d5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c42 : check b42 d42 = true := by decide +kernel
end

section
private def b43 : Box := ⟨![11110400,24919040,0,0,54282240,30632960,0,101580800,130785280],![31744000,49838080,18094080,18094080,72376320,45949440,18094080,105644032,131420160]⟩
private def d43 : Tree := packed [0x103b51dcbe88001f203dad88001ee12ec988001b7450a9be8800904a898800f,0x1b8f6c006eac0c02902948c800f11e9b4800a16c0131ee6e88003b904f5d880,0x1c1d38403d5c4c620a6d2c445d2840bffe1c414ecb18474b3f0a624c1d0c401,0x19401d4bfb09273fcd09824c1d6c40aef8b8604b38a8620ec958424c1d48424,0x1888cecc139b7a2c6ecc507ab87a693dd3aafc6a1f2c502d6c080dbdf25ecf0,0x1ced0a604c1d0c4189c801db6c07080c02b798c8001ee20adb48003cb4215de,0x18403c4e58404c9e48404c9e3845584c627f48603c4e28403c081c404e1840e,0x1e3dd03bdc688f2c510a080daa704f3a0941bc1e09202e7a098049c96c42dd6,0x18001b84208dfc7f7cd9501878cfebd8108dfc89cbcc101e8c794d3dd74eea1,0x1fac48404fac18404fac0c413cc8002bda6c03ac0c0241fe9cc8003b902d7f4,0x107fb9392c9bb01fab392c8bb04fac0941beab092129ea098638b8628ea8604,0x101b44607ba80eecdc501c6889cbdc1758591c3c536c0809bab08d78591c2c5,0x18001ee09cea88001ea1e99a88003cb0187d08001b813b9d88001b707c8e080,0x184029df2c401d9c28403ee81c40eecd0a603ee80c419a6c06ab0c02b038d98,0x1920692809804bbd68404849b8601eaea8609a5c207f9e4e604bbd48404bbd3,0x1d505caa4def3c576868f92c50188c080dddd0188c080dcd704bbd0940cb9b0,0x101bfacaccd8103b7a0ecfccb09a3c7f4bcc102b784c5f3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c43 : check b43 d43 = true := by decide +kernel
end

section
private def b44 : Box := ⟨![11110400,0,0,0,54282240,45949440,0,101580800,130785280],![31744000,49838080,18094080,18094080,72376320,61265920,18094080,105644032,131420160]⟩
private def d44 : Tree := packed [0x107a6ec8003b51b9ad48001f201a9c48001ee159dac8001b70cccfc8003d558,0x1f202d3888001ee13f3e88001b707f9988001ea07a6ec8003cf2197fc8003b9,0x101ea05fda88003cf1ac8a88003df1feeb88003b905fda88003b51cc4988001,0x1e48003b510ceb480031deddc8001f203fccc8001ee12caa48001b70acca080,0x116c01304d3e48003cf17f5a08003df1ec4f48003b904d3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c44 : check b44 d44 = true := by decide +kernel
end

section
private def b45 : Box := ⟨![11110400,0,0,18094080,54282240,0,0,101580800,130785280],![31744000,24919040,18094080,36188160,72376320,27141120,18094080,105644032,131420160]⟩
private def d45 : Tree := packed [0x103b904f5d88003b51dcbe88001f203dad88001ee440a9be8800904a898800f,0x1c471ac802e96c001b6c0c023038d988001ee411e99a8800d16c0131ee6e880,0x1c4038bb58203e5c4c42ba4840490e3840490e2840490e1c40df0d0a60490e0,0x18003b54106a680b0ddd50892c4eae3d50490e0941798e09211abd0980490e6,0x1c401e8c1c40e9bb0a6049290c4209cc001808c8031b6c001bbd0c02604a898,0x19211ecc098049296c40396f582049294840383d3843da5c602a9e4c601e8c2,0x199a88003cb4306bdc0b0ddd504d3c48ef3dd03c1a4eae3d50492909417a0c0,0x13ca6c001e880c02605f8bc800a06bca4800e038d988001ee09cea88001ea1e,0x10488c4840488c3840488c2c40488c1c40dc2b0a60488c0c42cfcc0019edc80,0x1e4e8a3d50488c09416e9f0920dbc80980488c6c4018abbc64dfac603818582,0x1c470fc8027c6c001b0c0c02606bca4800f069da0d88dd50294eba1ecc107f5,0x103eed58203d694c403cee38402b3a4c6019bc284019bc1c40c82c0a603cee0,0x1cbde83dd028e84dfc3d50ee080dbb504a3909417ffa0921682909803cee6c4,0x1a48001ee0be2b48001ea1c859c8003cb430886a0c1cdd503efe69ae3dd029f,0x1988284049881c40f84b0a6049880c423bcc032bc800ff6c00197b0c02605a1,0x117c0f09210b7f098049886c41cfbc610dac60387b5c20498848403bcd38404,0x11c859c800d05f8bc800a06b5e0fabdd539ebbeccc10888e4ecd3d504988094,0x103fdf0c41a9cc02ddc800ba6c00190e0c02805a1a48001ee0be2b48001ea42,0x103fdf484018ec68602b9f38459f2c403a48284018ec2c603fdf1c40ea6c0a6,0x1edf3d503fdf09416aea0920eebd098018eccc603fdf6c4018ecac603e0f582,0x1a0c0260be2b48001ea06bca48003cf06bca48003b54305c7c0fdcdd509f684,0x1838404abb5c637a4c60295d2c207e4f0a60295d0c430ecc00adc8012f6c03d,0x1bce080dbb504abb09418add09218add0980295d6c402cd858203f4848402cd,0x101ee440caff4800906bca4800f08d6e080dddd6ec080dbed04aba080dbdf03,0x180018db0c02d16c0131cd2dc8003b90789e48003b51bb7dc8001f205eee480,0x18601c5a68604c4b3840187f2c402b1d28403b9b1c40fe9c0a603b9b0c40fbc,0x18ae09836ec8604c4b6c47a9b8667fa860181a58203bba4e604c4b48402cee7,0x1aabbfc9108f5a4d8d3d502968080dddd02968080dcd704c4b09413ae90920a,0x1e2b48001ea1c859c8003cb43029687f1fd913bc6c7ad8504c5e7e8ccd10193,0x181840f9cb0a603fae0c41accc049dc8019d6c001a580c02c05a1a48001ee0b,0x18602d5c58276f4e6049ed4840ca68602c2938445d2c403b5828403afe1c44b,0x1bda4e2d3d547e080dcd7049ed094169ce09210dfc0980cacc6049ed6c413aa,0x105ab828dd5d547e6e98d9147eadefcc108]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c45 : check b45 d45 = true := by decide +kernel
end

section
private def b46 : Box := ⟨![11110400,24919040,0,18094080,54282240,0,0,101580800,130785280],![31744000,49838080,18094080,36188160,72376320,27141120,18094080,105644032,131420160]⟩
private def d46 : Tree := packed [0x103b51dcbe88001f203dad88001ee12ec988001b7450a9be8800904a898800f,0x11cfea88001f213b9d88001b74204a898800b16c0131ee6e88003b904f5d880,0x1c5c6038dc4c60afdf0a603a2c0c409bcc023ec8016a6c007f580018090c029,0x1c09213a4b09803a2c6c404b9858203a2c48401f9d7860181b68603a2c38415,0x1dd08f280defdd503f3aaafbc910699e8d6b3dd02d8a080dbdf04ced09419f3,0x1b0a603fcb0c472dc8014a6c001d58001b4f0c0281e99a88003b9412b80c3bd,0x1c403c6b58203fcb48403fcb3840190a5860186f48601e5928401e591c40dd0,0x1aaffd3dd05eae4c5f3d502a0c080dddd049ba09417d3809213f7809803fcb6,0x187d08001b813b9d88001b707c8e08001b44604eca08095d501dba5d183dd70,0x11bb6c068a0c02a0fd5a8800a038d988001ee09cea88001ea1e99a88003cb01,0x188e4c601f7d4865bf2c45bf1840cafd0a6029dd0c401bee084069cc00cac80,0x19fd0920dfdb09803dca6c45bf58403dca48402b6a78601a5868603dca38401,0x1b44508ffa399ad9504eccad1ec9104f6a6a7a3dd02d1abe4a3dd04bfd09419,0x190c0290ca1b0800b1dd5c08003b9088cc88001c104ec808001b80bad908001,0x18603f1e3845ea4860393d2840393d1840de090a603f1e08401a6c021a58057,0x188e09416ebe0920deaa09803bd96c434d6840393d58403f1e4845697862dc6,0x106b082a8ed9501acaac8bc910197868cb3dd53ab85f3dd05c8e6aad39504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c46 : check b46 d46 = true := by decide +kernel
end

section
private def b47 : Box := ⟨![11110400,0,0,18094080,54282240,27141120,0,101580800,130785280],![31744000,49838080,18094080,36188160,72376320,54282240,18094080,105644032,131420160]⟩
private def d47 : Tree := packed [0x18003b51dcbe88001f203dad88001ee440a9be8800904a898800f0bf0f8800a,0x11cfea88001f24104a898800b18a5d88003df4116c0131ee6e88003b904f5d8,0x1918e039ab4c62f92c42f91c40c8190a603aa90c437dc8014c6c001c2a0c02b,0x1a580986ffcc603c9c6c402acbb860185ea8603cbc58204b9b48404b9b3842f,0x1cea3dbd3dd02a4cfa6a3dd01dfe5ce93a13ee080dcd704b9b09417cce0920e,0x172cc802696c001bdb0c0271e99a88003b9410797808095d504d8e8f4ccc106,0x194c6c40381b5820494c48402fff38403fe828403fe81c40defa0a603fe80c4,0x1b0f3a10ee080dddd0ee080dcd71ea080dadf0494c0941784809211d5a09804,0x1cea88001ea1e99a88003cb4406a0c0ae9dd505a2cfcda107fca4ce83d51dc6,0x1968604aff38401c0a0a66da6c001b180c02c18f3988003df038d988001ee09,0x157ec86049ab6c408b1cb8603c3ba8642958474898604aff48407a887860388,0x1c2d77ea8a5a2d1079ed2b8c8df2ba080dddd2ba080dcd704aff09417cdf092,0x11083e5909cd10292e8cfdcc15dc99aa3dd4184eae3d507eca5bec3a16b8ac7,0x1a6b28402a6b18406e4a0a64b90c401dba08449d6c01b80c0240691c3b0bdd1,0x180dae504ccf09419e9d09219e9d09801bef6c467c68402a6b48402cfd38402,0x104cce080ddd504cce080dcd504cce080dbdf04cce0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c47 : check b47 d47 = true := by decide +kernel
end

section
private def b48 : Box := ⟨![11110400,0,0,36188160,54282240,0,0,101580800,130785280],![31744000,49838080,18094080,72376320,72376320,61265920,18094080,105644032,131420160]⟩
private def d48 : Tree := packed [0x1f203dad88001ee440a9be8800904a898800f11a0e08002ab11a0e080029142,0x1411e99a8800d19f190800c16c0131ee6e88003b904f5d88003b51dcbe88001,0x18603ccd2c403ccd1840e9f90a6049ed0c442a6c001afa0c026038d988001ee,0x192049ed6c403a5c58203c4d48403a5c78603b9c6c60391b686049ed3845285,0x105a6e08095d508bda4bcc3d50d95ea80d29101a48080dddd049ed09417e6d0,0x191c40ed4e0a604a2f0c40eecc041fc801fb6c0019e80c02504a8988003b541,0x112c4d09804a2f6c403a6d58203ada484049483847495c6049ae4c608928408,0x1b08002ab08d0b08002914206ddc0b0ddd508b5c4a8c3dd04a2f09417fea092,0x1d3840fd48604fb82843ac2c631f0a60fd0c40197c002d386c00fe0c02608d0,0x1dbef1fa080dbdf058ad0941cc4e0920fd6c40994840299e78608ad8686058a,0x18001ea1e99a88003cb4305a8c3b8cc9539898083ed19db8799f29109bd8080,0x104a3a1840e9bd0a604a3a0c406dcc03df6c05f80c028038d988001ee09cea8,0x1e09804a3a6c41cbac803a3b48402ccf78673e68604a3a3844ad2c403d8e284,0x1a59c8d91058ea6faccd10bc6facc9106dfe4edf3d504a3a0941880d09209a2,0x101e6e59c8dd1058e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c48 : check b48 d48 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨8,6,true,31744000⟩] hb (by decide +kernel)
  rcases box_cases_on 4 36188160 hN with hL | hR
  ·
    have hN := bounds_sound hv [⟨13,2,false,33648640⟩,⟨11,5,true,36188160⟩] hL (by decide +kernel)
    rcases box_cases_on 2 53012480 hN with hL | hR
    ·
      have hN := bounds_sound hv [⟨13,0,false,12380160⟩,⟨13,4,false,16824320⟩] hL (by decide +kernel)
      rcases box_cases_on 3 36188160 hN with hL | hR
      ·
        rcases box_cases_on 3 18094080 hL with hL | hR
        ·
          rcases box_cases_on 5 18094080 hL with hL | hR
          ·
            exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
          ·
            have hN := bounds_sound hv [⟨11,4,false,18094080⟩] hR (by decide +kernel)
            rcases box_cases_on 1 36188160 hN with hL | hR
            ·
              rcases box_cases_on 2 43330560 hL with hL | hR
              ·
                have hN := bounds_sound hv [⟨13,0,false,22062080⟩,⟨13,4,false,26506240⟩] hL (by decide +kernel)
                rcases box_cases_on 3 9047040 hN with hL | hR
                ·
                  rcases box_cases_on 6 15872000 hL with hL | hR
                  ·
                    exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
                  ·
                    rcases box_cases_on 1 18094080 hR with hL | hR
                    ·
                      exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
                    ·
                      exact check_sound hv b3 _ (rebox hR (by decide +kernel)) c3
                ·
                  exact check_sound hv b4 _ (rebox hR (by decide +kernel)) c4
              ·
                exact check_sound hv b5 _ (rebox hR (by decide +kernel)) c5
            ·
              exact check_sound hv b6 _ (rebox hR (by decide +kernel)) c6
        ·
          have hN := bounds_sound hv [⟨15,1,true,54282240⟩] hR (by decide +kernel)
          rcases box_cases_on 6 15872000 hN with hL | hR
          ·
            exact check_sound hv b7 _ (rebox hL (by decide +kernel)) c7
          ·
            have hN := bounds_sound hv [⟨8,0,false,15872000⟩] hR (by decide +kernel)
            rcases box_cases_on 5 18094080 hN with hL | hR
            ·
              exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
            ·
              exact check_sound hv b9 _ (rebox hR (by decide +kernel)) c9
      ·
        exact check_sound hv b10 _ (rebox hR (by decide +kernel)) c10
    ·
      exact check_sound hv b11 _ (rebox hR (by decide +kernel)) c11
  ·
    have hN := bounds_sound hv [⟨24,2,true,36188160⟩,⟨10,1,true,67932160⟩] hR (by decide +kernel)
    rcases box_cases_on 4 54282240 hN with hL | hR
    ·
      have hN := bounds_sound hv [⟨13,0,false,11110400⟩,⟨13,2,false,15554560⟩,⟨11,5,true,54282240⟩] hL (by decide +kernel)
      rcases box_cases_on 3 36188160 hN with hL | hR
      ·
        rcases box_cases_on 3 18094080 hL with hL | hR
        ·
          rcases box_cases_on 1 33966080 hL with hL | hR
          ·
            rcases box_cases_on 6 15872000 hL with hL | hR
            ·
              rcases box_cases_on 5 27141120 hL with hL | hR
              ·
                rcases box_cases_on 0 21427200 hL with hL | hR
                ·
                  exact check_sound hv b12 _ (rebox hL (by decide +kernel)) c12
                ·
                  rcases box_cases_on 1 16983040 hR with hL | hR
                  ·
                    exact check_sound hv b13 _ (rebox hL (by decide +kernel)) c13
                  ·
                    rcases box_cases_on 6 7936000 hR with hL | hR
                    ·
                      exact check_sound hv b14 _ (rebox hL (by decide +kernel)) c14
                    ·
                      exact check_sound hv b15 _ (rebox hR (by decide +kernel)) c15
              ·
                rcases box_cases_on 0 21427200 hR with hL | hR
                ·
                  exact check_sound hv b16 _ (rebox hL (by decide +kernel)) c16
                ·
                  have hN := bounds_sound hv [⟨26,5,true,50949120⟩] hR (by decide +kernel)
                  rcases box_cases_on 4 45235200 hN with hL | hR
                  ·
                    exact check_sound hv b17 _ (rebox hL (by decide +kernel)) c17
                  ·
                    exact check_sound hv b18 _ (rebox hR (by decide +kernel)) c18
            ·
              have hN := bounds_sound hv [⟨8,0,false,15872000⟩] hR (by decide +kernel)
              rcases box_cases_on 5 27141120 hN with hL | hR
              ·
                rcases box_cases_on 4 45235200 hL with hL | hR
                ·
                  have hN := bounds_sound hv [⟨13,0,false,20157440⟩,⟨13,2,false,24601600⟩] hL (by decide +kernel)
                  rcases box_cases_on 1 16983040 hN with hL | hR
                  ·
                    exact check_sound hv b19 _ (rebox hL (by decide +kernel)) c19
                  ·
                    exact check_sound hv b20 _ (rebox hR (by decide +kernel)) c20
                ·
                  have hN := bounds_sound hv [⟨24,2,true,27141120⟩,⟨25,6,true,27141120⟩,⟨13,0,false,20157440⟩] hR (by decide +kernel)
                  rcases box_cases_on 1 16983040 hN with hL | hR
                  ·
                    exact check_sound hv b21 _ (rebox hL (by decide +kernel)) c21
                  ·
                    exact check_sound hv b22 _ (rebox hR (by decide +kernel)) c22
              ·
                rcases box_cases_on 4 45235200 hR with hL | hR
                ·
                  exact check_sound hv b23 _ (rebox hL (by decide +kernel)) c23
                ·
                  exact check_sound hv b24 _ (rebox hR (by decide +kernel)) c24
          ·
            rcases box_cases_on 6 15872000 hR with hL | hR
            ·
              rcases box_cases_on 1 50949120 hL with hL | hR
              ·
                rcases box_cases_on 5 27141120 hL with hL | hR
                ·
                  exact check_sound hv b25 _ (rebox hL (by decide +kernel)) c25
                ·
                  exact check_sound hv b26 _ (rebox hR (by decide +kernel)) c26
              ·
                exact check_sound hv b27 _ (rebox hR (by decide +kernel)) c27
            ·
              exact check_sound hv b28 _ (rebox hR (by decide +kernel)) c28
        ·
          have hN := bounds_sound hv [⟨15,1,true,54282240⟩] hR (by decide +kernel)
          rcases box_cases_on 6 15872000 hN with hL | hR
          ·
            rcases box_cases_on 5 27141120 hL with hL | hR
            ·
              rcases box_cases_on 1 27141120 hL with hL | hR
              ·
                exact check_sound hv b29 _ (rebox hL (by decide +kernel)) c29
              ·
                exact check_sound hv b30 _ (rebox hR (by decide +kernel)) c30
            ·
              exact check_sound hv b31 _ (rebox hR (by decide +kernel)) c31
          ·
            have hN := bounds_sound hv [⟨8,0,false,15872000⟩,⟨10,1,true,52060160⟩] hR (by decide +kernel)
            rcases box_cases_on 1 26030080 hN with hL | hR
            ·
              rcases box_cases_on 1 13015040 hL with hL | hR
              ·
                rcases box_cases_on 5 27141120 hL with hL | hR
                ·
                  rcases box_cases_on 1 6507520 hL with hL | hR
                  ·
                    exact check_sound hv b32 _ (rebox hL (by decide +kernel)) c32
                  ·
                    exact check_sound hv b33 _ (rebox hR (by decide +kernel)) c33
                ·
                  exact check_sound hv b34 _ (rebox hR (by decide +kernel)) c34
              ·
                exact check_sound hv b35 _ (rebox hR (by decide +kernel)) c35
            ·
              exact check_sound hv b36 _ (rebox hR (by decide +kernel)) c36
      ·
        exact check_sound hv b37 _ (rebox hR (by decide +kernel)) c37
    ·
      have hN := bounds_sound hv [⟨24,2,true,18094080⟩,⟨25,6,true,18094080⟩,⟨13,0,false,11110400⟩,⟨10,1,true,49838080⟩,⟨26,5,true,61265920⟩] hR (by decide +kernel)
      rcases box_cases_on 3 36188160 hN with hL | hR
      ·
        rcases box_cases_on 3 18094080 hL with hL | hR
        ·
          rcases box_cases_on 5 30632960 hL with hL | hR
          ·
            rcases box_cases_on 1 24919040 hL with hL | hR
            ·
              rcases box_cases_on 6 9047040 hL with hL | hR
              ·
                exact check_sound hv b38 _ (rebox hL (by decide +kernel)) c38
              ·
                exact check_sound hv b39 _ (rebox hR (by decide +kernel)) c39
            ·
              rcases box_cases_on 6 9047040 hR with hL | hR
              ·
                exact check_sound hv b40 _ (rebox hL (by decide +kernel)) c40
              ·
                exact check_sound hv b41 _ (rebox hR (by decide +kernel)) c41
          ·
            rcases box_cases_on 5 45949440 hR with hL | hR
            ·
              rcases box_cases_on 1 24919040 hL with hL | hR
              ·
                exact check_sound hv b42 _ (rebox hL (by decide +kernel)) c42
              ·
                exact check_sound hv b43 _ (rebox hR (by decide +kernel)) c43
            ·
              exact check_sound hv b44 _ (rebox hR (by decide +kernel)) c44
        ·
          have hN := bounds_sound hv [⟨16,5,true,54282240⟩] hR (by decide +kernel)
          rcases box_cases_on 5 27141120 hN with hL | hR
          ·
            rcases box_cases_on 1 24919040 hL with hL | hR
            ·
              exact check_sound hv b45 _ (rebox hL (by decide +kernel)) c45
            ·
              exact check_sound hv b46 _ (rebox hR (by decide +kernel)) c46
          ·
            exact check_sound hv b47 _ (rebox hR (by decide +kernel)) c47
      ·
        exact check_sound hv b48 _ (rebox hR (by decide +kernel)) c48

end CycleMassBox

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  CycleMassBox.fromMass CycleMassBox.closeModel