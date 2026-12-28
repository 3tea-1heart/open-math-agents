import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Adapted the rational certificate checker by @bigdegenenergy from PR #396623.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4404d864c65911bfd272b733014a32e7f69da60/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Changed the initial intervals and model membership proof. The subdivisions,
-- selected inequalities and Farkas multipliers below are new for this branch.

/-! Cover the input region by axis splits and derived bounds. At each of the
227 leaves a nonnegative combination of linear inequalities contradicts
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

private def initial : Box := ⟨![0,0,36569088,0,0,0,0,101580800,130023424],![36569088,73138176,73138176,73138176,73138176,73138176,73138176,105644032,130785280]⟩


set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi s0Hi s2Lo hsum ak kb cover top sp qb rLo rHi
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
  have cellHi (j : Fin 7) : s j ≤ 9/50 := by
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
    rw [show (initial.l 0:ℚ)/denom = 0 by decide +kernel, show (initial.u 0:ℚ)/denom = 9/100 by decide +kernel]
    exact ⟨(sp 0).le,s0Hi⟩
  · change (initial.l 1:ℚ)/denom ≤ s 1 ∧ s 1 ≤ (initial.u 1:ℚ)/denom
    rw [show (initial.l 1:ℚ)/denom = 0 by decide +kernel, show (initial.u 1:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 1).le,cellHi 1⟩
  · change (initial.l 2:ℚ)/denom ≤ s 2 ∧ s 2 ≤ (initial.u 2:ℚ)/denom
    rw [show (initial.l 2:ℚ)/denom = 9/100 by decide +kernel, show (initial.u 2:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨s2Lo.le,cellHi 2⟩
  · change (initial.l 3:ℚ)/denom ≤ s 3 ∧ s 3 ≤ (initial.u 3:ℚ)/denom
    rw [show (initial.l 3:ℚ)/denom = 0 by decide +kernel, show (initial.u 3:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 3).le,cellHi 3⟩
  · change (initial.l 4:ℚ)/denom ≤ s 4 ∧ s 4 ≤ (initial.u 4:ℚ)/denom
    rw [show (initial.l 4:ℚ)/denom = 0 by decide +kernel, show (initial.u 4:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 4).le,cellHi 4⟩
  · change (initial.l 5:ℚ)/denom ≤ s 5 ∧ s 5 ≤ (initial.u 5:ℚ)/denom
    rw [show (initial.l 5:ℚ)/denom = 0 by decide +kernel, show (initial.u 5:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 5).le,cellHi 5⟩
  · change (initial.l 6:ℚ)/denom ≤ s 6 ∧ s 6 ≤ (initial.u 6:ℚ)/denom
    rw [show (initial.l 6:ℚ)/denom = 0 by decide +kernel, show (initial.u 6:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 6).le,cellHi 6⟩
  · change (initial.l 7:ℚ)/denom ≤ a ∧ a ≤ (initial.u 7:ℚ)/denom
    rw [show (initial.l 7:ℚ)/denom = 1/4 by decide +kernel, show (initial.u 7:ℚ)/denom = 13/50 by decide +kernel]
    exact ⟨aLo.le,aHi⟩
  · change (initial.l 8:ℚ)/denom ≤ b ∧ b ≤ (initial.u 8:ℚ)/denom
    rw [show (initial.l 8:ℚ)/denom = 8/25 by decide +kernel, show (initial.u 8:ℚ)/denom = 103/320 by decide +kernel]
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
private def b0 : Box := ⟨![0,0,36569088,0,0,0,0,101580800,130023424],![36569088,73138176,73138176,73138176,18284544,36569088,18284544,105644032,130785280]⟩
private def d0 : Tree := packed [0x11e84808003a30ccc8080039f08dc808001d116a4808001ee04ec808001ea48,0x11bc01305e8808001f21b90808001ee09d8808001ea]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![10158080,0,36569088,0,18284544,0,0,101580800,130023424],![36569088,18284544,54853632,73138176,36569088,18284544,18284544,105644032,130785280]⟩
private def d1 : Tree := packed [0x103a310fa8080039f11f6808001ee099a808001ea520d8a80800d11b880800c,0x18001ea1998808003a310bc8080039f12b4808001ee09d8808001ea19d68080,0x10ad4808001ea18da808003a30ffe8080039f0fc0801812f2808001ee0a9680,0x1c48bc013c486c014189c808003a30fc08080039f018bc0801813b0808001ee,0x1570da980800902c5c080184104ae80800e099a808001ea15e6808003b54213,0x101ea1199808003b915c7808003b50da9808001f206d4c0801811d7808001ee,0x1808003b915a8808003b50dc8808001f20792c0801811f6808001ee09d88080,0x11589808003b50de7808001f207d0c080181295808001ee0a96808001ea10fa,0x103b50e86808001f2088ec0801812b4808001ee0ad4808001ea10db808003b9,0x102e4c0801815c7808003a34213c48c8013c486c01410bc808003b914ea8080,0x1c401bff28402f5c2c601bff18405bce0a601bff0c43c800dcbc0018cd0c02c,0x19216ea909804b5b6c4069ac602add5c201dab58204b5b4c402f5c6c601bff3,0x1a3d556a08093f556a080a3d706c1c080dbdd05eb8080dab704e0c0941ab4f0,0x1bbc00294a0c02d08dc80800c098b8283add51e83dffd951e8bfddcc157e5bd,0x1dbd4c401ad96c602daa3c402daa284019782c602e6b18402f080c452ac8062,0x1f5a080dadb5b8080daab0594f0941ccdf0921197f098048786c402b585c404,0x1dcc10482eb83b3b502ae87cb82d70fe4b7c2d302c080ddcd04d9c080dbad04,0x10fa180800d05bda1c5bdd503c5e9a5a504e6c4f7ed9502c6ffccd104e4aaba,0x10cb3c0a603bfa0c475dbc01ce6c001cc80c02a06c580800e0bb1808001ea41,0x118c6c09210fde0980494d6c404aef4c40494d3c40494d2844b91c403c9b184,0x1d57cc186b3a927ea84eba901a4a8ece2d748e7dee3b506c080dcd704b8f094,0x180800b06a0a1a4fdd5018ce3eefd95018cebaeacc12cc080a3d70689e4f2f3,0x1c1841081d0a603c1d0c4018ebbc02ee6c001c8d0c0260dc8808001ea4113cf,0x1d704aec09412bbd09212a3809804aec6c404aec4c40481f3c404aec28404ae,0x17bedb0e5a15e8ba4958959aae9e4c908d2a4e3f3d559a080ddb501d9e080dc,0x18d80a602e490c43dec8024fbc001ba90c02b0fa18080039f4104a1e0b3edd5,0x19804d4c6c44fa5c204dfa4c457d7860388a3c404dfa28457d3c604dfa18411,0x1b8f3d515c8fe93b50398c080ddb503e0e080dcd704dfa0940ed5809213edb0,0x101e3c0baddd502b1c8c4a589018083adacc969ab8294c90997e4d383d50cb3,0x190d0a602bec0c437bc8030cbc001c3e0c0290bb1808001ea13cf808003b542,0x1bec6c404aeb4c401f0868602bec38402bec2841bb2c601d4c28602bec18409,0x1f3d503e088f6d3b503e08080dbdd04aeb094189ea09214d6909801f08cc602,0x1808001ea500d8a80800d089781c5bdd514addaac810292c58bf3d50299f2ed,0x1b4808001ee09d8808001ea19d6808003a310fa8080039f11f6808001ee099a,0x10ffe8080039f12f2808001ee0a96808001ea1998808003a310bc8080039f12,0x114189c808003a30fc08080039f13b0808001ee0ad4808001ea18da808003a3,0x11a9480800c04ae80800e099a808001ea15e6808003b54213c48bc013c486c0,0x1cb90a60491e0c4018dcbc033d6c001c4b0c0210bb1808001ea410fa180800d,0x1e09416ffb09210b880980491e6c40491e4c40491e3c40491e28403cfd1840e,0x18c90c0260bb1808001ea13cf808003b54206aca1adddd507ece4f6d3d50491,0x195878601b9839c03d5968604a1e38404a1e2840fd380a603ccc0c4229bc001,0x1ca80d29104a1e09417d8a09211b09804a1e6c402d5a5c222958204a1e48404,0x165e0a602bfa6c051f0c02106a881b5edd503f6a79abc91088ac5bec3d508e7,0x1f1a080dbef0591e0941cc690921485c20a858209b2c6860591e3840591e284,0x1091ec2808002a74164c88693ed3c8080a3d71cccc798d29102cdf0b3f9ef06,0x101ea1199808003b915c7808003b50da9808001f211d7808001ee530da98080,0x18001ea10fa808003b915a8808003b50dc8808001f211f6808001ee09d88080,0x1808001ea10db808003b91589808003b50de7808001f21295808001ee0a9680,0x113c486c01410bc808003b914ea808003b50e86808001f212b4808001ee0ad4,0x1841291840f9fa0a6038790c44ccbc001b1c0c02515c7808003a34113c48c80,0x198049696c47d85c201fa8582049694c402fdf7860181b6860496938402c782,0x106acc1c5bdd505fbe6e48c9107ede58bf3d5049690941797d0920ad4b0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![10158080,0,36569088,0,18284544,18284544,0,101580800,130023424],![23363584,18284544,54853632,54853632,36569088,36569088,18284544,105644032,130785280]⟩
private def d2 : Tree := packed [0x109d8808001ea0f82808003b917de808003b50b92808001f213ee808001ee49,0x11c801331f2808001f90f82808001d10dc8808001f216a4808001ee]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![23363584,0,36569088,0,21839872,18284544,0,101580800,130023424],![36569088,9142272,43171840,27426816,29204480,36569088,18284544,105644032,130785280]⟩
private def d3 : Tree := packed [0x1a0c464abc035b6c001b7a0c0290287c080180df6c08001d10df6c08001ea43,0x1aaf4c403a1a6c60189d3c40189d28402bfc2c661d2860189d18401e5c0a641,0x190e080dbe90190e080dbb704f3a0941b9cf0921acbf09804aaf6c47b95c204,0x10182c4bcc3d506c2ceff83b507d3a79da2d709c9d480d1d501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![23363584,0,36569088,0,29204480,18284544,0,101580800,130023424],![29966336,9142272,43171840,27426816,36569088,36569088,18284544,105644032,130785280]⟩
private def d4 : Tree := packed [0x1c401c08c8052a6c038d5c001d0c0c0302ec0801e098ac0801c4206c580800c,0x1c403a3d4c401f0c7c67ed6c603a3d3c402acf2c403a2d3c601d0d1c402e6b0,0x103f18080daf304aba080dadb059c9094159fa09214b8e098048e96c40397e5,0x1dfd3ad28aaecf3a956b480c9d701b3a080dcd902e5c080dcd701b2a080dccd,0x1c0cc9dd502e5c3a0eda5059387d8ad9502ade2d59cd5019584ced3d505e584,0x1dc805ca6c01eb5c001e880c02e098ac0801c4104ae80800f029780800a029d,0x103e6b4c46787c601f3f6c60298f3c40298f2c47482c60398e1c47a90c401c6,0x180dbb901f4a080dbab02bdc080daaf0595e09418a0c09218d0e098049bd6c4,0x1e4fa82d701ce8080dda901ce8080dcd302dee080dbf501a2a080dbd9039b80,0x12e0d8a80800e06aae0b1fdd501ce87b9dd95658cbe8d8102b382968cd505f9,0x103c7e38403c7e2c40288f3c603e2a2c60189b1c401b9ac8045f6c001fed0c0,0x1c080daaf05b5f0941deaf0920adbd09805b5a6c4029bf5c403eb84c4239686,0x192d30d8080ddc90d8080dcd70395e080dbf5028be080dbd901a080dbb7078f,0x191e9f8bd8505bacaec8d8109cca3eefcd54583e083b503ce88dbf2d70d8af5,0x10fd7a08001d112bbe08001ee0c95e08001ea430fd7a0800d0185c0a6ddd504,0x18404d3e28404af81c4119ed0a602f1d0c459ac801cb6c035e5c001b5e0c02a,0x1940cfba09213e8f098518dc604d3e6c4019fc5c204d3e4c4028ee3c402c583,0x1ccd2b5a102e7eafff58909a2e4ced3d503c4a080dcd7018e8080dcd304d3e0,0x19fd0c02c0be7a08001ea1398e08003b54202c3e0a6ddd5018e8aafe5a501fe,0x186038f83840bb682e6038f82c41992c604d4e1c40bd090a651dc8009f5c001,0x1c080dbb90591d094098bb0921588d09804ffe6c40287b5c404d4e48401c5e6,0x1d523d4809bd301e28ae392d701ffe9c2b2d7069e8080dcd762c080dcd3038b,0x1aca0c02f0d8a80800e62ca98ad850198aad3dd8101fae3cd9cd505f184bcc3,0x1b38402beb2c440c2c663d1c402a3b18408eeb0a602a6c0c445ec802896c001,0x1b704ffb09416b4f09217eff09803ddb6c4019f858203e0a4c401a3d68602be,0x18183d577e9e2a2d701c6aed3a2d301f68080dcd702be8080dbf502c48080db,0x101f68a9ea5a102ade5c79d9531a3e0ccd578889b94c901b5e8ed8cc104a3f0,0x101ffcc8074b6c00295c00288e0c02d04ae80800f0fa180800e05a9e093fdd5,0x1a4c463c7c62186c60482a3840482a2c42182c60482a1c403eeb0a60482a0c4,0x1d301be8080dbf505ef8080dbab04e1a09416b3d09214cec09801e9e6c40482,0x194d101c38efcc3d501be84d2d2d704f385f8d2d501ba8080dda9019f8080dc,0x1cc8005ebc003c6c001e5c001bb90c02d06c1c0b39dd501c786d1fd9527edc7,0x1a0d6860182b3840182b2c40395a2c627c2860182b18403d0c0a60182b0c41e,0x180dbf50593d0941cd0b0921799d09804efc6c41ca5c404bf9484019c96c602,0x1a9ead2bd8102a9e491fcd548a080a3d706f9ce9993b507daa8d582d701a980,0x101b390c02c0bb1808001ea13cf808003b50fa1808001ce4307fdc0cc9dd502,0x197b3840497b28436b2860497b1840facf0a60497b08448bc8016e6c034a5c0,0x180a2d704b6d09418cc90922decc6049bb6c404b6d4c4069cc7860393a68604,0x1d505b0e59bbcd10788cbbc8c9106dec4cbc3d547d0b1e3d53ed1bac3b5088a,0x101c7c0a6ddd505b0e6c7ad952fc3f09c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![29966336,0,36569088,0,29204480,18284544,0,101580800,130023424],![36569088,9142272,43171840,27426816,36569088,36569088,18284544,105644032,130785280]⟩
private def d5 : Tree := packed [0x1b3d2c60192d1c467f08206ec804dabc001f4e0c030029780800a06c580800c,0x1b8d6c404ff85c404ff84c404a4e7c605b3d6c601aab3c40ce2c403a8a3c605,0x1dcd902b78080dcd703b3c080dbbd04ff809414fe90920bcd809801df9cc604,0x183dbcda107c6e99ded9525c080a3b703d0a5d0d3b508f1a9a3e2d702a1a080,0x1801c4104ae80800f27b0fd9505a5e493ecd502bb86c7c3a928aadce5a5018c,0x1a2840298d286019ac18402f2c0c476dc8058abc042f5c002a1e0c0300aa5c0,0x1809801e7acc604a996c404aec5c405a794c418f7c60295f6c6048083c402bb,0x180dcd303d9c080dccd02e1a080dbdd02cec080dbbd05df90940badb09216e6,0x1cbc6a3a902bee78ed3a505d9a389c2d702f9888892d303d9c080dda907b380,0x1cbc0028790c0300d8a80800e02e8a491fda5048ba8bb8d9531e4aafcd104f6,0x1c601a1b6c603d5c3c403cab2843f83c60295c2c6559286028ca1840fbc805d,0x198c080dadb05d6d09413f0809213ebc09804cce6c40587f5c404d3c4c43f87,0x1a708e2abb2d704f8a8a6a2d7019dc080ddc90498c080dcd701fca080dbb704,0x187a8ed9563cbdac58902c4e597dcd503b1c8ecbcc10794e084c3ad168084d3,0x1faa0a60185f0c420ec800eabc001b9a0c02c1381c0800b03dfabdab5a105cd,0x104ec96c404afa48417c6039186c6019ea3c4019ea2c403a9b2c60185f1c403,0x1d703c8c9bca2d703f5e8cee2d706a1e080dbbd059ba0941cfaf0921793d098,0x127eabd9101c18a9f9d8101c18580ccd5018ba58bf3d530e28183ad67d19cf2,0x1c001d3c0c02f0feec08001d10feec08003b90feec080039f4308d281c5bdd5,0x1e0d3c403fba2844cd3860180d2c6048bf1840ed3d0a602a8e0c42bfc804aab,0x1e080dbbd058190940ffba09212e7909878acc604ba96c4058194c453b6c603,0x1d5019cb295e3b501b391bbf2c3678080dcd904a2c080dcd745e080dccd01a4,0x1e1c5bdd504a2cdd7c5a145e7918d9501bac9d8cd8553c3fcdcd508aea580d3,0x1a602e8d0c41aec80399bc00d95c001aff0c02d04ae80800f029780800a01d3,0x1c20199c604b1a4c401c5e68602ebd3c402e8d28401c5e28602e8d1840ad480,0x1a080dbdd038bc080dbbd04f4c0941ba3e09210d4a09802ccc604f4c6c42fe5,0x102d9cc8f9d8102dbe482acd503a4e5cdc3d50687ffe3a10497e582f2d7018c,0x1c1b0a602b6c0c478fbc001c7a0c02f0fd7a0800d0d8a80800e0697c2a4bdd5,0x1c41ce5c40581b4c40c968604f5a3c404bab2e6049992846ce2c602ffe1840f,0x1dcd702a9c080dcd318a080dbb70581b0940c89f09214a4b09811acc604e0e6,0x18893d501a5e4f883ad01a7e884b2d7018da080ddcd018da080dd9d03ace080,0x1e08003b541019ca3c4bda545e4b7bda1018cabfc95a1018da4affcd508bca5,0x18cd2e61d848601e3828401e381c407eb80a60191e0c420bbc041a0c0271398,0x1c690941ee9b09803e396c401e3858403e1f4c401a48401e386c6028093c412,0x108e8e080dcd702a3c080dcd307c6a080dbdd03c68080dbb303c68080daf305,0x1af828466b1c403c8f18410c2b0a603a980843adbc00190b0c02d1381c0800b,0x13aecc604af86c46ef58204da84c401d4e78601b2c68604af838403af82e604,0x1bad3d356938893b502908080dcd755c080dbdd04da8094149ca09208efe098,0x1f2e297add502a6e9c3ad9102a6e7b0acc103a9cba0cc9107c5c5c2f3d50482,0x1438bc014a5c001b590c02f0feec08001d10feec08003b90feec080039f4302,0x102bae68601caa3c401bba38402aca28401c3f2c603edc1840bf090a6149c80,0x1b905a4f0940cbc909218a3809802baecc60385c6c47ad5c205a4f4c44ac786,0x1d3d5039490d8c3d502d193c993b501958080dcd9068b8080dcd701edc080db,0x1d0c02c01f5a2b6a5d5068b8fb5b5a1019587aebd9501f4e080a3d705c1858f,0x1a0a28403ddb3860289b28604a0a184108ae0a604a0a0842afbc004f5c0018e,0x106dcc604a0a6c402a8c58203d6c4c449f48403b9d78601f1c68604a0a38404,0x1ac8505cba2a89dd565cab1fd8107c6c5d0d3d504a0a09417cfe09201c7b098,0x165c7e4ecc107d8eacedc9547cdad]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![23363584,9142272,36569088,0,21839872,18284544,0,101580800,130023424],![36569088,18284544,43171840,27426816,36569088,36569088,18284544,105644032,130785280]⟩
private def d6 : Tree := packed [0x1f0c440dbc02086c0019480c02b0df6c08001d10df6c08001ea420df6c0800d,0x1dfc6c601c3f3c43be2c40188928410f2c602ced28601c3f1c405b0d0a601c3,0x180dbb704e8b0941ae0c09218c7b09804a3a6c442a5c20194958204a3a4c402,0x1e0a6ddd502f6c4bfd3d505bf87efe2d7018ab480c9f504b4c080dbbd018aa0,0x1c5c0801e2ec08018420d8a80800e06c580800a06c580800c0ea580800908fc,0x103be9484029ff6c6029ff3c4029ff2c404bfe1c4219c800fabc05790c02502,0x1bfe080dbad08ffc080dadb06dfc09425bdc09804bfe6c404bfe5c40181d4c4,0x1c001cef0c02d0dbf8080dda90dbf8080dcd704bfe080dbf504bfe080dbb704,0x1b182c401db838674928603aea18401edd0a603e290c40182ec8037e6c02bc5,0x11d82809210beb09832ecc603e296c40aa58203ceb4c4019db6c602b183c402,0x180c9b70387eae78d810387e3cd9cd506bf91c0a2d3039ca080dbf5059cc094,0x1b6c005e5c00183a0c02c07b1a0bfddd503b68cb5ac8503dcc2b6e3ad02baf4,0x10183a28403f3c604faf3860285e2c60493c18403d3e0a60493c0c4249c8027,0x11cc5a0920bbdf0980493c6c40188d5c265a58203a3e4c402a0b6860183a3c4,0x180a3b702c4efc393b50aa3a0cc9dd503dbe080dbf506a0c080dadb0591d094,0x1a604abc0c401ec800bcbc00486c00185c0018ce0c02609fdabda8c8501fc80,0x103a1d58204abc48405d4c78603a1d68604abc38404abc28404abc1840fbba0,0x10c06dce0cc9dd50ba98bc49c9108bdc4ced3d504abc094188de09204abc6c4,0x1dbf0c4209c8025cbc001f5c001c8c0c02b04ae80800f06c580800a06c58080,0x19fb6c47ed58204bec4c402e2d6c601dbf3c401dbf2c402e2d2c601dbf1c401,0x1a2d705c5a080dbbd03b7e080daab059fb0941d91f09214f1809801a08dc605,0x19b82a89dd502c08c8f9d8101a2808093f57f85d0d3d57fe580b2d70687a580,0x1d3c60289d28602aeb18402d5b0c41dec802cbbc001b0d0c02b0d8a80800e0a,0x1909801fdfcc602d5b6c403b3a58204d1e4c401fdf6c602d5b3c402aeb28424,0x1d2daa3058fa080dbdd04c1a080dbb704dce080daab04f680941baca09215bd,0x1c02f1381c0800b08b7828bbdd549a7a3ed9549a6b59cc5038ca5b9c3d54e92,0x101d7e2c407e38601cec28601d081c406b090a602bea0845c8006f5c00187d0,0x1941bcd909216a5909821bdc60584e6c46195820495c4c402bde6c601d7e384,0x104fbc9a0d2d711c080dcd70fc080dccd04b48080dbbd01dec080daf30584e0,0x192e283add501cadff5a101aac7858951eac0ad8102b9a5bda3d547c4aca3b5,0x11b8bc02cd5c001d590c02a0feec08001d10feec08003b90feec080039f4309,0x19859bcc604bea6c40595a4c408b7860595a6c608b3860594b2c672860bfc80,0x1e3b508a8cfaf93b501b8d2ecd3b508fcc8e4d2d70595a0941ca9b09219a0a0,0x1800f09e981c5bdd51feac4dd8130c4edecd511a0beac8b41a580d3d549a4db,0x1c3c605a3d28602d8c1840a9790a602d8c0c426bc8065c001bdb0c02c04ae80,0x180941ca0f092058b86c432a5c204c1f4c401e2d68602d8c3c402d8c2840683,0x1d747c9e0dd853c84c0ecc50bbfcbc6dc850192d480c9f503d2e080dbbd058b,0x1800e06e7a292fdd501fdcc949d81028983ebecd5038185bfe3d504e584e3c2,0x124d28407c4b38603f0d28603f7c18405ad90a603f7c08401a8f0c02c0d8a80,0x11dd8809202dbe09803f7c6c409c5c203feb4c402c2b6c601b593c40190c2c4,0x1a08093f570e080dbdd01aec080dbbd02e98080dbb70584e080dadb05ac8094,0x1079f82a89dd503b986bc8d9503b9878c8cc50bcfeba0cc857b8c82b3b502db,0x1c602bff38601ad82c604c5f1c40ccad0a604c5f0840886c013c5c076a0c02a,0x119a0b09201f0d09804c5f68402c8f5c403a9f4c403a9f3c403a9f28402cb93,0x19edcc501dfabcb8c8502b8808093f501c1e5d0d3d502b88080dadb04c5f094,0x1840dfdc0a603d990842fdbc0019fa0c02708b789e6fd851eacbdbd8108d586,0x103d996c403cc858203d994c402fd978601d6b68603d9938403d9928403d991,0x1d501bfb480c9f501bfb480c9d701bfa080dbdd04b8d09418d790920ad4b098,0x107f5e1edbdd505faaba0cc9103d685a193]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![23363584,0,43171840,0,18284544,18284544,0,101580800,130023424],![36569088,18284544,49774592,27426816,36569088,36569088,18284544,105644032,130785280]⟩
private def d7 : Tree := packed [0x14104ae80800a0ea5808001d10ab5808001f20ea5808003b90ea58080039f44,0x1048dd1840cb790a603b9c0c4228c804a9bc019e6c001c180c02e01aac08018,0x10f8ec09804d4f6c40185d5c404e0c4c40193b6c603c1c3c403c1c2841bc2c6,0x105a1c4ced3d501efecdac2d301ffe080dcd7378080daf704fc80941686e092,0x194c94ea080a3d702be8df193b501fce0cc9dd501ffebc3f5a103f3e8ddbcc1,0x1ede0c472dc803bcbc038f6c001e3e0c02c06c580800c04e086b4cd956ca080,0x102cec5c403e1c4c454f6c6038cc3c4038cc28479c3c602a8a2c601ede18401,0x1bcd2d706998080dbad03dbc080dadb0590e0941cc0d09211f2d09804c296c4,0x1f388d29d8503a9ead2bd81059d8491fcd501a9f2c483b504becc9aa2d76a88,0x1a603edd0c421abc017d6c008f5c00182c0c02706c580800a0584c0cc9dd501,0x10681e78602f3968603edd3c403edd2840681e38602f3928603c5b1840dd3b0,0x183c9d2fc9507c4e4ced3d503edd09415b6b09203edd6c402f3958203edd4c4,0x182840ee880a60497d08419ec80299bc00af6c0018480c02205fd80cc9dd50c,0x1d50497d094179fd09211bdb0980497d6c40392e5820497d4c40497d38403e6,0x106be80cc9dd50896e4ced3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![23363584,0,36569088,27426816,18284544,18284544,0,101580800,130023424],![36569088,18284544,49774592,54853632,36569088,36569088,18284544,105644032,130785280]⟩
private def d8 : Tree := packed [0x101d1149cc08001ee420df6c0800d04ae80800f0ab5808001f2410ea5808009,0x1048da3c4048da2840eb6f0a6038490c449abc052b6c00194d0c0240df6c080,0x18da09416e5e09204f2f098048da6c40395b582048da4c4058f978602a4c686,0x101d4a0c02414f9c08003b541088ea4b1a3d506b780a6ddd50a9ea8f7dc9104,0x18403fde38403fde28403f3a1840e98e0a603fde0c401bcdc8043b6c02dc5c0,0x1f5e4cbc3d503fde0941690a09210faa09803fde6c40386d58203f6d4c40794,0x1dbc07cb0c0220df6c08001d1149cc08001ee420df6c0800d0693a093fdd507,0x1f194c402c783c402aa93840bf9a2e603e1e28402f4f1841196b0a661c0c44c,0x1b54109e2a4b0d3d507d0e080dcd704f1909405f7e0921599b09804f196c404,0x1d2e602e9f2c401b4f2840f8e90a602bea0c433e6c0018bf0c02614f9c08003,0x19202bdf098049ee6c402d9a582049ee484069ad78602e0f686049ee38401cd,0x105c680c79dd50cb5a8f1bc9108aa84ced3d50181e080dcd7049ee09414dee0,0x10df6c08001d119e5c08001a9420df6c0800d0ab5808001f214cb808003a342,0x101c6b6860493d3840493d2840ed9d0a6029d90c439dbc015b6c0019bc0c025,0x193d0941789909209a790980493d6c4018685c20296e5820493d4c403c0c786,0x102a4e0c439cbc001b4f0c024078188ed8c9108a7a4bcc3d506b9f480d1d504,0x16bf5c2028eb5820497f48404fba786028ce6860497f38402bec2840feb90a6,0x1c5bdd509f6c8bbdc9107f0e580d3d50497f09417a1a09204e0a0980497f6c4,0x106b3c1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![10158080,18284544,36569088,0,18284544,0,0,101580800,130023424],![23363584,36569088,54853632,54853632,36569088,36569088,18284544,105644032,130785280]⟩
private def d9 : Tree := packed [0x109d8808001ea0f82808003b917de808003b50b92808001f213ee808001ee49,0x11c801331f2808001f90f82808001d10dc8808001f216a4808001ee]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![23363584,18284544,36569088,0,18284544,0,0,101580800,130023424],![36569088,36569088,49774592,27426816,27426816,36569088,18284544,105644032,130785280]⟩
private def d10 : Tree := packed [0x117a0808003a310fa8080039f0d8a808001d111f6808001ee0bd0808001ea53,0x1ee0ccc808001ea16e2808003a310bc8080039f12b4808001ee0c8e808001ea,0x101ee0d8a808001ea16a4808003a30ffe8080039f099a808001f212f2808001,0x113c48bc013c486c01415e6808003a30fc08080039f0a96808001f213b08080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![23363584,18284544,36569088,0,27426816,0,0,101580800,130023424],![36569088,27426816,45711360,27426816,36569088,36569088,18284544,105644032,130785280]⟩
private def d11 : Tree := packed [0x1840e9890a60485d0c401b4ec803ba6c001cf90c0230ea580800908dc80800e,0x1c09210f290980485d6c40485d4c447f3c403bde38447f2c403bde2840485d1,0x18001d680c02b14cb808003a34106a280cc9dd507f3c4ced3d50485d09416bb,0x1c403e9f3c403e9f28405dbe38602e9e28603e9f18410bce0a604c490c454fc,0x1dd9d328080dcdd36c080dbdd04d1f09416b8e09204c496c401d2f58204d1f4,0x17d8aa2fcc10bcd8a9f9c8507e3e58bf3d536ca8ec3b50199c080ddb567c080,0x1f380800a06c580800c0ea580800904de81c5bdd547caa2fd810199c3c0dcc3,0x1c0018db0c02b0fa1808001d112f2808001ee0bb1808001ea430fa180800d0a,0x1845b92c4019992860397b18402c9f0a60397b0840cfc8016cbc013c6c006b5,0x1e0941bd7909218d4b0984bfcc603e4d6c401aed58204b0c4c403d5b6c65b93,0x1c684ced3d502b2a080a3b704f8cec9a3b5019ac080daf704f8c080dadb04fd,0x110e6c018f5c001b5a0c0260bb1808001ea13cf808003b542099380cc9dd503,0x101d2d58204a8c4c401e7d38404a8c28404a8c1840febc0a604a8c0846fec80,0x102f083f3fcd50881e4ced3d504a8c09417fdc0920ce8c0983fccc604a8c6c4,0x1d112f2808001ee0bb1808001ea430fa180800d03f4c0a6ddd502f08ae78d81,0x194c384049591840f8a80a60495908430dc800c85c00189f0c0210fa1808001,0x1089284ced3d5049590941792809211b3a098049596c40390f582049594c404,0x18459fc800dd6c001a4c0c0260bb1808001ea13cf808003b54206baa0cc9dd5,0x18ac6039bd58274c4c40385a48414868602978384048de1840ebff0a6048de0,0x184bcc3d52884e4a2db1ec080dbf5048de09416e8d09211ef9098048de6c414,0x186049591840ecec0a6049590c430ac8076c0019b90c02606b7a08095d507fd,0x1e098049596c40395c582019494c403818484049593840495928461a38632e2,0x103a34106b7a0a6ddd501c2cab8ec85089e84ced3d5049590941791d0920fb2,0x101b2b0c0230fa1808001d1410fa180800d0af380800a06c580800c14cb8080,0x102c5c3c402c5c28408c1e386029ca28604e1f18409bba0a6039ed08412dc80,0x1b89c8504b8d480c9f504b8c080dadb04e1f0941abbf09204e1f6c402c5c4c4,0x103c4a0c4398c802b8bc001d1e0c02b13cf808003b54109c3e1adddd51183ca,0x157a58204d284c404adc3c4039bd3c60389938603b2d28604ca918411cbe0a6,0x1d9029be080dcd70fe080dbdd04d2809413d0b0920eacc604c3f6c401dbe5c2,0x1d9fdd5029be281bda50cc9cae78c8508ec84f6d3d51cc8f1e3d3029be080dd,0x102e0a3c405e4b38602e0c2860fe9c0a604a0b084379c8001b190c02202d6a0,0x1850880e580d3d504a0b09417d0a09201b0e09804a0b6c40380a58204a0b4c4,0x1860195a1c40e8da0a603e5908402ec807ab0c02a06c0c1c5bdd50bc8e9c3ac,0x18405a6a7860188968603e5938458c4c601f7b4860195a28406b6e38601d582,0x19fe080dbdd03e590941587a09205aaf09803e5968421e5c202ae958203e594,0x107caa0d3ddd50accc7fa8c9502a0ead3dc8505]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![23363584,27426816,36569088,0,27426816,0,0,101580800,130023424],![36569088,36569088,45711360,27426816,36569088,36569088,18284544,105644032,130785280]⟩
private def d12 : Tree := packed [0x1840dfeb0a6048280c401c18c8044b6c001d8b0c0240ea580800908dc80800e,0x19211858098048286c4048284c403e68601abb3c402d2f38403fea284048281,0x114cb808003a3410699e09c8dd507fba4cce3d507c080dabb0482809416a7a0,0x1ec93c6038ec386038d828604caa1840be180a604caa084579c8001dc80c02b,0x1caa6c401b0a5c201a6a58204caa4c45bb78601b5e68602b983c402b9828403,0x101b6e080ddb501b6e080dcdb02ebc080dabb04caa09415bcf09201ccf09804,0x1c0c02506c580800c0ea580800905c8e0e3fdd50df5a8f5ec8508f8e4ec83d5,0x1c411d3c407b383860182a28604d5818408b6a0a604d580840dfc8058d6c06c,0x193f504c3a080dbdb04d5809419f4d09206f6909802b3b6c404c3b58202b3b4,0x10d91d0a603dfa0843696c07bf0c0280ee688efcc8509aa80cc9dd504c3a080,0x1c404c7a78606d9a68603dfa3c402f9d48665d28402d0b38605c8e28665d184,0x107b8efedd3d50b8dc9a4e29503dfa09414e6d09203dfa6c403dcb58203dfa4,0x19c8001cae0c02214cb808003a34107bec0909dd50d86a4ac9503edebda8c91,0x1d09802a7a6c404cec58202a7a4c408f5938601bfc28608cad0a603b9e0842b,0x1c4bc8504ced480c9f5099d9480d1d504cec080dbdb04cec09419d0d09204c0,0x111eaa8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![23363584,18284544,36569088,27426816,18284544,0,0,101580800,130023424],![36569088,36569088,49774592,54853632,36569088,36569088,18284544,105644032,130785280]⟩
private def d13 : Tree := packed [0x18601b0f38607db82860cc790a678c0c402f5e0841babc00182d6c022e0c027,0x19415b9c09246e6c403a7b68401bcb4c402b1e48406fbc68603eea38403eea4,0x10283e5a4ec9502e1eae78c850db2c8c0e29507dcc080dbdd03eea0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![10158080,36569088,36569088,0,18284544,0,0,101580800,130023424],![36569088,73138176,54853632,73138176,36569088,36569088,18284544,105644032,130785280]⟩
private def d14 : Tree := packed [0x10d8a808001d111f6808001ee099a808001ea510d8a80800d11b88080029541,0x1a310bc8080039f12b4808001ee09d8808001ea19d6808003a310fa8080039f,0x101ea18da808003a30ffe8080039f12f2808001ee0a96808001ea1998808003,0x113c48bc013c486c014189c808003a30fc08080039f13b0808001ee0ad48080,0x180800e08dc80800c15e680800a1a9480800a099a808001ea15e6808003b542,0x1e0a60499908440bc8025f6c0018a80c0250bb1808001ea4113cf80800b08dc,0x1c401bdb5c201bdb582049994c403bab3c402e4a3860180a286049991840ee4,0x1a192edd505c8c79abc850884a5a383d50499909417a7e0920aefa098049996,0x19c807c96c0018ec0c02b0bb1808001ea0fa1808003b90fa18080039f4306a3,0x1e78602b6f3c402b6f28409f3d386039aa28604ad91840fb180a604ad908418,0x1b503c3c080dcdb04ad90940eb1b0920498c6c46795c26795820498c4c401e1,0x1e7a6e98c8512b1b883d907fca4dd83d519b292e3d329b480bbb503c3c080dd,0x18604d0b18407e3d0a604d0b0c442bc8060f6c0018bd0c02503a680b9bdd513,0x1f504d0b09419daf0920d8ff09802a5e6c404b2958202a5e4c40cd3c4058ca3,0x1c02404d5a2add3db09a0e1839dd509cae79abc85019bca80d285048f9480c9,0x1c402d2b2840394e2c607b4d28602d2b18408faf0a602d2b0c401aad6c065a0,0x1d29502a88080dbdd03e6b094158e909202d2b6c402d2b4c40ac9b68602d2b3,0x1e5d6c00185f0c0220d8a808002954102dab18cc3d502cab1f6c3d51592e798,0x185b4c40285b3c404d2c2c603bbe28604c9b18406f680a604c9b0c418fc8001,0x1048ae08093f5058883efb3db15a4e8ccd28504c9b09419b490920285b6c402,0x1d286059be1842be0a601d086059be08402caf6c023d0c02308dc8080029541,0x1019af0b3f9fb099ce080dbfb059be0941cfe80920184c201d48643c386098d,0x101a2e3b6dd9505a7e482cb1cb78798d285]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![18284544,0,36569088,0,10158080,0,18284544,101580800,130023424],![36569088,54853632,54853632,36569088,23363584,36569088,36569088,105644032,130785280]⟩
private def d15 : Tree := packed [0x117de808003a30f828080039f0b92808001d113ee808001ee0b92808001ea4a,0x11331f2808001f90f828080019d09d8808001f216a4808001ee0dc8808001ea,0x11bc0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![18284544,0,36569088,0,23363584,0,18284544,101580800,130023424],![27426816,27426816,49774592,18284544,36569088,36569088,36569088,105644032,130785280]⟩
private def d16 : Tree := packed [0x110fa808003b917a0808003b50d8a8080019d0bd0808001f211f6808001ee56,0x1ea10bc808003b916e2808003b510fa808001d10c8e808001f212b4808001ee,0x103b916a4808003b510bc808001d10ccc808001f212f2808001ee099a808001,0x18003b50ffe808001d10d8a808001f213b0808001ee0a96808001ea0ffe8080,0x113c48c8013c486c0140fc0808003b915e680]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![27426816,0,36569088,0,23363584,0,18284544,101580800,130023424],![36569088,27426816,45711360,18284544,36569088,18284544,27426816,105644032,130785280]⟩
private def d17 : Tree := packed [0x101a4a0c469cbc044a6c001b5d0c02c01aac080144104ae80800e0ea580800d,0x101b3d4c41187c602f5e6c601b3d3c401c6f2c40390f2c601a4a1c404c0b0a6,0x1cf06838080daf704b5909418c3c09216f2809804b596c40380cac603efe5c2,0x122828bbd952288e4fcd101b3c4cbc3d506f7b0b1e3d52c8df3938d1ee3ceea,0x102b3e1c402b3e0c401d48bc062f6c001f8a0c02d06c580800a089f80a6ddd5,0x1e9a5c4038fc4c40287e7c601e7c6c602bde3c402bde2c401cbe3c601e0c2c6,0x1c48080daf704e7c080dadb04f1c0941b92f0920a8a80980497b6c45deac604,0x19105d3c8f9cd8109e385cfacd513f0d892d701a3e080dbb704fbc080dbad03,0x1a601def0843fabc024f6c00199b0c02a06c580800e0397c3e9fd957885d38d,0x1c20283d4c402cda6c601b5c3c432b2c40183928402a3f28601def1c404fce0,0x1db9b059ac080daf704d1809419de909218fcf0980482e6c401d58ac603c795,0x113cf80800b09a280cc9dd5019ba993b3b502c993d397078eb0a1c3d5538080,0x10889f0a62fe0c401edf084068bc030f0c0280bb1808001f20ec4808001ea42,0x185e6029dd58401a3c4c40397e48479d38204bba2c479d28618c1c402859184,0x1bba080dbd704bba080dbad01f3a080daf705b4f0941e89b0980397a6c411fc,0x101c4b0c02b0bb1808001f20fa18080039f420ae9e080ddb501f3a080dbdd04,0x1c402dc828401d3e3860393b28602dc818409fd90a602dc80840b9c804afbc0,0x1e0940eebb09212cf809804f5e6c407c7e5e613a5c404f5e4c40299e6c63c93,0x10597e4c9d3d519aeabf3d504b3c6cc83b504b3cce2d2d704bfe080ddb504f5,0x11c4106c580800a04ae80800c14cb808003b541049480a2add503a7cbbdac85,0x1c404bbf284019ee3c605c0e2c61780c4619c801e8bc001f0e0c02e01c9c080,0x19418e5f09210e0c09804e9c6c401e79ac603b785c403cea4c411a7c6019fd3,0x1e080ddc90289e080ddb50288e080dbdd03e48080daf705c18080dacf05c090,0x19b88bbdcc50289e3bbdcc302a5ea9f9cc102d3ca9bd3b504c8ef80a3a50289,0x1c443ec805b90c02704ae80800e029780800c06ed8580cd9502aca6ddecd502,0x101a1b5c402d2a4c403bef6c60281c3c40281c4c6029dc2c601a1b1c402d2a0,0x180db9b06fde080daf704838080daab06919094228a909805c0c6c4029dcac6,0x181c0800b0ca2a080dda50ca2a080dccb09dfc080dbdd01a1c080dbb901a1c0,0x19b9284028db2c602a291c4079184089dd0a602a990c42fcc800196d0c02f13,0x116c9b09215ce809804b6c6c401c2fac635f58203b7c4c40e86c602ebe3c402,0x1c080ddb502f5a080dccb06b7a080dbdd049ae080dae71c8080dabb05c4e094,0x19502eaa1f4c902eaded4c303e2ead9acc1029cc9deb3b501928080a3d702f9,0x123bc803ee0c0250feec08003b90feec080039f4204aca1bf9dd503e48587bd,0x10286b5c40395b4c421c382059bf284018f82c60286b1c407eef0a60286b0c4,0x180dbcd029e8080dba7048ce080daf7059bf0941cfe9098048ce6c410dda5e6,0x161ec8017f6c001aa80c02a0fa180800906ede080ddb503ca8080dda506aae0,0x10197e68643e3c402d693840399f2840197e2860399f1840bf590a60399f0c4,0x180daf704bef09418f9e09210ba809804bef6c40197eac602a7d5c20399f4c4,0x181adddd501f8e8d9dd8101f8e6c9ecd504e5e4f6d3d502f9b1c0a3d502ca80,0x1b2860283d18407f0b0a60283d08421ec800198b0c02d13cf808003a34105ee,0x157bac6018e958204b1d4c427e78601e4d6c66df68601dbf3c401f9e28402f0,0x1c080dc9b0184e080daf73be080dacf04f4809419c4809214cfa09804f486c4,0x19dd50499c5c8c3d504a0ade4d2d74fcac2ecc104dc8a80a3b54fc080ddb54f,0x1c0c40196fc8005bbc039c6c001c7c0c02b0fa180800906c580800a0883829e,0x18ad58203f9e4c45d968602d1938402d192c472d2c602bbc1c4099680a602bb,0x180dbdd2b8080dbad01e5a080daf704ecb0941af6e09212fe909803aea6c401,0x1e0cc9dd503d0a491fd9503d0aad38cc101aee080a3d702d1ac98e3b504b6e0,0x101e0d1c40cf18402cbc0c41dfc8005bbc0019890c02c13cf808003a3410688,0x104be96c40197eac60ea5c203c3b4c401d8e68602e5b38402e5b28401f2d2c6,0x1db01bca080dbb305cae080dbad03e08080daf705b3b0941e81a09216aba098,0x18cddd501d1e58ddd950288e5c2f3d52ed480c9d701d1ead3dcc1059ca5e4ea,0x105d3a38602d0a28603f8a1840ed4b0a603f8a0841d8c80018ef0c02608cc82,0x128c09803f8a6c401e8c5c203f8a4c405d3a78602d0a68603f8a384038bd284,0x10ba6c9a6cc9507abc5b0e3d505f481eaadd503f8a09415f1c092]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![27426816,0,36569088,0,23363584,18284544,18284544,101580800,130023424],![36569088,27426816,45711360,9142272,29966336,29966336,27426816,105644032,130785280]⟩
private def d18 : Tree := packed [0x1c622eca1c422eca0c401d9ac800fe7ebc006ee96c013a390c02f06c580800a,0x10ec09ac62fab95c423dcc4c410cfb7c625dae6c60fe893c40fe892c40d98b2,0x1e080daf745d8c080dadb32d4b09401fff9a092588ab09831e496c40fb695e6,0x18dc49fdcd5219ee6cdccd12993c8b0bcc127e8e4ced3b51fd0a18e83ad1def,0x1ea4e0cdbc0800d029780800c06d2a0cc9dd54ab2a6b4cd950b8dcac4dd810b,0x101ea14f9c08003a310cbc080039f0cdbc08001d112a4c08001ee0df6c08001,0x18001ea148d808003a30fdf8080039f32a0c08001f91391808001ee0ee38080,0x1ea4113cf80800b1bc01330c7c08001f90ccc808001f213fdc08001ee0fcfc0,0x192b28603f2e1c40ebbb0a603d990840bdbc00b96c00196a0c02c0ec4808001,0x19204bae68467d5e602cac5c204bae4c424b68823e6c603f2e3c405fcf38604,0x1cae6e2d733a080dcd771c080dbbd1ee080dbb71ee080daf704ca90941783a0,0x10fa18080039f4106bde0cc9dd56fa999e5a10cb68bc49c8507ebc4ced3d571,0x18604add28603c481840da5c0a603c480841f8c8006abc00dc6c0019d80c02b,0x1f1e09204bdc6c47cbac60397e5c203c484c41bf6884c868603c483c405f4d3,0x1bcc10be9abc49c8505ece4ced3d502d18eb6c3d501f38080daf704bdc09418,0x1a4c08001ee0df6c08001ea4e0cdbc0800d06ecc0cc9dd561e79bdd8561e8b0,0x11391808001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc08001d112,0x1f213fdc08001ee0fcfc08001ea148d808003a30fdf8080039f32a0c08001f9,0x101a3e0c02b0ec4808001ea4113cf80800b1bc01330c7c08001f90ccc808001,0x194c4198686049db3c403d6a28419828603d6a1840fda80a602f9f08449abc0,0x1a080dbb704d5909412e8e09213d28098198cc666c4049ce68401df85c204d5,0x1018489a2ecc107e2a4cbc3d5018af087a3d501848080dd9d02c78080dcd76f,0x18060bbc029b6c001ab80c0260fa18080039f4103fba0b4e5d502c78ba5a5a1,0x1c404ebc78603a0d68604a2a3c404a2a28404a2a1841088d0a604a2a084139c,0x1bc9108b9a4cbc3d504a2a09417db809204a2a6c401eca5c201b4c58204a2a4,0x106cce0a2fdd509d78dba]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![27426816,0,36569088,9142272,23363584,18284544,18284544,101580800,130023424],![36569088,27426816,45711360,18284544,29966336,29966336,27426816,105644032,130785280]⟩
private def d19 : Tree := packed [0x18001d112a4c08001ee0df6c08001ea4f0cdbc0800d06c580800c06c580800a,0x1c08001f91391808001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc0,0x1f213fdc08001ee1f8080140fcfc08001ea148d808003a30fdf8080039f32a0,0x101ab80c02d0ec4808001ea4113cf80800b1bc01330c7c08001f90ccc808001,0x186c603f1b3c4038ab2c422f2c603d781c40dd1840eb6a0a602aab0c446fbc0,0x1b701b4c080dadb059cb09410baa09215adb09822fcc604cbc6c4059cb4c47d,0x1ced3d51bb08ee3d501b4cfbcf3b501ce8080dd9d04c2c080dcd701a1c080db,0x18080039f4102a1c0cc9dd504c2ccf185a11be696cd9501e9e8cdecc107fc84,0x1e28602b5e184098e80a602b5e0c408fc800180abc02fa6c001cea0c02d0fa1,0x1b6c401979ac653c5c203f1b4c405a5e786049bd68602b5e3c403f1b28402bf,0x1c9d3d502f7ce88a3b502888080daf702f7c080dacf04f5b0941ba8e09204f5,0x1a4e0a2add5039ae68ebd954ee6c3ccd102cca8a8acc109fcecafdc9105ed84,0x110cbc080039f0cdbc08001d112a4c08001ee0df6c08001ea4e0cdbc0800d05,0x1a30fdf8080039f32a0c08001f91391808001ee0ee3808001ea14f9c08003a3,0x1c01330c7c08001f90ccc808001f213fdc08001ee0fcfc08001ea148d808003,0x187a0a6048790c42bdbc010f6c0019780c02a12f2808001ee410fa18080091b,0x185c4048794c405e1a78601c7b6c601b6b686048793c404879284048791840f,0x184ced3d5018ceec9a3d566e080daf704bac09418e1b09204bac6c41beac645,0x1808003a34101baa0cc9dd5069f87fded91069f86e6ccd105a3ebc49c9105a4,0x1c407eac2e604a7c28404a7c18411f180a601b0e08461cbc0019ac0c02a13cf,0x108aac09214c1d09831f6c404ae96840f95c404ef94c438c7860f968604e083,0x1099784ced3d5298ee6d3d5718080dd9d06dec080dcd71ea080dbb704ef9094,0x18001ee0df6c08001ea4e0cdbc0800d06c580800c0286abaff5a17185aeecd1,0x1808001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc08001d112a4c0,0x1fdc08001ee0fcfc08001ea148d808003a30fdf8080039f32a0c08001f91391,0x1ecc0a602dd808410c6c00181a0c02c1bc01330c7c08001f90ccc808001f213,0x1878601a0a6c60285e68602dd83c402dd828402f9b38602eef28602dd818409,0x103e2e080daf704ceb09419d090920b83909804ceb6c456a58202dd84c403d2,0x19503a0e491fcd502d1e9e1ac9501b1acb5ac9104cdb0b1e3d503ffc988d395,0x1860499d1840edea0a6038ca0c432a6c05780c02c05fc80cc9dd501b9869afd,0x1c20392f4c405cee78603a1c68603d9f3c43fe3840499d28406b2b3860389b2,0x1e5029ae080ddc9029ae080dcd70499d0941199a0921fbc860499d684029495,0x19feda5028dc4d49d950ce4e8ed8c9553cbc6dc9108b3a4bcc3d50287c080dd,0x113a6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![27426816,0,36569088,0,29966336,18284544,18284544,101580800,130023424],![36569088,13713408,43171840,9142272,36569088,36569088,27426816,105644032,130785280]⟩
private def d20 : Tree := packed [0x1c401cfbc800fdbc06d96c001d6e0c02e0af380800f0fa1808009029780800c,0x10186cac6059ca5c402b594c404ffb38402ce92c4019092c602b8b1c402cea0,0x1059ca080dae7059cc080dadb059ca0941be0809208bd909804acc6059ca6c4,0x184b9acd5018285aabcc539e4f6a4c332a080dcf52bc080dccd059ca080dbad,0x165f6c001f0d0c02e0d8a80800e07c0defdb532a7d1bd8509feeaa4ed81089f,0x1c601a8e6c64dd3c40382e2c401abe3c601b7c2c60382e1c44dd0c401e1dc80,0x1f0941e9a809208b7c09804d8b6c425aac605b7f5c401bfc4c402a2e4847ee7,0x1eaa080dbb901bf8080dbb703aba080daf704eaa080dacf019ba080daab05b7,0x1d1410feec0800d01fdc5d8dd955a86c7fd850898a996fd810aefe686acd504,0x1bbb2c602d2e1c402d2e0c401a8bc8007fbc04fc6c001ceb0c02a0feec08001,0x1a09805a5f68401b6fa8605a5f58402d7a48401a4f6c602d7a3c402d7a2c401,0x1c0b6f2db098db3f2d705aec080dbad05abc080daf705ad90941dde8092089a,0x101d5c0c02a1381c08003b5410adaa992cd8109e5a5a2acd574e695acc505a5,0x18605b6d58403b794840195d686039be384039be2c40593f2c65c9c8019a6c0,0x106b7c080dbad05b6d0941e92e09206ffd098209c8605b6d68468a59c018dda,0x19d8106bf85f2acd504aea8ed8cc10586efe6a2d705e6ade292d736e080dbbd,0x1802ebbc001de90c02f0d8a80800e13cf808003a34104aea7878d8506bf898e,0x1e5c404b2b4c436d6c672f3c402f9b284019783c604b1b2c661c23780c439dc,0x1dd0288e080dae705f4a080dacf05b6f0941db2e09216e7f09804b5d6c401a6,0x11ec8d5acc106898ec883b502dbeeefa3b56da4d692d321e080ddc943e080db,0x1c0800d07bae1cbddd52380e885b502eea6d0dd9502cfe688ecc509c1f1ecc3,0x1c401bda08423bc801babc019d6c007c5c00185b0c02c0feec08001d1410fee,0x1c684358ac601c0d58203bca4c401bda6c601f5e3c43eb2c402b4928601bda1,0x1dae702fac080dadb7ce080dacf05b280941df980921bd2a09802b5e6c401bb,0x18003b5410ae481c5bdd50381a080a3d727ce83f3b506d18080dbbd03ebc080,0x1c21892c4048692c60df2861891c460d0a60ee08221ec8001c1b0c02e1381c0,0x1d4a080dbbd05c9c0941cfe90921af6d09804c1868404ac9484049486c611e3,0x1b4c916a4f6d3d501a7f086d3d520add1a3b502fe90bf82d705d3ede1c2d705,0x1d55bc1d8edb55db0d5a4d502abf29c83b50190c0d9fdd55da980bd815bc382,0x1f0c4558c80258bc024d6c001c5f0c02c0af380800f0fa180800908c4c2a89d,0x1a484019e97c60284d6c602ac838402ac82c467f2c60380f1c408dcb0a60380,0x1a9e080dadb05a0a0941d96e09206c3e09805a0a6c404afc5c401d5c4c40293,0x10884aa9cdd8104beece2e2d70ac0c5c9dcd501e1d1c0a3d502f9c080dbbd01,0x1c403eed0a6018580c45fbc802bc6c001afb0c02d0d8a80800e02bca98bdd91,0x1840493b4c40492b78602fff6860185838402e392847dd3c601d6c2c602e391,0x180daf703bcc080dacf059090941cbd809208b9b09851ec8603dff6c404b2c5,0x1a68bfd850aa0a6c9ecd501bbb0ea83d503bcc080dbb902e0c080dbb701f9c0,0x1c406e5b0a601e9d0c41e8c800586c004f5c001cef0c02d08a4e7eabd9101fb,0x1c401b5958404eed48459d78603a2a68601e9d38401e9d2840184b2c601e9d1,0x1d5098fa8efccc1718080daf705a790941dbd809204ce909804f6868403f285,0x1c8c7cd910be7be8d8562a080a3b705a7eee9e3b505a7ebb2b2d701bfa583dc,0x1c407bc801ebbc001b280c02e0feec0800d0d8a80800e13cf808003a3410ac2,0x1b78602a6e6860389d3c40389c28404bbb3c604d7a2c65981c402ced0a64390,0x1e18080dbad04da909419a6f0920aa8809803f8b68404da95c403fc84c404bb,0x1d7098e86a8dcd501e4f18e93b50693c3d3a101dcb18de2d704e7edc7a2d704,0x1c8b0c0291381c08003b54122c6b9a5a108f6e6a8dd951ba2f3858926a098ac,0x1b4c403b1b38404cef28402f1c2c64ef18402bca0a64ef0c455ec80119bc001,0x180daf702bb8080dacf04f6a0941badc09219a0a09803c0b6c401d4b58203c0,0x1d51dec87a3b5038cf1b8b2d7138ab192d74ee080dbdd05c58080dbad02e280,0x1efd08432fbc003a6c001b3b0c02b0feec08001d1410feec0800d09ecc1c5bd,0x1e68402d9b58402e494c401aeb48402e7f7c6059ec6c601b8928602efd1c402,0x1b7a080daf705dfa080dadb05ae90941de3e09211a1f0981ccc8630c6c403da,0x1d505cfe7e49d9505cfe6ccfcd127858bf3d505c3928393b502e292b3e3b502,0x108c6c0a603c7a0842f9c8040ebc001d4b0c02a1381c08003b5410582c1c5bd,0x16ddc860484c68401efe58404e4b48402e196860290f3840290f28403c7a1c4,0x1c3b57acaffa2d702fdc080dbbd02ece080dadb058680941c84e09209f6e098,0x102f181c5bdd506aaa8f3ad9106aaa89cbcc103bbc58bf3d502a9b1b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![27426816,13713408,36569088,0,29966336,18284544,18284544,101580800,130023424],![36569088,27426816,43171840,9142272,36569088,36569088,27426816,105644032,130785280]⟩
private def d21 : Tree := packed [0x13f8c8003d6c001dae0c02c0d8a80800e0af380800f0fa1808009029780800c,0x1a3f6c601e0b68601bee3c401d0d284039692c601bee18405c5f0a601bee0c4,0x18123e080dbcd0595f0941cdd909210f5e0980595f6c401ebb5c404d4f4c401,0x1c4dcd5018484f6d3d506acac99c3b501c5ad98c2d705e98b85b2d762caa7ad,0x1d0c447dc800bbbc003a5c001cfa0c02b05ada1adddd503fbc9de9d8104de85,0x104d2b58403e5a48427860399b38404b382843cd2c603a8d1c406fad0a603a8,0x1b4d2cb01d78080dbbd0294e080dbad059ec0941d8d809207b6b098059ec684,0x149e1fd910a99c9e1fd810a9a8580ccd50198a4cdb3d503ebecc0b2d702f2c3,0x1f2c403cbf2844fd286038eb1840ba790a6038ed0842fec801a96c07380c02c,0x1c3c0920494c09804aad6c44da5c402bdf58403dea48476d3c402e7c38401a4,0x183d5019fb480bb9702a5a080dbcd01b2c080dbad02b88080daf704faa0941b,0x1a8c0c02c13cf808003a34109eea9d99d8113b3bdb2d309eea7a39cc519e4ec,0x1e9c38403e9c28405f7d3860387d28603e9c1840eecf0a603e9c0842ebc8001,0x1a080dbdd04c7909419a7a09204b4f6c417aac601d1a5c4039ad4c46fa48403,0x1d53388ed8d810386a6c5bcd504eac6d1fcc540eba093b50196f0a0b2d701bb,0x196a0c02a0fa180800907be87a7cd8504b1cbbdfc85049ca58a83d51481c5bd,0x1b2e38404b2e28404d0a38601edc28604b2e18410adf0a604b2e084219c8001,0x19418f9809203f6f09809bcc604bee6c401a0d5c402958403e1d4c451948404,0x1069fe4e6b3d507bde7999d8501e2ebc49c85188080dbdd188080daf704bee0,0x192c0a603c1b08417cc800ccbc001a480c02e13cf808003a34107bde6a6ecd5,0x1c7c605ddc78603dcf68603b483c403b1a2840693838603cfb28603b1a1840d,0x180ddc901e0e080dbdd42c080dbbd04c2f0941397c09204c2f68403d594c435,0x185f5bcd50291e2af8cd30bcfead2bc950493c4ced3d5028390f9e2d70291e0,0x17fe0cc9dd50291e0b39da502e885a9ed9502e8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![27426816,0,36569088,9142272,29966336,18284544,18284544,101580800,130023424],![36569088,27426816,43171840,18284544,36569088,36569088,27426816,105644032,130785280]⟩
private def d22 : Tree := packed [0x1c001b5d0c02c0d8a80800e0af380800f0fa180800906c580800c06c580800a,0x102b6c68602c4838402c482c479e2c602c481c402c480c4018a8c807bc05396,0x190a0920ed3a098048eb6c403c085c401ade4c40290848401b2c7c6028dc786,0x1dcd501f3c080dbb705888080dbad0394e080daf705888080dadb058880941c,0x1c404cc8001abc013a5c00190e0c02c039081adddd5078088b7ad91078084ea,0x18442c7c60484a786029fa6c60396838403add2c4039681c40be6f0a6039680,0x180dbbd2fa080dacf04c6f09419a5f09205bfc0980499d6c402ceb5c403cfc4,0x191098de6fb9cd173a08093f502fdcfc7c3d569d192c3b501d88bb7c2d709c0,0x1a18404cd80a6019ea0c411dc801786c0018980c02e0d8a80800e098de8d9dd,0x1c402c5a48402aaa7c602d6f7860492968602c5a3c402c5a28403bc82c6019e,0x1dbad0583a080daf7058780941c8a9092088ca098058786c4029c8a86039d95,0x1e4eec3d502ce8db282d75b859cdd9509a7a7efbd9103a3e080dbdd02ce8080,0x1f391840a8e80a603dcb0c407d5c00181b0c02c09a7a6afccd55b88a4ccd12f,0x1d58403e6d4840288b7c60385a786038ad6c602dbe38402dbe2c401e9a1c401,0x1a080daf70281a080dadb04bf909418fbb092049df0987afd8604b586c4038a,0x19108a5c6d89cd102e984f6d3d501bdadfac3b51791dee3b541c080dbbd01b1,0x197e084058c8014dbc00186b0c02d0d8a80800e13cf808003a3410a9ba7eabd,0x1e58203de84c401a2f68602b8c38402b3c28401a3b2860297e1c408bea0a602,0x1c104fc8080dbdd02cb8080dbb70585c0941c82809215ab809803dff6c401d9,0x141d0fdb3a50390d0dd82d70891e288fdd54de7a1ad9518a8d48d916688d48c,0x1c0a601d3f0841babc001c1e0c030019388cd9d81019387adecd130f0b193d5,0x184048ca786029cb686029483c40196b3840393d28401e8a28601d3f18406ab,0x180daf7068080dadb058c80941ab9a09209e7809804bda6c40497b58403e994,0x1038cead792d709c2e8b0bd917dd2e5e3b52dc080dcd901e9c080dbdd02c5e0,0x1a9b5a1078fe5c4dcd552c5c4dcd15e9296b4d101aaa7f08cc103b381e9f3ad,0x1a602d1f0c40dfc801e9bc00ea6c001d0c0c02a0af380800f0fa180800955c9,0x1038ca5c403d2c4840888e78603d6c68603d2c38403d2c2c402cea18408ecd0,0x1fd9157a080a3d702f0d18ea3d502c48490a3a904f090941b8b909204a386c4,0x18fa0c02b098387c5cd9109e0a4f6ccd506b1abc99c9103e5acffc2d75da788,0x1eaf78602d9d6c62ef6860394e3840394e2c403a081840be1f0a60394e0c401,0x180daf704c7f09419abf09204b1d098238dc604c7f6c40388c5c403b3848404,0x102feefc7c3d502dfc9bad39101d4aea592d726a080dbbd16c080dbb90192a0,0x1c001abe0c02c13cf808003a34108afc6fb9d91029dc5d9fcd506f2a7eabcd1,0x19de68603c3938403c3928443f28603c391840dd7e0a603c3908405dc8032ab,0x1cda09419c9f09206dcb09804bae68401cc95c460a58404ad94c40483a78602,0x1d77eaa9b92d706ad87828cd501d9e7828cd1049ce5bda3d501d48080dbbd04,0x188a1840f8fd0a6048e9084018fc0c02d0886c6fddd912ab1c9f2d76c8bf7f2,0x1e5c2049cd4c406f9e78602ef868603a7d38403f5c284068de38602f4c28604,0x1ddc901d88080ddb52ba080dbdd02c080daf7049df09412eab092048fb68407,0x176c6a9d4d309ec89d7fc9506edc4ddd3d5128b8983b516f0cde3a501b2c080,0x103e1e4b3dd9503e1e695acd561c2b98cd3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![27426816,0,36569088,0,23363584,0,27426816,101580800,130023424],![36569088,27426816,45711360,18284544,29966336,18284544,36569088,105644032,130785280]⟩
private def d23 : Tree := packed [0x1a3f0a677d0c401f9fbc04ca6c02ef48002a2e0c02e06c580800a04ae80800c,0x1028397c601e396c602bdf3c4028ca2c402a1a3c603b5b2c60f91c468c18403,0x1d705a2e080dadf04dde0941aa5909209c4c09803d0d6c404dde5c404d894c4,0x1a69afcd53ca7fdecc504f98ad2bcc104b4ca8093b5038ccf80a3a50f8ef5e2,0x10bb1808001f212f2808001ee430fa1808009029780800c09bbc491fd950486,0x10e9990a604dae08412dc8038cbc00de6c029848001b490c02e0fa18080019d,0x1dae6c402dac64cd5c204ca94c44e96c60292d3c403e992c44f938603fef184,0x1db03f48080ddb5019ea080dccd2da080dba704f1b09410a5c09215a1b09804,0x1bcb5d5019ea3c6ad9503f48cd384c3089ec4ced3d57b87adc3b501c9c7e6c2,0x18433fbc00cd6c005d48001a0c0c0300bb1808001f213cf808003a34202ddc1,0x1c60382a6c601bec3c401c2c2c41df3860382a28601c2c1c406b7e0a601e0c0,0x1cb25c080dbd704f5c09419ecd0921695909804e2e6844c95c204f5c4c41df7,0x1a4ced3d506aa89d093b50283e4ced2d7048190b1e2d743e080ddb5088080dc,0x1ee430fa18080090291e0cc9dd505cee1d5b5d56ee4818d956eeae3acc102fd,0x129cc80109bc01586c001a290c0310fa18080019d0bb1808001f212f2808001,0x1b6c602b6e6865c83c45c828402b386049792865eb1c402d5d0a65ea0c41084,0x104f4d0941b97a0921992c09804f4d6844ebac67985c204a794c404f78601e0,0x1c8f693b51584cbc2d706fcaee992d7019bb480c8f704e080ddb504e080dd99,0x1b1808001f213cf808003a3420994e0a6ddd504e6c5bcd502c6c4cbc3d50791,0x1e0f38603b9928603eca1c40e8ed0a603eca084059bc00cd6c0018ec0c02f0b,0x18bc68402d9e5c2049da4c403f8e786029e96c603cbc3c431d2c40399f28405,0x183b53ecfde82d741c080ddb541c080dc9b23c080dbd7049da0941688e09204,0x141cae78cc107afeae78c9504928bda8c8507a784ced3d502afde83d56289cd,0x18001f20ec4808001ea4213cf80800b06c580800c06c580800a06a1c0a6ddd5,0x103c6f2c62dd1c401a590a62dd0c4209bc020a6c012c480018ca0c02d0bb180,0x1dfc09803f4c68401cdf5c203f4c4c405bef78603f1b68603b7b3c403b7b284,0x1c080a2f704a1b0b1e2d702f38080dbd70693c080dbad05ae80941de3909209,0x19f440ad1e0cc9dd50afdecb5ac9106c08093f52cc4ced3d57aa7d1e3b502ec,0x1c02df48001eff0c02d01aac0801c0fa18080019d0bb1808001f20fa1808003,0x1a9d3c4049ea28405e3c65ef1c403c591840dcae0a603d9e0c401cdbbc03dd6,0x180dadf04db909419f6d0920689e09804db96c402aa95c404a9d4c405e78604,0x1ccd504e284ced3d5019ff2cbd3a162e080a2f731c4ced2d70bc080dd996e80,0x1808001f212f2808001ee430fa18080090bd3d5a5850892c8b0bd81089ea6b4,0x10bbbf0a60395c0c401808bc02da6c001b48001d1e0c02c0fa18080019d0bb1,0x10297c5c4049bf4c406f8d78602f2d6860490b3c403f4e2847492860395c184,0x1f2e76b8080dbb701a28080dbad01a28080dadf04c5e09419a090920490b6c4,0x187a5d0cd9107b1c5edacd555e8c6fcd105ea8bbdac9104dce4b0d3d553e6eb,0x1ff80a645c0c4588bc041d6c001ba90c02c0bb1808001f213cf808003a34208,0x1cb94c404b787c601f8d7860498a6c603cb93c403cb928403c0e28645c18401,0x1d7068ba080dbad058fc0941cb9c09206c2b0980486a6c43b9ac601ede58203,0x195d50cdfabda8c910281a4b0d3d50388e080a2f703f8efc7c2d70292c080db,0x18626cb91840187b2b0a626cb90845ce6c00ad0e0c02b06c580800c09e6e080,0x126cb94c435c887860a86b6c611ac968626cb93c426cb92843894c3861c92c2,0x184ced3d501eab0b1e3d527ab909401dac4e0920cb7a09827ab96841b84b5c2,0x138aba0a3cdd5059985e3ad851ac08093f501c0919ed2d770a989e1ac954aaf,0x18404b5d2841f928604b4e1840fbdc0a604b4e08406bbc00896c00186b0c02b,0x104b9e09418dd909201ccc09804b9e6c404b5d4c4059fb78602c1b68604b5d3,0x1cbc49c91078ba4ced3d505c2a68ded910a909c82d7088080dbdd028080dbad,0x101e080cc9dd501fba6d2ccd503c7888dbc9504fc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![27426816,0,36569088,0,29966336,0,27426816,101580800,130023424],![36569088,27426816,45711360,18284544,36569088,18284544,36569088,105644032,130785280]⟩
private def d24 : Tree := packed [0x1801c0fa18080019d420fa180800906c580800a04ae80800c14cb808003b541,0x1c4058a82c401afe3c605dba1c46de0c401bddc8020c6c001fb80c02f01c9c0,0x1e48092188fb09805ead6c44eeac605acc5c4059494c40195a7c671b6c659a3,0x1f6d2d70199f1cdc2d708e1c080ddb52be080dd8d0a948080dba905f1909407,0x159e7b98cd508d08fdf94c90189a4f6d3d514acead3b101cec4f592db08ed84,0x1d0c420fc802a8bc001c7d0c02b13cf808003a3411aa6fdada1029983bdcd95,0x1f6841285c204d794c403d7a6c66cd3c46cd2c403d7a2c66cd1c403a5e0a66c,0x1219480c9f508f4c1c5bdd506bde080dadf059ad0941cf7d09217c4c09804c3,0x1ad95018dcabdecc101c4859fa3d504fda8fef3b502d88a8cd3b570f290b2d7,0x1cc8024a6c001d4c0c02a04ae80800e0fa18080019d410fa1808009018dc584,0x1b4c405d68601e7a3c402c9938404b0b28404b6818410a5a0a604b680c401a5,0x116e080dbdd0ba080db9b04c1a0941987a0920a8cf09804bbe6c427d5c204b0,0x1adddd504d587eabd8104d587b98cd50ba08093f506d4c4f6d3d516e080a2f7,0x1c286028ad18407f7c0a602aed0c439bc8002f6c007948001aec0c02e02dbe1,0x19804d496c40180e58202afe4c402a4b48402c3a68601b1a38401ecf2c402a5,0x1f7a2db5cb192e2d701bfa080ddb503eee080dadf04fec09417c7f09217e2a0,0x1a0a3bae5d501bfacbde4c304d3a4f6d3d503d787c2e3b501afc9d5d3b53bc1,0x180a602d6c0843dbc8016abc001c4d0c02e13cf808003a341048b81adddd503,0x1c202d6c4c40294f68601e5f38402d6c28401f9c38603a1f28602d6c1840ab2,0x1dbdd03bfe080dadf04ebb09415ffc0920ceee09804ebb6c402d3bac60383a5,0x1e19480948903f38ba6ec8503bfe08093f56a8080a2f701e18080ddb56a8080,0x19d410fa180800906c580800a06d6a1efadd501e18b8ebcc104dda5a2b3d501,0x104aff1c404aff0c402b7dc800182c6c002a1e0c02304ae80800e0fa1808001,0x118a6c09211def09804aff6c404aff4c403fa93c435f38401e292c402cde284,0x1800be6c001b4e0c02d06dea185ddd508b384e5e3d508dfe080daab04aff094,0x18402be86c601d696867a93c47a92c4049492c67a91c403c6d0a67a90c426fc,0x180dadf0591a0941cc3e09215da80980591a6c47d9ac61ca58203e3c4c42de4,0x18ef7c2d707fec1adddd501cec7b98cd502dce4f6d3d50280a080a2f703a780,0x101a5c0c02e0fa180800f13cf808003a34101cec883bd8106ae88dde3b50387,0x1c4048f96863cf3847582c40497e2866cc1c403a5a0a622d0842a9c8006abc0,0x1a080daf70584909418e09092188190980584968403c4fac602d4b5c201dc84,0x1d501ce8a80a3b501df8de9d2d770a080ddb5069da080dbdd118080dbad06d0,0x1a0c02c07d3a1c5bdd50193e4e7b5890193e083dcd770aa9f9cc101c0e58bf3,0x103c5d28402f8a28602a9c1c40983c0a602a9c0841cdc802dfbc00bf48001b6,0x10af0b09804e1e68401dcaac668b5c403c5d4c402e3a78602b8b68603c5d384,0x1b2c5bda3d502b8b480b2d702b8a080dbad02b8a080dadf04e1e0941abbc092,0x1cc8004e6c003d4807af0c02e02c08283add505c6c598fd9105c6c8e6ecd505,0x1d68604b4c38404b4c2840188b3860187b28604b4c18410b4b0a604b680840b,0x1038080dbdd04b680941887a09204b686840197f5c404b4c4c403cea78601f0,0x1c2d1bcd32bcb88ecc10988e9f48c9506b685c1d3d5039480c9f511e080dda5,0x1058686b5ed9117c4eea58901daa8ed8d8117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![27426816,0,36569088,0,23363584,18284544,27426816,101580800,130023424],![36569088,27426816,45711360,9142272,29966336,29966336,36569088,105644032,130785280]⟩
private def d25 : Tree := packed [0x18001d112a4c08001ee0df6c08001ea510cdbc0800d029780800c06c580800a,0x1c080019d1391808001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc0,0x1018bc080140fcfc08001ea148d808003a30fdf8080039f32a0c08001f910cb,0x1a18080091bc01330c7c08001f90fdf8080019d0ccc808001f213fdc08001ee,0x14bdc8073abc02fd6c01da48001f280c02f0fa18080019d12f2808001ee420f,0x1c440968603eb83c403c7c28422a3c60286d2c60297b1c40991a0a602bb80c4,0x1e08080dbad0587a0941ac6909207b0e0980587a6c456cac603afe5c403eb84,0x1bcd57fa7878cc503af8ebff3d502cae4a6d2d702cdf2dda2d7478080dcdd02,0x1d180c02e03a2c0800a13cf808003a3414793a38da109c7a8aecd81088186b1,0x102bdd2c401e283c6018e82c6028fa1c402c6b0c402868bc06df6c02a848001,0x115d8e09848bcc602c6b6c409f3c5e60587a5c40587a4c4019286c601bdd3c4,0x174e18ee4d30581e080dbb70581e080dbad058ce080dadb0587a09409e7f092,0x1c0300291c0cc9db52781bdfda504928495b5a503c486b4cd9503c48694dcd5,0x104aca2c6608286019fe1c404d9a0a6019fe08446cbc012b6c006948001e8e0,0x1e595e6058ca5c404efc4c403cfe6c6019fe3c4019fe2c401e2a3c601bcc386,0x1c08093f530f2ddd3b540d1e6c2d7058cf09416b880920ae6e09804f6968402,0x1088a87859cd506eeecbfd3b502a6c4caf2d704c5ef85a2d7088a87a5dd8501,0x19f0cdbc08001d112a4c08001ee0df6c08001ea500cdbc0800d029084fba5a1,0x101f910cbc080019d1391808001ee0ee3808001ea14f9c08003a310cbc08003,0x18001f213fdc08001ee0fcfc08001ea148d808003a30fdf8080039f32a0c080,0x19d12f2808001ee420fa18080091bc01330c7c08001f90fdf8080019d0ccc80,0x1c407b6e0a6028090c4199c80678bc033b6c03c848001c3f0c02b0fa1808001,0x101ceaac603b5a584038db4c401cea686038db3c4038db28402dbc2c6028091,0x1e4fd8103d9cee4e3d5029ac080dbad05a280941da0b09206cec09805a286c4,0x180c03013cf808003a3410ac486d9bcd504a9a080a2f7029aceb292d70ac488,0x1018ec2c403bfc286018ec1c405cbb0a601be8084638bc01ac6c012c48001d6,0x1e0b0921288a098058ab68401b595c40591f4c40181a7c603f586c601be83c4,0x1e980bd8101e284ced3d50798cec9a3b55f8080dd9d0f8080dbb70591f09419,0x102b8a6f1ecd55f88ca8cd104b0e4cdb2d702e7eeddf2d701a3c88dbd910194,0x101ee0df6c08001ea500cdbc0800d029780800c05d7a0c9ddd5018185a2d5a1,0x18001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc08001d112a4c080,0x1c08001ea148d808003a30fdf8080039f32a0c08001f910cbc080019d139180,0x1c02b1bc01330c7c08001f90fdf8080019d0ccc808001f213fdc08001ee0fcf,0x103d3c28404f381840d98c0a604f5e08408cc801f8bc01886c022a480019790,0x1f504f5e0941b84d09227a09804f5e6841785e603edd58403f284c403f283c4,0x1d3a50586c8f9d38502c4d3d3f2d302cfcad2bcd1078eaad2bcc10287c08093,0x1c0a604b7f0840edc8011b4800182c0c02907bce5edad8508ecf0b3d53d84bf,0x18401a2b58404b7f4c404b7f38404b7f28404c8b38601e1c28604b7f1840fc8,0x1dacbc6dc8506aae4caf3d559898cb38504b7f09418d2e09204eac09804b7f6,0x1049884bcbd9502f5c69c9d85039e85edacd5049887cddcc501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![27426816,0,36569088,9142272,23363584,18284544,27426816,101580800,130023424],![36569088,27426816,45711360,18284544,29966336,29966336,36569088,105644032,130785280]⟩
private def d26 : Tree := packed [0x18001d112a4c08001ee0df6c08001ea500cdbc0800d06c580800c06c580800a,0x1c080019d1391808001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc0,0x1fdc08001ee0fcfc08001ea148d808003a30fdf8080039f32a0c08001f910cb,0x18001ee420fa18080091bc01330c7c08001f90fdf8080019d0ccc808001f213,0x1d580a6028990c401a18bc02ad6c046b48001d6b0c02f0fa18080019d12f280,0x1a4c401d4e7c601bdc78601a796c60485e3c403abc284018c928602bdd1840b,0x180dcdd01cfe080dadf04e8809414e5a0920d9cc09804d196c4029af5c4049e,0x19ff386a4d5059ac4ced3d53192ddd3b501e7b38283a501ae90f9e2d701a980,0x10ea4b0c02913cf808003a341029287d4a5a106a4c78cdd9104ede5f5bcd502,0x183842aa4928428b3e18401988e90a628b3e08409f6ebc001df96c002cbd480,0x12c95b09401f5b0809276c7e09829a3a6c40181e684079ca5822c95b4c42aa5,0x191259588eddcc14387e4ced3d503e2d3f6f3a503e0e080dbb703e2c080dadf,0x101d112a4c08001ee0df6c08001ea500cdbc0800d23dbe0cc9dd5259586eafd,0x180019d1391808001ee0ee3808001ea14f9c08003a310cbc080039f0cdbc080,0x1c08001ee0fcfc08001ea148d808003a30fdf8080039f32a0c08001f910cbc0,0x123b6c001b3c0c02b1bc01330c7c08001f90fdf8080019d0ccc808001f213fd,0x18404c8c4c404c8c384049da28402adc18408c180a617a0c40296a0842d8bc0,0x1018df2a7c2d702b5ccdac2d70589b0941c97f09205dda098048fa684048195,0x1bcd504e8c78cdcd1058cead2bcc101f4a080a3d71cadf193d504b690f983a5,0x1840e8d80a60482b08437a6c055f0c02a058ce5a9ed910586a8efcd811dc5f5,0x18405b5d78653b6c601a8c6860482b3c40482b28405b5d38601fbf2860482b1,0x1d55c87b183950482b09416a9f09203adb0980482b6847d858403fa84c408b4,0x106b0c3f09d9506d2a5f18cd5049989bacc95068b84cbc3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![27426816,0,36569088,0,29966336,18284544,27426816,101580800,130023424],![36569088,27426816,45711360,18284544,36569088,36569088,36569088,105644032,130785280]⟩
private def d27 : Tree := packed [0x1800e0fa18080019d410fa180800906c580800a04ae80800c14cb808003b541,0x1d8b0a65cc0c426cc801dbbc01786c002848001f4b0c02d0feec0800d0d8a80,0x1bac605bc85c404c3b484058096c65cc3c45cc2c40bc3c60583d2c65cc1c402,0x1868a8d850ae188dedd8105bc80941eb0d09206c0c0985b8cc605bc86c40199,0x181c08003b5410af88783fcd507cdca94f3b50289b297f2d707b5cf9692d717,0x193c40392b2c402e7d2c602abe1c408a5d0a601baf0c4519c80019bf0c02f13,0x1909218f9809805b4a6c40ad1f5e601c99a8601bfb5c403eb9484028186c60a,0x1dd9d6fe080dbb902bda080dbad0392a080daf702d3a080dadf05b4a09407c3,0x101bbd39794d569e982c4c907ba84f2f3d559ce83f2d706d2a080ddb541e080,0x1c0a601b9808412cc8003e6c010d48001d490c02d2fe0d2bdd501bbc5fcd5a1,0x18605b0c58404bed48401ccb6c601b983c401b982c402a0e2c601b981c405b0,0x1ecd54ba080a3b704be8fc7c3b505b0c0941df0f092049da098058af68445da,0x1dac3b501e7d3d5a2d705bcadd392d70386e8d2ed8507daa8d9dd8101e3a6c9,0x1ebc019e6c00193f0c02c0fa180800f13cf808003a34108fde8efccc10182ac,0x1ced68602e1938402c2a28402ced2c602c2a1c404ebe0a6019ff08404cc8015,0x1dadf05dc80941fe38092058bb09805dbe68402c7ba860492a58402e8c48402,0x1b88980bd8102a495a3a90393c080dbdd0ee080dbbd05e78080daf70391a080,0x186d2c601bc81c403cc802a9bc00297d0c0290bb887e6dcd50380f0e5d3a10b,0x1c09805d6a68402b4aa8605c6b58403b5f4840486d68601ced38401bc82c404,0x190c3f3a104de938482d7498080dbbd06cea080dadf05d6a0941fc2c09206e8,0x18001c4a0c02d0ba487c6ed810ba4888dbcd51fc5add3d502dbe983f3b503c7,0x101e4d38401e4d28450f3861ad2864bf1c40482818406d2c0a604cdf08422b4,0x18fb2d705b8c0941e9d909204c4d09804d9968405b8c58404d5a48402998686,0x1d2c582f2db07d28683ed9502bbc980bd91028beea0c3b501dae98b938516af,0x10a0cad8080034163a79bdcd502f9e7a0dcc50793eab0dcc103d5e989c3b505,0x196c002a4800183c0c02d0d8a80800e0fa18080019d410fa18080090696c080,0x1b5d78601e4e6c603adb38403adb2c403adb1840cbde0a603adb0c410dbc00a,0x1dadf04e5e0941ad1d09204a3a098048ac6c401dbf5c40197a58404d5848402,0x1c4e593d501cbef8ff3d50198c8f1e3b527b18892d701b6c080dbb70192e080,0x18080a620d0c401f9f0c02e09888782dd9104eba8e38cd1049ceac3bcc10299,0x1d58403c6848402caa7860391868602d4d38402bdc2c403abf28601baf18401,0x1bfcdd392d705a2f0941d9b809208f6c09803c6d6c401dca68401b1ea8604a1,0x1d501d48df193b50ee4ecd3b102a0b28f83a502c4b2e9d3a103c1b3d5a2d706,0x18003a341059186da8d9103c0abc58905ade8bcfd8103c196f4d70ac286a7bc,0x103b8c28601c8d184068b80a602ac801eebc0019cb0c02b0fa180800f13cf80,0x18601c8d58401c8d48406f1c78606a3e68601c8d3841282c401b6d28408a288,0x106ebc080dbdd06ebc080daf704feb0941bdab09202fee09804feb68403c0ea,0x1c02e10db80800b4109eec6a2bd910ea88dbd8109fce6d1acd503f4ccc8dc91,0x1f38402fec284019c928602a2f1c402ecb0a601b1e0842fbbc003c6c001d1c0,0x1d09209d3e09803fad6844efa8604cec5840482f4840588d78602ccb68603ae,0x1a1028bc080a2f7018df0b282d701a88080dbb30494a080dadf0588d0941c93,0x1fd9509a9e5a9ed910896c7d8acd501fae8efccd101f4af80a3a503ae92ab93,0x1d3e286039ed1840c8780a6039ed08410b4807b80c02d0ef2c0800b4167c491,0x1d5e601dca58404b2948405c9e78603dad68603f8a38403e6d28404a7838602,0x101a8d18b93a5478df392d701c8a080dadf04caf0941188d09204a6b684058a,0x1cd9504f285b3ecd503dc8a86ec9505c8cccd8c9105dda4b0d3d573eccdf3b5,0x10383a0c79da504f284d3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![18284544,27426816,36569088,0,23363584,0,18284544,101580800,130023424],![36569088,54853632,49774592,18284544,36569088,36569088,36569088,105644032,130785280]⟩
private def d28 : Tree := packed [0x1b917a0808003b50d8a8080019d0bd0808001f211f6808001ee560d8a808009,0x103b916e2808003b510fa808001d10c8e808001f212b4808001ee10fa808003,0x18003b510bc808001d10ccc808001f212f2808001ee099a808001ea10bc8080,0x1808001d10d8a808001f213b0808001ee0a96808001ea0ffe808003b916a480,0x10f15e6808003a34113c48c8013c486c0140fc0808003b915e6808003b50ffe,0x180a60491a08417fc8038e6c00191d0c0250ea580800d08dc80800e0d8a8080,0x1a68402dda5c23185820491a4c4028fb3c406e9a38602f382860491a1840ec1,0x1d2c8c08c8506b4a0cafdd5088ae4ce83d50491a09416fcb0920197c0980491,0x1bde2860490c1840faee0a60490c08458ac8001aae0c02514cb808003b5410d,0x116f8b09206f5909803e2f6c42dd6845585c20490c4c403e6828403abf38601,0x180034102c080cc9dd5049085a9ed8506d7e8efcc85078b84ced3d50490c094,0x1f28404e4a38604cfb1840a98e0a604cfb08411ec804496c068e0c02a189c80,0x1db04def0941aaba0920c8bc09802f3f68401d9a58403b5b4c402f3f3840195,0x1dc93be9bb53ce9df93b53daa8ae3b5018ea7f6b2c501a080dbdd03b78080db,0x12b0fc080800b15e6808001ff4209bde580cd950985a586ecc50b88c1fc8502,0x1845cc38629d2860482a18404f1860e8cb0a60484b08411d6c024e48051a0c0,0x10484b09416b4e0920afed0980484b684048085840482a4c403d5d3840482a2,0x1b98980bc9509e8e6ec8304d3a093d506cfc784d395378784d38504a080dbdd,0x104a5e3b3cd9501a5e3b3cd8501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![18284544,0,36569088,18284544,23363584,0,18284544,101580800,130023424],![27426816,27426816,49774592,36569088,36569088,36569088,36569088,105644032,130785280]⟩
private def d29 : Tree := packed [0x110fa808003b917a0808003b50d8a8080019d0bd0808001f211f6808001ee56,0x1ea10bc808003b916e2808003b510fa808001d10c8e808001f212b4808001ee,0x103b916a4808003b510bc808001d10ccc808001f212f2808001ee099a808001,0x18003b50ffe808001d10d8a808001f213b0808001ee0a96808001ea0ffe8080,0x113c48c8013c486c0140fc0808003b915e680]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![27426816,0,36569088,18284544,23363584,0,18284544,101580800,130023424],![36569088,27426816,45711360,36569088,36569088,36569088,27426816,105644032,130785280]⟩
private def d30 : Tree := packed [0x10481e08401bddbc042c6c001d780c02304ae80800e0ea580800d08dc80800e,0x10481e6c40481e4c40481e3c41192c403f0d284019ff1c402e1f1840e8ae0a6,0x1800e06c580800a069ae0a6ddd507f7e4cbc3d50481e09416a6b09210fed098,0x1cbc048c6c001dca0c0230bb1808001f212f2808001ee420fa180800906c580,0x1c4c403f9c3c403f9c28401d2d1c402a6f1840ea680a603f9c08404ac8001ca,0x14206969480bd9507f384b0d3d503f9c09415f8c0921192909803f9c6c403f9,0x110fe90a603d2e0c4679bc01886c001c2d0c02d0bb1808001f213cf808003a3,0x112f290920fa8c09804deb6c404d194c40e868604d0c3c404beb28404cca184,0x1b50fe893f3b55ee6dcd39524a080dcdd0297c080dcd71c8080dadb04e1d094,0x1b0c3a0ed9531eda5d4c9758becb4c902a9ebc49cc107f5e4ced3d512c6f983,0x10bb1808001f20ec4808001ea4213cf80800b01cdc0cc9dd502bbe99dc5a103,0x1c464a2e604b7f28404b7f1841087c0a6039ad0c45bebc010a6c001c2f0c02c,0x1dbd704fc909411f1a0920f9f909804b7f6c40ceac67ee5c404fc94c403f583,0x1a4b0d3d557efc7c3d50188ca80a3b50185c080ddb502bac080dcd70188c080,0x18080039f4201fd89b985a1058aa3cd9d95028baa8094c90484eae78cc1069a,0x18404db918411a5a0a604a790844c8078abc001b2a0c0280bb1808001f20fa1,0x1a09212f6f09804a796c409c985e620aac604db94c419b6c6029693c404db92,0x1c79cd119aafabcc109b6a4bcc3d5058a8080ddb5688080dd9704db9094088d,0x196b28603f9c1840dede0a603f9c0c427d6c07790c02a01b6ebb0c5a101b6e5,0x1c3e58403f9c4c404cc878601baf68603eee3c40ae38403f9c28405e4b38602,0x19567eae78c910398cbda8c8507bcc798d39503f9c09415f8c09203f9c6c402,0x10c14cb808003b54102ebc08095d502afe3cd9d950587c4c0ecd503a8e88dbc,0x1f5f1840792e0a601f5f08415ebc007b6c0019090c02b06c580800a0d8a8080,0x1c6c401da85c203e7c4c403bbd78602f7968602d8b38402d8b28401f1d28601,0x1adc080dbdd029ea080daf701c58080daaf04f6d0941bafa0920de7f09803e7,0x109c88283add5029ea080a3d70187c5bda3d5029eaa80a3b506f7aabbac9103,0x103e8f28401c8838601c8f2865191840cc9b0a603b0c0840afbc001a9a0c02c,0x118c7809201ccc09804aeb6c403e8f48405f5a78603bdc68603e7e3c401a384,0x1c080a3d705c3c4ced3d501fbec9aa2d70199e080dbdd70e080dbad04b5e094,0x1c001b9f0c02901ffe0a6ddd505c8e3f3fd95039087c0cc9508daeae78c910e,0x1948406e9d7866ef68604f3938404c6f28402da91840a87e0a602da90c406cb,0x104b28080dbed04f390941b9be09202def09802ede6c44dbac602d4d58202da,0x1d50393a4f29d910393aace8cc1018c88bbdc950cc7c8c3ec9104b292cd92d7,0x160b0c02c06c580800a0d8a80800c0ea5808001d1410ea580800d06d2e1d6ad,0x1c78644c68603c6b3c403c6b28403c6b1840cbac0a603c6b0842bebc039e6c0,0x1daf704fad0941bc5d092048df0980381c6c401bfa68402d7b5c403df84c47b,0x10287c799ed9107edeae6bd8110c8c1acc142e080a3d731a080a3b701f4c080,0x1bd80841fdbc001e6c6c066c0c02b09e4e6f9fcd103c19086d3d542f480c9f5,0x1bd84c404bfb78601a5968604bd838404bd828402e9838645f28601f6918404,0x1d3dab8ab04bd809418efd0920981b0980fec8603a0b6c4019ce68459c58404,0x1d283f09d9501caa7809d91079cc3f09cd501e2aac9dc9107c7a4cbc3d5098b,0x1928402c3f18409b9c0a602d8e08435fbc05da6c063b0c02b0b928080034105,0x1e09803d4b6c4028af58402d8e4c40598f7866da68602cda3c401d4f38404a2,0x184af85c2d750aa8182d766c7ec82d703938080dbed04b6a09418c9f09208bb,0x10cad8080034207f8a4fbcd9108ecc5888cd101c588f28c910299e8a0f39102,0x1819284048191840ef590a60db0c403f3e08418abc07bd0c02814cb808003b5,0x1f09804a896c401b6d5c40481948401b4b3dc029a878601a096860481938404,0x19ce69bccd10594e5b7d3d54e8080dbdd4e8080daf704a8909417fbb09206f1,0x1079ce6f6ed9107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![27426816,0,36569088,18284544,23363584,0,27426816,101580800,130023424],![36569088,27426816,45711360,36569088,36569088,36569088,36569088,105644032,130785280]⟩
private def d31 : Tree := packed [0x1430fa18080090af380800c06c580800a0d8a80800c0ea580800d08dc80800e,0x1abc013e6c02bb48001b7a0c02c0fa18080019d0bb1808001f212f2808001ee,0x1ddf38401fc82e604ddf28402dda2860280d1c407a180a60280d0840ffc8052,0x1c080dbad04ddf09417a3809212a6b09804d3a6c404ddf4c468f78615f68604,0x101d1e495dd9101d1e697ecd503a9e4ced3d505a3e49092d716f2cbf2d705ba,0x1c008e6c014c48001aed0c0270bb1808001f213cf808003a34205fce0cc9dd5,0x1c60182c5c204ac94c404ac938404ac928404ac91840ff8e0a604ac908460db,0x1acbcc107dea4ce83d504ac90941891b0920aafd09802e5a6c401c6f68456ca,0x1a6048e90c419dbc005d6c0018fd0c02702ff80c8bdd503f5a4b8dd9103f5ab,0x1019eb5c4048e94c403d4b78601c6c686048e938403ead284048e91840eb6a0,0x1d0bc9105dfc4cce3d501a1e7adf391048e909416eb909205f2f098048e96c4,0x1e0a603e780843ef6c003848044e0c02806b883e2bd9103a5c78a9cd10483a9,0x184c402aff78674868603e783c403e7828403a3c38601b6928603e781840dac,0x1b7dc8506fea691d39503e780941591c09205c6e09803e786c403e7858403e7,0x1c0a602d7f0c415fbc04cf6c04fd0c02805bbe2a3ed9504dfe7d28c9501e7ab,0x19802ebf6c40198f5c402d7f4c4048a978604bef38403dfc28402d7f18409b6,0x180abc70181e6efb39103a68080dbed288080daef04bef09418f9d0920b8180,0x180800c14cb808003b54108d1a3988d9104dca7dcdcd103b7e8cbac9103a694,0x180228bc00ee6c001cc90c02b0fa18080019d410fa180800906c580800a0d8a,0x1e78601c8c68603fec38403f9828470a28603f981840db5e0a603cdd0c43f8c,0x1dadf04a8c09417fda09208f8909804a8c6c470aac6018995c403fec4c403c4,0x10789c3f3fd910789c780ecd506bee4e783d561d1e593a156f3adf2d75ee080,0x18402f5e28439c2c80fa0a0a603d2f0c4258bc001ace0c02613cf808003a341,0x19418a8a09204b0a6c439cac6039195c203f6e4c40684c78603cad68603f6e3,0x106efe1e29dd50c898ab1fc91079fe598b3d5738080a2f7738080dbdd04b0a0,0x1faf284049fc38601dde28603faf1840eddf0a603faf08402a6c0018390c02a,0x1ffd09203faf68432958403faf48405ec978602c896860286c3c401f4b38403,0x1f2cc9503ebaac9dc9151ebbc8c8501ebe4cbc3d505fac6aad39503faf09415,0x16df08415c6c001a1b0c02c0cad8080034105a5e0a6ddd528e2c4ad9507ed87,0x1c48408aea786048fd68604ccd38404f6c28467a2867da18403d290a60fb0c4,0x105f88080daef6ca080dadf05acd0941ddbb09205acd6c401aaf58429e88653,0x195038388ed8c950dd9c8ed8c9108bba793839101facfa982d701fac080dbed,0x1a60ab0841dbbc031b6c05f90c02d0b92808003410689808095d501cda3babd,0x101b7d58404ade48403a0a7860196f68604b1838404b1828404ade1840fa580,0x1d706c080dbed22e080dbdd04c2a094198cd09207aaa09802a8f6c40299b684,0x190c6ddecd506b986ddecd105cde580d3d51ec580d3d166c7fcd3952990f0b2,0x10697e598fd95018988d48d8101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

section
private def b32 : Box := ⟨![18284544,27426816,36569088,18284544,23363584,0,18284544,101580800,130023424],![36569088,54853632,49774592,36569088,36569088,36569088,36569088,105644032,130785280]⟩
private def d32 : Tree := packed [0x1c38603a7c28603e291840c80c0a603e290847d96c01be0c0270fc080800b41,0x1b09203d586844bd4c4029e848403bcc78604b2a68603e293c403e2928401b9,0x1cd9504868adcbc9106f485e2939506e2a8c8f2951aaed7f9eb03e2909414f6,0x105c5c1dc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c32 : check b32 d32 = true := by decide +kernel
end

section
private def b33 : Box := ⟨![18284544,0,36569088,36569088,10158080,0,18284544,101580800,130023424],![36569088,54853632,54853632,73138176,36569088,36569088,36569088,105644032,130785280]⟩
private def d33 : Tree := packed [0x1f3840494f284039581840bced0a60aabc05186c03080c02711b88080029141,0x194f094179090920bd6b0980494f6c40494f58403f3c4845497861ea6860494,0x1cd9d9516c79abc950191c79abc9106e7c798d3953ee798d39142f0b3f8ef04,0x105d9e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c33 : check b33 d33 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨24,4,true,36569088⟩,⟨8,6,true,36569088⟩,⟨11,5,true,36569088⟩] hb (by decide +kernel)
  rcases box_cases_on 6 18284544 hN with hL | hR
  ·
    rcases box_cases_on 4 18284544 hL with hL | hR
    ·
      exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
    ·
      have hN := bounds_sound hv [⟨24,2,true,54853632⟩,⟨13,0,false,10158080⟩] hR (by decide +kernel)
      rcases box_cases_on 1 36569088 hN with hL | hR
      ·
        rcases box_cases_on 1 18284544 hL with hL | hR
        ·
          rcases box_cases_on 5 18284544 hL with hL | hR
          ·
            exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
          ·
            have hN := bounds_sound hv [⟨16,3,true,54853632⟩] hR (by decide +kernel)
            rcases box_cases_on 0 23363584 hN with hL | hR
            ·
              exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
            ·
              have hN := bounds_sound hv [⟨23,2,true,49774592⟩] hR (by decide +kernel)
              rcases box_cases_on 3 27426816 hN with hL | hR
              ·
                rcases box_cases_on 2 43171840 hL with hL | hR
                ·
                  have hN := bounds_sound hv [⟨13,4,false,21839872⟩] hL (by decide +kernel)
                  rcases box_cases_on 1 9142272 hN with hL | hR
                  ·
                    rcases box_cases_on 4 29204480 hL with hL | hR
                    ·
                      exact check_sound hv b3 _ (rebox hL (by decide +kernel)) c3
                    ·
                      rcases box_cases_on 0 29966336 hR with hL | hR
                      ·
                        exact check_sound hv b4 _ (rebox hL (by decide +kernel)) c4
                      ·
                        exact check_sound hv b5 _ (rebox hR (by decide +kernel)) c5
                  ·
                    exact check_sound hv b6 _ (rebox hR (by decide +kernel)) c6
                ·
                  exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
              ·
                exact check_sound hv b8 _ (rebox hR (by decide +kernel)) c8
        ·
          have hN := bounds_sound hv [⟨15,3,true,54853632⟩] hR (by decide +kernel)
          rcases box_cases_on 0 23363584 hN with hL | hR
          ·
            exact check_sound hv b9 _ (rebox hL (by decide +kernel)) c9
          ·
            have hN := bounds_sound hv [⟨23,2,true,49774592⟩] hR (by decide +kernel)
            rcases box_cases_on 3 27426816 hN with hL | hR
            ·
              rcases box_cases_on 4 27426816 hL with hL | hR
              ·
                exact check_sound hv b10 _ (rebox hL (by decide +kernel)) c10
              ·
                have hN := bounds_sound hv [⟨24,2,true,45711360⟩] hR (by decide +kernel)
                rcases box_cases_on 1 27426816 hN with hL | hR
                ·
                  exact check_sound hv b11 _ (rebox hL (by decide +kernel)) c11
                ·
                  exact check_sound hv b12 _ (rebox hR (by decide +kernel)) c12
            ·
              exact check_sound hv b13 _ (rebox hR (by decide +kernel)) c13
      ·
        exact check_sound hv b14 _ (rebox hR (by decide +kernel)) c14
  ·
    have hN := bounds_sound hv [⟨8,0,false,18284544⟩,⟨14,1,true,54853632⟩,⟨23,2,true,54853632⟩,⟨13,4,false,10158080⟩] hR (by decide +kernel)
    rcases box_cases_on 3 36569088 hN with hL | hR
    ·
      rcases box_cases_on 4 23363584 hL with hL | hR
      ·
        exact check_sound hv b15 _ (rebox hL (by decide +kernel)) c15
      ·
        have hN := bounds_sound hv [⟨24,2,true,49774592⟩] hR (by decide +kernel)
        rcases box_cases_on 3 18284544 hN with hL | hR
        ·
          rcases box_cases_on 1 27426816 hL with hL | hR
          ·
            rcases box_cases_on 0 27426816 hL with hL | hR
            ·
              exact check_sound hv b16 _ (rebox hL (by decide +kernel)) c16
            ·
              have hN := bounds_sound hv [⟨23,2,true,45711360⟩] hR (by decide +kernel)
              rcases box_cases_on 6 27426816 hN with hL | hR
              ·
                rcases box_cases_on 5 18284544 hL with hL | hR
                ·
                  exact check_sound hv b17 _ (rebox hL (by decide +kernel)) c17
                ·
                  rcases box_cases_on 4 29966336 hR with hL | hR
                  ·
                    have hN := bounds_sound hv [⟨11,5,true,29966336⟩] hL (by decide +kernel)
                    rcases box_cases_on 3 9142272 hN with hL | hR
                    ·
                      exact check_sound hv b18 _ (rebox hL (by decide +kernel)) c18
                    ·
                      exact check_sound hv b19 _ (rebox hR (by decide +kernel)) c19
                  ·
                    have hN := bounds_sound hv [⟨24,2,true,43171840⟩] hR (by decide +kernel)
                    rcases box_cases_on 3 9142272 hN with hL | hR
                    ·
                      rcases box_cases_on 1 13713408 hL with hL | hR
                      ·
                        exact check_sound hv b20 _ (rebox hL (by decide +kernel)) c20
                      ·
                        exact check_sound hv b21 _ (rebox hR (by decide +kernel)) c21
                    ·
                      exact check_sound hv b22 _ (rebox hR (by decide +kernel)) c22
              ·
                rcases box_cases_on 5 18284544 hR with hL | hR
                ·
                  rcases box_cases_on 4 29966336 hL with hL | hR
                  ·
                    exact check_sound hv b23 _ (rebox hL (by decide +kernel)) c23
                  ·
                    exact check_sound hv b24 _ (rebox hR (by decide +kernel)) c24
                ·
                  rcases box_cases_on 4 29966336 hR with hL | hR
                  ·
                    have hN := bounds_sound hv [⟨11,5,true,29966336⟩] hL (by decide +kernel)
                    rcases box_cases_on 3 9142272 hN with hL | hR
                    ·
                      exact check_sound hv b25 _ (rebox hL (by decide +kernel)) c25
                    ·
                      exact check_sound hv b26 _ (rebox hR (by decide +kernel)) c26
                  ·
                    exact check_sound hv b27 _ (rebox hR (by decide +kernel)) c27
          ·
            exact check_sound hv b28 _ (rebox hR (by decide +kernel)) c28
        ·
          rcases box_cases_on 1 27426816 hR with hL | hR
          ·
            rcases box_cases_on 0 27426816 hL with hL | hR
            ·
              exact check_sound hv b29 _ (rebox hL (by decide +kernel)) c29
            ·
              have hN := bounds_sound hv [⟨23,2,true,45711360⟩] hR (by decide +kernel)
              rcases box_cases_on 6 27426816 hN with hL | hR
              ·
                exact check_sound hv b30 _ (rebox hL (by decide +kernel)) c30
              ·
                exact check_sound hv b31 _ (rebox hR (by decide +kernel)) c31
          ·
            exact check_sound hv b32 _ (rebox hR (by decide +kernel)) c32
    ·
      exact check_sound hv b33 _ (rebox hR (by decide +kernel)) c33

end CycleMassBox

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  CycleMassBox.fromMass CycleMassBox.closeModel