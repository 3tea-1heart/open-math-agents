import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Adapted the rational certificate checker by @bigdegenenergy from PR #396623.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4404d864c65911bfd272b733014a32e7f69da60/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Changed the initial intervals and model membership proof. The subdivisions,
-- selected inequalities and Farkas multipliers below are new for this branch.

/-! Cover the input region by axis splits and derived bounds. At each of the
773 leaves a nonnegative combination of linear inequalities contradicts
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

private def initial : Box := ⟨![36569088,0,0,0,0,0,0,101580800,130023424],![73138176,73138176,73138176,73138176,73138176,73138176,73138176,105644032,130785280]⟩


set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
    rw [show (initial.l 0:ℚ)/denom = 9/100 by decide +kernel, show (initial.u 0:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨s0Lo.le,cellHi 0⟩
  · change (initial.l 1:ℚ)/denom ≤ s 1 ∧ s 1 ≤ (initial.u 1:ℚ)/denom
    rw [show (initial.l 1:ℚ)/denom = 0 by decide +kernel, show (initial.u 1:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 1).le,cellHi 1⟩
  · change (initial.l 2:ℚ)/denom ≤ s 2 ∧ s 2 ≤ (initial.u 2:ℚ)/denom
    rw [show (initial.l 2:ℚ)/denom = 0 by decide +kernel, show (initial.u 2:ℚ)/denom = 9/50 by decide +kernel]
    exact ⟨(sp 2).le,cellHi 2⟩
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
private def b0 : Box := ⟨![36569088,0,0,0,0,0,0,101580800,130023424],![73138176,73138176,36569088,73138176,18284544,18284544,73138176,105644032,130785280]⟩
private def d0 : Tree := packed [0x10ccc808003a31e848080039f1a94808001a904ec808001ee16a4808001ea4a,0x1131e848080019d05e8808001f215a8808001a909d8808001ee1b90808001ea,0x11bc0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![46727168,0,0,0,18284544,0,0,101580800,130023424],![59932672,36569088,18284544,54853632,36569088,18284544,54853632,105644032,130785280]⟩
private def d1 : Tree := packed [0x1800f0d8a80800c08dc80800a17de808003cf0b92808001f202b6808001ee43,0x1a3c404d9a2c401c292c6039791c4039790c403ed805296c05190c0290bef80,0x1ab0ed2aeb4ac8106dce09425ae909212dcc604c6d6c47085c204d9a4c404d9,0x193bd01ffe886e3b5069d8b8db3ad0399848482db02df848482d70395d287da,0x1c025ddd0c02b04ae80800a11e6c0800f0cce83a3add502cbe6bfa3d56ea1fa,0x1e186c602abede3c402abede2c401b591a2c601b6bdc1c401b6bdc0c441d2e6,0x1c5f09211d8fba0983eddbdc61fdbbd860398be86842c8a85c202ebcee4c43f,0x183ab8aeb0387c6e0eba2df3eedc5eba2db01bcf1a9c0ed8104b29ec09418b3,0x1d50182bfe6bfa3d546ada1fa93bd03a3dcc886e3b501ed93cb8db3ad02eac8,0x1e38601d0c28603bde1c40b86f0a603bde08461c6c034c0c02c08ba91a3a3ad,0x134ddc66a8d8605bae68401f6f5c204f0f4c401b396c603bde3c403bde2c440,0x1d77be7da9d8501bbe9c0ed8109a6ceb4ac810b8ab2d38505cca0941f8ba092,0x1cb4309abc3a3add505dae6bfa3d502e6a1fa93bd01b6e0eba2df02c3aaeba2,0x103a78084368cc07ba6c040c0c02b02e4c08001ee16d2c08001ea1189c08003,0x18401e7d5c203e494c403e493c403e492c405a2c837f28603a781c40acf90a6,0x1c7878d8107988eb4ac810198a9f1d38105c8a0941ef5809203d4ed8605c8a6,0x1d3e6b0a3d501b3e6b2cbbd0194a3c2faef01fac7b0e2df01b3f1cca2d706de,0x1f21781808001a919b7808001ea4305c980800b0bef80800f09d2e390cdd504,0x191c46c81840ed7f0a6049380840aed802dd6c018d4c053a0c0290ea5808001,0x1c09205ad96c4038cd5c2049384c402d8a3c401baf38403b782c45c828403a7,0x1e3dd0491c5bdf3d578f3cba3d502b4a1a7e2d70bf9aeb4ac8105ad90941dde,0x1a9d1840ee8f0a604b6e0841dd6c01aa4c051d0c02809c9a283add502a08d99,0x1c0d0980585f6c402ae85c204e5b4c404b6e3840390a2c401a6c2840d81c404,0x1018986b2cbbd69c48482d734e887c2d706c3ceb4ac810585f0941c84909205,0x184028bc03bd6c00bb4c04080c02813cf80800c07fee3a3add506bd86bfa3d5,0x1840195b58403aed4c453d4840482a3840482a2c40482a1840ce0d0a603f580,0x1a48dcd95039eeeb4acc109a8eeb4ac8105d890941fcdb0920196f6c402ebb6,0x14be0c02806c5808001ad4103abe6b2b3f502a38886e3dd03b6ee9483d50bb0,0x1b3c404f1d38421b2c404f1d2840593818410ac80a604cbb08425e6c01bc4c0,0x1a5bcd3d104aea5bcd395059380941ccd90920593868401a9f5840593848421,0x19ee1b3fdd505b1c1b3fd9106caaeb4acc503a2ceb4ac810185a5bcd3d504ae,0x196b38651a2860580a1840ff0b0a60580a0843cf6c03b80c0270d8a80800c02,0x1a6c404b3868402fe85c20580a4c402a6c3c402d9d384018c92c403f4828401,0x1c3a3add508eb86bfa3d502aceae78c8506c3aeb4ac810580a0941be4d0924d,0x101e993867df28602f1e1840dbbe0a679b0c403a5d08454b6c02680c02a0791,0x1e8c092049f8684049f85c201d0f4c402ce9484049f838401ada48602f1e284,0x186e3dd01e8e6bfa3d562ae9483d503d2aae78c850986aeb4ac8105af80941d,0x10a92a3a3add502a086b2b3f5049ec8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![59932672,0,0,0,18284544,0,0,101580800,130023424],![73138176,36569088,13205504,24887296,36569088,13205504,54853632,105644032,130785280]⟩
private def d2 : Tree := packed [0x1cd803786c053d0c02b0ab5808001f241039380800b0d8a80800f08dc80800a,0x1820482e4c404adb3c425a4c6048892c445f2c603baf1c450c0c4039790842d,0x1f1a88aab07a6eeb4ac810689b09421ded0920b94909804adb6842acac66cf5,0x1c886dcd3d502acc5d093b5059d8ad093ad0482c5b692db019af287bad303bd,0x184138d8037e6c056a0c02b0ab5808001f21fdd8080039f420ba4c3c89dd502,0x1c205a8e4c405a8e3c42fe4c604f982c401e0a2c60398e1c40bf5a0a603c8d0,0x1a88aab09ef8eb4ac8105bfc0941ec4b09258ccc603aa86c401a6b68402a8f5,0x1d506fe86dcd3d52cc29bf3bd03c0c9d9b3ad07c2d2c2d7028887a7f2d733d1,0x1804286c04790c02818bb808003cf0ab5808001f242039380800b08d2e3c89d,0x1059d83c4059d82c44282c833928603e3a1c444d1840eb7a0a604a7f0841ead,0x1d2d708e3ceb4ac81059d80941d84f09255fc8604c7968402f5a5c2059d84c4,0x18001f21fdd8080039f4307d8a3c89dd5089d86dcd3d501eaaad093ad6de8cf,0x18411cfc0a603cb808428cd8014ebc034c6c04e80c02618bb808003cf0ab580,0x1f09229bd8612dcc604fd968402f1f5c204fd94c404fd93c404fd92c404fd91,0x1800f078483c89dd508daa6dcd3d552e9818d8107cfceb4ac8104fd90941bd3,0x1e8808003a322b28080039f3e808001ee1d88808001ea560d8a80800d0d8a80,0x1df05aa808003a321f48080039f7c808001ee1dc6808001ea05e8808003df05,0x103a321b68080039f099a808001f201ba808001ee1e84808001ea05aa808003,0x180039f0a96808001f201f8808001ee1ec2808001ea04ec808003df04ec8080,0x1f0a605e9d08453ebc056a6c05690c02a04ae808003df04ae808003a320f880,0x1e9d68404b895c205fed4c405fed3c403d5b2c4038c93861582864991c414e6,0x1d1a3d50aeae8c9f4830befaeb4ac8105fed0940396d092038c9dc6158cc605,0x1c05480c02803fac1c68dd5059cf1e3f5d50698a1889dad0aff858bf3d557a9,0x1c422d18e04ece2c45ae38631828604ece18411d1b0a60583b0841a9d802fe6,0x18c85069b8eb4ac810583b0941bf690920583b68402cfb5c20583b4c40583b3,0x1c046d0c0283382a89ddd06b7c4e89dd53fa5dbf3dd07fbc7de83d501b5cae7,0x1a4c404cda3c448918e049e92c403f4b286049e91840efc90a604cda0843286,0x1aeb4ac8107dfa8ccd38504cda09419c9c09203f4bc8604cda68477d58204cd,0x16ac2a89ddd01bf84e89dd5018485dbf3dd07dca7de83d523a5b3ed8502f0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![59932672,0,0,24887296,18284544,0,0,101580800,130023424],![73138176,36569088,13205504,49774592,36569088,13205504,54853632,105644032,130785280]⟩
private def d3 : Tree := packed [0x180039f13b0808001a93e808001ee1d88808001ea5a0d8a80800d0d8a80800f,0x1f2808001a97c808001ee1dc6808001ea05e8808003df05e8808003a322b280,0x101ba808001ee1e84808001ea05aa808003df05aa808003a321f48080039f12,0x1ea04ec808003df04ec808003a321b68080039f099a808001f212b4808001a9,0x103a320f88080039f0a96808001f211f6808001a901f8808001ee1ec2808001,0x1800908dc80800a11e6c0800c13c48bc013c486c01404ae808003df04ae8080,0x1a4c602eea2c402eea1c40cace0a603c2c08407ed8020e4c05190c0291fdd80,0x1a1a09213a9f0985ac6c40482c68402a885c203c2c4c40190b3c402b2938454,0x194b3f502e9f0e7d3dd02d3a6dcd3d502b587a7f2d70eceb4ac8104dd80941a,0x104e6c01f84c055b0c02a0393808003df0393808003a34208c8a3c89dd5058b,0x1e4c403ffe3c449f4c603b5f2c422c2860393b1c40df080a603dda08418bd80,0x1ad70f3c2a2d504cff09419d8c09211ccd0980494a6846fb5c201ede58203ff,0x180800907dac3c89dd501a0a09b83fd0193ea9b83dd04cbc6dcd3d5458c9d93,0x1847ad38642a28603b4d18410ade0a604d4e08423f6c01484c049a0c02a1fdd,0x1f09204d4e68403c4f5c204c2c4c412a48404d4e38401a094860390c2c42492,0x1dd02a6a99ed3dd05a5a6dcd3d501f5aae78c8508b1eeb4ac810598e0941cec,0x116d4c050b0c02a0393808003df0393808003a34208ce83c89dd501a1f0e7d3,0x185b2c401aef3865eb28601d8b1c42cf1840fe3d0a6049ee08408fd802096c0,0x1ac8105b080941dee8092049ee684048ce5c2049ee4c4049ee3c40299b4c602,0x1c89dd502a2a09b83fd04b2ea9b83dd02a7c6dcd3d502ddeae78c8509ab8eb4,0x186e0c02822c1c080039f05f7c08001ad2ec08001a61189c08002914409fce3,0x1c403ded3c44884860396c2c401b8d184078ab0a603dbb08420cbc04ea4c001,0x1c293029cc080dbfd058fe0941cbaf09214bf909803ded68403f6d58202a3c4,0x1bc8991c3ed0a9fc4d68dd501d68a8df3dd3f8de0e3d554eeb4ac8103bc8393,0x104b2b1840ea580a604a3f08402ebc018a6c00bf4c050f0c02a11e6c0800c03,0x1b09812ad8608ac8604b2b68404b2b58455a4c403dd948404b2b3c404b2b2c4,0x1818d8102d7aeb4acc50689e7cad39501bfe7cad39104b2b09418b4c09207ac,0x10bc0c08001aa2ec08001a60f91c080034703e7848dcd95028ec48dcd9124c9,0x1c020a4c046b0c02a17afc08003cf0bfec0800322c1c080039f05f7c08001ad,0x1840195a58403d6f48404ed838404ed828403d6f1840cd0d0a603d6f0842686,0x1d3d104d0c5d5d39102e4a393d2970286c080dbfd05f0a09420d3909203dcf6,0x1a1d3ed9503b2c1d3ed9107e3ceb4acc104ffeeb4ac8536c5d5d3d50184c5d5,0x102acade0e3ed03c881d3edd50389]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![46727168,36569088,0,0,18284544,0,0,101580800,130023424],![73138176,73138176,18284544,54853632,36569088,18284544,54853632,105644032,130785280]⟩
private def d4 : Tree := packed [0x10b92808001f202b6808001ee421cca80800911b88080028911b88080029542,0x1c40487828401add3863ec28604f9f1840fdc90a604f9f0845cc6c038a0c025,0x1eceeb4ac8104f9f0941bc1a09204f9f68402f1c5c208e58204f9f4c404a983,0x1a6808003df06a6808003a3420788a3a3add508dfe6bfa3d502dba79abc8506,0x1c401b9d38642f28602f391840ed980a604c2b0840c8d8052f6c04090c02806,0x105adb0941ddfe0920496e68403c5f5c204c2b4c404c2b3c401cfb48602f392,0x1d501d6809b83fd039eea9b83dd03c6e7de83d502f3a79abc8508b2ceb4ac81,0x109ab84e89d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![36569088,0,18284544,0,18284544,0,0,101580800,130023424],![54853632,18284544,36569088,36569088,36569088,18284544,27426816,105644032,130785280]⟩
private def d5 : Tree := packed [0x180800b2ec080184106c580800f099a808001f2099a808001ee4215e6808009,0x102f3b0c46a86c044b0c0280da9808001f204bdc0801811d7808001ea430da9,0x1d9b5c205b6a4c401eb96c603cb83c403cb82c402c2f2c602f3b1c409b290a6,0x10384a399e2d702a8e497f2d70c938eb4ac8105d5a0941fbd909205b6a6c401,0x1039f4309f9a2b4ddd504e485e5f3d504e28fb68bad228caaf3ad29a0eb8bab,0x1cff0a604c980c421cbc029e6c069c0c02909b9808001f24dc0801815c78080,0x109a6a09804d4a6c404d4a4c404d4a3c4048192c45382840ba2c604c981840f,0x1bbad10eca0a3ad0ba7f692d70ba7f682d702df8eb4ac8104d9b0941a8cf092,0x1a6c06bb0c02e08dc80800c06d0e3f9cdd505e592bbed07ef8784d3d505ef92,0x1a5f4c449b6c60382a3c403a7a2c47bc2c602f591c47dc0c401f7c0846bc013,0x18fb692d702c3cfb692cb05dad0941fdb809214c9c09803f096c401a495c404,0x1d53da78ed3d504c0ecaaf3b5048b84ab93ad028485b692db02e2caeb8adb36,0x1cf80800902aea3cd9d9541c8f6bd8102aeaad3dcc108afe4868dd541c99ebc,0x183c0c402a6a08409abc054b6c03980c02a0bb1808001f20bb1808001ee4213,0x1d5c205a4d4c401cee68603d5f38403d5f2c401faf28603a9e1840bafc0a601,0x17bcfb692d702faafb682d70b81aeb4ac8105d4a0941fb7e09205a4d6c40280,0x1a34209b6c396edd505f3a6b5a3d556ecf683b501a5ebbe93b501f9acf68bad,0x1c0a601c280c401fea08406abc04da6c03e90c02a0bb1808001f20fa1808003,0x1c40295e5c20597b4c40189d686048de384048de2c401d7928603c0a1840bfc,0x1f3ad01a5ecf692d70288eee2a2d70ad8eeb4ac8105ccf0941f8ef0920597b6,0x18003a3420993e396edd506b1c6b5a3d501fdaee2a3b5168aaba3b5019b8caa,0x18ac1c45380c402bbc08444c6c04ec0c02b08dc80800c099a808001f20d8a80,0x19804d7d6c436d5c204d7d4c451d6c603f6b3c40484c6048282c401c9a2c603,0x1d2d70388cab692d70188efb692cb0ca0eeb4ac8106cc909424d1c09203f0d0,0x1a4868dd50187878ed3d502ac8aa3e3b50783a6f9c3ad059485b692db208df2,0x1eb808003a319f58080039f08fb808001ee1685808001ea530da980800d0ce8,0x10ccc808003a319d68080039f09d8808001f2099a808001ee16a4808001ea0c,0x1ea0cad808003a319b78080039f0a96808001f209b9808001ee16c3808001ea,0x1c02a0c8e808003a319988080039f0ad4808001f209d8808001ee16e2808001,0x1f4c2c402b8b28401d6e286039a91840bc5e0a6039a90843bfbc072b6c04280,0x1b4ac8105c0b0941ec9c09204f0f6c402d2c5c204f0f4c44486c604acf3c401,0x18595f3d501bfd3a7cbad01ee8dafb3ad01e18680c2d701ccc6cda2d70c80ae,0x1b6a0840f9bc02fc6c057d0c02c0d8a80800c09b581d1fdd55bc9a7cbed0695,0x101a8b5820596f4c405838384058382c44cb28606b1c404aff1841094d0a604,0x1b692d745cdf2b2d701cae78c91078fceb4ac8105af80941de8f0920587a6c4,0x1069ac4868dd501fca7c0cd950794a78ed3d527e0a3e3bd0199caa3e3ad5cca,0x1d0841ccbc02ef6c00e94c05690c02906c580800f01c989ed8101fdead3dcc1,0x1b6c404f8b4c404f8b38404f8b2845f82860499b1840faaf0a6019fe0c402f9,0x195edced3ad6cc2f692d751c3f2b2d70990ceb4ac8105abb0941dd4b09204f8,0x180c02a04ae80800e089ee4868dd554aab68bed06eda78ed3d52aa0ebabbd01,0x102ceb2840187c28603f3b1840ea0a0a60196a0c402dd908407cbc037d6c04f,0x1b4ac8105b9c0941ea3809204fb86c402ab95c204fb84c404fb838402acc2c4,0x106dba78ed3d51bcfb68bad01f3caa3e3ad019b8ab692d774adf2b2d709b78e,0x1f7d0a604aeb08412ebc037c6c00384c05880c02b08c1c4868dd52ccab68bed,0x1bcc604c596c401cb95c4058ce4c4058ce38403d9a2c401b3c28404aeb1840f,0x1abdadd8103dd879abcd5048ca79abcd14c8eb4ac810591f0941cc7809201b8,0x106f4c78ed3d501bcedced3ad248df2d2d713eab692d70eedf2b2d707e9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![36569088,0,18284544,0,18284544,0,27426816,101580800,130023424],![54853632,18284544,36569088,36569088,27426816,18284544,54853632,105644032,130785280]⟩
private def d6 : Tree := packed [0x112b4808001ea10fa808003a319d68080039f099a808001ee11f6808001ea53,0x1ee12f2808001ea10bc808003a319988080039f19d68080019d09d8808001ee,0x101ee13b0808001ea0ffe808003a318da8080039f19988080019d0a96808001,0x113c48bc013c486c0140fc0808003a3189c8080039f18da8080019d0ad48080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![36569088,0,18284544,0,27426816,0,27426816,101580800,130023424],![54853632,18284544,36569088,36569088,36569088,18284544,54853632,105644032,130785280]⟩
private def d7 : Tree := packed [0x1800908dc80800c04ae80800e11f6808001ea410d8a80800b15e6808003cf41,0x18cc04ae6c03ee0c02915c7808003cf0da9808001f208fb808001ee43168580,0x1bfc6c603a7d3c403a7d2c401ece2c602faa1c40a8da0a646e0c402b3c0840b,0x1849582df0ce8aeb4ac8105e3d094208cf09204e7868401e5b5c205e3d4c401,0x1410abf82b4ddd503d6c5e5f3d547e7cc93b504a9a4c183b561c1b2bbad04d6,0x103ded1c401c1840dd9f0a603e09084069cc02f86c05290c02b0ceb808003a3,0x104a2d6846edac602c1e5c204bcf4c4018af6c604a0e3c404a0e2c401cbb286,0x1ad01acc098d2f701eaa5b692df08ffaeb4ac8105b2f0941dfea0920188f6c4,0x1808001ee4316858080090888e3f9cdd507e0c784d3d568aaeb9bad51c3ced3,0x181840a97f0a602fdb0845296c02fd0c02a15c7808003cf0da9808001f208fb,0x105ebe4c40188a6c609f68602fdb38402d3c2c42a82840192928622b1c402db,0x1a4d0a692d70ea2ceb4ac8105ebe09420b9f09201fdb6c40292968402a3b5c2,0x1eb808003a3410bd7c2b4ddd501b884c183dd05dcc7cc93b5028ec49582df03,0x102c3b2c402c3b2840586d18412baa0a603bc908403abc02796c04fd0c0250c,0x18eb4ac810586d0941c88c0920586d6840190bac67d95c40586d4c40586d384,0x1410af380800b08dc80800c08938784d3d5079ec5b3ed9505ecaeb4acc101bf,0x12cb28604bda1c40fe490a604bda08405abc02ef6c05ab0c02c148d808001ea,0x10196b09802d9f6c4028fe68463eac601f3b5c405a0b4c404e9d3c404e9d2c4,0x1c3ad6dc4abc2df0aeeabc2d7088bcccddcc1388eb4ac8105a0b0941d97b092,0x1fd8080039f4141a396edd5088bc6d1fd9505f986b5a3d56dc8ced3b558e6f9,0x104c7e3c404c7e2c437928604c2f1c40ff890a604c2f0842fb6c05af0c02c17,0x11cf6e0920188d09803dbf6c4019e96840186aac601fc85c40592c4c432a6c6,0x1b56c89b2d3b52ecfeb9bad4284abc2df3ac5b692df08a98ccddcc1059ac094,0x101dcc02ee6c048f0c0290aa396edd508a986d1fd9506a4a6b5a3d505919da3,0x19ca58404c1b48404c1b38402e192c401e0b28403b191840fa5b0a604c1b084,0x1dcc103bde8ccd39505bca0941eb2b09240b6c404818684379a8601e5f5c401,0x180039f4175e3ced3f501f5eab693dd0288f0f9c3d509b985b3ed950af8cccd,0x108fcc02ed6c00dc48052f0c02a0fa180800b08dc80800c04ae80800e15e680,0x1a4c47cc6c603f283c403f282c42df2c64ed28603f281c40e92f0a603f28084,0x1abc2df0abceeb4ac8105b5a0941e8be09203e6d6c40187f684029fc5c205b5,0x180039f4208fbe396edd505e986b5a3d501a18986b3b501e5e6abb3b502bde4,0x1029be1840cfd80a603b690842dc6c014f4804ee0c02b13cf8080019d13cf80,0x10285e5c2059eb4c401e8a6c603b693c40382d2c433c28401e8a2c6019ab1c4,0x1f682f703c1c2f692df0adbeeb4ac8105c6d0941eebe09202b396c402eba684,0x111b880800f0996a396edd50682c6b5a3d501ebe7f683b501e4e785b3b50f82,0x18403b492c40191b28404c5c18410c2d0a604c5c08412f6c006c4805bd0c024,0x18eb4ac8104c5c094199ee0920bf4809804c5c6c404c5c4c40191b3c403b493,0x103a1808402dbc01ac6c01984804b90c02806a7e4868dd507e7e78ed3d50185,0x104ac86840383958477b4c403b4d48404ac838404ac828404ac81840fe680a6,0x1d708e3c3cded9508b3aeb4acc104bc8798d3950598c0941cebd0920397c098,0x15a80c02c0fa180800b08dc80800c019aa4ab93f501d985b693dd01b7c0b693,0x1ebf3c436938404a1f2c45ce28604a1f1c40fc190a604a1f0842ea6c003a480,0x180809201ccc09803edb6c40191a68401979ac601fd95c4058384c45ce6c603,0x1e6b5a3d5508ee2a3b572aaaba3b501b9c5b692df08938ccddcc1059c90941d,0x18059a0c02f13cf8080019d13cf8080039f4228a396edd5089386d1fd950695,0x1c4049792c467928604e1c40492b1840fed80a6049790841f8bc024f6c00e94,0x1e09419ebc09204cba09804fea68471aac60296a5c40595d4c46796c603c5f3,0x1b501868bbe93b501cea2f692df5d91c094c951b192d4c30798eccddcc105a4,0x14ed0c03004a396edd5079da6d1fd9501a9f39695950698e6b5a3d5778cf683,0x1c4938415d2c404aeb28404b6f18410bdb0a603c180840ccbc024c6c00c8480,0x180dccf05b4e0941dbfc09204c4f68401d3a5c401d9858404d4c48402e68604,0x1ed9111c1e79cd708e9818cd10a83cccddcc542eccddcc10484c8ccd39108e0,0x101bca5b693dd01cbc0b693d720ecaaf3b51aadab95a531a5b3ed9508c085b3,0x10189a5b683f5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![36569088,18284544,18284544,0,18284544,0,0,101580800,130023424],![54853632,36569088,36569088,36569088,36569088,18284544,27426816,105644032,130785280]⟩
private def d8 : Tree := packed [0x101ee42168580800908dc80800c099a808001f211f6808001ea420d8a80800b,0x1a28603bdb1c40bf2c0a603bdb0845e96c03f80c02a0da9808001f208fb8080,0x19ee6c402a0d5c205afb4c401f286c603bdb3c402d7d2c465d28426e2c601cb,0x1a3b538cab692d7038acdf2b2d70b93ceb4ac8105be90941ebcc09210dcc605,0x101f20ceb808003a3420990e2b4ddd506acc5e5f3d502d08ea1f3b50194a8bb,0x101fad38601e4928604a4a1840ed2b0a604a4a0843bf6c03bb0c02a09b98080,0x11cbdd0920581968402aeb5c2058194c45cf686038283c401a2a38404a4a284,0x138ca8c83b53bea92c2d77e8de3b2d703f5aae78c8505d1ceb4ac810590a094,0x18446a6c046b0c02906c580800f07d8c3f9cdd507a4c784d3d50181a0a3e3bd,0x1e38402b48604fdc28401b1a3865fe28604fdc1840fefd0a60196a0c403e9e0,0x1d2ceb4ac810580d0941be6f092058086c402e3f5c2058084c4028793c402f8,0x1c02b06fc84868dd502cab693dd03e6f9c3dd08c6e78ed3d502e2cae78c8505,0x123f48604d8f28401acf3865db28604d8f1840fe590a604fcd08446c6c04090,0x18690941c85c0921596c404e7c68460a5c409d58404fcd4c47b83c40481d384,0x1dd07de878ed3d507aca4c0ed9502d9eae78cc522ceb4acc105cdeeb4ac8105,0x1dc80800c0d8a80800a099a808001f215e68080039f4224aab693dd36a6f9c3,0x11199808003a315c78080039f0da9808001ee11d7808001ea530da980800d08,0x1ea10fa808003a315a88080039f09d8808001f20dc8808001ee11f6808001ea,0x101ea10db808003a315898080039f0a96808001f20de7808001ee1295808001,0x180c02c10bc808003a314ea8080039f0ad4808001f20e86808001ee12b48080,0x1b9c2c405edf38602fcf2c629c28604a5d1c408ea80a604a5d0840197d6c02a,0x11ba0b0922d9cc6048496c405e684029dd5c204b794c401fdc6c602b9c3c402,0x186c3b5019287ccb2db02c6a7bae2db0bdbeae78c8501f7aeb4ac8104f3f094,0x182a08449c6c033b0c02b08b4a1d1fdd505b7c595f3d501e08dfd83b5029bab,0x184c401f3e686038a93c4038a928402808386028682860482a1840b9ff0a604,0x18ae78c85078deeb4ac8105c2a0941ed3e09204fe86840185a5c258f58204fe,0x10289efb683b501ddecaaf3b501a1aab692db02828df2aadb44afb692d70480,0x104d1a1840fdaf0a604d1a08452e6c02db0c029098fe4868dd505b1878ed3d5,0x1c276958204d1a4c40190878633f68604d1a38404d1a28403d0b38601e0f286,0x1950580eae78c8502a0aeb4ac8104d1a09419dfd09242c6c4048ee68401d2c5,0x1f0a604eed0840180a6c02980c02a06b884868dd507fbe78ed3d502a0879abc,0x1820498f4c401c3f68602d583c402d5828404bf938601ad928604eed1840983,0x1db08fea9818c8504c5aeb4ac8105b1e0941df880920498f68401a3b5c26cf5,0x18dd501abc0b693db04c3878ed3d501aeafb683b501d9ecaaf3b50387efb692,0x10995e486]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![36569088,18284544,18284544,0,18284544,0,27426816,101580800,130023424],![54853632,36569088,36569088,36569088,36569088,18284544,54853632,105644032,130785280]⟩
private def d9 : Tree := packed [0x1800a11b880800f15e68080019d099a808001f2099a808001ee4315e6808009,0x1918404b4908442b6c046c0c02904ae80800c08dc80800c04ae80800e0d8a80,0x18403dcfac6028595c201fcf4c402d5c6c60384a3c40384a2c401a5d28604b4,0x1a0b692df02998fb692db0aaa8eb4ac810694b094229bd09201d2f09805d9e6,0x188c4868dd506aac78ed3d501e0eab683b5029988ab83b506cfa1d68aeb02cb,0x1c404aae28479838644e28605a4e184049be0a605a4e0843ca6c04cc0c0290a,0x19a8798d39505cd80941f8f809205a8968405a895c401aa84c47db6c604aae3,0x101dee79d9aeb07f2c3cded9501f28ae78cc502a2ceb4acc105a6aeb4ac8109,0x10583e1840ffbd0a603f5e08457e6c03a80c0290290a5b6a2eb04d78aeb9aeb,0x1840583e4c40184a7862fd68603f5e3c4018e83840583e2840184a3862fd286,0x1acc105aeaeb4ac8106fae5e4d3d502b885e4d3950583e0941bf8c0920583e6,0x1a08455d6c032e0c02c038ce1e79dd5049fa1e79d950288c79abcd502f18eb4,0x184c402f0e3c402f0e28403cca3860ad28602c4b1c402c3e1840992c0a60588,0x1cddcc103aaaeb4ac8105c480941edda09203c3e684019ffa86029eb58403d0,0x1fdefb6a2db31afb692db06a185b3ed9504e6e5b3ed850798c9818cc503efcc,0x1e0a605b0a0846eb6c02fc0c02c03b985b683f509a4ab93f501beccaaf3b503,0x1f2f58402d994c402d993c402d9928403e093864291c404daa18437a18608c7,0x103bda9818c8506dbceb4ac8101f68798d38505c5d0941ee6b09203d8968401,0x1b693db01dae0b6a2fb0ab2e3cded9558c79abcd3048389818cc516879abcc3,0x180a605c5e0844ad6c00d84802e90c02d02b0a5b683f501c584ab93f503abe0,0x1c4c4029fa3c446a38402e5c28402f5938601c9c28602e5c18401b0918608ef,0x1ac813b8798d38505c0ca80d28305c5e0941ee7909201c18684019bc58402e5,0x1a5a3cded9551a3cded8504c08ae78cc566ceb4ac9101aaaae78c8503b8eeb4,0x1d6808003cf099a808001f20d8a808003a34304aaa5b683f504aaa5b693dd0a,0x1dfb284028aa38601d1f28604dfb184108ae0a604dfb0843286c042a0c02919,0x104dfb0941aae8092429c8604dfb6843695c404dfb4c401ee93c402f1a38404,0x1ed95039ba5b3ed8501c8cae78cc502cc8ae78c8503a88eb4ac8115a8ccd385,0x108d2a78ed3d5039185b3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![36569088,0,18284544,36569088,18284544,0,0,101580800,130023424],![54853632,36569088,36569088,73138176,36569088,18284544,54853632,105644032,130785280]⟩
private def d10 : Tree := packed [0x180800a08dc80800a099a808001f2099a808001ee4215e68080090d8a80800f,0x1c6c03580c0220da9808001f211d7808001ea420da980800b1a9480800c04ae,0x19be5c203b5a4c401c6d48404fbf38404fbf28410fe90a603d7a0c413dbc05e,0x107a8a2b4ddd50987a5e5f3d508f7ceb4ac8104fbf0941bcd809204fbf6c403,0x123dbc01bb6c018c4c05eb0c02306c580800f09b9808001f215c78080039f42,0x1a3f09804d2c6c404d2c4c404d2c38404d2c28404d2c1840ff0d0a604d2c084,0x14ca0c02406bcc3f9cdd50881e784d3d50289eeb4ac8104d2c09419e780920a,0x184b4c40584b3840584b284028a8184119af0a60584b0842afbc051e6c054c0,0x1c0ed95029bceb4acc105b4eeb4ac810584b0941bfbd0920584b6c46695c405,0x102b7818407db90a604cd90843ff6c03584c043e0c02c08bcc784d3d5078bc4,0x19304a1a798d29106c9a09423c2f09204dad6c402b7848405b6938405b69284,0x1c3cdecd104acaeb4acc531aeb4acc102ee8eb4ac811b81c8d29704acc1c8d2,0x103c7acdb9bed04ee83cdedd50399c3cded9504ddceb4ad812f83cdecd502ea,0x1c0c402abc062c6c037b0c0261ec2808002954103dda09b9bef0180a78ed3ed,0x18204f1c4c404f1c38404f1c28402c0f38601caa28604f1c1840fc1c0a604f1,0x1d50581eccddc850390eeb4ac8104f1c0941b92d09204f1c6c402cd85c20dc5,0x1c0a604f7b0c467f6c038f0c02d1a94808002954106e4e4868dd508b3a78ed3,0x1b4c425968604f7b3840182b48603f5828402bad38601cf928603f581840fd4,0x1acc103d1aeb4ac8101fba798d2950589a0941c9790927ad6c403de968404f7,0x1cdedd5028ca3cded9503becae78d8502e4a3cdecd501b6eae78cc501afeeb4,0x18001a90d8a808003a3430183e5b693dd01a4e4ab93dd0588e78ed3d502e183,0x10497a08419ebc014b6c02aa4c06180c02a06c580800f099a808001f21ec280,0x104e7c6c402add58204bba4c404bba38404bba2842482860497a1840e96b0a6,0x1ebabbd5be2f692d744e3f2b2d70386aeb4ac8104ed90941afaf0920abd8098,0x1c02604ae80800e2686818bed2da581b3ed07bda4868dd506a1e78ed3d54b80,0x10590d3840590d28401daf18411b1f0a60590d0840eebc02896c01784c053e0,0x1acc105f2ceb4ac810590d0941cc08092039dc6c401f3a68418b5c40590d4c4,0x18001a90fa180800342019ac4868dd508d6878ed3d505fc84c0ed9501eeeeb4,0x186e2840586e1841190d0a603fec084189bc02986c01ae4c056c0c02a1a9480,0x189b09256c098029ec6c402e8b68402c5f58403aa94c401dce4840586e38405,0x1cddcc5088ecccddcc104d9a6bed3d50fc6bed3d103db87f2d3950586e0941c,0x10fe390a6058690840ecbc047e6c03a90c0251982da9dd106f1a4c0ed951e8c,0x1e4d391058690941c85c0920586968403aee584058694840586938405869284,0x1910988aeb4acc507ceb4acc1188eb4ac8103aee5e4d3d519e5e4d39505eee5,0x107afa1e79d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![36569088,36569088,18284544,0,18284544,0,0,101580800,130023424],![54853632,73138176,36569088,73138176,36569088,18284544,54853632,105644032,130785280]⟩
private def d11 : Tree := packed [0x1099a808001f211f6808001ea420d8a80800b11b88080028911b88080029542,0x1c404eeb3c402b093866dc28604eeb1840fb7e0a604eeb08473e6c02ee0c024,0x19abc85058dceb4ac8104eeb0941b81d09204eeb68401f1b5c267b58204eeb4,0x1c0c024099a808001f215e68080039f4206e0c4868dd508ae878ed3d504e0a7,0x1b4c404d0b3c403efb38601b2b28604d0b1840fd880a604d0b0840188a6c02b,0x1e79abc8503a08eb4ac8104d0b09419db809204d0b68401dae5c26db58204d0,0x106b6e4868dd507fac78ed3d507de]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![41648128,0,10158080,0,23363584,18284544,0,101580800,130023424],![54853632,18284544,23363584,41648128,36569088,31490048,49774592,105644032,130785280]⟩
private def d12 : Tree := packed [0x1e0c401d8f08427ed8054e6c051f0c02909f780800c05f7c0800f0bef80800f,0x1b09204aaf6c401fe958204aaf4c404aaf3c404aaf2c45ca2c603cca1c401eb,0x1d3a915efd482d30298a6e3faab0fc5ceb4ac8106a7e080dad706d8c0942596,0x1f2c0800c0db183a3add516e580a3f501f5a396cbed049dc8f08bbd04efb3ad,0x1c40181e2c603a281c40aaef0a602f2c0c42fb08428dd8056a6c050e0c0280e,0x1a080dad705e6e094209e909205ba96c402aba58204a3d4c404a3d3c404a3d2,0x10283c58093ed02b4c6bfa3d502a6c8f08bbd5fc58c83bd0cc8eeb4ac8104b0,0x1d4c04ac0c0270dd7c08001ad0cbcc08001aa0696c08001a6430ae9a3a3add5,0x102e6a4c46bd48403d1e38403d1e28403d1e1c40c8a90a603d1e08413c6c02d,0x1eeceb4ac81038be080dad70597d0941ce7809209b2e0980597d6c402cf8582,0x10e09f780800c09faa3a3add501da8580a3f502d5aab693dd01a3e6bfa3d506,0x1c4048fb2c402c392c602dda1c402dda0c404bbc062f6c047f0c02b0bef8080,0x1ceb4ac8106d6c094258b809201a1ecc603fee6c405b0d4c4019186c603ff83,0x190aaa3e3ad04ac848482db02c386e7d2d7018ecfb692cb01e5cae78cc10cc9,0x1440ad9a3a3add501e5c7febd9502d3c6bfa3d562a2d7f3bd02eeeb9ac3b507,0x15c86c04680c02b0ea5808001f207ff808001ee0bef808001ce1781808003d5,0x101c1c6c60482b3c40482b2c402b3e2c6039091c40b88b0a6039090c408cd80,0x1c0ecc107c6ceb4ac8105d8f0941fd190927dccc603eb96c45ba68405d8f484,0x1c5bdf3d501eae387b3bd01c28cdee3b501e4cbd7e3ad02eccad482d704a8a9,0x1ff808001ee1781808001ea450ea580800d05b9a283add504a8a7febd9505f8,0x1fd8012abc06296c041f0c02b0bef808003df0ea5808001d110db808001a907,0x12be6c60485c3c40485c2c401a5b28602e7c1c424b1840af9b0a6038bf0842b,0x1f4c580a2d70cf7eeb4ac8105dad0941fdae09205a3868402bd958204b1a4c4,0x1d50295ca80abed03ebc5bdf3d501e2a2d7f3bd68cfbbc3ad02b9c3f3e2d701,0x103f5b084169d8052d6c03890c02a07ff808001ee4117818080090aaec283ad,0x1f4840195d68603f5b38403f5b2c437c2c85e82864ff1c403a5b1840deed0a6,0x1ead482d70aebeeb4ac8105ac90941dd8d0920595a6c401dc95c277e582058a,0x1ef808003df4108d7e283add507a885bdf3d502aba387b3bd01c3a6e7d2d77c,0x18404e0a2c404e0a1841194e0a604ecd08416fd802696c00694c058f0c02d0b,0x1941bd7d09202d4a0987becc601c3e6c403c2d6840195b5840587e4840587e3,0x1d533cad482d70797abfacd81078ce6dadcd5238e8de4d136a98dd3a1058aa0,0x10c11e6c0800f1cc3a3add521cee4e5d509cab693dd16a6f9c3dd078be6bfa3,0x1908455f6c038d0c02b0ea5808001f207ff808001ee42178180800909f78080,0x18404e8e48401c196c603a7d3c403a7d2c401d6c286039291c40b8fd0a60392,0x1069d89c0ed81079daeb4ac8105ebb09420b7e09201b58d8601a1f6c404a1b6,0x1bdf3d521a4d79bbd02e8e387b3bd2b8bd7e3ad01fdc0eba2df02e4edcef2d7,0x1e08438c6c04e90c02a0bef808003df410782c283add503b3898bdcd504cca5,0x1a68403c7c58404e2b4840491f3c40491f2c45e92c603b3e1c40bb2d0a603b3,0x18cadcef2d703ef89c0ed8108f7eae78cc105cff0941f9fc09201f7cd860599,0x1951ca396cbed02aec6bfa3d501b982d7f3bd01a4aaa3e3ad01bec0eba2df02,0x1c404a9a1840ddca0a603eb908444a6c04090c02b01c683a3add508f7e7febd,0x1e0bd8613fc8605a9d68439ba8602d5d58404a9a4841193c40498938404a9a2,0x1d386dadcd504f8eae78cc103d3e5e4d3d53fc8ccd39505a9d0941dcad09201,0x14501d4a580a3f501cbe0eba2df358dcef2d704ddc5b3ed950893e9c0ed8104,0x12b0ed3c08003df13bfc08001a9059ac08001ee149cc08001ea1189c08003cb,0x1c601f383c401f382c40190a28601f381c4068cf0a601f3808474b6c020a0c0,0x1d1b0920183cd8604f9968436cb8603f9da8602a7a58403b4c401efe4845f86,0x182f705ffe7b0e2df029887878d850af2e7878d810bf0eae78cc105c1f0941e,0x104f68580a3f501bfcf97f3d50cc0d4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![41648128,18284544,10158080,0,23363584,18284544,0,101580800,130023424],![54853632,36569088,23363584,41648128,36569088,31490048,49774592,105644032,130785280]⟩
private def d13 : Tree := packed [0x1bda1840c99f0a603ec80842bbd805ea6c048d0c02805f7c0800f0bef80800f,0x1bed09205a3f6c4039ee58203a3a4c448e48403ec83c403ec82c402aee1c401,0x1b693dd3ce6bfa3d50180cfbbc3d50cfeaeb4ac8102efe080dad705d5c0941f,0x1c005e4b0c02c04fbc0800c09f780800c0b97a3a3add50281a580a3f50392ea,0x1c402d2e28409b4c286258681c402e0a1847eaca0a627e6a0844c9d8004dca6,0x14c99b09806e28cc603f4d6c42cdee68405d3a5c4319ae4c427e6a3c42593c2,0x1e6e7d2d706f3cad482d734a1ebfacd8134a1e79abcc533868094029bcca092,0x1048cd0844bb6c038d0c02c1e9483a3add53cd1c6bfa3d512e9858c83bd0ae6,0x1e4841d83c403efd38402feb2c4018ea28446f3861dd286048cd1840d81c0a6,0x102c7ceb4ac8105d6b0941fc3b09201deec860498968401c6d58403a1e4c46a,0x193dd03cecfbbc3d52e8a80c2d7018de8adfd850a9f8bfacd810bace593fcd5,0x104d8e1840fc8e0a604f3e0842d8056e6c033e0c02c01dea580a3f502dc8ab6,0x18604f3e68401eaa4c40389c48404f3e3841b848604d8e28401c3d38651e286,0x1e7838dbcd503e38eb4ac8108a5e4f1d3d504faf0941bc780923d8d8601c28c,0x107411baab693dd2986f9c3dd018bc0d4add50387a8adfd8504d9ebfacd8106,0x18401b5c38626928604b0d1c40df480a604b0d08454d6c041c0c02e12958080,0x18604b0d68402deb58401dc84c402d4e48403bcf3c473e3840192d2c4039e92,0x1c79abcc520aeb4ac91018feeb4ac8102a2e8fed38505ac80941dd7e0924bdd,0x1d4cab693dd02beefbbc3d501b3a5f49d9509b9a5f49d850984aae78cd101d3,0x10187e580a3f501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![36569088,0,23363584,0,18284544,18284544,0,101580800,130023424],![49774592,18284544,36569088,13713408,36569088,36569088,49774592,105644032,130785280]⟩
private def d14 : Tree := packed [0x1cbc046a6c04090c02c0d8a80800e0ab5808001f24114cb8080090bef80800f,0x19494c401a4f6c602e2b3c402e2b2c401b7a2c602d081c412d0c402bdb0840c,0x1ce8482d701f38ae78cc105d8b0941fcea09214bfd0980487a6c40184a5c404,0x1953a86dcd3d54ff383f3b50293d08fa3b505c4e5c4a3ad05a0848482db02ee,0x101f2410ea580800b0d8a808001ce413c88ff9cc108eea3c89dd502af88e0cd,0x1c4038792c602e3a1c409e9b0a60290f0c452b0845ef6c03fb0c02b0dc88080,0x19420a1c09201b59cc604b5a6c40ab4c405dd848402cac6c6039fe3c4039fe2,0x18b91a5f3b579a9e293ad03a48cdbe2d7049289818cc107d3aeb4ac8105e7b0,0x12d05f7c0800f05e8c2a89dd50492899ebd9505e685dbf3d5038483b583bd02,0x17fc2840392c601ad91c40296c18407b7b0a603e3908407c6c02795c04fd0c0,0x1941a9bf09214e190980589d6c44ab58203dbb4c420c6c603c5e3c402c6a2c4,0x1038c8bc48bad02cd879db2d703c7919da2d34988ced4c93be68dc4c30589d0,0x15080c02d08f3a0800f08f3c3c89dd529cabebd9550a6dcd3d5028fc6dcd3b5,0x1c403bae2c401a6f2c6039a81c40bf5d0a601c0b0c401d9d0842d86c010a5c0,0x1920191bd865ecc8605cbd68403cd95840191f4c403af9484018696c603bae3,0x1bd41cbc48bad02b1cad0b2d702b1cad0a2d70bd7cbfacd8105cbd0941f87b0,0x1c028a6c050e0c02d018dc3c89dd509b4e78cdcd501fcc6dcd3d502ffa4848b,0x1f58403ffe48402fff3c4048182c406b28603f7e1c409b6f0a6038aa08407cb,0x1890eecaadddd8102ea85c7d2cb0684f0941cdcc09202e2ad860684f684058a,0x1cbe4848bbd12cbc48bad03c68e8482d751ae83f2d70188d286f5a16091eff5,0x1df0ea5808003a34370a3c89dd501dea0a3f4d709b1e8a3acd51cc6dcd3d503,0x1c067c6c03ff0c02f0df6c08001d1410df6c0800d0ab5808001f20ea5808003,0x18205fde4c4028ef6c603f3a3c403f3a2c403e9e2c60298b1c40298b0c414bb,0x104b0e080dadb06bde09421dcf09201c9dcc601dee6c402d9e6840bd5c238e5,0x19593ad02bfe880e2d70280c7e6b2d7538ecbd4c92d8a80a4c30dfc8eb4ac81,0x194e2968dd516c7d9cd9502efc5ccf3d502f8e5ccf3b5019caed9b3b507e6c8,0x18404c8d2c474d28603e2a1c40ea0b0a603e2a08414ad801f96c054f0c02c0b,0x19206dff09802e2d6c40287868401b7d5c403c994c401abc4840eb6c604c8d3,0x1bd01ccc8bcc3ad0194eab692d779ecdbe2d705f5cae78cc1059bb0941cfbe0,0x18001ea560d8a80800d02fc83c89dd505f5c99ebd9504cbe6dcd3d558a2fbc3,0x1808001ea10fa808003a317a08080039f0d8a808001d10bd0808001ee11f680,0x1f2808001ea10bc808003a316e28080039f17a08080019d0c8e808001ee12b4,0x10ffe808003a316a48080039f16e28080019d099a808001f20ccc808001ee12,0x1a315e68080039f16a48080019d0a96808001f20d8a808001ee13b0808001ea,0x114cb8080090d8a80800e15e6808003cf4113c48bc013c486c0140fc0808003,0x1c409e080a603ddd0840b8bc032a6c050d0c02e0af380800e14cb8080019d41,0x1b38684288b8604f2a58405bac4842296c603baf3c403c4d2c455b2c60391b1,0x1df0c8ceae78cc10183d185d2cb70a798d2c305f2c0941fefe09201b5a09804,0x1fd9501dda0b683d7029bb0c3f3b501b4ee80d3b501ddcadfabad01cde3b5b2,0x12894c08401b2ebc0049e96c006b5c0c02f23c2e3f5b523c2e4859d0b9ea7f1,0x1afa58433d0c48402f7c6c621f4f3c425abe2c406d9d28621c9d1c4559ea0a6,0x1f986bed2c33b8c909402bfacd09211fef09804daac862a93e684028ebb862f,0x121d2d08fa3b507c4a5c4a3ad04e7e3b5b2df7798a9f48cc115e5addae2cb09,0x14102c6c5a3f5b502c6c5a4859d718ba8e0cd9516d0e3b583dd0dbfd383f3b5,0x1e1c40def80a603dd8084088bc029c6c05390c02f10eac0800f0ea5808003a3,0x10587b6844a95c403a7e5840595c4844186c603f7b3c4048d92c47bb28603d2,0x1c9c0ed81128ecbd4c932ea80a4c309bd8ae78cc105c990941dc8d09262ed86,0x1d50192e1f8f3bd69edfe93b574e7b9f3ad0180b08ef2d701d4d3d592d701c5,0x1840484908417ebc021d6c051e0c0304086b9a5b509c1e8e0cd9503aee6dcd3,0x1fd860691968411bb8604d3aa86049f85843ea484039ba3c404de92c403d3b1,0x19bcae78cc153c796f3a961ea99d38107eaac9db2cb06a9f0941be5e092049f,0x1a504c687baad95088e87baad9105bae7baad851d8ecbd4c902be8a80a4c30a,0x1e4f5d3f57eadc38bad028fa1b9c2f710829ae2f702acc5b692df02d388f5c5,0x1f2e0a603cdc08404abc03fa6c04bd0c02b0ea580800b15e6808003d54103ac,0x1d1bc8603cdc68416fa8605ce858404baf48402f8b3c404b5a2c403cdc1c401,0x18cd503cd89818cd17ec9818cc10690caaff2cb0686a09421cdc09279ed8601,0x1ab93dd02b1c4ab93bd03eab1b9a3b501cfcaaba3ad0e8089c0ed8107c0e981,0x190a603e1c08420cbc03ce6c04ca0c02b14cb8080019d14cb8080039f4270e4,0x18603e1c68405d1d58404e1c48402a8a3c404a6b2c40180828603d9f1840390,0x101e4c9818cc51786e4b2e305d4e5c7d2cb0684b09421c3809279cd8601ccfc,0x1f503aea4848bbd03fb80b683b7019989e293ad0dfbe9c0ed810aa4a9818cd5,0x10ee483f3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![36569088,0,23363584,13713408,18284544,18284544,0,101580800,130023424],![49774592,18284544,36569088,27426816,36569088,36569088,49774592,105644032,130785280]⟩
private def d15 : Tree := packed [0x101d10df6c08001ee420df6c0800d0ab5808001f24114cb8080090bef80800f,0x18402cda28602e2818409dd80a602e2808435ebc07dc6c033a0c02b0df6c080,0x1e0921eccc60590e6c40281c5c205afb4c402c3f6c602ebc3c401eca2c47fa2,0x1ad0183acc3c2d703daaa80a2d70c93eeb4ac8103ece080dbbd05d8b0941fce,0x13b80c02a0ea580800b09e8e2968dd505cba5ccf3d5019b90f8f3b5138cdb83,0x1e38403bbe2c401cae2860ab1c403b1b1840cad90a603bbe0843df6c019d5c0,0x180941efec09205a7b6c402a4b582028ab4c402fc9484018186c649f68603bb,0x1b2e5dbf3d50395c3b583bd02838ab692d701d4acdbe2d70bbaceb4ac8105ca,0x18410dfb0a604b6d0841bcbc030e6c05c80c02b0d8a80800e09aa82a89dd506,0x1f686c402f3e5c405a094c420f68604c4d3840491e2c432f2842ef28604b6d1,0x1f1b3ad7ece83f2d708f6cae78cc118eeb4ac8105a090941d95f09215f09804,0x1c02905f7c0800f08f6c8e0cd9504d8e6dcd3d5639383f3b554908fa3b51c8b,0x102bbb384048ee2841fe28603ef81840ed090a603ef808401d6c02fc5c050c0,0x1c3f0941995d0921096e09804c3f6c4029fe58201d8a4c402b6c48401d3b3c4,0x1e3c89dd505f0e6dcd3d54be4848bbd3fd3848bad55879db2d755879da2d704,0x18405e2860393b1840ed990a603f1b08404abc01e86c01995c04ab0c02c078a,0x1b09862dc8604dca68402c9e58403f7948405e68603f1b3840186d2c402ead2,0x1848bbd01d5ee83f2d70b86abfacd810b86a6a7bcd505c390941ed8a09202d6,0x1808003df0ea5808003a34302f1c483f3f501b0c48483dd01cde0b683d70ea4,0x1802bbbc072e6c03af0c02b0df6c08001d1410df6c0800d0ab5808001f20ea5,0x1b6c603c4d3c403c4d2c402a492866ae1c4028f81840ab9a0a602f9e084098d,0x10beceeb4ac8105d290941fabd0921bfcc6058286c40299f5c2059df4c401d9,0x1d5068ee5ccf3d503b2e2d493bd0195edd6e3ad02858880e2d7028be7e6b2d7,0x1828622e8a1840183d7d0a622e8a0840a8d8036b6c0088ce0c02c09c9a2968d,0x190a9e092019deec09830fbd6c40882a58226a4e48426db938426db92c403f3,0x1dcd3d50981a4f5ebbd13cdfe93ad12b4eab692d709f28cdbe2d73182b09402,0x1a287c3dd179ac8c0dcc12edae3c89dd5179ac99ebd9509a3c3c2fbed249f86,0x18a808001d10bd0808001ee11f6808001ea560d8a80800d0ff980978dd503d7,0x117a08080019d0c8e808001ee12b4808001ea10fa808003a317a08080039f0d,0x19d099a808001f20ccc808001ee12f2808001ea10bc808003a316e28080039f,0x101f20d8a808001ee13b0808001ea0ffe808003a316a48080039f16e2808001,0x113c48bc013c486c0140fc0808003a315e68080039f16a48080019d0a968080,0x1d28403b2e1840ffee0a604b4a08410cbc03096c04be0c02e15e6808003cf41,0x183809204c7a6840485a584058da48441a7861ab68604c7a38402ffd2c401c7,0x1d484c7478ae78cc508beaae78cc1018be5bcd3b504a1a9d8d3950598e0941c,0x1dd018780b683d70792a6e79d9570e6e79d910182c88dbcd119d19d94cd10af,0x13cc7d2c3dd63e5cef3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![36569088,0,23363584,27426816,18284544,18284544,0,101580800,130023424],![49774592,18284544,36569088,54853632,36569088,36569088,49774592,105644032,130785280]⟩
private def d16 : Tree := packed [0x101a90df6c08001ee430df6c0800d0ab5808001f24114cb8080090bef80800f,0x111a0a0a657a0c402ceb0842d9bc075f6c027b0c0230df6c08001d116d2c080,0x104f480941ba0d09204f486c402c1d5c25ea58204f484c404f4838404f48284,0x1c01885c051f0c02905f7c0800f07a4e2968dd50982e5ccf3d50982eeb4ac81,0x1d98604f3f48404f3f38404aad28404aad1840fb8d0a604aad08411fd801ad6,0x1e2ceb4ac81758b91d2a104fee0941bdcc09204a0f09804fee6c402c7a58242,0x1c02707e8e3c89dd56ba48483dd06b886dcd3d501a8879da2d744a8d48ca105,0x1048bc48402abd384048bc284048bc1840ec9a0a601efa0844086c065c033d0,0x1d50289ceb4ac8105d2e0941fafa09201ecec860389c6c40182868401c39584,0x1a34402c38483f3f502cdc48483dd038ec0b693d70ba5cbfacd810ba5c5b3ec,0x1d0c02a05f7c0800f0ab5808001f21781808001a90ea5808003df0ea5808003,0x1a5b28456f28603a5b1840bd3e0a603a5b084048d8025cbc03bf6c01ad4c043,0x105e4f0942094909275c6c404efc68402a1d58203fcb4c456f68603a5b38403,0x1d502d284f5d3f501b8c7d2c3dd01e6c4f5ebbd04ff84b4d2d70d9baeb4ac81,0x18401f6b1840e94a0a60480808423fbc046e6c00bd4c044d0c0290bc9e3c89d,0x1941fba909201a9ec8604c3d6840287b58403be94c441e48404808384048082,0x1d1d493d50ba9cbfacd810ba9c5b3ecd5028aaeb4ac810187caf092d705d4e0,0x1841cbbc05ab6c03980c02a19b78080074102c1a4f5d3f50290e7d2c3dd02c8,0x18402a9b58404f5f48461868604f5f38404f5f28404f5f1841080b0a601e7b0,0x1d3d504bba4e2d3d104e2a7cad39504f5f0941babb09232ad8678fc8604f5f6,0x106e6848dcd9164c9c0ed8107aa8ae78cc501a3aae78cc144aeb4ac855de4e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![36569088,18284544,23363584,0,18284544,18284544,0,101580800,130023424],![49774592,36569088,36569088,54853632,36569088,36569088,49774592,105644032,130785280]⟩
private def d17 : Tree := packed [0x18001f2410ea580800b0ab5808001f24114cb8080090d8a80800c0bef80800f,0x1a38602bce2860399b1c41d91840c9080a603b6c0845bd6c02c80c02c0dc880,0x1c601e8b6c402ecd68402c885820599b4c401e3868603b6c38403b6c28401a6,0x1b692d70280acdbe2d702cccae78c8508ce8eb4ac8105a9a0941dc8f09244bc,0x105f7c0800f08cca2a89dd50796a5dbf3d502c2e3b583bd0183b1a5f3b53d8a,0x18401f3938601f992860487d1840eafa0a60487d0843ae6c00bf5c03c80c029,0x1810592f0941ccce09204fef68402aab58204fdb4c475f6860487d3840487d2,0x1c6dcd3d501ebe3b583bd77a79db2d777a79da2d703e6aae78c85069b8eb4ac,0x18614f1c404d481841187d0a604e8f0843df6c03ea0c02807f883c89dd50782,0x18604e8f68410d5c40197958404e8f4c402b7d38404e8f28403a4b38601afd2,0x1e8adfd855babfacd8107a4879abcd50288eeb4ac8104e8f0941ae39092239c,0x13f80c02d0ab5808001f20ea5808003df0ea5808003a3430782a6dcd3d506c8,0x10296838404e4a28403e18386028de28604e4a18412fce0a605b5d0842e86c0,0x1cb05b5d09412ce90920a8cc605b5d684019385c205b5d4c40a86860196e3c4,0x1dcd3d5019faecbd4c9039bca80a4c307c28ae78c8503c48eb4ac810f82cad2,0x1c01bc0c02702f883c89dd5018282a89db5038fe89295b52b899ebd950a99a6,0x1e2c384359284049ee38602a5928604e2c1840fc1a0a64fe0c40492e0846d86,0x18c8506afa5e4d3d502c5c5e4d2d504e2c0941abfb09202b1a68404e2c48404,0x18007410395e1e79dd5028beae78d8502b88eb4ad8103e5c1e79cd506b28ae7,0x19bf38666a28678b1c404818184108bd0a604f9b08438e6c040f0c02a10db80,0x1f9b0941bbed09204e2868401dec58403fab4c47ef48404f9b38404f9b28402,0x102a0e79abcc502abeeb4ac91049de696d3d502988696d3c501a8a8fed39504,0x107a9c5f49d850296e79abcd503bdcae78cd1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![36569088,36569088,10158080,0,18284544,18284544,0,101580800,130023424],![54853632,73138176,36569088,54853632,36569088,36569088,54853632,105644032,130785280]⟩
private def d18 : Tree := packed [0x19ef1840fb5b0a6059ef0845e86c038e0c02a11b88080028911b88080029542,0x104f6968404cda4c451e48401d8c3c403c6c384059ef284018193862ec28605,0x1c2eeb4ac910698a798d3d5018ae798d3c501f58798d2c5059ef0941d8fb092,0x1039ae3cdedc50282a79abd9502d2aeb4ad8101dc83cdecd502a0c3cdecc504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![36569088,0,0,0,36569088,0,0,101580800,130023424],![73138176,9142272,9142272,18284544,73138176,18284544,18284544,105644032,130785280]⟩
private def d19 : Tree := packed [0x10490d1c404ee90c4078cc067c0c02818abc0801a411a9480800904ae80800c,0x1b290980acdc604ee96c43c9ac601e7d5c403f384c43c96c603f383c40ac3c6,0x1a3ced3ad04aaa6f9c3a508a1a7dba2db01bb8a9ba2d305f8a09416f8f09218,0x113fdc0801a411ec280800908a1a7c0cdd503e4b2aba58503cfa0eba4db03cf,0x1c404cd92c4038781c404e7f0c40cad8077a0c02318abc0801a4104ae80800f,0x1a2d305c8eefaf8ab05c9c0941efca09210d6809804e7f6c404d2c4c404cd93,0x18003cb410b93899ebdd50ae5fad3b5058585fad3ad01f9859ba2db03c1e7db,0x1e4c410f6c604b4e3c402b682c401f491c404c5c0c401cd8064f0c02a1ec280,0x1e8c2d30682d0941886a09218c1b098048386c442c68410fac601ddc5c404b4,0x1b28cb4d902d3e6d684d306c4c5fad3ad02a588e8a3a505c0e5faf2db03caa8,0x11a04ae808003df1fecc0802d4308caa7c0cdd502d3e6d685a567b28cd58d67,0x104e791c40391c0c401d5d08412dd8016fcc016fbc0718077e0c02313fdc080,0x1faf8ab04e790941ad990920dd5b09804e7968404e794c404e793c404e792c4,0x112dae08012431bb6e0800d13fdc0801a411a9480800909cea9e1fdd50ced8e,0x1f4c4069eb3c403fca2c41aa2c6068490c47cc0c02c01a2e0801e01a2e0801c,0x1ceb4ac8107eab09413e3d0921aacc6068496c42bebc61fcac602f585c405fe,0x185a7c2c3d50aaae6f9c3ad04d9c4b0b2db05dbe7c7a2d301d381d682a311fb,0x185a502ead1f1958d02db8fb5f4d905e992e094d17fc6a0accb3f80a3e3ed04,0x1c0e1c4048c90c40ebcc05eb0c02807b9a08003cf4105a6c4c6bdd50681a6d6,0x1f8e098048c96c401cf85c415c4c404c7a4840186e3c403d6938401a0a2c403,0x1f6e6f9c3ad04e68aa3e3a507ae86fe92db67d1f588ab0681a09418b3909217,0x10e1a9480800d08e4a7c0cdd5039e86d685a502948089fcdb018a81e7ecd303,0x1e5c404eed4c404eed3c404eed2c445a2c604a0c0c45bc067d0c02904ae8080,0x1a6f9e2d301a3d0d898ab05ff9094188880921783f09845acc604a0c6c401ae,0x1038b92ab84d12dcdab9cc301b4a9f4e3d508d4e7db83ad02a183cef2db05a9,0x10cad805fb0c0291ec2808003d54107eca7c0cdd503a9a0eb85ad0fa99ebd95,0x11cb490980492c6c40287e5c403f594c428948404a3f3c404a3f2c40492c0c4,0x138c8c1b3d508bac8e8a3ad03e1a3cef2db04e6c6f9e2d30694c09412bdf092,0x1a0fad5ad1ce99ebd95059bd28cb4d156cdab9cc301b4e09ee3f50da38cb3ed,0x1c412fd8076b0c02804ae80800f1ec2808009029780800b069ee5e3add505d5,0x186c42da5c402cbb4c4029fd48404eaf3c404eaf2c40193c601eef1c4049280,0x1a2db03ee86bba2d303a9b0d898ab05d6f0941dc4b0921395a098019dc60492,0x1808003cb410ad3a8afedd55ce0fad5ad5ad3c3c4d106f3a8e8a3ad01d7e59b,0x1d6860582e38402bda2c4029ab1c401dff0c402ff8084069cc05a90c02c1ec2,0x1b2a136d2b498a3068cf0941b8e809215d1d0985af6c404848684059bd48404,0x131e38cb3bd05efc8e8a3ad05f8c5faf2db56a6d5f4a15be6d6948303e49185,0x1802d4209afa6d1fdd501c3e0fad5ad74f28cb4d94f93c3c4d102eae99ae3d5,0x1c4139ea0a60285c0c401f9b08409ad806cc05c90c02604ae808003df1fecc0,0x1d7c098039b96c46e8684039b94c471b484048cb3c408a4c6048492c403f6d1,0x1d98080039f42089ce8f3add51b87db83ad14c3e7a2df048eb09416eca0920c,0x1039e918413a7f0a604b4c08401bd8053e0c0281db6c0800d20d9808003b920,0x196c401ffa68401b8c5c257f4c403fef48404b8d3844d82c403cfd2847ed1c4,0x193d53ca49ce3bd3fe2bcd2df37f185b2a104dae0941a94b0920ad9b09802d5,0x1a08402cd805de0c02805b9c08003cf1ee18080254206b1a7f89dd505f5aaa1,0x1c40292948404b6938401a3e2c402eac2840484d1c413fef0a602e4a0c401bd,0x19db2df4feec5b2a104d7a0941a81c0920abb809804cec6c4019ea58202c0a4,0x106c3c8bbddd505a7cad893d538c39df3bd13a8f3c3ad59e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![36569088,0,0,18284544,36569088,0,0,101580800,130023424],![54853632,9142272,9142272,36569088,73138176,9142272,18284544,105644032,130785280]⟩
private def d20 : Tree := packed [0x1801812dae08012421bb6e0800d13fdc0801a4104ae80800f11f6808001f241,0x107ad94c45b97c605d7a3c401d5f38407ad92c406a4d0c4018ba0c02809fee0,0x1b0b2d30a8190f9c2a90feb8eb4ac8107e5f0940d86809206a4d6c4028c85c4,0x180cd90acc301e2d2e094910adfc7c2c3d504d9aaa3e3ad71c199c2db03e7e4,0x1c4028bd1c403ece0c465d0c02554c4c6bdd50af2c18ed5ad09f2afb5f4d101,0x19213ae909803ece6c402cdb4c402a6948404ebb38401d5c601fd94c602eea2,0x1dd15afb68bad06e2caa3e3ad05a2859ba2db02efd0f9c2a905cbb0941f86a0,0x1c40495f1c404b6a0c4018490c02b1ec2808003cb410b93c7c0cdd507e8c1b3,0x190941fc28092109fb098059ae6c42ba58203e384c403c3b3c407b4c603bc92,0x195e1d69bb501afeaa3e3ad03f285faf2db01bfe5faf2d704c8c1d69aab05d6,0x1fd8cc102f7cddaac813ba398aad308d6c5e3add57eeab68bed51e6f9c3ed02,0x101c4c1c5bdd50191a3a3ad950191ab]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![54853632,0,0,18284544,36569088,0,0,101580800,130023424],![73138176,9142272,9142272,36569088,73138176,9142272,18284544,105644032,130785280]⟩
private def d21 : Tree := packed [0x1029ea1c403c0e0c426bd800191d0c02c029780800b1a9480800d04ae80800f,0x1d09806adc67cbcc603c0e6c401aee5820480b4c404c993c404c992c478c2c6,0x1db83ad02a7a0a482db02e4e1f9e2d30295b1db82a905dce0941fe6d09210fe,0x18ddaac810191a799a39508f686d1fdd50280c1bb83f50191aa9b83ed05ebec,0x119ed8002fbc00190a0c02d20d98080039f41028f82b5fdd50ccc92fd8102b4,0x111ecc6048be6c401b2a5820492b4c404abb3c404abb2c40390f1c4048be0c4,0x180a482db01e3a3cef2d303af91c7d2a905e4f0942093e09210aa80981dddc6,0x151f1b3d2d10995a6d1fdd502f6e9c7a3ed02c4e49ce3b502b18c9d93ad02f3,0x1c280800d029780800b02a282ceadd53babfd8d8102eaaddaac8132a7ada395,0x1c4d38401e5d2c40ae2c601daf1c403f3f0c47f908462a0c02a1ec28080091e,0x1f185b2a1068490941ca4909212d7f09804fde6c461e5c23ea58205e2948405,0x103cbabd5f3ad15c09f82df03b5e38cd2db01b4e6d5f4a101b4e6d6948307bd,0x190840cfd805f80c0280a88c6d1fdd504b6c8c1b3dd1fe99ae3d53b809ee3bd,0x1a195820590c484059bb38474e5c602bff2c402b581c40bd0f0a646d0c403ec,0x1eace93d505b78ecdc2a1059bb0941cfbd0920cc69098029bc6c40297a68402,0x11fecc080254107e2a8afedd515ea9b83ed03d7a9f4e3dd01dff1db83dd01c9,0x18404dbe3842f85c630d2c40386928403b6e1c410c2a0a604a7f0c46090c028,0x102caaddac2a104f9b0941bbee0920affc09804d2f6c447b5c273d58204f394,0x1e8f3add54ac09ba3df01b68aab93dd03d7cb84c3d52ee18983bd5682dba2df,0x1e1a0c402ccb08454d0c0271db6c0800920d9808003b920d98080039f420790,0x1c27ed4c403d4d48404c2e3841a948604a8d2841592860493c18413f590a601,0x18bad28ebaec3ad38c1c7e2df04d5c09419f7b0920aa9e09804c9f6c401c195,0x1acc08408fd805af0c0281ee180802d410694e7f89dd50698caa193d522d396,0x1c26ae58204f1d48404f1d38418b48604a4e28401d28604a391840fb590a604,0x1ad02dacdd5c2a9698f92f2a104f1d0941b93f0920ae1809804add6c4018d95,0x1800d1ec2808003cb4106dba8bbddd50199f1dab3dd05de8ad893d503add5c2,0x1c401b5d2c602c9d1c403c9d0c424f6c00684c052e0c02c1ec280800917fd80,0x1c604ade6c401ea95c204e994c4169484018fc3c403efe384018084c603ffa2,0x101d3abd5fadb4cebd682d706bba1d69aab05aff0941dedc09211f5809851cc,0x1c0800d08c684f4ddd51488e8a3ed05d287e883d561a1d69bbd03af8bd5f3ad,0x101f8a2c449f28601aeb1c405b2e0a603d9e0840dcd801684c04cf0c02b14da,0x105b9b0941cafc09214d9c09804a296840395b5c248a4c403dbb48404a3d384,0x18b83dd0193ecdb83ad0193f3cb82d548abb7a4a129a580b48304d6e094d2a3,0x1b2b08409dd8056a0c02a0a9ba5abddd502abc09b83fd0282c6e1d3dd02d4ac,0x1e3c68402db85c20681f48405fd838401c8b2c40197a2863191c401d0e0a604,0x1a4f4a101c4e49be48308e9b29782a10681f0941a9c909211c2d09863bc8604,0x106d187e883dd01b0adfb83dd09e2db83bd02aeccdb83ad67f2fb82dd02a289,0x1bbb0a601bcb0c40396c08457e0c0291b9fc0800d1ec280800909b8a6d1fdd5,0x103f6c405afd68401fd85c205e4848405a3938401bac2c430d2c60189f1c404,0x1df01d0c8ab84a101bfa7a3d48307d1b2dac2a105e480941a8ab09211fec098,0x103cf4109b1e69afdd505e9c7bbd3dd0181e09ee3bd61abd5f3ad01e7e3abb2,0x1058ce38401ded2c401ded1c407e090a603d6a0c464f0845ce0c02a07d0c080,0x18080dc9305d0809419e29092108da09805cdf68401bbe5c205b1a48425c786,0x19bbd08c9c3f2df02a182b1b2df01d885eb84a172c6b3e48306dcb09ac2a14b,0x1cbc05ac0c02b1b9fc0800d09a3a7c0cdd504d288c1b3dd17d1b1b3dd4fc1d6,0x105d7a48405b0d38401eb92c407c28a01eb918408b2f0a604c9908407ad8003,0x10f9084d2a506fbf084d2a105d7a09419dce0920fc2b09804e9c68402ac95c2,0x1afeb83dd4da2db83bd2da3abb2df01ebc792c4a10f83d2848701a9e3d28483,0x1a0a6048bc08452c0c02907d0c08003cf4109a1a7f89dd504dfc8eeb3dd01fe,0x1a0920fc88098048bc68404caa48404caa38402f5860292d2840292d1840ad0,0x1818d955cea80acc344c58094a1039badf2a2a10286d09488a305b5b0941bcd,0x101f3a9f4e3dd02f2d1db83dd09c9c3f2df04aaa9818dd52ea292c5a10599e9,0x101d6a09b83fd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![36569088,0,0,18284544,36569088,9142272,0,101580800,130023424],![73138176,9142272,9142272,36569088,73138176,18284544,18284544,105644032,130785280]⟩
private def d22 : Tree := packed [0x1ea4115e680800d11f6808001ea411a9480800d04ae80800f1ec2808003d541,0x1d2c41292c602c6e1c4048dc0c4199d8023e6c010e4c05a90c02916a4808001,0x1941de5a09215a3a098049fd6c40283d58201e6d4c402b99484049fd3c4049f,0x1878ed3d5029dcaebabbd02caaec3c3ad03b1e1d5fad3058dc0ebaaab05aeb0,0x13ae6c05b80c02b08ebc0801841189c80800909cce4868dd567c8e8a3ed0395,0x1c404a6d4c40194c48415c6c605a5e3841fc4c60586a2c40182e1c405bba0c4,0x1a482db08b283cef2d33fe0ebaaab0ec0eeb4ac8106efe09422d9909205bba6,0x1c3abac9301a0e899dbed04f7e58bf3ad019ab299dbad04a7ad8d83ad0284c0,0x1b1c403b090c405ed800180e0c02f0cbee3a3add55aae80d4d1418bd68cc320,0x196c40293958203a5c4c4019f848404c4c38402f6e4c601cac2c4018592c645,0x1cbc0ebaaab1885b3eca105dd90941fa5e0921289f09812bdc6019cbcc603bc,0x1add5278cb194d57688e8a3ed02abaaebabbd04c18ec3c3ad03ace0a482db03,0x10d8a80800c4beca2cd8101dcaddfac81778487b3dd01d6c9fbe3dd0afb85e3,0x1b7a38401a194c6049692c402c882c653e1c402f1b0c474d0c02d1ec280800d,0x1e78c910681c09421b3a0920bcea09802c38cc602eac6c454c5c405b7a48405,0x10adbcbd5f3ad138ec3c3a903d7838cd2db01fea5faf2d301e0c9818cd125ca,0x1fd8d8125c8c1fcc501f18ddaac812ce6f392d50983a7c0cdd501d6e9f4e3d5,0x1af82c401dc91c4048290c4058cc056b0c02c17fd80800901e0ca9f9d85358b,0x1c403829bc60dfb860588a48402efa7c67cb78631c6860588a38402a9f4c601,0x1a9818cd102ec858094a101b7cae78c9105eef09418d890920ef98098048296,0x1a8a6d1fdd502b6d1ca94d907f089b2d3ad0693e59ba2db02a0d0d5f2a903e9,0x1c3c3845dc58601d0b2842881c405e1f0a603bbf0c446e0c02b35c4f4dddd0b,0x1b590920aa8809826f6c40395868403b79b8601d0b58405c3c48403b7978605,0x18cd505ebc9818cd102b1d297d4d102d3c3d1e4a105f3cef9f2a105c5a09417,0x18080090384c7c0cddd02cec09ba3df029789f4e3dd02d0cbd5f3ad05cd8981,0x18606a2838403be82c402e482842ea2c6029ff1c403e180c401a3e0c02e17fd,0x1a2809422d7a09203baf09878bcc6039ff6c40cda8602b4f5c405ffd48430d7,0x1a3ad6cf0d5f3a903d8e1d6a2ab02b5a79abcd161a9818c9105e9aa80d2d106,0x1db8ddaac81038fc0a192d30795a6d1fdd5068384a5ad4585e1d3ed07b9cd84,0x1a4860380828401ef81840d85d0a60392e0c46d807580c02d05a8eaef9d8502,0x10cd5c0980392e6c408ea8602feb5840494b4840ef78604a3e3840de48a018d,0x1951bc79abcdd07c2e79abcd5638a80d2d502c6ca80d2d104d9c0941a8de092,0x13baca6fc8502ac8dfcf3dd5088e8a3ed6bcaebabbd01d28ec3c3ad1de9818d,0x112e2c08001ea4119a7c0800d148d808001f24117fd8080091ec2808003cb41,0x1d6c604dfc3843284c604adc2c443e2c602c7d1c404b3d0c44c96c04c90c02d,0x1accddd810ec4aeb4ac8106d4b09424e5909204f8f6c40190858204f894c418,0x105a1ed84a3ad029ec388f2db01898388f2d702f5c6c1c2d303d4eaebaaab02,0x1a2ebddd502ad9df4d509d0efc4d103b0c692a3d525c581f3ad02d2b1f68bad,0x1f4c602c092c401afd28403efd1c40feba0a604bed0c42096c05480c0280c98,0x1059590941cd9909204b8f098059596c443858266b4c4049ef48404bed3844e,0x1ddd505e1c7e883d5019df1f68bad01ada38cd2df10c5faf2db069fceb4ac81,0x103ce80c40b9d803486c00de4c052d0c02c14dac0800d17fd80800d088ac4f4,0x104b8c6c4019c95c204bba4c4028c83c402afa38404bba2c46da2c603aae1c4,0x1d0d5fad305c98aebaaab069b8eb4ac8105fcb0942196d0920bf7909802ecc6,0x1d7c6e1d3d501f5e38cb3bd018cc5fad3b503adcec3c3ad01a8d0d682d301ff,0x1c601e592c401e591c40de0e0a603a3f0c409bd806ee0c02d0ad9c3cebdd503,0x1921097809801cf96c403a1c68401aa95c24c84c404c0d48404eae38401ede4,0x183d543e38cb3bd02bfd2e8a2dd30eccddd8102a187c5d3a1058cd09419fba0,0x1898d93dd11c396eddd07b0c4f4ddd5019dede8a4d501cfa6b5a3dd01f1a7e8,0x1bcf28401bcf1c405ebe0a604b6c0847890c02c1b9fc0800d0186e3d9e3dd64,0x197b0920fda8098019a86c403c89684029a858205bfb48404d8f3844cb58601,0x1cac38cb3bd46c189a2df04accddd8133e6bed3a10684a094d2a305c2f0941e,0x193dd029dcbacd3dd09c1869afdd5158ffad4d503d4e7bbd3dd05eaebabbd01,0x1c9a0a6019aa0c403e7a08459e0c02e07d0c08003cf4101a2cddaac8103a4b8,0x19805bfd6846aab860cca8605c1a48456b78605c1a38401e4b28401e4b1c407,0x1818cd102b5f297d4d127eccddcc107a6f1d7a2a10686e0941bc1f0920b8cd0,0x1e79abdd50299c1addda501ffeccddd850195eccddd810195e9818cd50390a9,0x1059688c1b3dd019ff1b1b3dd2291b193dd01ece9c3f2df04c4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![36569088,9142272,0,0,36569088,0,0,101580800,130023424],![54853632,18284544,9142272,36569088,73138176,9142272,9142272,105644032,130785280]⟩
private def d23 : Tree := packed [0x12e96c05fa0c02606d4c0801811d7808001ea421ab380800d11f6808001f241,0x19804dd96c404dd94c404cbf3c411a38451f4c6048ba2c4048ba1c404dd90c4,0x18bad01f9aaa3e3ad028283e2a2db07b8a1d69aab059da0941d85e0921299c0,0x102b6808018411ed1c0800d08a1a491fdd5068ea798d3d53281d683b526afb6,0x101de83c402d3b38401d4e4c602dcd2c402dcd1c404b1b0c416f6c05e80c028,0x1a2ab02e0c1d69aab05c6c0941eeaf09213ddd09804b1b6c45ce58204dfc4c4,0x188c6b3d5019defb68bad04a6caa3e3ad0fa0a982df04cae681e2db01b7c1d6,0x1e4c080184115e6808009049ec08003cf049ec08003b5420a82c5e9cdd502c4,0x11e86860587a38402c2a2c402e0a1c409cdd0a605a5a0c427acc06ce0c02902,0x1808fd2a305a5a09418e4d0920ee5c09805a5a6c410aac602bcb5c205958484,0x1d3dd03ade8bcb3d534cab68bad55a7d2c2db68a4eed4a101b7abb1f483058a,0x182c402c4d1c40880d0a605b9e0c423ecc065a0c02a07c0a5dd8dd504d5a78e,0x19419ccc0920fe7909801c7c6c40398c68402c7c5c20580d48404e0938401eb,0x125a9efe3d549d1dba39d019483f2a4a101d088c5c48306ad92adf8a305c490,0x10989a7bafdd515809ba3df04ace8c1b3dd748f9ba3dd01b3a59ba3db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![54853632,9142272,0,0,36569088,0,0,101580800,130023424],![73138176,18284544,9142272,18284544,73138176,9142272,9142272,105644032,130785280]⟩
private def d24 : Tree := packed [0x190c414a0847a80c02b01a2e08018411bb6e0800d13fdc0801a411ec2808009,0x1edc605f1b6c401a795c405f1b4c405f1b3c405aae2c406e3c601bbb1c405dd,0x1e4b0b2db04e7c7c7a2d304a6f0d898ab0e90ceb4ac810794e0941be5f09206,0x18d24b089d4d904a9b2f7a4d103ccc8f5f3d507aec5fad3ad6988e8a3a503af,0x1c404dba0845e90c0281f93b0800d088f86a3ddd50181c6d685a503d9b1f195,0x1058582048cc4c445e4840996c601b3c404d0e384019de4c6029c82c402a591,0x19f92db02d591f0d8a305def0941ff2b09213b2909804aad6c430d684099ac6,0x1d08003cf03dcd08003b5420bb3a7e18dd514ca8eb3d506f3c5fad3ad0785e6,0x105e5c602bed2c402dbf1c421f0a60491a0c40188d08415fcc06cd0c02b03dc,0x1941f86a09210fca0987486c40488e6844fb5c202c4b4c402b8b48404fce384,0x104efa5fad3ad04efa7acb2db4182ed94a14dc5cda483068b90abe8a305f6e0,0x180c02e18d2a0800d1fecc0802d410b8ba8fdfdd501c6c9f4e3dd3ac59ba3db,0x18205b4d4c405b6a3c407e4c605aec2c42ae2c602c6c1c40584a08415fd806e,0x1ab1dc580b48305ea909418d8b09212a4a0982aecc602cea6c402b686842aa5,0x19b83ed06b889b6a3d503e987db83ad77a2ce92db029fa692d2d308b2d0d898,0x10d05ede6f3ddd502dba0eb85ad07c8d1cd9502dbb1bbe4d107d3fbe4c903a5,0x1a3c432d38402bcb2c42b82860291b1c404eaf0840fdd8066d0c02b1c9fb080,0x1fff0941dadf0921292b0982b8cc601b7f6c403b386843a858205afa48404e3,0x105f3a7db83ad059dc4e9f2db01a0a6daf4a10181a3c5c4830594919dc8a305,0x18029228f9080254201b786cdcddd09c6e8aaedd501f68acab3d532e2db83bd,0x1838401faa2c414f38601faa18409f7f0a605eed0842bc18074a0c02a03cd90,0x1d480920bad809805f0968460c5c201a5958204ad94c401c384846b93c40585,0x1a083d529e1bee4a50390c4acb4a103a0a38c848309fbcfdfc8a305f0909415,0x107c589958dd507ebea8bf3dd3aab]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![54853632,9142272,0,18284544,36569088,0,0,101580800,130023424],![73138176,18284544,9142272,36569088,73138176,9142272,9142272,105644032,130785280]⟩
private def d25 : Tree := packed [0x101a8f0845d8017c6c018c4c05480c02915e680800d029780800b1a9480800d,0x103ec86c401c9a5c203e0e4c403e0e3c435f4c603aaf2c4038fc1c402b7e0c4,0x183ad04a5a0abc2db4da5eb8ad302e5c1d69aab05bdc0941eb9a09216fd8098,0x1c04ec0c02c1ec28080090afb84f4ddd50392c1bb83f51de3fb83b504dc8cdb,0x1a48404ffd38402b194c6029092c44ba28601c4f1c40efe90a604b4b08401c6,0x1d09416d8c0920f88e09836acc6029786c402b2b68402b4f5c201eab4c40395,0x1d501ba8bd5f3ad4dcaeb8adb01aeca8094a10191c880e4837ce094d2a304ff,0x19bc0a604ebf08402cd8057d0c02b0799c4f4ddd50591c78ed3dd02bea7e883,0x1f68402fbf5c205f4c48405f4c3841fb5c601bcd2c453b3867592867c918404,0x1dc8501c3e480f48308eff1bb92a105f4c0941a84c0920e9aa09840cc8604eb,0x1d1fdd506f4a8c1b3dd01fbcf9b83dd01818cdb83ad0292a8c9d4a101a6eccd,0x1e0c402f3c0841ee6c008d4c04fc0c02c15e680800d20d98080039f4108f186,0x1049984c452d4842fe3c404bbf38401c494c603a7c2c40182c2c602a5818475,0x1db04c3a1d69aab05b2b0941dfbd0921382d0980182ccc603e9a6c401d6c5c2,0x1f4ddd556c9c7a3ed04b287e883d50186e1c7c3bd04bdcc9d93ad038f80abc2,0x1843685860199c48603b4e2c403b4e184138ed0a604cea08456f0c0260989c4,0x104cea09419aea0920ba2f0980383f6c401cab6840283e5c204cea4c404cea3,0x180800b0689a6d1fdd502b387e883dd04e7c99ae3d5098a8094a107c880e483,0x102d2d1c40bc0b0a66f80c40493b0845d80c0281ec280800d1ec28080090297,0x118b790920df7b09804d9a6c429868402c185c205b1848405b1838402d2d284,0x1c99ae3d501bda6d5f4a101bda6d6948304f7d185b2a14bb2b498a305b18094,0x102d790c402a6f0845fb0c02b07c0e6d1fdd504d1a8c1b3dd6bd1b193dd02e6,0x1948437978602968604fe93841c958603c9a2840184b1c402c4f184119bb0a6,0x166c080dc9304fe90941983909209eb90980399b6c401e4e68401e4e58204fe,0x1afedd502e9e9f4e3dd04c9aace93d57b83ab84a107eae78c9103b3f0cdc8a3,0x10d828603ec818413dbd0a604c7d08405cd8057b0c0291fecc0802d410692c8,0x1f09804c7d68401ccd5c204ddf48404ddf38460818e1fd48603ec82c42ed386,0x192bd93dd03958b84c3d55daccddc8501a4cecdc2a104ddf0941aa5f09208a8,0x11db6c0800920d9808003b920d98080039f42069cc8f3add502f3eaab93dd30,0x10398f48404db838443e4860482f2840482f18415c4c0a604db80845880c026,0x1f4a153a6d6948304db809417e1909209ee909804db86c401a185c201c294c4,0x11ee180802d413bc69afddd05ada7f89dd57588eeb3dd069eeaa193d553a6d5,0x1b48604aeb2846393862d828604aeb18416f5f0a604cc908406bd8056b0c029,0x1d0a094189df0920786a0984096c40490968401cfb5c204d0a48404d0a3840b,0x1bddd058188bbddd506facad893d537c2fbc4a5018eeccddc853be496948304,0x143e6de]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![36569088,9142272,0,0,36569088,0,9142272,101580800,130023424],![73138176,18284544,9142272,36569088,73138176,9142272,18284544,105644032,130785280]⟩
private def d26 : Tree := packed [0x113ee808001ea42189c80800d11f6808001f2411a948080091ec2808003cb41,0x18460c4c603d3b2c457d2c603a7e1c4048890c45096c05090c02a04bdc08018,0x1b4ac8106dab09425a0c09204dfe6c455e5c204dfe4c42bf6c603ffb3c434b3,0x106e5aaa3e3ad0282c0ebb2eb068de5f482db79c6b2d2d767a2a7b2d70f85ee,0x1c02c02c5c080184115e68080090cfaa3a3add501b4a6bfa3d502daa0a3e3b5,0x1f6838401a2c4c60382b2c403e0d1c40cf4f0a6058390c40eacc03186c056f0,0x19201ed8098058396c409dac601a5c202a4d58204f9c4c45ea6c601aef3c402,0x1d502c58ab68bad75838cd2df01e388e8c2db08fceeb4ac8105bdd0941eba90,0x1b1d08404bcc068d0c02c08dc80800c08f7e4868dd575838cd3db05da878ed3,0x1845dfac621b5c404fff4c45df6c604fff3c401a0c2c404c891c402bbf0c403,0x102e981d682a304d1d2b688ab0692809413e6f09215d0b09804c3d6c401aa86,0x1d5850593c0faf4db3fcdabb4a50887c8c1b3d50393e3ced3ad04cfc8e8c2db,0x1c447f18411b4d0a604c9808467a0c02903d9e5e3add53fcdab8da104a9f28c,0x197f5820490b4c438d48404c983843ce18e019394c62992c4038cf28402ee91,0x1d3dd048388c1b3d504c9809419b290920ce7b0980490b6c438d6840f95c202,0x1847180c02917fd80800d08dc80800c01a9a480c3dd06bdc5e3add501f6a78e,0x184018ef5c205ba94c405af93c435d4c604f9c2c403fbf1c401afd0c403fcf0,0x101b5e5e1f2db0a8f92b688ab05d4a09419f3d0921089d098048ff6c4019cd6,0x1cafdad7ee0eb85ad01ff93cb84d107ea899ae3d516859b83b501b287db83ad,0x1c402f791c414b0c4059880840180c0c02a1ec280800905dcc6d1fdd50180a0,0x1abf098039cb6c40290868420e5c204dba4c404d793c413918e3584c602b482,0x1a09ee3bd05d285fad3ad06d8c8e8c2db0480b2cbe2830697f09422afd0920b,0x1800d25ea9f9d8125e6baecd504ededdaac81018dc5b5e3dd0be3e7c0cdd508,0x1d38402d0b2c462f38622b28602b2c1c40af980a604efa0845f90c02c1b9fc0,0x1d890920cead09837adc62bdd8605a2a68401dbf5c205af84c402ee93c402a3,0x1db83ad668189a2df01c5e0f49da501f1e3d2848305d491c0c8a305b1e09418,0x1d0c08003cf4107e387f89dd504a288eeb3dd02968aa193d53ae2db83bd3c87,0x1ea93840287e2c401c6c38602cbe1c40a9ac0a6059ee08406fcc05ee0c02b07,0x1d09418e5f0920bb7809801c6cd8605bff68401ceb5c204dad4c401f0c3c402,0x188888cd2db01a3eae78d8501e9b39ac585028ae39ab48306c7b09488a305c0,0x1800917fd80800d08f6c99ebdd5018d809b83fd049aa9f4e3dd42a2b1b2df01,0x18e2995c601fcb4c602a9d2c402b491840fd090a604b0c08471e0c02b1ec280,0x19419f690920ee3809804b0c6c4028b85c204d2a4c401cd83c402d9838407c1,0x1d50287a6b5a3dd02d4e7e883d558a09ee3bd1585e1f2db51aae78d8504d5a0,0x18448f0c02a14dac0800d51a5d0ccd14583e3e3dd01acc8b1a3dd06f2e4f4dd,0x1d5c20681e4840681e3842ec2c403ccf3860280e2862ec18403e9b0a60681e0,0x18ca094d2a30681e094148cc09206dbe09802f58d8601c9bc860681e68403a0,0x109eaa6e1d3dd05ea8ae78d85048febb7a4a101afeccddc8502adc580b4830a,0x101e1a2867ef18404add0a605d8c08455b0c02c01bca3cebddd079e85abddd5,0x101cecd8601bdcc8605d8c684028d85c20683d4840683d3847ef2c40287a386,0x1f4a171cccddc8507b2f29782a102e292edd8a30683d09417bab0920895e098,0x186d1fdd5098287e883dd7bcdfb83dd05bdeae78d8502a19192c4d103cea9a4,0x1cf82c401cf818406da90a604cd90846780c0281ec28080090be4f4dddd0698,0x1a9f0941dcbf0920bfd909804cd968401cf858404dd848404dd83846b858601,0x101b0f1b1b3dd01cfb1b193dd08fde79abd9503ec92dac2a102bb93a798a305,0x104f980845480c02d028caddaac810197e5ba93dd088cfff3dd0395e8c1b3dd,0x184018693c403fc8384168486049ac284019ff38629a2860380918413e2b0a6,0x1b5f1c0c8a3058290941394f0920a9da098019ffd8629ac8604f98684058294,0x1c502b4e0f49dad5cc0f49da503d8c79abd950391aa80acc306eeaa80d3d501,0x101bae9f4e3dd14d1db83dd4fc79abdd577aae78d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![36569088,9142272,0,0,36569088,9142272,0,101580800,130023424],![63995904,18284544,9142272,36569088,73138176,18284544,9142272,105644032,130785280]⟩
private def d27 : Tree := packed [0x1c43ab6c04ea0c02a03b2808018411bbec0800d148d808001f24117fd808009,0x18204b894c401abf3c4038c938401a1a4c60396f2c41b82c602fbf1c4049d90,0x1d70586aaebaaab09a2aeb4ac81069e809422d1909207e3d098058ba6c467a5,0x1ebd3d508ebd683b502fcf1f68bad03c2ad84a3ad03b484b4e2db01dcc19ec2,0x1c6039e82c404e681c40584c0c471d0c02908dc80800c0bd0e3dafdd502b9e6,0x1c0941bacb09211e29098058796c45ca5820582c4c402c5d3c402bcf3841ed4,0x101e585e1d3ad01cde9b2d3a503b087dba2db05a59ba2d7079fd2b688ab05d8,0x1a0800d07a786d1fdd501c4f3cba5856380cafcdb61e0eba4db05c2e99ae3d5,0x16894c603f6c28403f6c1c411d6a0a604d5a0c409a0840ff6c058b0c0261f97,0x18301aa8eb4ac8104dec09418ea90920ad2c09804dec6c404dec48404dec384,0x18003b54206bae596bdd501d0a6d0e3dd0697a883c3d522c8bd94a136acd8e4,0x12fe1c401bfc0a6029de0c403ecc08412ccc050d0c02e03d8e08003cf03d8e0,0x102abbb8601d4da8603c7a5820695c48403d8a78601d4d6860695c38412f2c2,0x1cd93ca84850bcbd3e5f2a10695d09412f890920ac4a09803acd6c401acfbc6,0x1f5d351a1e7bdd30fa09ba3df0bbcc7e883dd07b0c9818cd1018290f9cca104,0x1c061f0c02902c5c080184115e680800d1a9480800d02abc6b09dd504f1a4a1,0x1b8a3c404b8a2c404b8a1c40fbc80a603b6c0c40181f08413fd8015f6c015a4,0x1db17b1b192d504c2c094198e80920e9cd09804c2c6c402bab58204b8a4c404,0x106b5c4868dd503c1d683f50dafb68bed07b0878ed3d506eaebabbd03a0eb8a,0x10387e38404bcc2c45ee2c601c4a1c404f3d0c403d08467f0c02a08dc80800c,0x192b688ab0688a09415bcd092158880985eecc604f7a6c405e3c4c402dbd3c4,0x136adabac9307d3e8c1b3d504d588e8a3ad0397c3cef2db02eca1d682a304b2,0x190c0281b9fc0800904bce5e3add504b380fad5ad03d8f28cb4d136adab9cc3,0x190e5c2058ff4840587f3843ef48602c482c402c481840fa9b0a60587f08450,0x184a101f38a80b4830285a0eed2a30591c09413ecc0920fffe0980591c6c402,0x1f484bd8dd502c3a688a3dd0680c7bbd3d51383ababbd16b18992dd028bcaf5,0x191840692d0a605bb8084069d8054a0c02807d0c08003df4102aec2dfeddd04,0x1f09210f0b09805bb868402b7a5c24dd58205c6c48405c6c38401c292c401c2,0x1c3dd4988c1b3d50285c9cdc4a101d1a780d4830888f3c7a2a105d9c09418b2,0x12f08dc80800c1ec280800d08c5a5e3add507ae878ed3dd2cf0f9e3dd548ec3,0x1f3c402f8d38405918e6094c602a4f2c402acb1c402e0c0c4028de0847bb0c0,0x106a2f0942292a0920cc2e0986cc604eeb6c41ad582038ba4c402a1c4840282,0x1d684d362e38cb3bd069188e8a3ad069985faf2db20c7a3b4a103e692cbc2a1,0x19114e99bfd851687be8cc504bdaddaac810183e5b8a3dd0bf7a7c0cdd514e6,0x1f1b48404f1b38401bad28401e8a1c40685c0a60580808454b0c02b1688f9cd,0x106edd2cbc2a105cda09419cf90920fc5c09801c5d6c4038cf68401bad58404,0x1088be79abcd529d297d4d152ef80acc301fe87a3b4a129aa80bc932a80d2d5,0x1800c04d5a8c1b3dd01d3b1b1b3dd35f1b193dd01c78aeb8bdb0190eccddd85,0x102fce1c409abb0a601f9c0c403c2b0840e8cc063b0c02c1b9fc0800908dc80,0x10df4809803f7a6c401a1c68401eca5820598e4845496c604c4d3840285c2c4,0x1a8a7dba2db0191e3d1e4a101b9c792e48305d9d1c0c8a305c2b0941a86e092,0x19dd504809ba3df03df88eeb3dd46a59ba3db028deaa193d501a8a18983bd01,0x101c3828402c2a1c40ba6b0a604c6b0845990c02b07d0c08003df4108a6a7f8,0x10c8cd098028096c402dad684019deb86019af58205a8e48404a893846182c4,0x1db77c292e4c301c48ccddcc17f839a94a10584b09488a305beb0941bb9e092,0x1899ebdd501a7a09ba3df029aa9f4e3dd028e82b193bd28e2dba2df3cc7dba2,0x1a38440a58601e1f28401e1f18409a9e0a601d3a0c402efe0844ee0c02a09f1,0x1a505afc09417e9f0920b9e809804c3868402bcfb8605aea48402bcf78605ae,0x19abcdd05b4c79abcd52ca9818cd102b0d297d4d106d2aef9f2a102958080dd,0x101d9809ba3df04d489f4e3dd04b289818dd16ea7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![36569088,9142272,0,0,36569088,9142272,9142272,101580800,130023424],![63995904,18284544,9142272,36569088,73138176,18284544,18284544,105644032,130785280]⟩
private def d28 : Tree := packed [0x112e2c08001ea4219a7c0800d148d808001f24117fd8080091ec2808003cb41,0x10396e2c478d2c602fdb1c40df290a6049c80c43ef6c04b90c02a019b808018,0x105b5b6c40196f5c201acd5820594d4c45fa6c601e483c402d1b384019ed4c6,0x10280f1f68bad0296b2f2aadb2bf1e3f2d70ac1ceb4ac8105b5b0941e8c9092,0x18cc02ab6c058e0c02b08dc80800c08e9a2ebddd541c7f68bed06c78692a3d5,0x1c223a58204d594c41ed6c656d3c403e9a38403ece2c404deb1c404deb0c416,0x1faf2d706b5a0ebb2ab05b0c0941df1a092128af09804deb6c409aac601b1e5,0x105bae7e883d52ac29083b501a4a5e1d3ad01a6a9b2d3a50387e8e8c2db22a5,0x1e681c4129780a60394d0c401f5b08403dcc023b6c056e0c02b08d0a4f4ddd5,0x187a6846eda866be5c4058a9484058a938411818e2494c62fa2c404b6e28404,0x183d506b3e79abd9506b3eccddcc1058a90941c9bd09201f3d0980482e6c401,0x12a86c05880c02b08dc80800c17fd80800d69c4f4ddd56aa6b5a3dd06e8e7e8,0x1c401d4d5c204e784c40b86c604dbf3c404dbf2c4048df1c404e7a0840ddd80,0x18a89b2f2d30793c0ebaaab018ae78d8505b4b0941d92c09211faf09804eba6,0x1c4d105ffe7e883d53ca5fad3b502a3a8e8a3ad01b185e1f2db088290a2d701,0x1ed802ea6c008c4c054f0c02814dac0800d0892a4f4ddd529e0cafdad2af3c3,0x103aea3840bd18e1ff4c604e6a2c401b9a1c403ad818411d190a6058690840f,0x1d50894aeb4ac81058690941c85c092058696c402f885c2058694c401d7e3c4,0x1a6058fa08406bd801296c052d0c02e0795e3cebdd557a5aef3dd088fc6e1d3,0x10598b4840598b38468f4c637a486039ba2c423f2840ee28603c1c18412f7c0,0x19abcd501e29297d4d10598b09418b0d09206a1c098569c860598b68449c5c4,0x10682c7e883d5178feb8adb01cdc2a0dda514cae78d8504d4eccddd8104d4e7,0x1a630f6808406cde0c02a1b9fc0800d08dc80800c6ca396eddd02afa6b5a3dd,0x184048ad58236f084840cd6c60ce0e3c42488c3840fcf92c418c9d1c4499f80,0x1d2db1c9780f49da530d8e094d2a339b6b09401efd8d09201c096c0983690f6,0x1bbd3dd1cd7e8eeb3d50c8da38cb3bd0ad8c8e8a3ad0ab68189a2df0c94e7bc,0x15bb0c02c04ae80800c07d0c08003cf413decc69afdd51c978bd684d320bde7,0x17eb5c414b4c404c9948457d6c60486d3c431f38471f2c403b6f1c405938084,0x18529af80c4a503d392edd8a30696909417ffa09216abe09805a2c68432dac6,0x1a5fad3b505bec5fad3ad06ede88cd2db1f859f82d729af809da10392b39ac5,0x1a605f9d084028cc067a0c02d06f7e7c0cdd503dae09f84db03b7e9f4e3d54a,0x195c401eaf58405aeb48405d78602c68605aeb38402cbb2c40390e1c40afec0,0x18cd50284e0f49cd305f1b2edd8a305f9d0941bb2f0920483e09805f9d68425,0x18ae88cd2db0284ef809da10ba9818d95368ae78d8506a98ccddd8106eaa981,0x1e0a62190c404e9808451d0c02f04e5a8c1b3dd6cd1b1b3dd0281c9f4e3d501,0x1860594e6841a8602a582059394840593938437e48604dab28403a6f184148e,0x101e4ef80acc34dcccddcc1089888ccd3d50594e094148190920bcee09804ec,0x1c0f49da50186e79abd9571eccddd8171e79abcd52889818cd101bc9297d4d1,0x15fc8c1b3dd15a38cd2df01b6e5b3edd502e780f49dad28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![36569088,0,9142272,0,36569088,0,0,101580800,130023424],![63995904,9142272,18284544,18284544,63995904,18284544,18284544,105644032,130785280]⟩
private def d29 : Tree := packed [0x1c406838402c2a2c40193c1c404f6f0c45dd0c02711e6c0801a4117fd808009,0x1ab0685c09413fb80921ae0b09804f6f6c402b9d5c40ee8c603eac4c403e4c3,0x1a89cd304a4edab94d307dec5e1d3ad0498c5faf2db05b8abd692d315d2b688,0x102ef90c4099bc0018690c02e17fd80800d0797e6d1fdd504f3a8ab95a54ec2,0x1c4018ac5c404d484c40db6c604aeb3c404aeb2c44ab3c601ecb2c601b0a1c4,0x1c5e1f2d702fe89b2f2d305dec0941ff0f09210d4b098248dc676ccc603d7f6,0x1c154addaac8109a886d1fdd54ba8e8a3b508dce8e8a3ad02e0c290a2db01d1,0x19fc0800906c580800b029585ef9d95488ab0dd810194e8c8ecc50180caa68c,0x1848404ee8384018d82c401d19284019de1c401b7f18404ee808456c0c02b1b,0x1a2a305f1a0941df3a09213e9809801dbf6c40392a6841f858201dbf4c403ae,0x137c18983bd05b787bcb3ad05b785faf2db13a98bf4a113a98c948304a5829d,0x1c02607d0c08003df4109e98789cdd564eeb9d5a564eb8ee4d302b7e9c7e3d5,0x1c44aa3c403b4a38403fec2c42cb1c403ccf18412c2c0a603f9a0843d8052f0,0x1838cd2df1e87b1b2d70492c094178380920db1e098048c86c402e684048bf4,0x1281cab808003b91cab8080039f4208a588afedd51ae2b193bd0ac88cb3ad0d,0x10481f384018092c4029e9284018091c4029e91840ec0f0a60481f0844f80c0,0x1941bbed0920ea2809801c096c403afb68436e5c236e58201c094c403afb484,0x1e7c0cdd503b289f4e3d501dba1e693bd01dba1e6b2df01d7c1bea2a304f9b0,0x1089b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![36569088,0,9142272,18284544,36569088,0,0,101580800,130023424],![63995904,9142272,18284544,36569088,63995904,18284544,18284544,105644032,130785280]⟩
private def d30 : Tree := packed [0x1f882c46da2c6038ae1c403d3d0c441b6c04df0c02917fd80800917fd80800d,0x106b5c09423d3f09204f4a098059886c45f95c204c0f4c404c0f38448f4c603,0x1ad03e3cd84a3ad02abe290a2db0388e5e1f2d704fbcaebaaab0aedeeb4ac81,0x1dac0800d06c580800b0c8284868dd502a7a78ed3d52befeb93b502cfd1f68b,0x18404d5c2c404d5c18411d9b0a604d5c0840dcd8013b6c00dc4c057b0c02514,0x18104d5c09419f7b09208f1809804d5c6c40195b5c24ad58204d5c4c404d5c3,0x19580a6048e90840bbd806690c02806b1a4bd8dd507f4a7bbd3d502b8eeb4ac,0x199c5c20285e4c402bda48404c383840285e2c402bda28405828604be818412,0x1068ec8c1b3d50a8ec3c3ad04c380941990f0920c9c9098058cc604be86c402,0x1c02e14dac0800d1cab8080039f41018ee4def3d504cc99b3d50697c5e3add5,0x1c404c2a28415d38651f2860498918410cbb0a60488f0840ff6c001e4c04ee0,0x190941a8bd09207f9f09804ea86c40283a5c227e4c404c2a48404ea838427e2,0x18de3ad73a3c1e2d730c8ab92d70ae580b48b0cecc0b48303b6aeb4ac8104f4,0x1808453e0c02506eee4bd8dd52bae8de4d5078087bbd3d5018786b5a3ad1cee,0x1d396c44ab5c204d3948404d3938404d3928428938604ab818413ddf0a604ab,0x1af94a92fcbe9a4a150a49be48f1eaac3f48304d39094169dd0920c85809804,0x10df6c056d0c02417fd8080091b9fc0800d068be5e3add507c5a8c1b3d555c6,0x19eb48404cff38404cff28402e391c401ece18411c4a0a602e390c401ece084,0x1ce889583d568ceb4ac8104cff09419d8b0920af0e09804cff6c401b1d4c403,0x186d2840386d1840fd6a0a604b280844eb0c0281b9fc080090692c5abddd507,0x1de90920eead0980386d6c401f9c68401a685c213c5820580948404b2838403,0x183bd019ca189a2df0186898bf4a10186898c948301c9a29da2a30584b09417,0x103df07d0c08003a34201c38396eddd0689c6d1fdd505afa99ae3d5019ca189,0x18403eaa28413a28a03eaa18413e3d0a6049ef08407cd8053a0c02b07d0c080,0x104e6b09417f4d0920bcbc09802c4e6c4029ea68401ceb5c204e4e48404c7e3,0x1bd3fc189a2df63a880c4a126c6afb4873186afb48326d1faf2a53291faf2a1,0x18003cf07d0c08003b5427f84bd8ddd05b8e7c0cdd506b1e9f4e3d53a82b193,0x1c402af818412fca0a6048fb0c448908418dcc05aa0c02817fd80800907d0c0,0x1d09804d7c6c44dbbc6028b85c204d7c4844db78604d7c38404b2d28402a8c1,0x1e9c3d4d307bee8eeb3d5018bc3e094a949e8e094a104d7c09415b2d0920bcb,0x1048992840489918410ffa0a603d0c40489b0844dc0c0260686c69afdd5019a,0x1a0920a86b098039b86c47286841e85c204a78484018ee78604a783841e8486,0x108ce88e6edd53c91b193dd029dcae78c9101aeee85d2a904a7809417f5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![36569088,9142272,9142272,0,36569088,0,0,101580800,130023424],![63995904,18284544,18284544,18284544,63995904,18284544,18284544,105644032,130785280]⟩
private def d31 : Tree := packed [0x103ffb0c454d08429b6c05990c0271381c08001f24114dac0800917fd808009,0x112d4f09804feb6c431eac604a2b4c401b1b6c603a2d3c403a2d2c404d481c4,0x101bde3c1c3ad04a0c8e8c2db6fe8e8c2d70587c0ebb2ab05b2f0941dfec092,0x1c445e6c04fd0c02a17fd80800d099585abddd50480889583d501ffc3c1c3b5,0x1c22e95820593f4c401b2b6c603e1c3c403e1c2c401b2b2c603e1c1c403e1c0,0x1ab019980ebaaab0b9dceb4ac8106aa80942393e09203e8d0980593f6c42e95,0x1d3d502eb85e1d3b5059185e1d3ad059185e1f2db02eb85e1f2d7019980ebb2,0x101a5b18410f880a604dc808452d0c02b1b9fc0800d0bee84868dd5029ec78e,0x186c402c5c68433958204dc84c444e6860497a3843684c602e9e2c4028991c4,0x189c7bcd2db019ccac3d4a101b5abe9c48304f6f09415d4c0920faba09802ae,0x1f0cddd04fea5abddd506f2a89583d571efeb93b517e5e1d3b52f8189a2df01,0x10eb180a604e1c0840cfcc04e90c02c07d0c08003cf07d0c08003b5420287e1,0x1dac64fe5c20188e58204cfe48466f68603fad3840381928479c1c402eec184,0x1aff4a158cab3d48301a6a29da2a304fce0941996e0920ea3d09804fce68411,0x106b0869afdd50689c8eeb3d501aacf9ef3b536c2b1b2df01cde88cd2db43a7,0x1c603b7a1c403efd08421a6c05480c02717fd80800d1b9fc0800971a396eddd,0x1b09213eac09804c1f6c404dcb4c40296e3c40292a38438a4c603f0d2c439b2,0x1b50486c7bcb3ad0393c5e1f2db01a4c5e1f2d704cbc0ebaaab05bac0941ea8,0x1d0a60498f0844bf0c0281b9fc0800d09dec5abddd502f0e89583d57fa7bcb3,0x1f3a68427e5c276858201d0d4c403a2d4840498f38403a1b28403a1b1840ee1,0x1a2df2ee98bf4a12ee98c948301ccc29da2a304f8909419faa0920ed8809804,0x18003b54244a396eddd079f86d1fdd504c8c99ae3d501b4e18983bd01b4e189,0x12fd1c403aee184108280a604b1e08404ccc05190c02807d0c08003cf07d0c0,0x10ceee09804eac6840197e58201a294c403b5c48429c68603ffd38403b4f284,0x1d501b0818983bd71c2b1b2df53888cd2db01a6d1fb928304efa0941b869092,0x1c02317fd80800d07d0c08003df07d0c08003a34207b4c7c0cdd504d9a9f4e3,0x1fac48404c8d3c404c8d2c404c8d18412c080a604c8d0842bad800986c05fb0,0x107a6e8eeb3d504c8d09419afe0920ba6e09804c8d6840284b58202ce84c401,0x1863d828603e8e18412cd80a604afd08450a0c02b1b9fc0800d05f3a69afdd5,0x1909804e186840188f5c228958202f1c4c401f3948404afd38403e8e28460f3,0x125c880c4a101c1eccddc852186afb4836ed2edd8a304e7a09419d4e09209be,0x18003cf413084bd8ddd06c2e7c0cdd505bde9f4e3d56aa2b193bd62e189a2df,0x103d582840ed38603d5818412d680a603fdd0847cc008fc805180c02907d0c0,0x117f580920ce9a09801c9d6c402d7f68405f58201ff84c402a3e48403f4d384,0x1edd519eafac3d55ca2b193bd47e2b1b2df1daccddc8551afc7d28304a78094,0x108bfe8e6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

section
private def b32 : Box := ⟨![36569088,9142272,9142272,18284544,36569088,0,0,101580800,130023424],![63995904,18284544,18284544,36569088,63995904,18284544,18284544,105644032,130785280]⟩
private def d32 : Tree := packed [0x1d9b1840fe5c0a603f2c0c466f08437e6c04ba0c02a17fd80800d17fd808009,0x1c401a4f5c27e9582058e84c404def38402b6c2c402a8b28431938624c28604,0x1e5e1f2d723cfeb92d762accddc85088eceb4ac81059c90941cfff092059c96,0x18bc6c006d5a0c0231b9fc0800d07f7a4868dd50787a78ed3d569b1f68bad61,0x1842dc9f3842dc9f2841bacb1c4129dc18401ace6f0a61bacb0c4129dc08402,0x1d54affa89583d52dc9f09401fd9ab0927baac0982dc9f6c424bb94c4098ee4,0x190c403a2d08414acc04ba0c02d07d0c08003cf07d0c08003b5423cc7e5abdd,0x1e3848401fef7860189e68604e38384248604e2d28404e2e1841386e0a601c0,0x1e7948311f3a7b2a904e3809416a8e09205ebf09804e2e6841ac60290a58204,0x1eb8bdb07d0c8eeb3d529c3f2df60e3e094a903fdeae78c9160e9cde48b4ecc,0x1f6c001b4c048a0c02714dac0800d17fd80800d1b9fc080090695c69afdd52a,0x104f0f3841dc2c404d3b2840198e38660a28604f0f18412c1a0a604f0f0842c,0x18505b6aeb4ac8104f0f0941b8fc09204f0f6c402daa5c203d2c4c4019eb484,0x1f18410a7c0a604b280844fd0c02706e3e4868dd508b2a78ed3d502b1cccddc,0x10382e6c40288868401a5f5c21184c404f9e484058ad384448603bdf28403bd,0x1d50299ebe9a4a101f3aac3f483028ef19da2a3058ad09413acf0920ee3d098,0x1a605a3c0844fa0c02a1b9fc0800d0399e1f0cddd03a6c5abddd508fea89583,0x1c4e5c260f58205a3c48471878605a3c38402c7b28471838602c7b1840f9df0,0x1898c948303c6a29da2a305a3c09413ac80920cdef098028aa6c40399b68401,0x1d0c6d1fdd502dcc6b5a3dd0589a99ae3d502bc898bf4a101e289818c9502bc,0x195a0a604df90844db0c02a07d0c08003cf07d0c08003b54202dc8396eddd04,0x101ccb58204df948401ecd78644968604df938404df92846ec38604df918413,0x179e880e48301c5f18788ab04df909415f2f09205f4f0980182b6c403dcf684,0x1cdd506aa89f4e3d5018d82ddc4a901dd89818c9501fcaae78c9140a4e7b48b,0x180840cfd8068d0c02b17fd80800d07d0c08003df07d0c08003a34206ad87c0,0x183c4039f838431a4860486e28401f283860198c2860486e18411fcf0a604b8,0x1c09419f2809206f0b09854e6c403e3a68402b6f5c2019684c403a284840199,0x1d50785c69afdd544d0d693dd578d8cb3dd03e5c8eeb3d503e48ccddc8504d4,0x104cec28472e38604cec18415d2c0a604cec08409cd8056b0c0270290a5cfb3,0x182dde48b04cec09417ea809206cfd09804cec68454b5c404cec48404cec384,0x1edd505a2cafac3d501e5cccddd8503d9e9818cd51a84e794a931a880c4a139,0x102d1e8e6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c32 : check b32 d32 = true := by decide +kernel
end

section
private def b33 : Box := ⟨![36569088,0,0,36569088,36569088,0,0,101580800,130023424],![73138176,18284544,9142272,45711360,73138176,9142272,9142272,105644032,130785280]⟩
private def d33 : Tree := packed [0x115f4c050e0c02b11d7808001f2411ab380800911f6808001ea411a9480800d,0x18203c6e4c40485d3840182e4c60382f2c40892c602fae1c403fdc0c427b6c0,0x18aeb8adb04b1aeb4ac8105f1f09420dbf0921090d09804c686c43eeac636c5,0x1e1e2e3f3b5018fd0c7dbad01da8dd693ad01c2c0eb8bab04d680eb8aeb04b6,0x1a0c02b1ed1c0800913cf80800c029780800b0ba6c491fdd501aa8798d3d502,0x1a3840fc5c60d94c603ff928401e0b1c401e1f0c402aab08416d6c01fe4c04f,0x1bdc5a4829305c9c0941efbe0921687b09804a4f6c402d0b5c202b994c4048c,0x193d3dd7287ed83d501e3a29dbbbd5ced9093ad5aeaeb8adb03b1cbd69aab04,0x1ad8001e4c00188b0c02c049ec08003df410ac7a4fafdd5048acaa3e3ed56e7,0x13ca5c2028fb58202c1a48203f8d3c403f8d2c401dfb1c275a18203eba08463,0x1b1d4d106a2cbb1d49107dfa0b6929305dec0940ebba0921cedd09803eba684,0x105fca396eded26a4cb85ed0182809b83fd06a9cbbb83ed128df2a3ad04cfcb,0x105c6c03bf4c041a0c02e1ed1c080094ae4e6fcd10296efd4dbed6fd0a2a3dd,0x194b5c202fea5825c94c404cac38414858604fcb28448928629d0a603f6c084,0x16388d2cc8307ee82e4829305e380941b83f0921783e098489cc603f6c68401,0x1f3ed01c8f0b9abed05ffebdaa3ed0190a793d3ad33cbc894d1018a8bc89491,0x143f0c022049ec08003df417ac3f0b5ed28848bdddd09b5c4fafdd501cac5e0,0x105bb80941ac3d09212c9d09803adc684059ee384059ee28403adc08443f4c0,0x1d3ed06cfacdb83ed02e0e9fb94d107dfc6a7bc917489a6d291079192e8f291,0x18fa08423e4c059a0c02815e680800d20d98080039f4138c09b83fd03ee878e,0x18582049084c40490838404908284028881c4028881840fdbc0a60280e0c402,0x160aef2b3d517b1c7d2d504cde09419ccd0920f8dd098049aa6c448b5c20288,0x1808404dd807780c02a079ac4f4ddd57bcbd683f533cc9d93dd0592e7e883d5,0x1f6d5c2049bb484049bb384049bb2843ea28603dda18409e8b0a604b0c403cc,0x1b3ad02dfb2c4d2a904fa80941bc2809210a1a0983eacc602d5c6c47ae68402,0x184ad9fe3d508e1a6d1fdd54eec9d93ed02bee99ae3d501bd8bd69bbd2deef2,0x101f5b486039a828403d2c602c1d0c401a290c02d1a9480800904ae80800a03,0x1e09420dbc09206d5809802c1d6c402d6f48474b78605f1e38413c18e57e586,0x105fccaa3e3ed37edced3ad05afc1d69aab09f0e79abc91048aca80d29105f1,0x1810290eaf1dcc501a98ddaac8101f5cdced3dd028ad0d899df01d6c5e3addd,0x17bd28401ec80c401d99084019fa0c02d10e9939dc511aaa68d8501eaec84cd,0x180d0920fe7e09801ec86c401d996840493e48401a19786059d838401efd586,0x1aa80d3d909ca80d3d138ca80d2d1028ef185b2a90698f185b2a105f8c09421,0x103ad879abdd503d1c79abd9d02a8c79abd91038ec79abcd501cf879abcd11b,0x1c02a1a9480800901908ddbcc8104d68ed583dd01b6e09b83fd0292ccdb83ed,0x12f85860181a48603d7e28426c1c403b1a1840f94b0a604d2d0c41996c05190,0x1ccd39504dfd0941aafc09206dbc0980495d6c40394b5c40495d48404d98384,0x101dd88c1b3dd32e59ba3db4fceb4ad8106a9e5b3ecd502b7ceb4acc105d588,0x186028da28402aa818407a7e0a605aea0845cd0c02e32eaa3e3ed54b0f9c3e9,0x1a5c3dae29b05e4c0941e9480920a9af09805aea68405aea48405aea38470d5,0x1d3dd0299a8ccd3d5019ae8ccd39d1ec0aff2df78a8ccd2dd078fb185b2a101,0x1e6eeb4adc15bc6d5f5a102ffc5b3ed95038ec5b3ecd55bcdab84d103cea8cc,0x16c8cdb83ed09c09ba3df01aa85b3edd55bcccdddc502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c33 : check b33 d33 = true := by decide +kernel
end

section
private def b34 : Box := ⟨![36569088,0,0,45711360,36569088,0,0,101580800,130023424],![73138176,18284544,9142272,54853632,73138176,9142272,9142272,105644032,130785280]⟩
private def d34 : Tree := packed [0x1c02a11d7808001f2411ab380800911f6808001ea411a9480800d04ae80800a,0x102a1e4c4048ff384048ff28424d2c603eba1c403eba0c41796c02fc4c04da0,0x1eb0291a1d5fadb05b1e0941df7e09215948098048ff6c401ee8ac601c5d582,0x1c798d3d56e90fcd3d502bda2e3f3b50286d0fcd3ad5da1d6a2eb05b981d5fa,0x1d384049fd28402bfd0c44ff4c00180f0c02609cd8491fdd509cde6cbed03a2,0x1ccd29105aec0941de5f09214c3e09802bfd6c426da88018dda8604c484049f,0x10294e09b83fd04f78f9b83ed098f9b83dd0ab7a5b3ecd104ffa0a4829357c8,0x18402adf1840cb980a603b680c40396c04ef0c02a2a8ddaac8103c8aadae3ed,0x1c0920cae909802bed6c477c68403dde5c403f8c48404c8938456948a03c082,0x1ecd5019fa8ccd39551e8ccd2dd02f388ccd2d502a488ccd2d104c8b09419ae,0x13ef0c029019faf9b83ed36809ba3df0184f1db83ad018985b3ecdd0583a5b3,0x1b6c402b6b5c405baa3841ba48a058fd284058fd18405baa0842ad6c037f4c0,0x1812fe798d39d54a798d39508b28798d29505e8f09420aa909207f3e09802b6,0x1ceeaeb01ac8aeb8aeb07fae3cded9503a7aeb4ad8125c3cdec9d0291aeb4ac,0x106e580a3fbeb03c0e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c34 : check b34 d34 = true := by decide +kernel
end

section
private def b35 : Box := ⟨![36569088,0,9142272,36569088,36569088,0,0,101580800,130023424],![73138176,18284544,18284544,54853632,73138176,9142272,9142272,105644032,130785280]⟩
private def d35 : Tree := packed [0x1c018e4c059f0c02917fd80800917fd80800d1ec2808003b91ec28080039f42,0x1f4c404c2f38404c2f2840792c6029ab1c402a1c1840f82a0a604bbf0c40fa6,0x1a290a2d703e5eb92d704c7909419a7f0920e95b09804c2f6c402a1c58204c2,0x1c0800d06b2a4868dd507cd84a3ed07d3c78ed3d509efa3fbad04d0d5f3ad0a,0x15d948603bd828403bd81840ff8a0a60e90c4048bf08412d4c04f90c02714da,0x1c3c2d504d3b09419ec80920efed09804a6a6c402ccf5c2049a9484049a9384,0x107aea5abddd5018e9092d3dd019f8afad3dd04e1e89583d503f0d5f3d51993,0x1df948602ece28429928602c3d1840eb2e0a6048eb0844c80c0291b9fc08009,0x1e2a904e5e09418ddb0920fa8809804b6c6c401a0d5c204cbf48404cbf38401,0x1dd4aadf8e3dd5fcca2e3dd03f3a89583d5588be9a4a152b3bfe2ad01b7d3bf,0x1049680845890c02807d0c08003a34106df85abddd54989efa5d502c8a5aef3,0x104dde6c402c5c5c205ab948405ab9384018d94860491828435a28603dbd184,0x1fad2dd1a8ab3b4a16ad194b2ad09ebd194b2a905ab90941d8ad0920fc4e098,0x1091a859ee5dd07d8a69afdd50b8a9ee5d501d9ad8cb3dd068ac8eeb3d5418f,0x104a8e38404a8e2840486c1840fade0a6039ff0c466d0847ce0c02a17fd8080,0x1a79abc9104e1a0941ab8d0920cdfd0980486c6c402aad5820494c48451d786,0x1fdd50199cbf9dbed03fa899ae3d51c8fa3fbad31e79abd9131e79abc95018c,0x1a18404b7d08455c0c028018bc1c5bdd54ccbfd8cc101f78ed8e3d50681e6d1,0x196c6c401a9d68414d5c405af84840190c78605af83847fc48604afb28404a5,0x1d504faaa80d3d514b0e382ad0ac9f0e382a905af80941de8b0920cb5b09803,0x101ff91b193dd03bbc79abdd502c4a79abd9502a1879abd9102a1879abc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c35 : check b35 d35 = true := by decide +kernel
end

section
private def b36 : Box := ⟨![36569088,0,0,54853632,36569088,0,0,101580800,130023424],![73138176,18284544,18284544,73138176,73138176,9142272,9142272,105644032,130785280]⟩
private def d36 : Tree := packed [0x105948406db838406db82845a81840299b0a65a808458a6c07484c00890c026,0x1e3cdecd50acfceb4acc10bdf8798d29106e3a09425d1e0925a868403b1aac8,0x10c92a09b9bef01b483cdedd504f0c3cded9501c2e3cded9101c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c36 : check b36 d36 = true := by decide +kernel
end

section
private def b37 : Box := ⟨![36569088,0,0,36569088,36569088,0,9142272,101580800,130023424],![73138176,18284544,18284544,73138176,73138176,9142272,18284544,105644032,130785280]⟩
private def d37 : Tree := packed [0x1fd80800d1a9480800904ae80800a15e680800c1a9480800c1ec2808003cb41,0x1c40389b0c443e6c046d0c02a01c9c08001ee1381c08001ea4214dac0800d17,0x1c604aa96c464f5c20589c4840589c38401b9c4c603d08284028092c601bff1,0x1c1c8ab92d70380d2ab92d30dd58eb4ac8106d2d09424f5c092018ba0985fbc,0x102b0e6e1d3d501fc8aeb93b501aff0abcbad06e7adced3ad0392a0abbaeb02,0x1bcf4c601ead2c470a28401eb91c403a7f0c41dd6c04ca0c02a0cbea3cebdd5,0x18ac0941c9dd092129ef09828ecc603ef86c403cb85c402fca4840497d38401,0x1eb48e290a2db02b8ebd5fadb019ceaebb2ab02c3e5b3ed9506bbe5b3ed9105,0x1c406b6c079f0c02e02fee7e883d5028fd0abcbad02ccadced3ad0494e1d5fa,0x1a5c40290c48404f1938413a58601e28486038f928441b1c407b880a602a3b0,0x1accddd810489a8ccd3910587c0941c8d90920db09098309cc60499a6c402e3,0x1ab8bed3c8aa3e3ed6cc78ed3dd04c0b0f9c2ed29a1d5faeb07f6a5b3ed9112,0x1800d1ec280800912a3a1bcd501a88add8cc53dec9b8c8502d7cb85f3dd48cc,0x1f3c284059ab0a61fa0c4048f908456c01ee4c04be0c02a1cab80800917fd80,0x19305f5809418a3f0921891a09803bcc62286c4048cb68468a4c403f3c38403,0x1c8f3dd0799c5b3ed9501baeccddd850aeccddd8104d0cdab84d105eea5c7d2,0x14e90c02806c5808003a341038b81b9cded04dc8b8483ed039ceeed83dd668c,0x195c4019d94c403e3838403e3828446e1c423b18405bbb0a60485f08422d4c0,0x1dd85029feca7e4d1059ae387d29305ba80941ab9e09215ebf0980485f6846a,0x1b182a89ded04c0cbd5f3ed0389d0d693dd24ad8cb3dd08d4a5b3ed956ecccd,0x1d5b38421b58601a5a48602f4f28402d0b184109fc0a604a3d08449f0c02e01,0x1dac2a104d5b09417d4d0920cd1a09822dc8604af968401a6a58404b0f48404,0x180acc321c8ab84a520c8ab84a102ddc8ccd3d573a8ccd3954ea8ccd39171b2,0x1f3ed0392c8c1b3dd1af1b193dd13eaebb2df26c2da9da505f085b3ed954d8a,0x1c41fe18405efe0a603dbb0843d802684c04ed0c02804ae808003a341498bd5,0x1921497809807ed8603dbb68401c5e5c401c5e4c403c3b38403cbb28401a681,0x183ed09f7e5b3ed950fc5b3ed910fcccddd8504bba0c7d2930583d0941bf7d0,0x1f0a604d7c0c447b6c007b4c04790c02b1a9480800902f0c09b83fd048bacdb,0x1e996c403ac85c401dbe4c405c4a3843d84860587a2846ce286049ab18405ae,0x103b8eeb4acc10685ceb4ac8108cea798d39505dbc0941fdff09201db9cc603,0x1ed01ab8aa3e3ed0190c38cd3db03d28aebb2eb02c58aeb8aeb08aae3cded95,0x18a04b8e28404b8e18411a3f0a604e0a0840cf6c01bb4c05290c027278cab8b,0x185c798d39504e0a0941ab3a09209e3f09804e0a68404e0a48404e0a38419a5,0x1dd01f983cdedd504a5e3cded9502c2eeb4acc12cc798d3dd06f8c798d3d501,0x104b4a1840df380a604df80c43596c013c4c05280c02c1a9480800922e3cded,0x105b6f0941df580924bacc604eac6c402efb58404b4a48405b5e38405b5e284,0x1acc507fa8eb4acc101ece798d3d5059ac798d39501ea8798d3914bc2fcd2d3,0x103adceebed01deedced3ed1880ebb2ef01b483cdedd50695e3cded95548eb4,0x1ba838404ba828404b181840ff780a604ba808433a4c04d80c02a0ba2a89ded,0x1db1280c7d2d304c190941986a0920e90c09804ba868402bbf58203bb848404,0x1edd10183cded950aaeb4acc507b7c798d3d513e798d39505e798d39140c7d2,0x1c0841d96c04b84c03c80c0250de09b83fd12cf9b83ed069a83cdedd50883cd,0x195059ac0941cf6f092059ac684059ac384059ac284059ac18410a2f0a6059a,0x19d9104deceb4acc504ef8eb4ac8103cce5e4d3d50388a5e4d3d10388a5e4d3,0x103e081e79dd103e081e79d950d81e7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c37 : check b37 d37 = true := by decide +kernel
end

section
private def b38 : Box := ⟨![36569088,0,0,36569088,36569088,9142272,0,101580800,130023424],![73138176,18284544,18284544,73138176,73138176,18284544,18284544,105644032,130785280]⟩
private def d38 : Tree := packed [0x180800d04ae80800a17fd80800c04ae80800f1ec2808002a71ec2808003d542,0x1c6018c91c401b1b0c41ff6c015f4c064f0c02b17fd80800914dac0800c1a94,0x1c6019ae6c401f4a5c405ac948405ac938425a4c602dfa2c402a7d28403fea2,0x1c3cef2d701f9b0d6a2ab07eb85b3ecd105bbc0941eaeb0920afa80980494fc,0x1090481aae9cd8542c4f4ddd506cc87e883d508df8fe1d3ad69a0a482db01a2,0x1f4838423c2c403d0c28408d182048390c409c6c019c4c04880c02a1b9fc080,0x105f7e0eed2d305d3b09417fca09218bac09802fbf6c4039ea5c4039ea48403,0x1bd0284b0a2d3ad029693bc83a905ce85b3ecd504b7aaf584d10181879abc95,0x1df07d0c08003a342018180cafded01d5a4868dad039f89efa3ed03bee3abab,0x18682c446d2840bb2c604bfe0c41fad8004abc011c4c05af0c02a07d0c08003,0x1beb0920fffc09804a896843c9a860490b5840490b48411bcd3a604ccc38404,0x1fad3ed07dea7e883ad3292e8a3a9028dc5b3ecd507afa9cdc4d104deb09410,0x18402b5c1c402b5c0c416b6c03ee4c03ed0c02942c4f4ddad2cb092cbed6fea,0x1d0920fdea0980298c6c402c3aa8603f2a584588602c2848404bfc384058682,0x1ab04b18febaaab078dc487acd502d5e7c5d2d505a187c5d2d1058680941c84,0x1b0c402b6c04e80c02801cacd8cb3ed5d80a483d70385d2e8a3ad018b8bd5fb,0x1efb58415f98604ac948404ac938432848a03a5e28403a5e1840e89c0a603ef,0x1c8ccd2dd05ba88ccd2d504ace0941895a0920bb0c09802caa6c401a5968403,0x1e6c01ee4c04ea0c0247ae09ba3df40c5b3ecdd05c9c5b3ecd579c798d3a152,0x18ec584048ec484048ec384048ec284048ec1840cedb0a603c8b0c446a08408,0x1a3cdecd5079b8798d2d5048ec09416ed90920cead0980298e6c401f5e68404,0x102dfe1c408f390a60397808423d6c06dc4c034c0c02a13cf808001aa4105d1,0x19421cce0925dd6c402b9b68403a6ba8607c88602cdd48405fed38406869284,0x1aca2da9cd50482aeb4ac8102c786bed2d56ec2dcc2d307be86bed2d1068690,0x1c2808003cb4106ccf1b193ed05bfc2da9dd502b6ceb4ad850496aeb4ad8103,0x1c011e4c043d0c02a1cab808001a93e808001ee4217fd80800d17fd8080091e,0x1c38418f2c403f6c28401e8d1c402a6f1840cfda0a60289f0c40285c0843b96,0x1e5b3ecd505de8eb4ac8105ffc09421a8909269dc8604dca6c4048fc484048f,0x10284f2bed3d5039cafebb2d743efeb92d70489a3cdedd507f5eccddd8107f5,0x1f384058bf284058bf18411e590a6058bf0c432b6c050d0c02a03aacb9c83dd,0x1d1058bf0941ca5a09233bc8604d8c6c433b68470fa86768584058bf484058b,0x1dd85029d85b3ecd104f38ccddcc1018cceb4ac8506e6a798d3d501b98798d3,0x1840896c021d4c04d80c0290cc3cdedd104b5a5b3ed953de5b3ed91029d8ccd,0x1049396840188e58204a6a48403e1f38404a8928404a891840f82b0a604eea0,0x1c5b3ecd505f1a798d3d501908387d2d304eea0941b81a0920beee0985b96c4,0x1018cd1b1b3dd02b0a3cdedd502c0a3cdedd102c0accddd851dcccddd8102dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c38 : check b38 d38 = true := by decide +kernel
end

section
private def b39 : Box := ⟨![37584896,0,0,0,36569088,0,18284544,101580800,130023424],![73138176,18284544,18284544,36569088,45711360,9142272,36569088,105644032,130785280]⟩
private def d39 : Tree := packed [0x103cf11c7c08001f204bdc08001ee431694c080091f808001ee411ab3808009,0x1c2c603f081c408e1840db6c0a603f8f0c40cdcc053d6c04df0c02911a8c080,0x1b0941deaf09204f9b6c402c1a5c205afb4c47b86c603feb3c403feb2c40180,0x1d52da1d683b502b4e0d4c3b50ba8c3b3ad02dea5a992df0af7aeb4ac8105af,0x1c02911a8c08003cf11c7c08001f24204bdc0800b08fce2bafdd50687c5eaf3,0x148c4c6048292c45ac2c603d0d1c40ea4e0a60282f0c40296b08445e6c04df0,0x1eeb4ac8105a9a0941dc9809204f3d6c402d5f5c205a9a4c42986c604cae3c4,0x1fdd506e8e5eaf3d579a39ff3b556efd9dbad50caafd3ad01f6c5a992df0ac5,0x1b2c47b928404ecc18411e590a604ecc0840dfcc01cb6c055b0c02608d4a2ba,0x19204b9b09802f6a6c401f6a68402d4d5c204ecc4c401bcd3c403aff38403f1,0x1bd808003a34106db8491fdd508a7c798d3d50595aeb4ac8104ecc0941af7b0,0x1b18411dea0a604edc0841cb6c006a4c054d0c028049ec0800b1ed1c0800908,0x1d6c40289f68402d9e5c204edc4c4039383c401dac3840e918e04e4b2c404e4,0x119e5e0f3dd0894a78ed3d505aeeeb4ac8104edc0941afce09204a2b09802e3,0x1840fcbf0a603f6e0846cc04cc0c02a08dc80800c14e2aebddd06cbc4868dd5,0x1b09804d3968401eca5c204d3e4c404d3938435948603f1f2c45cb2860395c1,0x10194c4abb2df24ac8f82d74bed9bb4a13289ddb48304eef09418eee0920ea5,0x180c0286482aebddd069f85dd8dd506b3a8bcb3d501c0a8e3bd01b8e681c3ad,0x1c404c6a3840dd2c404b8d28406f28804c6a1841287c0a603cba0840ccbc068,0x13bcae78d8504c6a09419a2c0920be4d09806fcc604c6a6840281f5c204c6a4,0x103a34222e0b0ddd53bc69cecd101a4a4e283d505bcc5dd8dd5068cc8bcb3d5,0x1e2c44fd28a01a4e184058eb0a604e2a0844cb0c02c049ec08003df049ec080,0x1fd8601becc86068196840389d5c214b4c405ece484019ff3c404e1a38401a4,0x134e4eef483019fa08fd2a70899a08fd2a3068190941887c09208d4a09802e0,0x18dd509b8e78ed3dd0e88bcb3d505c1eae78d8102f3abb1d4a1019ec4eef487,0x108cee5dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c39 : check b39 d39 = true := by decide +kernel
end

section
private def b40 : Box := ⟨![37584896,0,0,0,36569088,9142272,18284544,101580800,130023424],![73138176,18284544,18284544,36569088,45711360,18284544,36569088,105644032,130785280]⟩
private def d40 : Tree := packed [0x15586c03ef0c02b08dc80800c02b6808001ee41189c8080091ec2808003d541,0x101f6a6c603af93c403af92c402a5e2c602ffd1c409e9d0a602ffd0c4028cc0,0x1dcc10aeaaeb4ac8105f5a09420eed0923cc6c404e8e68401a8f58205b5c4c4,0x1059786bfa3d503cca5f3e3b54ef0b2bbad50e5f3e3ad04cbc4abb2df6e8ccd,0x1a603c9d0c416c08451f6c044b0c02a0d8a80800f09a5a3a3add56e86debd95,0x1c40182c6c660a3c4039eb38403fee2c401a192c6018981c402d791840ca690,0x102cbc0c7e2df0ad9aeb4ac8105c8c0941ef6b0920581a6c40284e5c205c8c4,0x1c0c02a099b83a3add505f6a6bfa3d55890b2b3b502bbe5f3e3b53dad8d83ad,0x10282b2c4028cf284018981c40386b1840dc0f0a650f0c403bec0843cb6c03e,0x105dba0941fded09265d6c403a9e68401ddaa8601efd58404b9c484048fa384,0x1a3d5038b90b2cbb50d90b2b3b50bb6c5b3ed950bb6cccddcc101caeeb4ac81,0x1b6c04990c02b08dc80800c0d8a80800f04ae80800b038da9c0b3dd0286d0da,0x104c3d4c4049983c40294c604b0b2c469f2c603c6c1c401a9f0c4029ef08449,0x10290eae78d810d8e8eb4ac8106e2909425cbe0920188bdc604fca6841df5c2,0x1d3b506b7a8e8a3ad04e3c8aba2db02e7a4abb2d70297b0abd2cb16eaebaaab,0x19ee0a61ec7a08403b0a6c0059e80c02c0da3a4868dd55cc78ed3d502c5c5fa,0x1e5c208e795820886b4c426e4b4842ab8b38409cb94c614fc92c414fc91c476,0x198d3a134abe0940291aad092018e9ee0980280fdc60ec3fd8634abe68401ee,0x1cf9ee4d520a9878ed3d51396aaebabbd25a4c0abc2df24d5cae78d8111be87,0x1a6a0a603f690840edcc047e6c04a80c02e06a4aee7c4dd4ed584868dd5089f,0x19ccd8605cfd6841ef5c204f8d48403b0a3c4019d838403f692c403f691c40e,0x1a9818d8102d3eccddcc104c6ceb4ac810187a5e4d3a105d290941ebfc09202,0x1d504d8878ed3d576aaebabbd20c38cb3bd01faa4abb2df0191e8aba2d704c3,0x11baf80800908dc80800c06ca84868dd502d3e7c0cd95278f9ee4dd0ab28cb4,0x1838404cd82c42ac2860cd1c40496818410a280a604a2c08414f6c04fc0c02c,0x10594a0941cd4a09206cfe09804d9d68405cac65ac5c40496a4c47bd48404cd,0x189e7c3a3b55587c3a3ad7c85b6a2df12c4abb2df018cab92d70584accddcc1,0x1c1808003df07c1808003a34203a2e4c3add50584a7febd9505afa7c0d3d501,0x196a38404ebf2c4018e938625928603b8e18412cf90a604e4d08453d0c02f07,0x19415e180920985a098018e9dc60ffcc604f9e68404b0b4c446b4846693c404,0x1df029ba1a7bcc304ceb9d4c30285eccddcc107e8cef4832190d69aa3058990,0x1a4a0c7cdad049dc8a3ad95079da89083d50882a793bd4aa882b3ad2aa4abb2,0x18413b580a60491e08417b6c00284c05090c02d1baf80800902f585a68dd502,0x1b6840190c5c406d886058cb484058cb38402848601d882c4038fd28404e7d1,0x151d280c4d502a5e9818cd1058cb0941adca09201e69098368d8649ec86058c,0x19ddd07aea7c0d3d549a3cdeda501dccae78d8505b48ae78d8103f6e9818cd5,0x1ab918414b780a604b2e08453f0c02e07c1808003df07c1808003a34249a188,0x1019fcc8605c0d68437b5c405c4e48405bab38402cdc2c402e8828409c28a02,0x1bac9c7f4ad3ea2cad2d33b90d682a705c4e0940edb9092099e909801b0bd86,0x19dad4cc79abd9104e68ae78d8101aaaff7c4d504fc8ff7c4d14ccccddcc101,0x109ebd5f3dd0a91889083d514e2a793bd04a981e7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c40 : check b40 d40 = true := by decide +kernel
end

section
private def b41 : Box := ⟨![36569088,0,0,0,45711360,0,18284544,101580800,130023424],![73138176,18284544,18284544,36569088,54853632,9142272,27426816,105644032,130785280]⟩
private def d41 : Tree := packed [0x104d2d0c410bcc032f6c05df0c02a1ab380800911f6808001ea4104ae80800b,0x1c2059f84c403ae83c401c1c3844ee4c604a0e2c41ce2c60483f1c40fdfe0a6,0x1ad5aa79dc2df08a7eeb4ac81059f80941d8fd0920186809804efc6c402caf5,0x11ed1c080090882e491fdd543add693dd06eda798d3d5798fd9dbad1fcaafd3,0x105cee4c445c3c404f4d38401f992c401f9918407dfd0a604f5808455e0c02b,0x1848306f0e0c7e2a305cfd09418dbf09210bab0981bcd8605ba96840297a5c2,0x1d529c0a8e3bd31e79dc2df09e3cef2df01bce1e79da133e9f4f4a10199c7e4,0x1df049ec08003a3420788e5e9cdd50185f28dd4d506c88793d3dd01eb88c6b3,0x1ee8384019282c417e28a0192818407bbf0a60492e0844ec0c02d049ec08003,0x1d09419c390920a91b09803eead86068fc68401e9c58205808484019283c403,0x18d813ea8c5a4a12fc3f2c48702bfa3f2c4832fd1b2b2a50682f1b2b2a10690,0x1bafdd501d6809b83fd03b8c8c1b3dd03a183cef2df0283c1e79da105d98ae7,0x1c05c90c02908dc80800c17fd8080091ec28080039f4101cde5e3addd0998a7,0x1a5c204dc84c4029183c40291838404a292c404a291c404a290c421bcc02ad6,0x18aa482d706b880c7e2ab05a8a0941dc2f09213abe09803bfe6c462b68401f2,0x1d501ccc0a483d703cbc7e883d573e29083b5028ca29083ad028caaa482db17,0x194d184119fa0a604df80c4199cc01ce6c05db0c02504ae80800a099d84f4dd,0x1fdd09804df86c402b4f5c204df84c404df838403f9f2c465928401cab1c403,0x156d0c02806b2c4f4ddd507f5a7e883d502db8eb4ac8104df80941aac909207,0x18405828284039fa1c401e2e184129eb0a6019790c403eae08411bcc025b6c0,0x1941beeb0920183f098028896c402f9f6847695c4029fd4c402e2b484058283,0x1dc80800c0897e7e883d506eb85b3ed9502c88eb4acc103eceeb4ac81058280,0x1928401d2e1c402c1818412e380a604ddf084138cc05bd0c0281b9fc0800908,0x1b0920c89c09801ed86c402f0f6840296a5c204ddf4c404ddf3840481d2c412,0x1a69afdd507e6e8eeb3d5668af584a15cca80b48334ac9da2a304ddf094178a,0x103aa91840facc0a60488808451d0c02907d0c08003a3410194a2dfeddd04ed,0x10d8ea09804e1d68401b5c5c204e4f4c404c5e38402b2b2c401b7d2843ff286,0x1ad01b383cef2df1cc9cdc4a1178780d483019ed3b9e28304f580941ac0e092,0x11b9fc0800924e4868ddd06f9a789cdd505b789c7e3d53ea09ee3bd7fe5fad3,0x104e594c404e4e38404b0b28404b0b18413a7d0a604ad80840afcc051c0c02a,0x18320ec9da2a36da080dda904e5a094168080920cc5909804e5a68401e8d5c2,0x1d7088ba8eeb3d50191e4839d01a3cef2df02aae78d8148eaf584a13dea80b4,0x1a603f8808451a0c02c07d0c08003a3415582dfeddd04bbe69afdd56fc3ab94,0x18604dba6840196d5c404dab48404dab38403e2c404d3828403cfc184149480,0x1adf2ad07d3c7a2a501e78080ddad04dba0941595e0920acdd09838dd8612ac,0x1bd950287879abd9154aae78d850195f1c0acc75191c0acc369aa80d39527d0,0x10789a9c7e3d50983cef2df0280a79a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c41 : check b41 d41 = true := by decide +kernel
end

section
private def b42 : Box := ⟨![36569088,0,0,0,45711360,9142272,18284544,101580800,130023424],![73138176,18284544,18284544,36569088,54853632,18284544,27426816,105644032,130785280]⟩
private def d42 : Tree := packed [0x1f0c02a3e808001ee4117fd80800d17fd80800908dc80800c1ec2808003d541,0x1d2a6c6039e93c4039e92c401aa82c603c6a1c401f290c401d4908454e6c043,0x1aeb4ac8106e4b09425d8c09203a8a6c401c886842bbac66595c204c584c401,0x1cde5e1d3b506bca5e1d3ad01b2b19dc2db05dac9b2f2db03edc9b2f2d70ee6,0x1c1acc003b596c006b3c0c02d0af3808003cf410dade4868dd54be78ed3d502,0x1848403f9d6c60d9d93c419c9a384208d82c42486d1c41bd0a0c40f8fe08401,0x1810db2f08f82a33b94809402c8d2d0920195acd0982cbd868413e2a5c42ae0,0x1d3ad368e88cef2db10c4e8cef2d709e7e4d682ab0897c5ebaaab2c88cae78d,0x1c0800947aca4f4ddd52c88c99ebcd507b787e883d50aa585e1d3b52e9ae5e1,0x186c604d7938445b2c62cb18202b680a604aae0844390c02a17fd80800d1b9f,0x18f82a30689d09418cab09217bfe09804f0968401c8d5c22e858205c0f48419,0x1afa3ababbd2fe7bcb3ad03ac8290a2df02a2caf584a102888a80b48307b286,0x10af3808003cf410296c1f0cddd08ece5abddd531a3ab9bed0499c5aef3dd02,0x1a58205d8c4847d96c604e6d38401c2c47ed2c601d9a0a604e1b0844cb0c02c,0x18308d5818f82a30682d09419b0d09213dce09851fd8605e3e6840baa8602b4,0x1b9e3dd0294e3ababbd02c2a1f9e2df01a3e0f49da131a98bf4a102dda98c94,0x107d0c08003a3427fa2dfeddd0991c69afdd503e3ab9bed06a78688a3dd04ae,0x1d2e48404d893844d82c44d828604a8f0a6048ba08446c0c02c07d0c08003df,0x106b0f0941a9aa0920ce5909803adfd8617dc8606a8e68405ba8601f6e58204,0x1ad04bb83cef2df06dbeae78d8102cd89cdc4a1028aa780d483068fb3e0d8a3,0x1868ddd09b7c789cdd501f7caeb9bed01ecc78ed3dd01c4a9c3ebbd28c88cb3,0x1c40aecc044d6c04e90c02d11f6808001ea4104ae80800b17fd80800902d6a4,0x1ae84c42f868604e5e3842584c603fcc2c42f82c603fcc1c40eea90a604a0b0,0x1e78d8109e0aeb4ac816bc5e4d3a105b6b0941dbb80920595f6c402c1b5c205,0x194d50789c6b5a3d57eabd683b512a29083b501ae879dc2df5ce3cef2df04aa,0x1c4049bf0843096c04990c02b14dac080091f81b9cddd08888396edd523d1ca,0x1f5820592a4845bd68604bcd38404bcd28402ecf1c401cfe18410a290a620e0,0x103fceccddcc104eaaeb4ac8105a2e0941da4d092059896c44adac60985c221,0x1cebdd5078286e1d3d532e8ab93b578c3c1c3b501b7a3cef2df03fce79abd91,0x1f1838404f1828404f1818412f5c0a604f180841cc014f6c050f0c02c0499a3,0x1f8d0922cf09839a6c404cac6847ffa8601b2d5c404fda48413e7861bd68604,0x1aaa482d706b4a79abd9568a79abd9127c9818cd106f58ccddcc10583e0941b,0x1840ce3f0a604bac0840183a0c02f07a2c7e883d518afeb93b512a3cef2df13,0x104ed968401c5aa8601bff58404cea48404f3d38401b3f48601fbd28401fbd1,0x1d109a18ccddcc17285e4d3a1019ca68f82a37a8c9dbaa30680d09420d2c092,0x1de8ec3c3dd71c79dc2df029b85b3edd509a1879abd9503aae78d8124b297d4,0x1daac8101ae83e6a3dd14aaed93dd5dc9d1f3dd5b90dfa2dd02c090f9e3dd01,0x102c0cd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c42 : check b42 d42 = true := by decide +kernel
end

section
private def b43 : Box := ⟨![36569088,0,0,36569088,36569088,0,18284544,101580800,130023424],![73138176,18284544,18284544,73138176,54853632,18284544,36569088,105644032,130785280]⟩
private def d43 : Tree := packed [0x1c0c0281ec2808001a93e808001ee11f6808001ea4315e680800d1a94808009,0x193847ba4866dc2c4029cc2840389f1840ce9d0a64f80c403b690843ce6c034,0x10a96ceb4ac8105dda0941fe9c0926dc6c40397d68401849584048594840485,0x1cf4103b0a0a3e3f505a6caa3e3dd5bd0f9c3d50bbac3cded9502eeeeb4acc1,0x1ebf28404ebf18411aeb0a602cad0c402cad08435c6c04ab0c02a0d8a808003,0x198d39105aac0941dcfc09202cad6c402cad684059594840595938429b48604,0x1a3cded9104ccaeb4acc50492eeb4ac8503a0a798d3d502b2c798d3d102d3e7,0x1c0241f80808007413eedcef3dd3eedced3dd60a3cdedd503a4c3cdedd103d2,0x1ddd48404ddd38404ddd28404ddd184119ab0a604ddd0840ce6c01ba4c051e0,0x1acc107a18798d3d50184e798d39504ddd0941aa4e09209dec09804ddd68404,0x1029aa3cdedd504a3a3cded9502c1ceb4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c43 : check b43 d43 = true := by decide +kernel
end

section
private def b44 : Box := ⟨![36569088,0,0,0,37584896,18284544,0,101580800,130023424],![45711360,9142272,18284544,27426816,73138176,36569088,35553280,105644032,130785280]⟩
private def d44 : Tree := packed [0x1c041a6c056f0c0291cca80800d0ccc808003cf16a4808001f24204ae80800b,0x1dea4840b86c604f8f38404f8f2c40583f1c410e1a0a60583f0c417ed801fcc,0x187dbf2db08bbceb4ac810588a0941c91c0920584c6c402fac58203a5d4c401,0x103cf4107a583a3add508e0e6bfa3d507e4ab93bd0ec8ab83b50184d5a2df16,0x1e2c441d2840396a1c40c8bf0a60493d0c418ccc00f96c05690c02906a68080,0x1a30580f0941afff0920fccf09804ecf6c401b6e58204eff4840493d38402d4,0x188c1b3d501b8c4ab93bd01b2e3e9e2df0e879d94a116ec9af48301fac0e4d2,0x10c0d8a80800e189c80800d1ec2808003b9410880a5e3add56a878ed3dd0485,0x1f3c403d9a2c40481f1c4039ec0c437d6c055c0c02b02a6c0801e4106c58080,0x1f690920ad2e0980481f6c427dbc63f8ac602b495c402b2d4c401cfa4840481,0x1f2db03d6a98db2db03faacda82d70696cae78cc1029daeb4ac81068dd09421,0x1e3a3add505c7a8bbdd950497c6abb3ad039b8aaba3a9518eab93a50192cd80,0x1fe838404fe82c404fe81c410f2d0a646f0c404b790842ce6c057e0c02906d3,0x1b4ac8105a380941da6b09204fe86c416aac601d685c401b284c403f1948404,0x1954aaac7b3dd05f186bfa3d504d2c7e3d54aa8ab83b507f7aae78cc1019d8e,0x1b0a603b690c414ad8051b6c041c0c02908bd80800f5ac3a3add507f7a8bbdd,0x18204ddf48401a786c601caa3c401ecc38403b6f2c401a7d2c603b691c40bcd,0x185dab2d7019acfeb92d70bd48eb4ac8105da80941fd7c09205da86c401f5c5,0x12b06c580800c0a84e3a3add501a0c7cbed049ca6bfa3d503cc85b69bbd03ad,0x1c604a6b38404a6b2c401b0c2c603f1a1c4099ab0a603f1a0c44386c04ad0c0,0x1c105c7f0941ef380920286ec86039b86c4019ceb8602e0958405c5a4847bb6,0x1ecaaf3b50395caaba3ad17e7eee2df029fcd80f2db0be98db2db0bd3e9818c,0x1808406cd8047a6c04690c02b70a3a3add5099aaa99cd95039ae6bfa3d502bd,0x1ab860292b58404b2848403fdd38403fdd2c403fdd1c40dbfe0a638d0c403c5,0x1bcd501e8c9818cc105c0d0941ecae09254cd8601d09c8603cbb6c432a68474,0x18ac7b3dd01b9b2c7e3d502f28fb69bb5148caaf3b50caaaaf49d810b81a6a7,0x1d1c40db1f0a603e0d08403ccc062b0c02e1baf80800d0ad4808003cf410386,0x10497a6c401cad58204d9848451a68603c1f3840cd2c403b4c2842fe2c603e2,0x1acaaf3b56882c992df4385e1a2db0eac9d94a104e9a0941abe9092109f9098,0x1b3dd06a7a4c3add505c0c7c4d73fc8e0ccd504de87c0d3d53884ab93bd01f6,0x1844cf0c02e07c1808003cf07c1808003b54276e09ea5d5458abccd816c82ab,0x1a2978658868604c8f38401cda2c44dd2841be2c603f9a1c4088f80a6058590,0x1b4809413f88092109bf098058b86c415f68401a29bc6029ee58205a1a48401,0x1ab93bd37c2a7b2df78c59582db03ce88ced4a136a196d2a304dbd0d682a305,0x1018d82a89ddd06d385a68dd502c4b09d84d907c5e89083d501b184]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c44 : check b44 d44 = true := by decide +kernel
end

section
private def b45 : Box := ⟨![36569088,9142272,0,0,37584896,18284544,0,101580800,130023424],![45711360,18284544,18284544,27426816,73138176,36569088,35553280,105644032,130785280]⟩
private def d45 : Tree := packed [0x1c049c6c05580c02a1cca80800d0ccc808003cf16a4808001f24204ae80800b,0x111e68604f2e38404f2e2c40b92c604f9b1c410ccd0a604f9b0c40fad801dbc,0x1c2db08c4aeb4ac81058ad0941c9ed0920584c6c402f7d58204e8d4c41be484,0x14107acc3a3add508d886bfa3d50ca4ab93bd1788ab83b516a4d5a2df0daae2,0x1860391c2840391c1c40ca6d0a604aad0c420ecc00181d0c02806a6808003cf,0x1e0941afbb0920fb5a09804aad6c402a7d58204ebf48404aad38409f18e0bf4,0x1dd07f685e3add503eac8c1b3d533a5b69bbd5ce4ab93bd029ae0e4d2a304f2,0x180800c0d8a80800e189c80800d1ec2808003b9410199c48383dd01acceb093,0x1c403b192c401a8d2c603ccd1c403faf0c44aa6c04aa0c02e08bd80800f06c5,0x18106f9b09422ce80920fccc6059486c402d5f4c402cde48401c4e6c603c383,0x1c6abb3ad06b585dab2db02b2a5dab2d77ceb8dd2cb4483c38aab0fe1aeb4ac,0x18d15cfaba4d901a7c8ab94d301f2e6bfa3d504ab88ab83b52faac7dbad05cd,0x1e0c422a1d084039fc6c006b7e0c02d0be783a3add501a588ab95a517efe6f5,0x136dab48403c186c61493d3c4168be3842a9fb2c42de0b1c4018f9a90a60bbe,0x1dab09402aff6b0920794f6c426cbc684079beb86338a8614c9b5c409b8d584,0x107b5e0aba3bd11c0c8ab83b50abea7eee2df0782929382db6bdaeae78cc136,0x1f0a60593f0843ec6c04d90c02a059ae3a3add55da388bbdd9521d886bfa3d5,0x1ede4c402a6948454a7862296860593f3840593f2c40180f1c40493818411bc,0x1e78cc1038b8eb4ac810593f0941cd1f09204cbf6c44886841f8ac623f5c402,0x1bd80800f0298e3a3add505d588bbdd9507c786bfa3d501a8c88dbcd104acca,0x18403adf2c466e2c603f2b1c40bb180a603f2b084149d8053e6c04190c02a08,0x105dbd0941fe0b09205d486c401f1a58204d9948401aba6c601e5c3c401c8b3,0x1b69bbd46a4ab93bd0183a5dab2db1ccfeb8adb03ace5dab2d70bceeeb4ac81,0x1a0a602f5f0c46ce08440c6c043b0c02d0a80a3a3add504b4a6bfa3d502f5e5,0x1a5a5840589d4841dd3c403c5938403e2e2c469e2c602ae91c401b4c1840ce4,0x1c79abcc5028fa9818cc105b3c0941e81d09201e19c8603e2e6840187db8602,0x1d507b2c7e3d56cefb69bb502b4ecaaf3b50a89caf49d8105be879abcd504cb,0x190c02a05aa80800f1baf80800d0ad4808003cf4103a1cac7b3dd029fe6bfa3,0x18604a5b38404a5b2840ef28604d1b1c410acd0a604d1b0840afd8010e6c04f,0x1ebb0941af0f0920881d0980efcc64ca6c40485968402a9a58204e0a4843af6,0x1c3add507b787c0d3d53484ab93bd428caaf3b558a586d2db03b3aeb4ac8104,0x1c4b2c465e28409d28604fdd1c411f1b0a604fdd0840cccc055b0c02f06f284,0x110f380920fbdf09802c7e6c402dca68434f5c40594948430d68604df838401,0x15a88f8e2db32c8f8e2d704dde0b3eda501c1cc9abd8110eae78cc105b4a094,0x1e0c7bcdb01b0e8e0ccd508d5e7c0d3d55384ab93bd17ccaaf3b509c2c992df,0x1f7808412bcc04e80c02d07c1808003cf07c1808003b54201a984c3add504dd,0x101fde5820584c48477878617a68604b2e3840394c28404a291c40cccc0a604,0x1d4a103a5b0d682a3058fc09414ece0920f9fe098028bf6c402fbd6844a9bc6,0x101ee808d8cdb07edc89083d549c4ab93bd2182a7b2df2dc882d2db0284a8ce,0x16da2a89ddd05bfc5a68dd559e0d3b5b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c45 : check b45 d45 = true := by decide +kernel
end

section
private def b46 : Box := ⟨![45711360,0,0,0,36569088,18284544,0,101580800,130023424],![54853632,9142272,18284544,27426816,54853632,27426816,36569088,105644032,130785280]⟩
private def d46 : Tree := packed [0x1ee1685808001ea43168580800d10fa808003cf11f6808001f24204ae80800b,0x190e1c411c5a0a60590e0841a9d804396c059c0c0260ceb808003df1f808001,0x11cc0c0920590e6c4339ac639958202abd4c402e594840590e3c40590e2c405,0x1b4ddd504ec87c0cd950889c5e5f3d504ec8ae78cc104aaceb4ac810590e094,0x19f80a602ad90c402d2808408bd8023c6c05d90c0290ceb808003cf41038aa2,0x11e9ac64285c402cbc4c402b3e4840299a3c402e5f38404ffa2c404ffa1c412,0x10783e78ed3d505d0cae78cc104ffa0941bdf90920492a09804ffa6c4049bc6,0x1bd8025b6c059f0c02a08dc80800f15e680800d01f6c4868dd505c8899ebd95,0x1f6f4c401d2a3c403a4d38404f6f2c43ce2c604ba91c4109980a604ba908420,0x18eb4ac8104fac0941bc4e09204a9c09825fcc603dba6c475f68402cfd58204,0x1800c0782e4868dd50891a78ed3d579cdced3ad20e4abb2d70daaeb92d705cf,0x1840f96c6048ef3c403f6a2c4049dc0c41296c051d0c02f0d8a80800f06c580,0x1a9e09415e6c0921799c09825ddc620fd86359c8604b2e68402e2a5c404b9b4,0x1d3ad0492c4abb2db06a8aba2d704ccecab92d303868ae78d8124aae78cc106,0x1d4e99ebcd503faa3ab94d36ce6d5fcd301f0e78ed3d530eaa3e3b508c188ce,0x1b0a603e6e0842ee6c04cd0c029059e84868dd524a0cafdb504c2f2ab95a501,0x18604d6e68401d0aa8601fac584049d948403e6e3c403e6e2c403e6e1c40abb,0x1e08cab92d708fae9818d8107cceae78cc10593d0941cd0d092578d8601929c,0x1c02b56a4868dd505dc878ed3d56ce3ced3bd01ed88ced3ad01ed88aba2db01,0x1f1948404d9c38404d9c2c404d9c184118bc0a604d9c0840b9d802286c051a0,0x1d502ddcae78cc1059fb0941d92809201ada09822dc8604ec86840290858404,0x1aaa3e3b507cfb6a2d723acab92d702ddc88dbd950692aae78d810692a88dbc,0x10c06c580800f0d8a808003cf4146e0a3e3f5018beaa3e3dd04c6c78ed3d52f,0x1c7c67186c64793c403c8e384048ff2c448e2c6049780c454e0c02d06c58080,0x191a09413ab80921aa88098019b9cc603e5e6c402cbc601e2b5c40580f48402,0x101e28aa3e3b506fb88ced3ad01a4ebf9c3a90482e1f9e2db03c8e8cef2d306,0x1add501acf2ab95a5048993b9e58d05baf3b9c4d129e0a3e3f502dae8c1b3d5,0x1c401cfb28403f2c1c43db18411a9a0a604aff0841bfd807290c02c05d9a5e3,0x1c0920bac90980facc604c3c6c401d8958204c8a48402e68604c5c38402f692,0x1cca8c1b3d505caa3e3b52badced3ad27a5a482d778e88dbcd104d3e09419ed,0x180800c09e7c0800f78ebc7ad811cc8df93dd0193a4d1e3d505dc85e3add505,0x1e0b5c404c4d4842ae6c603f8a38403b9c2c44181c403f780c44cd0c02a06c5,0x1e482d7049dcb8ef2d34dc2da9da10699b09416ffd0921ad6c09804a3868401,0x1d30188c8c1b3d52ee3ced3bd6a8aa3e3b507e688ced3ad049e84b9e2db0ac7,0x18409d6c056e0c02d07e9e5e3add503c1d2ab95a5038aa5eb94d301858bd5fc,0x1840595e484058cf3840e848604bff28402bcd1c40283a184129f90a604cdd0,0x17ea6bed3a1298080dccb059fa0941c87809214bd8622fc86059fa68402b4d5,0x19da903b9c9818d9504cc8bdadd8104cba88dbcd509f280c4d10390cae78cc1,0x14af0c02e1988c08003cb4105cba8c1b3d51bc79dbbbd01a3a18ef2df08e0f4,0x173aa8601ca958405beb48404ccb38401c1c2c4039f81c40edcf0a603f3e084,0x18cc101bae9f0f2a305f3809414c1909202e5dd867dec8605b0a68403a8bb86,0x1e3ced3bd02caa6b0d2db04b581addda107feaaadcd81718ae78cc505e08ae7,0x103bd8dced4dd7190f9c4d901a6a0eb94d70193eac4dcd50695e89583d501e3,0x102bbe5abddd5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c46 : check b46 d46 = true := by decide +kernel
end

section
private def b47 : Box := ⟨![45711360,0,0,0,54853632,18284544,0,101580800,130023424],![54853632,9142272,18284544,27426816,73138176,27426816,36569088,105644032,130785280]⟩
private def d47 : Tree := packed [0x1c2e0a604d0b0c401ed8053e0c02904ae80800b1ec280800d08dc808003cf41,0x1809805cdf68401af8bc601c4d58205d1f48404d0b38401a6f2c401a6f1c405,0x1e78cc10195c880c4a101b3ca80b48306bc8094d2a305e5a0941aebb0920fad,0x184868ddd09d4e5e3add504e2878ed3dd0282e3ced3bd01fb838cd2df02de8a,0x1d38413f2c403a8e28403cb81c40ee0e0a6049c908451b0c02504ae80800f1d,0x1b6c29da2a304f3e0941b9fc0920dc9f09804e1f6c40181d58204f0e484048d,0x12b07e987c0cdd50481e9f4e3d501c683ced3bd018bc09f82df1ce38cd2db01,0x114dab28402f291c411e8b1844fb290a625abf0c402f2908404dd800bb9e0c0,0x14de7e098289e8684249cbbc603c2eac6138a8613c3d5c238909484289e8384,0x1e7c0cdd51fe4a3ced3bd48b8eae78cc12bf9c29da2a33890909402b7e7c092,0x1808003cf04ae808003b54203c2c3d0fdd52787adab83dd05b4addaac816cdd,0x1e4840180a68604afd38479f2c401faa1c4049280a604e290c45880c02d04ae,0x1fae09209a6a09805fcc604dca68402bbfbc63bdb8601a2fa8601fee58205d7,0x19ba2db05ef8ae78cc1768480d4a101a5a8c9f48306ebd0b992a105f9e0941c,0x1b6c7c0cdd501f2c09ba3df03bca8c1b3dd0be2dba3db02d0a3ced3bd01f585,0x10a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c47 : check b47 d47 = true := by decide +kernel
end

section
private def b48 : Box := ⟨![45711360,9142272,0,0,36569088,18284544,0,101580800,130023424],![54853632,18284544,18284544,27426816,73138176,27426816,36569088,105644032,130785280]⟩
private def d48 : Tree := packed [0x1808001ea4304cd80800b08dc80800f3e808001ee4115e680800d1a9480800d,0x1b3c0a6049ba0841bdd804da6c04880c02a0ceb808003df11d7808001f21685,0x1c402e6d58228e4c404e3e4845fa6c604adb3c404adb2c471a2c6049ba1c40e,0x1b6f3ad01bb80c7d2d727c2d192d70a9eceb4ac8105a2e0941da4c092058cc6,0x12da6c05ba0c02b08b182b4ddd507bac5e5f3d570a6fe9bbd75a3b6f3bd24ad,0x1c402cba38404f4c2c40ff28602a781c402cdb18411f7e0a604f4c08422bd80,0x186e0941c8980924cc602ded6c402a5a68402dbd5820584b4c40ff6c602a9a3,0x1868dd508b6e78ed3d51fe3ced3bd1684abb2d708eaeb92d707f0aeb4ac8105,0x1808003cf0ceb808003df11d7808001f21685808001ea4404cd80800b078e84,0x1c468d28604eed1c40f91841184b0a604fde08419bd804786c050e0c02a1199,0x168dc867ac6c40483a68401acea8604fde48468d6c604a8b3c455b38404fde2,0x1b9a7c0cd950989c5e5f3d506b9aae78cc101ecceb4ac8104fde0941bd79092,0x191e28458f28604f9d184128ad0a604f9d0842596c052c0c02b7282b4ddd506,0x1ac8604f9d68477eac608e5c468b58404afd4c44a848404f9d38403e7f2c401,0x1d18ae78d8101d189818cd505b0aae78cc10caeb4ac8104f9d0941bc0909262,0x104ae80800b0d8a808003cf410891878ed3d502a5a9818d95038ae9818d8501,0x184058aa38441818e04dfe2c404dfe1c412bcb0a6058aa0841fb6c056f0c02a,0x18aa0941c9ca09202e4c09803d086c401baa6840fabc620dac604d5f4c434a4,0x1d504edc99ebd957785dbf3dd06c0a78ed3d5058c8ae78cc101c3eeb4ac8105,0x1a61ffae1b08463c29d8006e1ffe0c02c06c580800f6082a89ddd01fd84868d,0x1858213a985b4c40cd1dc84841ffae1b3841e87fb92841e87fb918478b1fdd0,0x1038fbdeb8efaa324de8a909401ca9bb9d09275e8cdd09824a58596c40ff083,0x19d88c1b3d501ddfd8aa3e3b508d4c7c5a482d735e98c80b4a135e98c80d483,0x1e885d554cecbeedd810cd68f88ddf3dd36c5a3e5e3add554cec8afecd522ac,0x1f2862eeba18401b9bfe0a62ff5a08408bfa0c02e01ac95a0ceddd502a8b585,0x1a334af809402a1b9f0923097d68416dc858432bab4842ff3e3842eeba28403,0x1f48d8503c4abdadd8103c4a9818cd544a1e79cd34feeeae78cc1028deb8efa,0x1d725a9c8c1b3d506a3aaa3e3b56bc79dc2df44a0f49da54fd989f48d9515e9,0x1cf4103d3c2f5e3dd06aec8aba3dd03abe5c4e3d503bce5e3add504eba0eb93,0x101a381c40392d0a605a9d08450b0c02b04ae80800b1ec280800d08dc808003,0x19210fba09805e4968401859bc60288a58205d0a48448868604dc93845b82c4,0x1c3018f8ae78cc1028f8880c4a14eea80b48307ece094d2a305f990941a9080,0x1e5e3add506b4878ed3dd01e8c3ced3bd74e38cd2df019088e8c2db7ba1e79c,0x181c28403cca1840cc3f0a604d1b0846ba0c02b04ae80800f1ae4868ddd09b3,0x18fb0941cb8e0920ce6909804e7e6c401d2b58204dea48446a6860486d38403,0x1e3d501afa3ced3bd2ce09f82df0195c5faf2db1489818cc502abc29da2a305,0x18156addaac815fab93a3dd4aecdbd3dd27c68cd3d5088fe7c0cdd503e2a9f4,0x1b3c48404d6f38403b8e28403cfb1c40ea690a604edb0845ae0c029148bfd8d,0x1e08080dda501e08080dccb05e590941ba7b09204d6f6847cab86038bc58405,0x1bd09c3ced3bd08e1eae78d8508e1eae78cd101f8cae78cc102e3e29da2a301,0x103cf04ae808003b54201d9d0f9c3dd62caeb8bdb0293e9f4e3d50293a79dbb,0x1820699c48453f68603d7b38453f1c40581f0a604aba08448b0c02b04ae8080,0x198a306b8f0941ae5c0920baed0981aac860491868403f78b8621ba8601edd5,0x1a3ced3bd73a7dba2db07ee8ae78cc10283a480d4a102eb88c9f48305bff2b4,0x1039f85e3addd09d2c7c0cdd503a6e09ba3df34c59ba3db0584]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c48 : check b48 d48 = true := by decide +kernel
end

section
private def b49 : Box := ⟨![36569088,0,0,27426816,36569088,18284544,0,101580800,130023424],![54853632,18284544,18284544,54853632,73138176,36569088,36569088,105644032,130785280]⟩
private def d49 : Tree := packed [0x1808001ee11f6808001ea4415e680800d1a9480800d08dc80800f04ae80800a,0x111d7808001f204cd808001ee42168580800910fa808003df15e6808001a93e,0x1b28428f28602d6b1c401a2b1840dbdd0a603f8e0841dfd804bf6c03fb0c02a,0x1a0941eb2a09205bca6c402eab58204a1d48428f68603f8e38402f6b2c40182,0x103c8c5e5f3d502af90c7e3d56f85a5abbd03878aeb92d70c8d8eb4ac8105bc,0x1c01aa4c058a0c02804ae80800f0ceb808003df4109f4a2b4ddd544a8c883dd,0x1a0f3840290b2c40290b28404a0f1c40ebee0a652d0c403ce9084148d800bf6,0x1d551c0eb92d704c9d09419b590920fade09804c9d6c402b9958204a0f48404,0x129b6c00d94c05380c02c06f784868dd522a0eb93f54cecab93dd069fc78ed3,0x1848404b0838402d9c2c477828403d0c1c40cadb0a603b4d0c41bf084048d80,0x1d3a105d1b0941fa7a09202bbf09801ed9c8604acd6c4029ef58429898604b0,0x1ab93dd01d8eaa3e3dd0392aaebb2d70ad0eccddd810ba2e5b3ecd501bee8cc,0x1c0844d802ad6c04bb0c0253e808001ee4115e6808009018fa0eb93f502a2ec,0x194d6c40ca5c40594d484058fd3840594d2840594d18411bfa0a604fc90c418,0x1e78ed3d5028eeeb4ad8105d2c5b3ecd505baaeb4ac810594d0941cd5f09205,0x1c408cba0a617d0c403f3b08443a0c02b0d8a808003df4101d5e4868dd508ba,0x1d09817d6c403f3b68401aff58404d6848404d683847ec48601aff28401aff1,0x1ccd3a5019688ccd3a101b0cb8efaa30288e7b58aa30598a09419d4a09211d8,0x1dd32adcef3dd039f8dced3dd2ce5b3eda507aae5b3ecd501f3cc80b4d15688,0x192938430a48a03c9928403c991840f87d0a6049290c447c0c02603ffc5dbf3,0x1ccd2d50496b094179980920b8a809805d6c4048cb684048cb5840492948404,0x1cb4108e09ba3df0baf9ba3dd43e5b3ecdd04f7c5b3ecd542e8ccd2dd0699a8,0x18eb384058eb284058eb1840ffcf0a6058eb0843a86c03af0c0271a94808003,0x1058eb0941cb3b09229ad86019ecc867fc6c4048ef6840188a58403e6b48405,0x18d8507f1a5b3ecd10beeb4ac8501c0eeb4ac8105c6e5e4d3d502c5c5e4d3d1,0x1c401a681840cee90a6028d90c40281e0840a86c01cb4c04be0c02508c3cae7,0x1920cebb0986796c403a7e684048ee584048ee484048ee384048ee28402e8e1,0x105d1e3cdecd5079bc798d2d5048ee09416eec0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c49 : check b49 d49 = true := by decide +kernel
end

section
private def b50 : Box := ⟨![36569088,18284544,0,0,36569088,0,0,101580800,130023424],![54853632,27426816,9142272,27426816,73138176,36569088,36569088,105644032,130785280]⟩
private def d50 : Tree := packed [0x10ccc808003cf16a4808001f24215e680800910fa808003cf11f6808001f242,0x1f881c410fcf0a6058180c428dcc03db6c05fc0c02708dc80800e1cca80800d,0x18bc092058186c402ffc5c2058794c401e1a3c4039fe3840984c604f882c404,0x18ec7a3dd08d6c6bfa3d50181d683b50db19af39d08bceeb4ac81058790941c,0x1828404e5b1c4108c90a60592b0840efcc048c6c04980c02c07a683a3add511,0x1caf0920592b6c402e0b58204ecb4c426e48410f6c804c5f38403cbc2c40189,0x10ca8ab83b521ede992db02eae78cc108e38eb4ac8143c798d2c3059ee0941c,0x18003cf4118a1c68ddd07aae3a3add51b91fcb59508bba6bfa3d55ac4ab93bd,0x1b2c402c7a1c4049480c433ccc00192b0c02a08dc80800e06c580800c06a680,0x18fd68401b995c202cea4c401c5e4842db3c403e6d38407b5c601ccd4c601cd,0x101f3e6abb3a504e48ba9e2db03c3e0b1f2ab05c1a0941ecdf09215c0e09804,0x180800d48e48383dd02baeeb093dd08e6baa2d50af185e3add502f0a2aaf3ad,0x1b1a38402d8b28403a9a1c40ee8a0a605828084228cc001a6c05090c02a1fdd,0x1058ce09414cc80920ffff098058286841fdac602c1f58204e2c48450f68604,0x1c0d3d562c4ab93bd01a1eabb92db01afe79d94a102a08c9af4837f80e4d2a3,0x1c0c02d0393808003cf0393808003b54202e4c2e68ddd04b2e4c3add5088687,0x1860d968606af838401ae82c20197e1c403b1a0a606a080c403fcc038ec805c,0x1a09210f7809806a086c402d89b8625ba86039df5820696d4842081ce02b897,0x19bbd1b89c2c2db07dee3ced4a10292cafff4830ac8f395f2a106a0809409f9,0x1ca80c414ccc06dd0c02908fac5a68dd505b0a1eafcdb09fbc78ed3dd1585b6,0x1845087862ee68604ca83843bd18e019ba48603aee28403aee1c411b8c0a604,0x18bdadc9104ca809419b7e0920af8e098019aa6c403aff68402aaf58204ca84,0x1808003df4101d1a3f483dd06c8a5e3add501dcc78ed3dd03f3e8c1b3d501a0,0x103df0fc08001ee15f5c08001ea431694c0800d1ab380800d08bd80800f0d8a,0x1b2c407928604f7e1c410d8f0a604f990841dad804886c055b0c02b0cfac080,0x11bf2e0920580a6c40fc5c20385d5820580a4c40cc6c604f3e3c401b4c604f2,0x1e3bd2deb8bb503a6edd3b50b88a892db0ea0b8d2d70987eeb4ac810582e094,0x18411f8c0a604feb08427e6c04cd0c02907b8a2bafdd508f7a5eaf3d51683c2,0x1843fa5c20295d582058bf4c404feb38401a2b2c403d0928401d7c1c4039b81,0x116c0a482df07f58eb4ac8116a1b9d2a3058c80941ca1e09202dd96c402acc6,0x15480c02b1ed1c0800d01c2b4dddd07988491fdd508a8a798d3d51b83ced3bd,0x1c403c5e48437b68604fac38401da8284029d81c406e3e0a605b1f08403acc0,0x1c180c7baa305cf809419a7b09210b1a09805c6f6840b8ac602b8958201e194,0x1b3d558e3ced3bd138381b2df01868bc5f2db01a9e7e3e4a101cde9f5948306,0x1c02c049ec08003cf049ec08003b54208a985e9cdd505f8a793d3dd01ed88c6,0x106c686049ce3842e958601eef28401f5b1c40891a0a604d0d0c429acc077c0,0x18305c0a0941ec8e0920eb9f0983896c40498c68402e0b5c235f58204a3b484,0x1dd809ba3df1ae8c1b3dd03918f9ba3dd0d83ced3bd0d8a92c2db05b6d1b2d2,0x11694c0800d1ab3808003cb4101e98ddaac81028086a8e3dd0aa4c7bafdd501,0x1c3b0840b8cc049b6c03ab0c02a0cfac08003df0fc08001ee15f5c08001ea43,0x1c434f6c612868604c3b38402f5d2c401cdf28447828604c3b1840fb4c0a604,0x194a2df09d2aeb4ac810597c0941ce6a09207ecc60582d68402fda5c2058ab4,0x10cdbc08003cf4107f5a2bafdd508b485eaf3d529e3c2e3bd64a6edd3b57ec4,0x1d2c47f92840382b1c402bdf18413ab90a605c0a084138cc01996c057f0c02b,0x1a09413dee0920598e09805c0a6840199b5c20583e4c43cc48405c0a38402c7,0x1d3d57ae9dd9da102b7effaf58577a9b7b4a50686eeb4ac8138c2f7d3a505c0,0x103c9e491fdd503f2e2a1fcdb09e9a798]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c50 : check b50 d50 = true := by decide +kernel
end

section
private def b51 : Box := ⟨![54853632,18284544,0,0,36569088,0,0,101580800,130023424],![73138176,27426816,9142272,27426816,73138176,36569088,36569088,105644032,130785280]⟩
private def d51 : Tree := packed [0x156e0c02415e680800d1a9480800d08dc80800f1ec280800908dc808003df41,0x1820582c4c40582c3c40582c2c40582c18412a0c0a60582c08411dd8038f6c0,0x1e78ed3d507dcceb4ac810582c0941bf1d09204bd96c445c684029ec5c245c5,0x101e2e2c41bf28601e2e1840781e0a60593e08457f0c02806fcc4868dd508d0,0x10ff9d09805d7d68401e7b5c2018895820499a4c401beb48426a3c405b1b384,0x19ba8c1b3d5028b8a8094a101dec880e48307ea818edaa305d7d09417ed9092,0x18407c6c0a605a5c08452f0c02a1ec280800d088985e3add507ea878ed3dd01,0x1b2b58202f8f4c401e9a48404e293841482c401caa2845983864781c40197a1,0x1d185d28301b28080dca505d6b09419dd9092108aa09805a5c68401c085c201,0x109a1c7c0cdd504f4a8c1b3dd028bd1b1b3dd70d1b193dd028ba6d69483078e,0x1f08409ecc06ac0c02a03a2c0800c06c580800c04ae80800e04ae808003cf41,0x10bbac638b5c204ce84c40bb6c602a093c402adf38402adf2c402d5c1c405db,0x1e3ab84a173a5dca48305f68ecde283068190941ec3a09210f6c09805d48684,0x1dd0afec99ebdd501c0c9f4e3dd0fe7dba3db04f2c2b193ad05b28a9ba2db62,0x18e03f7f28403f6b1c405e18413c9a0a6049480840decc05390c02824a7c0cd,0x194e094178fc0920c9bc0980487f68424e5c237f4c403d08484048ff38436a1,0x1c7c0cddd07bce99ebdd50187e3fbed0fc1d5f3ed4189f4e3dd18c7dba3db04,0x116f68605abf38428f58602fe828402fe81840eb180a605b2e0845da0c02b4c,0x1f0cdc8a305b2e094198ee09209dea09805b2e68405858204d0e4840196f786,0x19501b6c3ab84e171888dbcd501bd81b7c4d31ca3ab84a10389aadad3d505e7,0x1f08402bcc049a0c02604e9c9f4e3dd028c888dbdd5718bdaddd103e4a88dbd,0x1a68402eab58403d1a48403d1a38417b18e0381e28403cfb1840ec3a0a6049e,0x19b87dba3db0892a9818cd501bfd0cdc8a304a0c09417d180920cb7e09803d1,0x1e0c02415e680800d1a94808003cb4103a09ba3df5ec9f4e3dd6fb1dba3dd01,0x102e4b384029ef2c402e4b2840583a18412a380a6048cb0840ecd803186c046,0x1d507ddeeb4ac810583a0941bf5c0920583a68402e4b5c20583a4c4029ef3c4,0x1e0a605c7d08407ccc052a0c02d0d8a808003cf4106fda4868dd508d1e78ed3,0x102dcd4c402f0948405ccd38447b2c45292840196e38605e28601a781c404df,0x1a3059aa18edaa305daa094178ac09210b1e0980196edc605cdb68402ece5c2,0x1b0f9e3dd1b8dcef2db04a79abd8502a9d080c585038ce880e48303cc818f82,0x12b18d2a0800d04ae808003df1fecc0802d4208a7e5e3add508dca78ed3dd0a,0x1e5c607a3c603cec38646b28601b7a18405e5a0a605bfc084159d80019b90c0,0x1b5f0920983a0980488a68403d0a5c25ea4c403aa84840488a3c429a18e01ec,0x1bddd06cde6f3ddd502eec2ce93db07abaae78c85059aa094d2a305bfc0941e,0x1d0c02a1c9fb0800d0a9de08003cf4101efa4dac3dd02faf0ea93dd03f98596,0x1d4c401d78484038fd3c401d7838403f2d38601c8b1c406e090a606a7e08455,0x1c5c48307d2b19dc8a306a9a09413b1f0920cedd09804dfb68403bee5c2038f,0x1e99783dd0390e4e9f3db03d2e0d0cca5018a86daf4a10492cae78c8505a6e3,0x103cd908029228f9080254304abc6cdcddd06fdc8aaedd502a4c09b83fd02f1,0x1e18e03a5c38601bdf1840987d0a605fd908424d18051c0c02a06d0d08003cf,0x1c8a305fd909411c2e0920faff09804bfa6840393d5c204af948404af93844f,0x1e6c5f3db01b7aae78c850593f2c3d48505d3838c8483588cd8e2830682afdf,0x105e7c7ddfddd0587e9958dd50293aa8bf3dd02a3b3e193dd02fb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c51 : check b51 d51 = true := by decide +kernel
end

section
private def b52 : Box := ⟨![36569088,27426816,0,0,36569088,0,0,101580800,130023424],![54853632,36569088,9142272,27426816,73138176,36569088,36569088,105644032,130785280]⟩
private def d52 : Tree := packed [0x10d16a4808001f24115e680800908bd80800f10fa808003cf11f6808001f242,0x1e2840498c1c46e9184119080a60586d08434a6c008a5804ec0c0261cca8080,0x188b0920498c6c46e96840381f5820586d4c40aa3c404fcb38401a8f2c403dd,0x10e06a6808003cf41079ac3a3add508f6a6bfa3d508afceb4ac810586d0941c,0x1c410e5b0a604c0e084069cc008a6c014f58055c0c02a1fdd80800d08dc8080,0x1c6c401d7968428d5c20288d5820491b4c432a48404c3d38404b4a28404b4a1,0x1d3d504e79d94a107ec9af4831f83dacaa304c3d09418fa90920db0909802ec,0x1b0c0290393808003cf0393808003b542069cc4c3add51f868da3dd07aee7c0,0x103aef582049eb48401c5c686049cf38401c5c1c405ef808409bc8009858055,0x189aafff48308d393c6a28305ef80941aa1f09212e2e09805ef868401c3fac6,0x1d3dd029b8cdba3dd53e89083d503b1dba39d038b8c82c2db0191e3ced4a102,0x1d381c40fb3c0a60485c08406d6c009a5804cb0c0270998a5a68dd506b4c78e,0x10bea80980485c68403c885840485c4840485c3840b918e32c48603d3828403,0x1df3ec78ed3dd3cecdba3dd05eae5b3ecd505c6a8ccd2d50499809417a7c092,0x18001ee15f5c08001ea431694c0800d1ab380800d0d8a808003df4127809ba3,0x1c404c9a1840f93e0a604f9a08406dd804f96c04990c02a0cfac08003df0fc0,0x190a6c401e885c20187858204f9a4c43fc6c603d183c468e3843084c60489e2,0x1bd07a6edd3b571ec9fa2db3bafc7badb09ebceb4ac81059c80941cffb09205,0x11292c0a60583d0842af6c048d0c029088a82bafdd5088ca5eaf3d577c3c2e3,0x1a68403d5c202d9f5820583d4c405f68604fdf38404fab28406f1c404fac184,0x104e0a482df0e8dbed2db07e4ceb4ac810786eddaa30588c0941c92c0920587,0x177d0c02c1ed1c0800d0788e491fdd508c38798d3d509c3ced3bd02a6f9c3b5,0x106a686049183846ae58601a5d28447b1c46d8184059390a604eff084019cc0,0x105b9c0941ea390920ff8909804eff68406aac603a2f582028a94c402dfb484,0x1e3dd099dc5e9cdd504b0e793d3dd0184afc7bbdb1bcaeec2df078880afdaa3,0x180800e049ec08003cf049ec08003b5420196eddaac8134e4ffb3dd02a2cb81,0x199838465f5860189e28401e8a1c404d8e0a605b3a0841cdcc07fa0c02d06c5,0x1920befb0985ebc8604d4e6845ebac602a095c201c4f582049984845eb68604,0x10385c8c1b3dd01efef9ba3dd01bcea9ba3db079691b2d28305d4e0941fbad0,0x180074102d6addaac817fa68093dd01a1ebf493dd09dde7bafdd543a09ba3df,0x104cf948404a1f38401baa28401fcd1c406ac80a605ce908456b0c02c0ba1c0,0x1b1b2d28305ce909418eba0920ceca098058bf684289b86019eca8601baa584,0x1d101c6ebdadcc101d3e8c5c4935088c5c48337a9a6d2d501c8e9a6d2c507a3,0x1c1b3dd01f58f9ba3dd0184ea9ba3db01eb8e9ea5850696c6a7bcd574cbdadc,0x18001ea431694c0800d1199808003df11d7808001ea1ab3808003cb4305ae88,0x184b0a6038ef0840abcc04596c037a0c0230cfac08003df0fc08001ee15f5c0,0x190920580c684039cf5c20580c4c404d0b3840580c28403ba91c401c6b18411,0x10cdbc08003cf4107ada2bafdd5098da5eaf3d508faceb4ac810580c0941be6,0x1d1c410d5a0a604ffd0841cecc054f6c048e0c02c0fc08001ee4115f5c08009,0x10ec68402c985c204ffd4c401878a0c86c804c6b384039e82c401d4d28404ff,0x1d9f2db79caf49d81089caeb4ac811a81c3d3b5058a80941c95c09204fbc6c4,0x1df4106d7a2bafdd579c7c0ccd508cee5eaf3d514e3bed2df05c789d2db14d0,0x1840599a18412e4e0a605a280840eccc01dd6c001b5804dd0c02b0cfac08003,0x105a7a09418f5f09205a2868401d8e5c203b1b4c401f5e48405a7a38404bbb2,0x1a798d3d502c7ec83e5850eaeb4acd116abd9a48308a0eeb4ac812fe4a883a5,0x11482b4dddd04c8e491fdd501bc83ffecdb0885e5f3dd099b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c52 : check b52 d52 = true := by decide +kernel
end

section
private def b53 : Box := ⟨![54853632,27426816,0,0,36569088,0,0,101580800,130023424],![73138176,36569088,9142272,27426816,73138176,36569088,36569088,105644032,130785280]⟩
private def d53 : Tree := packed [0x149f0c02715e680800d1a9480800d1ec280800908dc80800f08dc808003df41,0x10198d3c40481f38401c8e48603d1e2c403d1e18412f7d0a604d580842296c0,0x1b48308a38eb4ac81059ac0941ab8a092059ac68402e5a5c2188582059ac4c4,0x18454a0c02b07bbe4868dd50391c5dbf3dd05e2a78ed3d5568dab84a139aa80,0x1845aa3c404f383840885c63ad2c462c2846fa38601b2818404eec0a605cda0,0x1a505e2909417fed09210e8e09805cda684029895c26bb58202f3d4c402d9d4,0x1a78ed3dd2090f9e3dd29c6f9e3db02f2e880e48308e0a0df9aa301dec080dc,0x1d38601f5c184078f80a605cab08452a0c02a1ec280800d08c1a5e3add508c0,0x1a6b68401d095c2018d9582029aa4c402c6f48404e1838443858601d1c2847b,0x1018df0d6948501b1a6d6948307a9f185d28305cab0941b9480920e90909805,0x103cf4108ddc7c0cdd505dbe8c1b3dd01ce91b1b3dd4888e8c3db69c9818c85,0x18601e7c28419b3860282818408dbe0a605b69084138c805ae0c02a04ae8080,0x1e8aecde28305bb80941c86f0920dbac09805a0c68404c0c48404c0c38468e5,0x189818dd50482e9818d9569aea5958532e9818cd569a5dca4833583dac2a506,0x104ae808003df1fecc0802d4204fbe9f4e3dd01f6b1dba3dd358a9ba3db03cf,0x104ebd38626a2860288e1c4099ad0a60596a0843d8001a7a0c02f18d2a0800d,0x1b098038dd68403f0a5c2038f84c4038dd3c401c3a18e27b5c67af58631d3c6,0x18e8692d3db69d7e39b0abac9818c8501caa094d2a30596a0941cd4809208be,0x1acc503d5afc7d3dd03dec596bddd02f1bbe5d904d1a6f3ddd502f1d2c59504,0x1acd384029bd58605aa838654e18406d2808446e0c02c01f7b39e95d502e686,0x1aec6a28b03bdeec6a28306d4e0941bd3b09209d5c09803c1c68404acd48404,0x1c3a9818cc504c3a9818c9502cec9818c8502aea3c5c48303f6eec6a38304c6,0x1dd01a9c9a4c3db01b0e9818d850391b1d8e585018183c5c5837feeb4acd104,0x1841996c04e80c0221a94808003cb4107cd8884dddd0481c09b83fd31aaab93,0x104c1b68404c1b58404c1b48404c1b3c404c1b28404c1b18410b3b0a604c1b0,0x105e985b3ed9503e5eeb4acc107b9c8ccd39504c1b0941987b092049ae098]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c53 : check b53 d53 = true := by decide +kernel
end

section
private def b54 : Box := ⟨![36569088,18284544,9142272,0,36569088,0,0,101580800,130023424],![50282496,27426816,18284544,27426816,50282496,36569088,36569088,105644032,130785280]⟩
private def d54 : Tree := packed [0x1d1840cdec0a601d0a0c403a0c08442e6c04da0c02a08dc80800e08dc80800f,0x1c7b6c401ee95c204f0e4c4018bd6c6039483c451938416948603cf82c404da,0x197a9b2f2db019fa5e1f2d70e8feb92d70a89ceb4ac8105c9a0941efae09205,0x1f24114dac08009098c84868dd505e2e78ed3d50289efeb93b50de5e1d3b502,0x1846cc28603fd91c423f1840edb90a604a0f08444f6c041c0c0291381c08001,0x1f0920592a6c402d6d582058db4c403a6c669968604a0f3840289f2c4029782,0x1a3d501d983c1c3bd01a6a5e1f2d73ccfeb92d709f28eb4ac8105a5b0941db2,0x1c8c0a604f780842bb6c04d80c02c0e95c08003df4108a0e2dfedd507d78688,0x1fe968402a5d582058ad4c404f78384028cd2c402eab28417c28604f7818411,0x1a79abcc546aae78c8506f1eeb4ac81058f90941cb7e09204ecc6038e96c401,0x1d2ecc106c6c4868dd508a3878ed3d527c384a3bd1f85e1f2d70bafeb92d719,0x12a0feec08003cf1381c08001f24214dac0800908dc80800e5faaf49d8146a8,0x1b3c2c45ab28401e1f1c402e0a1840e99a0a604c290841dccc04386c04690c0,0x1b1e0941df8809201e5b6c402dce68402d2c5c205b1e4c434a686048df38403,0x1db05c5a688a3d561a8ab93b501e6e3c1c3b5019dc6dcc2df0af3aeb4ac8105,0x1a60582d0841bccc02986c05890c02604ae80800e098ce2dfedd50181e3f2ab,0x10582d4c401eb83c40397d38402e1e2c402a1828401e0a1c403a2b18411f280,0x108d0e78ed3d507bbceb4ac810582d0941bf2a09242c0980582d68402e485c2,0x19a82840594b18412b190a604c5f084059cc022a6c04d80c02606fcc4868dd5,0x1810594b0941cd4d0920594b68445dac64fc5820594b4c40594b3847ab2c404,0x1c02a03b0a4868dd50897c78ed3d50484879abd9504848ccddcc103e68eb4ac,0x1029092c402909284029091c4029091840ea5e0a604a0b0842cc03ea6c043b0,0x11fc1d09204a0b68406eb860186aa860285c584038dc4c40192f48404a0b384,0x1bed3d50389b2beb3d50bac879abd950bb9cae78cc101bfaeb4ac8105d68094,0x102ebcb9c83dd01acf2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c54 : check b54 d54 = true := by decide +kernel
end

section
private def b55 : Box := ⟨![36569088,18284544,9142272,0,50282496,0,0,101580800,130023424],![50282496,27426816,18284544,27426816,63995904,36569088,36569088,105644032,130785280]⟩
private def d55 : Tree := packed [0x15590c02a06c580800b08dc80800e05b9c0800f06c580800c0af3808003cf41,0x1c6c603c7f3c404e4c62cc2c40396d2840582d1c40194d0c403f2e0842ad6c0,0x1d8ab05b2d0941dfd909210ced098059286c449cac601cea58204bdf4c401bf,0x1cde8c1b3d501ebe3f8c3b56083f8c3ad03df89c3e2db15a59f82d706bbf3db,0x1bfc0a64190c404b5a08420e6c057a0c0281cab808003b94108b485e3add505,0x104f6b6c42abac604cc84c40194c6c603a4a3c43dd38403e1f28404f6b1c406,0x1b5019be5e1d3b502a988dcd2db04a7f3dbd8ab058ce0941caac0920ee5d098,0x1c047f0c02c14dac080091b9fc0800d07bea5e3add506b0e8c1b3d538efeb93,0x185d4847ae686048ae38403f8828403f286058091840fbba0a60581d08420a6,0x104aec6a48309998eb4ac8105b6f0941db0a09202acc60583b684029ee58205,0x1878ed3d56783c1c3bd018ecbf7d3b501eee8a392db04919d9adb2180f49da5,0x1dd804c90c02b0e95c08003df410380cafddd07fba4868dd52193a6e4d907ad,0x1e8a582058e94840bd686049f9384039ac28403b791840ed690a604eba08401,0x1e9c48301d1b19da2a34ee8cedaa30598c09415ffa0920f8580980591c68401,0x1b507eaa89583d55ce384a3bd32a8a392db31b19d9adb01818ae78cc102bbcb,0x1e08407b6b0c02907d0c08003b54102b6a1f0cddd03e185abddd5018180eb95,0x1c62f8ae4846ab68627d8f3842f8ae28403a9c1c42be1b18401bedca0a62f8a,0x1bcd509f6aae78cd12f8ae0940285ca909258d4f09802d4b6c42cb6b6846aba,0x18684c3d507c1b2ddd509f6a7baad8515d7a69afdd541c088eeb3d51fb4a79a,0x12e14dac080091ad9e0800d08dc80800e1db6c08003cb4106de8c85ed8106f7,0x1a68604a2b38404a2b2c4058fe1c41097e0a6058fe08421ecc02f96c058c0c0,0x1b4ac8105a3a0941cbd9092048cc6c40183968402a2f5c20583b4c40ca4846d,0x192df01948598b2db40ec8eb2db09ccc09da11ab1a3d585068880f4a508d7ce,0x107ddc3e9fdd50a8887bbdb07a2e6f893d540e8ab93b50199e3c1c3b508a5d6,0x18604cba38402f7b2840de28604c6d1840f90d0a604f2a0840eecc04fb0c02e,0x1a30592809414c1c0920feee098059286840180b5c2028bc4c402f4c48434d6,0x12fcc8eb2db5becc09da101fcd1a3d58539a880f4a53e819bd2a3019cd19da2,0x1d58ddd0492e5909dd502ef81d58cdb088ec7fec3d569afeb93b53fc2a8d2df,0x1c412dec0a605a8a0841c9cc059f0c02e0896a08003cf0896a08003b54203e1,0x126eac618f5c203bae4c401a5948431e68604d4f38471b2c401abd28405a8a1,0x1abefc2858539d2e09ca13fa2b993a505aab0940fd8f09210b1c09805a8a684,0x1ec94db09c5e8d7f3d505cfc7c3b510c5a7c3b50194eaffa2db4ea6a09da104,0x1a7c18410b7d0a604c2a0840183d0c02c01c0e5feedd501a881d58cdb03d9c2,0x1f0941dc6b09204aaf684039db584059cd484049c938404aaf284019ae1c403,0x1bcd506fbeae78cd101a2cae78cc166889fd3c55f8a80d2d523ea80d2c505a8,0x1e3c0dfe3b52ee5b883db5d82bcd3d701f48c949d91089ea8c7cd8501b2c79a,0x18475e0c0281b9fc0800d08dc80800e47dfd3dd01ccea8fe3dd57e4f183c501,0x1c4c40194f78657968604c2c38404c2c28404c2c1841191c0a621e0c404a0e0,0x1dadc9104c2c094198e809209dad09803dba6c467b68429e5c2028d858204c2,0x1c08003b54202c184bcc3d534b480d1d50688c5abddd504f4e89583d502a9eb,0x104b2918411f6b0a6029790c4029fa084038cc077b0c02a07d0c08003cf07d0,0x1c402ada58202bda4c401f9948401c7878674c68604b6b38404a48604b29284,0x190d5f3dd04baa8eeb3d5038e8bdadc9104cbd09419c0f0920882f09804b6b6,0x1c3808406dd801be6c04f80c02401cca4e7d3d54eeae8e3d506e9e69afdd533,0x1868404c9858404c9848404abc38403c7828404c9818411aa90a6038680c401,0x197eeb4ad810689c4c0ecd507e387f2d2d504c9809419b2909202d9b09804c9,0x105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c55 : check b55 d55 = true := by decide +kernel
end

section
private def b56 : Box := ⟨![50282496,18284544,9142272,0,36569088,0,0,101580800,130023424],![63995904,27426816,18284544,27426816,63995904,36569088,36569088,105644032,130785280]⟩
private def d56 : Tree := packed [0x146f0c02614dac0800d17fd80800d1b9fc0800908dc80800f0af3808003df41,0x1f6a38404f6a28466b38637a28604f6a18412d5d0a604afa0840ddd8022d6c0,0x18506b0aeb4ac8104f6a0941badc09204f6a6847e85c201df958204f6a4c404,0x1f6d0a604fef084118d804ef0c02b06eba4868dd508bbc78ed3d501cceae78c,0x102c6958203e1a4c4019ec48404ffe38403d2928457b38630828603d2918410,0x18301cdf19da2a30488cedaa304ffe094149dd0920cac809804ffe68405c5c2,0x1cddd03dba5abddd508e0a89583d501eeebe9a4a101aeeae78c8501ceaac3f4,0x1f38402f8f28402f8f1840fa080a604aff0844de0c0291b9fc0800d02dba1f0,0x1909417e090920f90a09804fed68416c5c201a1a58202adc4c402d8b48404af,0x1ac82d683bd019dc189a2df018dc98bf4a1018dc98c948301dde29da2a3058a,0x107d0c08003b54201c8c396eddd0696c6d1fdd510a6b5a3dd0594a99ae3d501,0x1e5a2842ee38603fcd18414c680a604e6f08406dcc052e0c02d07d0c08003cf,0x1c5a0920af7d09804e6f68401f1a58202c784c402a1b4841d878a04aab38403,0x13bf1c09ca101bec880e4832eeee1929b0bb1fb929332f1fb928304e8b09416,0x184bd8ddd04b5a7c0cdd507bc89f4e3d515c2d683bd2f91c09cb10b86af94b1,0x104d9e08413fd804a90c02b17fd80800d07d0c08003df07d0c08003a34201c2,0x18401bc83c4039dd384248604d9e28401fb83860187d28604d9e18412e2b0a6,0x18511f3c7a2a904d9e09417fea09205e0809804d9e684028c85c2288604d9e4,0x189a69afdd507c2a8eeb3d53189cdc4a927ece6f4a13183e0b48b03f68ae78c,0x18ce3841df4860487f284019183860489a1841189d0a604a790844da0c02606,0x1ee85f28b04a7909417f5d09209ffe09804a5e6841fa582039894c474d48404,0x11a94808003cb4108cea8e6edd53bf1b1b3dd02e5faf3db02a28ae78c8501a7,0x1c28604eae18412aa80a60489e0842286c045d0c0281b9fc0800915e680800d,0x11aedd0924aacc604eae6840194c5c204eae4c404eae38404eae28434a38666,0x10a879abd95039cc79abd8506eae78cc561eae78c8505caaeb4ac8104eae094,0x190844680c02f07d0c08003df07d0c08003a3420383a4bd8dd508fba7bbd3d5,0x194c405e68605b2c38402ef928403c4e38601a0f28602ef918405c0c0a605e2,0x1dda505e3c09410b4e0920afde09801a5bd8605ec8605e29684038985c205c7,0x1e78cc504ab8ae78c8505d2e8e0b48304b5d19da2a304b2f3a7d28b02cae080,0x1dd01d4c5abc5dd01b5a5abddd513f3abb5950ad1889583d516a2b193bd13ea,0x1acc18408aba0a604f9e08404ccc00185d0c02b0d8a808003cf4103fea2a89d,0x103d5d68401f3a58410b4c403b884847bf3c402ccb38402fb82840290e38604,0x1bd9504a1cae78cc51aea80d385038dcc9da2a3058590941c80a0920baba098,0x19acad183dd02aaaf8fb3d502d6e3cef3db16e79dc2df0cadcef2db09fd879a,0x101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c56 : check b56 d56 = true := by decide +kernel
end

section
private def b57 : Box := ⟨![36569088,27426816,9142272,0,36569088,0,0,101580800,130023424],![50282496,36569088,18284544,27426816,63995904,36569088,36569088,105644032,130785280]⟩
private def d57 : Tree := packed [0x104e8a0844bb6c045b0c02906c580800c08dc80800e08dc80800f17fd80800d,0x126c5c201eec582058784c401c2d6c603a5d3c403a5d2c404e8a1840b89b0a6,0x1ad84c2db6791f5fadb0af2eeb4ac8105e4a0942090b09203cea6c4019a9684,0x109eba4868dd50198e7f5fbdb04eec78ed3d578afeb93b502cac5e1d3b5029e,0x103acc3c401d6a3840582e2840582e18410f0c0a60582e08446e6c046d0c027,0x1e0941bf2f09204ceb6c434b684019eb5c201c5e5820582e4c45b978635b686,0x104ae80800f06fce4868dd508d1878ed3d501b6abdadc9106c8eeb4ac810582,0x104ecb38401d8e2c40393d284058ab18410a5c0a6058ab0843be6c048d0c027,0x1f2db08988eb4ac810598d0941ceca092058ab6c402dbc582058ab4c41df686,0x12a07b284868dd508b5e78ed3d501a7f69bbd1bc5e1d3bd1fed84a3b53be9b2,0x1a38458f2c403e3e28402e981c401d3d1840f84f0a604bcd0843a96c048c0c0,0x1e0941eb5a09215ac8604dec68403a4b58402c894c401f4d48401b5b3c40387,0x101ee8febb2d712afeb92d70af9cccddd8109b9e5b3ecd503bea8ccd2d505bc,0x101c11381c08001f24314dac0800908dc80800e01f28b9c83dd0182d2bed3d5,0x18b91840ec280a604c2d08420ecc046c6c045a0c0290feec08003cf10acc080,0x1c2d68402dae5c205adc4c42986860499d38402aeb2c401eba28401b7c1c403,0x157e8ab93b501d083c1c3b57bc6dcc2df0addceb4ac8105adc0941de0b09204,0x1b6d0840b8cc029a6c04ba0c02508fac2dfedd50187e7f5fbdb05e4e688a3d5,0x1058cc6847ab5c2058cc4c436b3c404d69384058cc284058cc184129580a604,0x1c0a78ed3d503c8e5b3ed9501abaeb4acc106a2eeb4ac81058cc0941ca8e092,0x18402d6d1c402b3d1841189f0a60499c0843596c046e0c02703cda4868dd508,0x11c9ce092058aa6840187ba860187b58402e994c402a1a48404ef9384058aa2,0x18ae78cd162eeb4ac9101a5eeb4ac8105afe5e4d3d502d685e4d3c5058aa094,0x12e14dac080091b9fc0800d08dc80800e0af3808003cf4107eb85b3ed8507eb,0x1b4b38404bdd28404ede1841187b0a604ede0841bbcc014d6c009d5804fd0c0,0x1941abfb09205ffe09804ede68402aab5c26d94c4048794840fc7862df68604,0x193b549e3c1c3b55be6e1d2db05b0d5fca107acc094a104ceaeb4ac8104f4a0,0x1acc04ff0c02a06efa4868dd504c0b5fdb91acdefb59507ce878ed3d51f88ab,0x1aff4c403dde4843eb68604cf93840389c28403bfa18410aeb0a6058db08416,0x1a2a30185df9aa3058dc09413b590920eecb098058dc684028fe5c246958201,0x1c5abddd50983a89583d501f4eac3d4a1029bcbe9c4837d919da2b30193919d,0x18051a0c02e14dac0800907d0c08003cf07d0c08003b542039cc1f0cddd03a7,0x10487c38413d4860480b28404bcf18410f2a0a604d0c08415fcc00496c00ec5,0x1e3a0920d99909804d0c68401bf95c236958204d0c48407f78a0c878632f686,0x106e687e883d575c6d683b575c6e1d2db06abd5fca108c8e094a104d0c09418,0x1128ab0a604e7a0840cbcc04e90c02b06a5e4f4ddd503e0b5fdb9248de8c595,0x1a582018c84c403dba48410c78a42b6860483e38415e48603bba284048e9184,0x1f4a17daab3d48301a5f194d29b04e7a094179cc0920cb5a09804e7a6840292,0x101a0a396eddd04fa869afdd507d8e8eeb3d517cf9ef3b52187aff4b13ea7af,0x18403b3b384048ac28467b1c403acb1840fbd90a667b0c403acb08464e0c02a,0x1d2c504b2e09418b6b0920a94c098048ac68409aa860394a5842c94c403deb4,0x1b5fbdb01d3eeb4ad9105b5e5b3ecd5019cc5b3ecc503d4c8ccd2d50180e8cc,0x152c4bcc3d5019a8abac3d550cf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c57 : check b57 d57 = true := by decide +kernel
end

section
private def b58 : Box := ⟨![50282496,27426816,9142272,0,36569088,0,0,101580800,130023424],![63995904,36569088,18284544,27426816,63995904,36569088,36569088,105644032,130785280]⟩
private def d58 : Tree := packed [0x102c0b6c00590f0c02617fd80800d1b9fc0800908dc80800f0af3808003df41,0x12dced3844ec18e01d6b4862bf8a2842bf8a18401acf980a624dae0840bad80,0x183d52dced09401fdb4f0927cf2e0982dced684098fe5c20dadf5822dced4c4,0x1c0a605a7908450e0c02c1b9fc0800d3daa85abddd504c9e5aef3dd46a4e895,0x18cd582048794c401a0848416b78a04fab38402c6e28467b38602c991840eca,0x12ce29da2b303c7829da2a305a79094148ff0920e9cb09805a796843b95c202,0x1b5a3dd05cbe99ae3d52ce98bf4b10ec98bf4a101cef297f4850394898c9483,0x1c0c02a07d0c08003cf07d0c08003b54202b08396eddd04d686d1fdd5038be6,0x18477a68603f9d38403ce828473a38604c5a18410c0c0a604f9a084019cc04f,0x191fb928304f9a094169be0920bc0d09804f9a6840289958202fe84c401d3d4,0x1dd06cca9f4e3d501f2e4e7b48b01e6d080c48501eecee1929b17cee1928b68,0x1b0c02b17fd80800d07d0c08003df07d0c08003a34206d0a7c0cdd5688f9f83,0x104c1c38401b2b48603a3c28405ab93867fb28604d7e1842bc0a6068a908441,0x1a7d28b068a909413b6f092079ac09804d5f68403d9d5c2038ed4c401b38484,0x188eeb3d502cac9cdc4a9028ccce6f4a102cac3e0b48b0ad6a9818c850996b3,0x1df80a605e5908447f0c0290addc69afdd502e4f0d693dd02e8c5e1f3db039d,0x1e1b5c20396f4c43fa48403d693840288c48602d9f28404b3f38603dce18401,0x18c8503ccd297f48509b9ce85f28b05e5909415eab0920bbd909804e2a68402,0x1faf5db0af6c8e6edd5049191b1b3dd01b1e8e8c3db0388c2dde48b05efa981,0x1a7d2840189f18410abb0a6048ec08402b6c044a0c0261a94808003cb415480,0x1d09417f8c09209b4f09804a7d684039de58404a7d4840189f3c4039de38404,0x1ed955d85b3ed8577aeb4acd101d788ccd3d53ce8ccd3c504fba8ccd39504a7,0x104eae5b3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c58 : check b58 d58 = true := by decide +kernel
end

section
private def b59 : Box := ⟨![36569088,18284544,0,27426816,36569088,0,0,101580800,130023424],![73138176,27426816,9142272,54853632,73138176,36569088,36569088,105644032,130785280]⟩
private def d59 : Tree := packed [0x1411a9480800d04ae80800e04ae80800f13cf80800c08dc80800f08dc80800e,0x1a0a604c490c444d6c052c0c02a11d7808001f2411ab380800911f6808001ea,0x1ada4c44f948401e683c40396b38401c7d4c603b4d2c438a2c602fcb18406fe,0x19aeb038fadf2aadb0be2eeb4ac810696909422a5d09204fca6c401bd95c204,0x191fdd504cea798d3d502b0f096fbad01edcc82f3ad01a582cc9bab02b3e2cc,0x110f1b0a604cfd08423a6c00dd4c050a0c02b1ed1c0800915e680800d0ad884,0x1a5c204cfd4c404cfd3840ce58601dbf4c602f3e2c426f38615828602f3e184,0x1d3d54deae78c8509c6ceb4ac8105aaf0941dd2809203c8c6c40187968403cd,0x18003a3420987a48bddd558c5e0f3dd01de90b9b3dd02b88bdaa3dd03fac793,0x130828602a9818407a9f0a60685a0841c94c047c0c02f049ec08003df049ec0,0x1920b8d909801adbc8603dca68403e1d4841ae3c403c0938466b486049d8386,0x1d131cae78cc502a4ebb1d4a1018beae78c8503e0a0c7caa30688a0941a89c0,0x180abc3db3ac3cdeda531c5b3ed9508c5cae78d8506fce5b3ecd50283ae9e84,0x1b08405a6c00de4c05390c02d02cfe4868ddd04c3c09b83fd2bc78ed3dd04d2,0x1e4c48404e4c384019ad48612e2c403b1928402928603c7d18412ee90a604e2,0x131acfbdcc305d8c8ccd3d504e4c09417dd90920bc5809804dec68412e5c404,0x1b3edd555ceb4adc10183c1e79da501e485b3ed9502f0c5b3ecd563d0c2c4d1,0x18412d6c055f0c02a1ec280800d1a9480800902b5a8c1b3dd0be79d9bdb34a5,0x1a3844095c601f284c602d7a28402d7a1c410d0b0a634a0c602e9b0c401abd0,0x1ffe8ccd39504c9a09419b3e092098ae098049586c402b295c404c9a48404c9,0x18ed3dd7bb0f9c3dd4aa8c1b3d56faeb4ad8106cde5b3ecd501a58eb4acc102,0x1c48603ad82840486b1c412e4f0a604e1f0c419dcc00ee6c05ff0c02b02e8e7,0x19416cbb0920cf1e0980488c6c406d58204e1f48406d68604e1f38426f5865b,0x101cfd192e58504aac5b3ecd506c9e8ccd3d505a2fcd3a52888ccd39504e1f0,0x1e1840b9180a605d1b08461b0c02a01b2e0cafddb01b788c1b3dd1de9818dd1,0x1b09419aea0920bcac09805d1b68405d1b48405d1b38420958602c7e28402c7,0x103e888ccd3d57ec8ccd39d0188e8ccd2dd06d7d2b498a30292a080dda505d1,0x1adc101f8e5b3ed9501d285b3ecd501cdf0d5f4d166edab9cc3048c88ccd3dd,0x1c029148d808001f24117fd8080091ec2808003d54101a2a5b3edd5028ceeb4,0x104bf838411c48a0589e2840589e18411a390a605a590c434b6c005e4c053e0,0x198d2dd02a1e798d2d505a590941db2809205a596c466a4c404bf848466a3c4,0x104abaeb4ad811883cdecdd03a083cdecd503f4eeb4ac8106e2c798d3d51ee7,0x1b0a662b0c40499a0841596c018e4c05280c02a21978080094103e7e3cdedd5,0x147f6c404b3e68427e58404fbd48404fbd3841ac48a04d2a28404d2a18411ac,0x1ecd5068c8798d3d52ea798d2dd02a08798d2d504fbd0941bcb809206b8b098,0x18080091ec2808003cb41039be3cdedd504c38eb4ad8124a3cdecdd03a6e3cd,0x10f85a0a602a5a0c402be808404ecc03ab6c044a0c02811f6808001f2411a94,0x103a7e6840486c58404e3a48401b3c3c403afe3845ce4860486c2840486c184,0x1dd088c83cded95099baeb4acc106d2c798d395059ef0941d8ee09201bbc6c4,0x1818411b4a0a604e4e08421d6c006f4c04bf0c02601a48ec3e3dd018cd0f9c3,0x1a09204e4e68404e4e58404e4e48401cca3c40398c38426a58a04a9828404a9,0x1ed9d069383cded9507bbceb4acc1438798d39d07efa798d39504e4e0941acc,0x1b28404d8b18410b7e0a601eae0c403c1f08428d6c01694c052e0c02d34c3cd,0x1d29505ae90941de3f09201f696c403ab868405a1948405acd38434a48a04d8,0x1d48eb4acc104b0ceb4ac815ec6bed3dd05ed86bed3d502ece6bed3951de6be,0x1ceebeb08e79d9beb03eda2da9dd509eeb4adc14a82da9d9d0393e2da9d9504,0x1c0c404fad08403bcc046d6c041d0c02a11f6808001ea1a94808003cb4211a3,0x18470b4c404b0f48470b3c404b0f3841b858a04f4b28404f4b18410c8a0a626,0x1b4ac8106ddc5e4d3d532a5e4d39d02da85e4d39505a190941d9bf09205a196,0x1808003d54327a1e79ddd03bdc1e79dd503f281e79d9504e4ceb4acc104f58e,0x1048c90c47cb0842996c01684c05280c02710fa808003cf11f6808001f21a94,0x172c6c4049696840399d5840588d4840588d3840588d2840588d1840ffae0a6,0x107a881e79cd52d8eb4ac8103d385e4d3d505e8e5e4d2d50588d0941c939092,0x10ae1e79dd508ffaeb4ad81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c59 : check b59 d59 = true := by decide +kernel
end

section
private def b60 : Box := ⟨![36569088,18284544,9142272,27426816,36569088,0,0,101580800,130023424],![73138176,27426816,18284544,54853632,73138176,36569088,36569088,105644032,130785280]⟩
private def d60 : Tree := packed [0x1c0800c08dc80800f08dc80800e13cf80800c1ec2808003b91ec28080039f42,0x105b4f18402a9f0c4038eb0841ef6c062b0c02a04ae80800f04ae80800e10ac,0x11ea98092098080980488a6c40585f5c4778484028983c403b1d38405bad284,0x1dbd9ab08a9f3dbd8eb078b85b3ed95069a88ccd39502dae8ccd29505bad094,0x1c024039dabfd8cc10c938689d30bc88cb3ed1bf0d5f3e93691feb9eb0286d3,0x1b5c403e3a4840584b3840584b2840584b1840cd8c0a60584b0842cc6c048c0,0x19783cded950896aeb4acc108e3a798d3950595b0941cdaa0920584b6840584,0x10595e08403dd802ff6c04ac0c02751c8abb2eb0198c4b9daeb7aa5c7baeb07,0x17da68401f9d5c4039c95840595e4840595e3840595e2840595e1840ab3c0a6,0x1ab08cc8eb4ad8107c6a3cdecd508fda798d2d505b1e0941df7e092028ef6c4,0x105a4a0842896c01084c04c90c0290186a8ababab01fbc4b9dbab01c9a5c7bb,0x1eca6c403b086844886059be48405a4a384448602bbb28405a4a18411c6a0a6,0x1e7c5d3d502fca7c5d39502fca7c5d2d501cc87c5d29505a4a0941dad809201,0x11a94808003cb411192e8a3e97ac487add507f28eb4adc10695e487ac9501ca,0x1840584f3840584f2840584f18410f7e0a60584f0840eccc03996c048c0c025,0x1049bc5e4d3d50599c5e4d3950584f0941bfee0920584f68402c2c5840584f4,0x10d1a94808003d54269a1e79dd506c4a1e79d950884ceb4acc101a18eb4ac81,0x1c18410e980a60281c0c402ff90840ebd803086c00bd4c053d0c0270dc88080,0x1941be6b09201a3c6c403dd8684039e95840580c4840580c3840580c2840580,0x1feaeb4ad8107a781e79cd51faeb4ac8103c4e5e4d3d505e8a5e4d2d50580c0,0x193918411a7b0a60593908431c6c03bb0c0270fdf80800d0fa1808002ab4208,0x1a6bed295059390941ccdc09205939684059394840593938455a3862e828605,0x1019382da9cd503d28eb4acc1048d8eb4ac81078ba6bed3d501d586bed39548,0x1039b82da9dd502f5c2da9d9501aacae78d85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c60 : check b60 d60 = true := by decide +kernel
end

section
private def b61 : Box := ⟨![36569088,27426816,0,27426816,36569088,0,0,101580800,130023424],![73138176,36569088,18284544,54853632,73138176,36569088,36569088,105644032,130785280]⟩
private def d61 : Tree := packed [0x1f48a04f2928404f2918405feb0840189e6c02111b880800c15e68080029541,0x109beeeb4ac81019dc798d29d099f8798d2950686c09421ced09205feb38459,0x1847fb6c018e0c02b0686c0b68beb0686c0b5fbeb7b83cdec9d07b0a3cdec95,0x1840292b48405bf938468d48a0491828401a1d38604d9e18406d9b0a6068880,0x1acc101f2ceb4ac8101c3c5e4d29d08cce5e4d295069ed09422d590920292b6,0x1e79dd5028be1e79d9502c3a9818d8503c9eeb4ad810396a1e79cd50582ceb4,0x106f184ababeb01a7e5b5fbeb0198e1e79ddd038c81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c61 : check b61 d61 = true := by decide +kernel
end

section
private def b62 : Box := ⟨![36569088,36569088,0,0,36569088,0,0,101580800,130023424],![73138176,45711360,9142272,18284544,73138176,9142272,9142272,105644032,130785280]⟩
private def d62 : Tree := packed [0x115f58050e0c02b11d7808001ea411ab380800d11f6808001f2411a94808009,0x1c204c684c40896c603fdc3c40182e4c602fae2c40382f1c40485d08427b6c0,0x1e2e3f2d704b1aeb4ac8105f1f09420dbf0921090d0983eecc603c6e6c436c5,0x1b68aeb9bad04d680eb9bab01c2c0eb9aeb01da8dd6b2db018fd0c7cadb02e1,0x1a0c02b1ed1c0800d13cf80800a029780800b0ba6c491fdd501aa8798d3d504,0x1f3c402aab3840fc5c60d94c601e0b2c403ff9184048ca08416d6c01fe5804f,0x1bdc5a3e2a505c9c0941efbe0921687b09802b996c402d0b58204a4f4c401e1,0x1a483db7287ed83d55aeaeb9bad01e3a29dc2df5ced90b2db03b1cbd6a2ab04,0x1bcc005a580018590c02d049ec08003cf410ac7a4fafdd556e793d3dd048aca,0x167d58203ede48403ede38404c58601c9c2c2018ec28203fbc1c403fbc0c460,0x1a7ebb1f48507e7c0b5f2a505dfa0940eb190921ce4a09802c5e6c201e8d5c2,0x1a5db0195809ba3df1588c1b3dd06a0cbbba3db0fcdf2c2db04cdebb1f58506,0x1f58041a0c02e1ed1c0800d40a4ebad8502ecefd3fbdb05f2e396eddb3584cb,0x1b58203f6c48448968603f6c38414858604fcb18429d0a604cac08405c6c03b,0x18507ee82e3e2a505e380941b83f0921783e0985c96c4489ac602fea5c20194,0x1ebdac3db01c8f0b99bdb0190a793d2db33cbc8b5856388d2bca1018a8bc8b4,0x1049ec08003cf4128848bdddd7ac3f0d5db09b5c4fafdd501cac5e0f3db05ff,0x11ac3d09212c9d09803adc48403adc384059ee184059ee08443f58043f0c022,0x1acdba3db02e0e9fbb58507dfc6a7bc857489a6d285079192e9928505bb8094,0x1e58059a0c02815e680800920d9808003b94138c09ba3df03ee878ed3db06cf,0x1a4c40280e3c4028fa384028882c402888284049081840fdbc0a60490808423,0x1d517b1c7f39504cde09419ccd0920f8dd098049086c4028885c248b582049a,0x1c07780c02a079ac4f4ddd533cc9db3dd7bcbd683d70592e7e883d560aef2d3,0x175d48441c68611c3c403bef38403dcc284049e91840a91b0a6049e908404dc,0x1b2c4f28b04f890941bb7c0921088d098049e968441cac602f2a58202dae4c4,0x1d508d486d1fdd54b8c9db3db02d3a99ae3d501b48bd6a2df388ef2d2db02ca,0x15ac386038cd18405d9c084019af0c02c1a9480800d04ae80800c02f9ad9183,0x1bd909802e6868436f5c402e3f4c402d6c602e3f3c44895860299d486178284,0x1edcef2db05c7e1d6a2ab09fe879abc8503b3ca80d28505d9c0941fd4d09207,0x1028feaf7fcd10188cddaac810489cdc383dd0190a5e3addd05abcaa483db3f,0x101efd58601a193867bd184059d8084019fa0c02d09cb8d9d9101f1cc9cfd81,0x1f8c0942180d0920fe7e0980493e68401ec84c401d9948401ec83c401d99384,0x19abcc524ea80d3c51baa80d2cd1daa80d2c5028ef185d28b0698f185d28305,0x192ccdba3db03ad879abdd503d1c79abd9d02a8c79abd9565e79abcd503f7c7,0x11996c05190c02b1a9480800d01908ddbcc8104d68ed5a3dd01b6e09ba3df02,0x1c404d2d3c42f85860181a48626c2c403b1a28403d7e1840f94b0a604d98084,0x1d3950491e8ccd2d504dfd0941aafc09206dbc0980495d6840394b5c40495d4,0x132eaa483db54b0f9e3cb02b3aeb4ad8106a9e5b3ecd5548eb4acc101c3a8cc,0x102aa8284028da18407a7e0a605aea0845cd0c02e32e59b83ed01dd88c1b3dd,0x1b185d28305e4c0941e9480920a9af09805aea68405aea48405aea38470d586,0x1dd0299a8ccd3d51ec0afd3bd78a8ccd39d019ae8ccd2dd01a5c3dac2ad078f,0x1eeb4adc1038ec5b3ed955bcdaba58502ffc5b3ecd55bc6d694c303cea8ccd3,0x109c09b83fd6c8cdba3db01aa85b3edd55bcccdddd102e6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c62 : check b62 d62 = true := by decide +kernel
end

section
private def b63 : Box := ⟨![36569088,36569088,0,0,36569088,0,9142272,101580800,130023424],![73138176,45711360,9142272,18284544,73138176,9142272,18284544,105644032,130785280]⟩
private def d63 : Tree := packed [0x1f24115e680800911f6808001f2411a9480800904ae80800c1ec2808003cb41,0x1c403b092c4038981c425d18403aed08412e6c023b58050b0c02916a4808001,0x1b2ab05b6f0941e94e0921888a098038ac6c424968474d5c2048f84c403c0d3,0x181d683a504a0d1b1b39502bcc0ebb2eb0390aaebb2df7d838cd2df04a18aeb,0x104c890844ac6c007f5804ac0c029189c80800d0aede4868dd503a1d683d724,0x19204f3a68401afb5c204f3a4c46196c6049293c428a4c603c892c404cb8184,0x103fb90dac2db03958ce3f2d705ebcaebb2ab0dd98eb4ac8106c6f09424b4e0,0x1c0290be5c3a3add5048786bfa3d501c2a0a3e3b501f580a3e3ad43e3ced3a5,0x1cfc384019384c6028a82c47781c40199d1840ca5b0a603cd808411a5804b90,0x1b09419cfe0921188809803cd8684028a85c401ab94c402a1f48401fdc3c401,0x1dd01dbf0f9c3dd48f0abbbdb08b585b3ed9501f1a8ccd3955fe2e3eaa304ce,0x13ba58a038ea28403dfe1840bcee0a604bac08406d6c04d80c02802e4aec3e3,0x1ccd38504bac09418e1e0920be8909804bac68404b0e5840398f4c403e983c4,0x10194d1b1b2db5685b3ed9d0593e5b3ed954c88ccd39d05a9a8ccd39501a388,0x1e1840a94f0a60499e0840f96c01da5804dd0c02613c09b83fd01aee1d68aeb,0x1d0920ddec0980499e6840499e58403a0a4c403b1d3c46893840499e2840499,0x1b2eb3daaeb9aeb0199a4ab9aeb0684a3cded9507a8a798d39504aab0941887,0x13daaeb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c63 : check b63 d63 = true := by decide +kernel
end

section
private def b64 : Box := ⟨![36569088,36569088,0,0,36569088,9142272,0,101580800,130023424],![73138176,45711360,9142272,18284544,73138176,18284544,18284544,105644032,130785280]⟩
private def d64 : Tree := packed [0x1800911f6808001ea411a9480800d04ae80800f04ae80800c1ec2808003d541,0x195a2c4048081c404dff0844ce6c006f5804ce0c02b13ee808001f241189c80,0x1e09203c8c6c40197b68414eac65d858204cb94c46ae6c603f593c45ff4c603,0x1ad03ad81d68bab0692edcef2db03ad80a482d70ee0eeb4ac8106d9f094259d,0x1f0c02c0cdaa3a3add50293c6bfa3d535c2a793b50181ace3fbad04b2c2a793,0x103fa94c402b3f3c401fea4c635e2c4029bf18408b780a6049a908404d6c072,0x1ecc50291a8ccd2c504ffc0941be0d09210c0909802b3c68417dac601e4e5c4,0x101fdeaa483db01fcecaafbdb02afa38cb3bd61d68bab6dd0f9e39b08bfe5b3,0x1fd8080091ec280800d3f808095d501bdcba19d910ae1ba9cd501fc8aea83dd,0x1188ac2c40b82a1c410e1c1840187c1c0a628fba08401ebc58007f5e0c02c17,0x1a885f09825a286c410c7a58228fba4c408fc83c41ca683842d95c60d97c4c6,0x1d693db1ff587e883d507b2cbd683b51bb185b3ecc52f8eb0940285deb09201,0x1c481e3dd0c95c8f6a3dd35d6e4f4ddd503f48d8cd3dd0ee190d5f3dd07b2cb,0x1d38421b58601a5a48602d0b28402f4f184109fc0a604d5b08449f0c02e03c2,0x1e28304d5b09417d4d0920cd1a09804b0f68422da8601a6a58404af948404a3,0x1d321c8aba49320c8aba483028fa8ccd3d54ea8ccd3c501c1c8ccd2d571b2da,0x1dd1af1b1b3dd498bd693db13eaebabbd4d8a809da105f085b3ecd526c2da9c,0x182c41fe28403cbb18405efe0a603c3b0843cc02685804ed0c0280392c8c1b3,0x1d0941bf7d0921497809801c5e6c407eb8601c5e5c403dbb48403dbb38401a6,0x1df048bacdba3db09f7e5b3ecd50fcccddcd10fc5b3ecc504bba0c7b2a50583,0x10fb58057f0c02c148d808001ea4117fd80800d1ec2808003cb4102f0c09ba3,0x18405a4c4c404d993c404d992c46991c404bbb1840faaf0a605a4c08430d6c0,0x1d502aba798d3c505a4c0941daeb09246dc8604fbd684018f9ac62e95c453c5,0x1cddd9119c5b3ed8501a5a5b3ecc5069aeccddcc101858eb4ac91069ae798d3,0x1b0a604adb08403d6c02895805ae0c02c0196eaebb2bb0681a5b3ed9501a5ac,0x112da8602d184c402b5c4840586c38403ddc2c454928412d1c404aa81840ef4,0x1c798d3d529a798d3c501c8a387b3a50586c0941c87b0920993b09804adb684,0x1db30caebb2df03b9c3cdedd50ee5b3ed9504c7c5b3ed8504d6cccddcd10596,0x1a605a0808443f6c003c58041e0c02a11f6808001ea411a9480800d79b0abbb,0x1d1958404b0f4c45e86c62ea6860493f3c45fe48603b4928404c0a1840d8b90,0x1b4ad81088783cdecd507c6e798d2d505b1a0941df580920493f6846faa8603,0x11bb5805290c0274190f9e3dd02838aa483db37ecaafbdb7ecaebabbd0995ce,0x18404e0a48404e0a38419a48a04b8e28404b8e18411a3f0a604e0a0840cf6c0,0x107a58798d3d52cc798d2dd598798d2d504e0a0941ab3a09209e3f09804e0a6,0x1029bc3cdedd502c2eeb4ad8122e3cdecdd048383cdecd5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c64 : check b64 d64 = true := by decide +kernel
end

section
private def b65 : Box := ⟨![36569088,36569088,0,18284544,36569088,0,0,101580800,130023424],![73138176,45711360,9142272,36569088,73138176,18284544,18284544,105644032,130785280]⟩
private def d65 : Tree := packed [0x107a58037b0c02811d7808001f2411ab380800911f6808001ea411a9480800d,0x101b3f3c402d4b384018294860386a2840386a1840ced90a60488a0844486c0,0x1b58eb4acc10afeaeb4ac8105f1c09420da90920488a68401b3f4c402d4b484,0x14105a48de6d3dd32cdd693dd03fd90fcd3d5028fc3cdedd509d3c3cded9502,0x1c48a03fe828403fe818413a0c0a603bdd0842cd6c03ce0c02608bd808003df,0x1e798d2dd0186c798d2d505a2d0941da4909203bdd68405a2d48405a2d38469,0x1d5c3cdedd504a98eb4ad8103b6a3cdecd503f38eb4ac8106dfc798d3d501b8,0x111b8b0a604e5f0840d86c01bd58052f0c0291f80808001410190c3cdeddd02,0x11ad2d09209efc09804e5f68404e5f48404e5f38430848a049b8284049b8184,0x1e3cdecd5548798d3dd05838798d3d501bca798d39501a1a798d2d504e5f094,0x101af83cdedd502c5eeb4adc141e3cded9d01c0c3cded950397]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c65 : check b65 d65 = true := by decide +kernel
end

section
private def b66 : Box := ⟨![36569088,36569088,0,0,36569088,18284544,0,101580800,130023424],![73138176,45711360,9142272,36569088,73138176,36569088,18284544,105644032,130785280]⟩
private def d66 : Tree := packed [0x11199808003df11d7808001ea421ab380800d11f6808001f21a94808003d542,0x1847fb3c402bad38403ba828403fd91840af5c0a603fd90845096c02ec0c02a,0x1810ba798d2c505d6c0941fc4809203ba8684439a864585840285d4c401b4b4,0x1fcf3d54bd191a3d501bfceb4ad8105fde3cdecd505aba3cdecc50bb1eeb4ac,0x151e0c02708bd808003cf0da98080074201d0ade6b3dd02e8ecc7dbdb059ed0,0x1d8a38404d8a28408b1c404cff1841190d0a608b0c404cff0840bf6c01ba580,0x1d3d561c798d2d504d8a0941a86d0920a94b09804d8a6840cc58404d8a48404,0x101dce3cdedd5029e8eb4ad8104d9c3cdecd507bae798]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c66 : check b66 d66 = true := by decide +kernel
end

section
private def b67 : Box := ⟨![36569088,36569088,0,0,36569088,0,18284544,101580800,130023424],![73138176,45711360,9142272,36569088,73138176,36569088,36569088,105644032,130785280]⟩
private def d67 : Tree := packed [0x1e0840696c053b5803ec0c0280d8a808003df1a94808003cb15e6808001b443,0x184019ac58404e9e48404e9e38402b4f2c402b4f28404e9e184109cd0a604e9,0x1e6a798d3d52ae798d3c502aaa798d38504e9e0941ae8909205eab09804e9e6,0x1018de3cdedc502fac3cded9502c683cded8504ceaeb4acd105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c67 : check b67 d67 = true := by decide +kernel
end

section
private def b68 : Box := ⟨![36569088,36569088,9142272,0,36569088,0,0,101580800,130023424],![73138176,45711360,18284544,36569088,73138176,36569088,36569088,105644032,130785280]⟩
private def d68 : Tree := packed [0x180800908dc80800e08dc80800f08dc80800c1ec2808003b91ec28080039f42,0x1c1818401949c80a62dc1808402c4c6c064c58005f3e0c02b17fd80800d17fd,0x180982dcdc68403dfc5c214c0e5822dcdc4c41bfbd3c41090c3842c8c92842d,0x1db018692ab8adb01b4eaebb2bb07ec879abc852e9490940280b780920185bd,0x1da9dc139dca4868dd54ba0c78ed3d5378feb93b5019785e1d3b501a9f0d692,0x184118be0a604c1808476c026e5804cb0c02414dac080091b9fc0800d07ec87,0x10caef09804c1868402bfe5c202a484c4029d848403fff38404c1828404c181,0x1808446a0c02a06a1c4868dd507e0878ed3d560ceb4ac8104c180941985d092,0x1c4038094840184a6860489a38401e0c48601e4f28402e991840bff80a60496,0x1829b02a493c0828b0591a09416d1d0920fb9c0980591a68402dd85820291a4,0x1a5aef3dd058fc89583d50e8feb93b501a18ac3d4a101bacbe9c4830288d3c0,0x1dac0800907d0c08003cf07d0c08003b542019e81f0cddd0687e5abddd503a7,0x1c6f48403e0c38404bcd28404bcd184128fe0a604bcd08422e58050c0c02314,0x183d504bcd09418edc0920cd2d09804bcd684018195c201a2a58202f5e4c401,0x1c48602f492846dc18405c1b0a604ece08447a0c0270684a4f4ddd507bc87e8,0x1f0941bebb0920ee68098059af68402bbc58204d39484019fe68603c0f3846d,0x1dd06bee8eeb3d532ece7958532e79aa49b02bfd194d29b05b1f194d28b059a,0x1818409fb80a60585808401a980c02a17fd80800d0793869afdd501db8d8cd3,0x102d0d6845095c202b3c4c45383c401e0b38402d0d284039ff38638a2860585,0x19abd9504c2da9ccb0fe9e79abc8505b4ceb4ac81058580941adfb09214e098,0x12a5ec08095d542d1ad85d105a0cdee93d502a6a3cf93db02c2c9b2f3db01e7,0x1840480f3842fc48603e5c28401a1e38604c791840dec90a604f6d0844bc0c0,0x1e3a29b01fb90e3a28b04f6d0941bafd09209f8f09804e1e68477d4c403c9c4,0x103f4879abd9530879abcd50293c79abcc504f6aa80d3d5608a80d3c50199b0,0x18426b6c049d0c0271a94808003d5415f91b1b3dd29ebd693db038e879abdd5,0x102c7858401da84c403b48484058df384058df284058df184119690a6058df0,0x1ecc506aeb4ac9104b1a798d3c504c9a798d2d5058df0941cb18092058df684,0x194808003cb415ce3cdedd507c5eeb4ad912feeb4ad812183cdecd50682a3cd,0x189d3c402fce3840486b2c40486b1840dcea0a60486b08433b5804c90c0231a,0x1d3950486b09416bfd0920cd190980486b6840486b5840189d4c402fce48401,0x1d3840597d28411b6d0a60597d08431f6c03be0c02505c683cded95078ce798,0x1d502baa798d2d50597d0941ce6f0920597d6840597d48455f7862eb6860597,0x1edd504a08eb4ad8103afa3cdecd501abeae78c9102ea8eb4ac8106d1a798d3,0x103de83cd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c68 : check b68 d68 = true := by decide +kernel
end

section
private def b69 : Box := ⟨![36569088,45711360,0,0,36569088,0,0,101580800,130023424],![73138176,54853632,18284544,36569088,73138176,36569088,36569088,105644032,130785280]⟩
private def d69 : Tree := packed [0x1df11f6808001ea4215e680800d1a9480800d0d8a808002890d8a8080029542,0x1a604ced08450f6c007e5802bd0c0261f808001ee411ab380800910fa808003,0x1920e8cf09803848684038484c402eec3c415c3840384828404ced18409caf0,0x10395acab93db04ece798d3d506fa85b3ec8501a588ccd28504d0809419d8f0,0x1844ae6c02ce0c02908bd808003df08bd808003a34227a1b2b3f576e0baf3f5,0x184038df4c4038df3c427e58602c8c48604ffa1840bbfc0a601d8c086048bb0,0x1a5b3ecd578eeb4acc1079dceb4ac8108ac88ccd28505ef90941db0b0927086,0x1e0878ed3dd08e9ecab93db02c2a5b3ed9501e4a5b3ed8501b98f80b58501e4,0x1a3c401d7d384058ab184058ab08410b6c03e858078c0c0250194e1abd5db01,0x1b3ec8507dde1c8d2a505ade0941a9d809211e6c0980297a4c401d7d4840297,0x182a8e6d3db04baa5dbf3db02b78dcef3db688dcedbdb018ecc80d58508ffc5,0x18402dda38409e2840491e1840491e0845ae58073b0c02a08dc808003cf4103,0x105a780c7b2a505c0c0941ec9e09212b5a098019fdc8820dc8609e68402dda4,0x185b3ed9509f185b3ed8534ceb4ad8134c5b3ecc501c5aeb4ac8113c0c7b2ad,0x103c6eaefd3db02ca809ba3df04dcef9ba3db13c5b3edc548]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c69 : check b69 d69 = true := by decide +kernel
end

section
private def b70 : Box := ⟨![36569088,54853632,0,0,36569088,0,0,101580800,130023424],![73138176,73138176,18284544,36569088,73138176,36569088,36569088,105644032,130785280]⟩
private def d70 : Tree := packed [0x10299d0a606dbe08458b6c07485800890c02608dc8080028908dc8080029542,0x198d28506e3f09425d5c09203b1dcc80596845a94845a93845a928406dbe184,0x1a3cdedd501c383cded950ad0ceb4ad8104f183cdecd501c383cdecc50be087,0x10c93c09b8bfb01b4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c70 : check b70 d70 = true := by decide +kernel
end

section
private def b71 : Box := ⟨![36569088,0,18284544,0,36569088,0,0,101580800,130023424],![45711360,36569088,27426816,9142272,45711360,36569088,18284544,105644032,130785280]⟩
private def d71 : Tree := packed [0x18404d6c1c41180c0a67df0c403d8e08425ad801fb6c06190c02604ae80800f,0x108d3c09804d6c6c402cbd58204d6c4c402ea93c401ecb38402ea92c401ecb2,0x108dc80800a06bfa4868dd50885878ed3d502efaeb4ac8104d6c09419fda092,0x1f2c60498c1c404f2e0c46b80c02e01a2e080144109fee0800e02c5c0801c41,0x1c6c403a2e68437bbc604b6b5c405fdc4c403c3a6c602dca3c4019bf2c401ac,0x1c0d3ad09e5c4abb2db01f788aba2d711abaeb4ac8107cf809412a0a09202cb,0x1e8f2b4d30298f1aaf4c901bcc78ed3d506eee9c0b3b5028ea3a3ebad03aac1,0x1c8c4868dd506e1e49685a501aa8881cd95028792c0c589028787c0ccd506e1,0x182c401f9b2c603b1d1c401c780c401ead08446b6c049a0c02e0ddbb0800e04,0x1b0920190b098779cc604b3f6c40181f5c405b1b484029786c6039483c40394,0x1ad06e3a4abb2db0284c8aba2d702c7aaa49cc10adcceb4ac8106c5d094249a,0x104f1aaf4c902efc7c4c374e78ed3d51ee4c2e3b5049c8cf5f3b506a884f5c3,0x180c41ba0842f96c050d0c02c1594d08003d5410a9384868dd502c889befd95,0x1c404fbd48401ae96c603fe938403fe92c401df92c603cda1c407b680a603b2,0x1a2d707db88dfacc105c690941ee8e09205d6d09801afacc603fd868402daa5,0x1a086f4b3d516f3d8bbb501faf09d83b503f1e7fe83ad039084abb2db5fe8ab,0x1e0a604d2c0842ed6c04df0c02708dc80800e02a1c3e5cdd507db8adbed9503,0x1c0920587e6840587e4c401d9b6c603aea3c403aea2c435a28604d2c1840c9c,0x1b5028fe8ab83b501ff8cab92db01b3efb5fadb0aa8eeb4ac8105d6b0941fc3,0x152f0c02c0d8a80800e09a8a4868dd52c85b5fbdb05dce78ed3d501a38df2b3,0x18401a2b2c403a8c28429c28601f5c1c402d5b18410d6a0a604caf0842186c0,0x1c10590a0941cbdd09202e7d098429cc60590a68401b7f5c404fce4c404caf3,0x1aba2d7348df2b2d701b8c9818d8505b7cccddd8105b7c79abcd501b8cae78c,0x1908404ed8028e6c051d0c02e0197c4868dd50696a78ed3d566c0c7dbbd56e8,0x1e48404b09384028ce2c402a3b2840dd28602a881c4028891840ff4f0a604b0,0x1ccd2c505b7d0941e98b09205dd8651fc8604b0968402f5c5c4029f84c4029e,0x1d71ba4ab93bd108ccddd910aeacccddd8109bac5b3ecd502ff88ccd2d525a8,0x1019380c7c3f501e8a8aba3dd028980c7c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c71 : check b71 d71 = true := by decide +kernel
end

section
private def b72 : Box := ⟨![36569088,0,18284544,0,36569088,0,18284544,101580800,130023424],![45711360,36569088,27426816,9142272,45711360,36569088,36569088,105644032,130785280]⟩
private def d72 : Tree := packed [0x110ff80a637a0c4049ef08423dcc01df6c05fc0c02604ae80800e08dc80800e,0x1d696c402cbb5c204d694c403b0c3c401a5e38401dcf2c402f9a28404d691c4,0x106bee4868dd50884a78ed3d502ef8eb4ac8104d6909419fb809208d2e09804,0x1d7e2c603a6d1c467b0c402bf908445a6c045a0c02d13cf80800d08dc80800a,0x104feb684018c8ac67b95c403eaa4c44af48401b6c6c6038da3c403c7f2c401,0x16a8bbeb2db04bfaff792cb03bfaccddcc10bb0eeb4ac8106dbb09425a6d092,0x195018c86b5a3d50699e8ab83b502d0c0aba3ad0499a2cca2df01a3ecf6a2db,0x181c403ea80842bd6c04da0c02d0fa1808003cf4109cae396edd503bfa6d1fd,0x101b1cac602ac85c402f7a4c459f48438e6c60387a3c403eb92c439f2c603ea,0x1c1aeabb2cb05e7eccddcc105f3b09420e4d0920d92809802a086c40283e684,0x1d5058dc8ab83b5029580aba3ad01fe82ab92df01bb8ee2c2db57caabc2db05,0x1c9b08419b6c04f90c02b0d8a80800f05fbe4868dd505e7e7c0cd9509878ed3,0x1c40584e4c404c9b38407a2c404c282842ce28660e1c403e8d18410d0b0a604,0x1a79abd8505e7accddcc10585c0941c82a09204b0a09804f6868455dac66095,0x18dd506d7a78ed3d52ccdf2b3b54aa8ab83b559c0abc2df03ef879abd9501f8,0x192847bb1c4039d91840f9ee0a60498c08410fcc02496c04ba0c02a01f3e486,0x1c6a0941ee9d0920498c684619a8602deb58404d594840498c3847bb2c4039d,0x1c3d779adf2b3b50aada5b3ed950b8ccccddcc164ceb4ac8101dde8ccd39505,0x10af380800e08dc80800a0d8a80800e01e2a0c7c3f501faa8ab83dd01f3a0c7,0x18403f9d2c444f2c603c4b1c40ced80a6028790c401bda0842796c04da0c02c,0x1dccb05d8e0941ebeb0920489a68474eb8604aec58405d8e4840fd6c603dfa3,0x1d19da3b501b4caaba3b501ffebd68bad01bd85b6a2df0cd3cae78cc134e080,0x1842ba6c050b0c02b1384868dd50ae8a8afed9536d3abb595028ec0c7c3d774,0x1f4842d96c603e69384049cc2c46bd2c603de91c40990c0a601d690c4028880,0x1c102b9cd87d2cb05e9909420abe0924afc8603fee684418b8604ced5840582,0x19ce8ab83dd22e0aba3bd03e3acaaf3b57ce4ab93ad59e5b6a2df0cd4c9f48c,0x181c402d4c1840ac1860de1f0a60481f0842bb6c048a0c02a0bd2a99ebd9502,0x190920481f6845c9b8603d0b58405b0a48403e4c38402afd2c401b4f2840190,0x1c7dbbd0ba8879abd950ccb8ae78cc131aeb4ac813ae798d2c305d480941fb6,0x1800a08dc80800a0d8a80800f3c80c7c3f52f88ab83dd0390c0c7c3d703a380,0x1840189b3c40288e384039292c402def1c402def0c43ea6c042b0c02a04ae80,0x18ac9818cc105f1809420d7b0925bdd8602c89c860395e68405a6858404edd4,0x1ad05bde4abb2db6decab92d70caeaae78d8103a889818cd101c4c9818cc506,0x1ee908429a6c04da0c02b6b84868dd52b80aba3f503b790abb3b506a4a8ab83,0x1efd58403fbe4840182e3c402c4838403ee92c40dd28603ee91c40bd580a603,0x14bc79abcc501a7aac7d2cb05dbc0941fe090920187ad8645dc860582e68403,0x1c3d701c2a4ab93bd028bc0c7e2df25acab92d70dc5cae78d810aebe79abcd5,0x1938604f281840c97f0a604f280842a86c04cd0c03002d0c0c7c3f5018080c7,0x10acd860183bc8604f2868402e7c58404d9a4840490e384039fd2c417928444,0x1c51ac4b0d3a5019fefc7b3a502f0eac7d2db19cac7d2cb05c1a0941ebe9092,0x1b3ecd502aa80a4d308c085b3ecc502d0eeb4ac8101d6e5e4d3d503dce5e4d3,0x10dc880800341019ec4ab93bd0189a79abd9508c0cae78d9104cf8094d973e5,0x106a2b5840483c484048bb38405ad92c405ad91c4048bb0841ad6c05db0c02d,0x1ad8ac7d2cb06a2b094119dc09203ee9d8672ac860483c68403ee9b8672aa86,0x10b93a9818cd501b1c9818cd101b1c9818cc506aaea80a4c305ad8ac7b3a905,0x193bd01e4d0abb3b575a4abb2df01e4d0abd2d706aaea80a5a10df6a9818d81,0x175a4ab]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c72 : check b72 d72 = true := by decide +kernel
end

section
private def b73 : Box := ⟨![45711360,0,18284544,0,36569088,0,0,101580800,130023424],![54853632,36569088,27426816,9142272,45711360,36569088,36569088,105644032,130785280]⟩
private def d73 : Tree := packed [0x1a604b480845ce0c0272ec080144108dc80800f06c580800e0d8a808003df41,0x1c602cbd3c401e8b3840394d2c4019fa28412828601bff1c402f4918411b9c0,0x1a8aba2d715edf2b2d704cb809419bdb0920c9ca09804cb86c404c684c41286,0x1f0c02a08dc80800a0d8a80800f0697c5e3add50783c8c1b3d524919da3b518,0x19bb68456fac601cbc5c40397c4c403a2d3c402a4f2c403b1d1c403eeb08454,0x192d7038b8cab92cb0fb080a4a10caf80b48305f7e09416fb809219ed809805,0x1c8c1b3d501dda8ced3b50492e1f9c3ad3f8bf9c3a504d1e8aba2db02daacab,0x112f0f0a604e2a08462c0c02b08a485e3add503b585c7c5a503b58fc7c4d334,0x1e5c204e2a4c403aac3c401b7e38412d2c404cfd28421b3861bf28604e2a184,0x18eaae78c95678ae78c8504e2a0941abea09206f2c09804e2a6840d9ac601b6,0x1d501b2c8cded8101c0eb9e8cc104ba85e3add507cbc8c1b3d50ea79abd9501,0x1b2a0a60491e0841bccc00ec6c057e0c02c0af380800b08dc80800a2cc18ebd,0x101c085c202a3e4c402b4d48401a6c604d8b38404d8b2c447e2860491e1c410,0x1a5a119cf80b58957e9818d8104d8b09419aed0920c9da09804d1c68401aac6,0x105ec84f4ddd55e8beafcd506c4c7e883d5018d81f9c3ad7fa581f2d70cea80,0x102a6f28602a791c4018dc1840d81c0a603bb90844ab0c02e17fd8080039f41,0x1a0980583968450bac613a5c20587a4c40ab48401e6d6c603bea38403f582c4,0x1ecc0b5890295a2c0b48b02c0ef80b48352d0f292a305bd809411b9c0921087,0x1c0ebeafcd506b4e7e883d502acc7ca93b50180e0a7c3ad039084abb2df02c0,0x1108ed0a60488f08417bcc00596c05280c02404ebe4f4ddd5018db1ab959502,0x188f6840488f5840488f4840284b3c40284b3840284b2c40284b2840488f184,0x10f08dc80800a05a085b3ed9506dca8ccd3950488f09416cdc0920ad2e09804,0x170e2c602dcc1c40af7e0a60490b0840ead8050c0c02e0af380800b08dc8080,0x1d6c402f5868432d5c4028394c402fe84841bc6c61383c404d2d38403bee2c4,0x1a3a502de84abb2db01cec6abd2d705c7e0941396f09214c2c09809ccc60282,0x1ced5e5a5049be6d684d305cfa7e883d5378bf9c3b502eee6f9c3ad0199c6b5,0x18406f2c0a603d1d08410dd8049b0c02c17fd8080039f4104db84f4ddd503ea,0x186c404ffa6840dc5c404f094840398a384049fd2c4019eb28667c1c40299d1,0x1c902d58c80c4c318e6d69c8b0287b0f292a305d4e094168ba09215e5a09805,0x1c7c5b5059887e883d504af85e1d3ad01f2a4abb2db02e588aba2d752b080a4,0x10ed6f0a603eae0844ec0c02d09e7c0800e17fd80800905f6e4f4ddd503afe5,0x11abcc604edd68401aad5c405a2f48402d2d3c404aac2c4019db286038da1c4,0x1d2d704bfef80a4c302f28bdadcc120c6bed2c305d6a09412e690920ffce098,0x17580c7c3d706b187e883d556aaa7c3b502bae384a3ad01b9c4abb2df4cb0ab,0x18406abc05590c02e1f84f4ddd50192b2f2b5d504caa0c7c5b502f288e6ed95,0x18404daa58404bdd48402d6e3c405b282c408c2c602c4a1c401ace0a604b190,0x1caadccc1088b89a7d2cb06aeb09412f3809211ab909856fd8637cc8604b196,0x1a9ad84a3b503fac5e1d3ad01adeae78d9101c28aadccd105f687c0a4c303a4,0x10194f2f2b5d5038685c7c5b502f08c9da5a504e6ca8d8d950293e7e883d504,0x1dcf1c406e690a603e8f08402dbc04a90c0300af3808003df0af3808003a342,0x18604f796842585c405c8f4841ce6c602e4a3c404e382c426938601fce28602,0x194c903db8a80a4c304adf08ee2a305f780941098e09215c0f098269d866ecc,0x1c7e883d503c085a3e3ad01c8e5b6a2df5cf1f6a2d70180eeabb2d702eaf0af,0x1800e08dc80800f0297a4f4ddd505c9c2d695b57cc99ebd954cafabc58d0883,0x1b3c404dfe2c476b38630828604dfe184149d80a6058de08458f0c02809e7c0,0x180a4c3058de094128ee0920cb3d0987c86c40491d6841985c4058de4c403a1,0x1d8e3f2b5b501f4e9d68d950989c8c1b3d550f280c4c901ece88dbcc503908f,0x11691a0a605cbb084078d800e96c056a0c02d1988c08003d5416085e3add503,0x1c403e9e4c401e1d48403a283c4048d92c452e28401cc93867af28604dff184,0x18c8504e18eb4ac815ec9d3d2c505cbb0941291f09202b6a09805cbb68454d5,0x1c4dd9509ede89583d501daaf8094c901dd86e0fcc503afa7c0a4c3018deae7,0x1aea38646d28604e8c184139ce0a604f580845180c02f04d3879da5b502c1aa,0x109aec09804f5868402aff58403fbf4c471b48404edb38404e48604a9928401,0x101dae7f2d3c503feaa80d3950fc6bed2d303e5e080dda504f5809410e1c092,0x1bcd5018aebdadcd10282b280c4c92fa88dbcc501868f80a4c30396e7f2d3d5,0x1198cab93dd028ec79abd957f9280c4d902ada88d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c73 : check b73 d73 = true := by decide +kernel
end

section
private def b74 : Box := ⟨![36569088,0,18284544,0,45711360,0,0,101580800,130023424],![45711360,36569088,27426816,9142272,54853632,36569088,27426816,105644032,130785280]⟩
private def d74 : Tree := packed [0x18411bda0a63da0c40495e0845fa0c02e2ec080144108dc80800e06c580800f,0x1f6c4028bc6019995c204d594c41e868604b4f38404b4f28402a5a1c402ade1,0x1b3b528a8ab83b539cbf9e2db18b1f5fadb04e6a0941ad4d0920ab6909804dd,0x121e59ce3d50584e5e3add529a99ebd95019de8afecd506c3e8c1b3d5188df2,0x1c053d0c02d0af380800b08dc80800a14c1daddd5019deb929d812dca9f9cc1,0x125c686049af3840498d28403f2c604bcc1c410d6a0a604bcc0841bfd800786,0x18b04c9a09419a2e0920da6b09803fcc604bcc6840290f58204c0b48402d786,0x1d3078887e883d519c4ab93bd15c581f3b51c8eab93b54385a482db01c880e4,0x1a603ebf08442a0c02b17fd808003b94106aca4f4ddd503cfaba4d901ead5f4,0x101f3f58204f8f48401dc9686039ce384038cd284018d828603dbe18409ffe0,0x1a1388680c48b01d090f292a30581a09419f1d0920ff1f09861fcc604978684,0x1f584ab93bd01c3b0abb3b555a3f8e2db019f8aeb8adb21e2c094a927af8094,0x1dde0a604ddb0841c805fc0c02e13cf80800907caa4f4ddd506a087e883d501,0x18401bda5821ab4c404c3948408f68603e1f38404dae2840ac28604dae18412,0x180c493068ae78c85328eb4ac8104ddb0941a958092089b809819ccc604ddb6,0x1bcc103eda4f4ddd507edc7e883d575c79abcd502cf8094b16f8ae78c9503b0,0x180a60487e0844cb0c02b0fa1808003df415ae193e5d501eacbc6dd8175879a,0x124d6c404daf68478d5c40582c48403cbf38404a392841ac28604a391840fda,0x1b9c4a9358dab84a165af80bc8b0286b08ee2a30582c09413df80920e8fc098,0x1d53582aaf3bd3392ab82dd02fde79abcd50193879abcc501eccf80a4c309e4,0x1c053a0c02d0af380800b08dc80800a08dc80800e02b8c5c7c5b50893c8c1b3,0x1e4c4028ef48404e9c38401f4d2c43ef2c604bd91c40caf90a604bd9084128c,0x1cef2cb05c1a0941397a0921492909802a3a6c402d8d684238ac603b5c202c2,0x106eb87e883d5018ae0aba3ad0287eaaba3a57de3cef2df028d8aa482db468d,0x117fd808003b941049ea4f4ddd5048ed3b9e5850289c0cafcdb0285818ef4db,0x18426e2c401faa2840183b28603daa1c408e880a6048ee084118cc04b80c02e,0x1cae09414cea09214bce098059296841c95c273c4c404a3f4847fa6860492e3,0x1a3ad0286e290a2df019fc9b2f2db0cef8094a1109080c48302ddf0f292a305,0x1f4ddd503c6a29da5a503c6b2f2b4d306c5e7e883d5028988ab83b501a7e0ab,0x1841ba286049bc18410d8c0a6049bc0840efcc06ef0c02d17fd80800d0588a4,0x1e0920cbfb09804b2968401b9a5c24fb58204b7f4c41ba68603aa9384049bc2,0x1c290a3d705e287e883d538e8ab83b52dcd84c2d7648ae78c9504d5e09419f8,0x180c8bdd5648980bd81648ba0ccc174c4aae3dd14e4f493d505aca4f4ddd52f,0x1b18412b080a604d9b08428ecc05190c02a0af3808003cf0af3808003b54276,0x1ab809804d9b68402b0a5c204da848421f78a02d7860492f3840492f28404d9,0x194b929e2c094a97387a3d48b64cec6a48343f2cbe29b04da8094159280920d,0x10d08dc80800a06aea4f4ddd507e687e883d5028cd693b50486abb3b549a2c0,0x124e28602de81c411ea80a604c0a08403fcc049a0c02e13cf80800917fd8080,0x1e4909805ce9684368ac602d5820586a48463d6860493838402de82843f82c6,0x1a4ad84c2d7049fabdadd815acae78cc103c4d080c48305ce909415acf0920a,0x1b501a9afc7e4dd03f9e99ebcd507baa78ed3d501a4a2f69bbd77e290a2df01,0x181c403a8f0a604a5f0843df0c02d0fa1808003df4102cbcfc7c5d55ac5c7c5,0x1a68414fa86029de58205d8948401b3a6860481b38401b6828401b3a28601b6,0x1b38dab84a103bace80f48306fef08ee2a305fcc09414fe909214eee09805d9,0x1e883d502b482aaf3bd30aeab93b502a78290a2df3fed84c2d7498ae78cc101,0x1808003cf0af3808003b54203d5e4f4ddd504bdd2f2b5d54985c7c5b508a1c7,0x1c6e3840486d28407d2c604fdb1c4159da0a604879084038c8052c0c02e0af3,0x1f09803a7d6c401e7f68442fbc607dac650e5c4058fc48407d78a0188e78604,0x1ea80a5b10280ca80a5a134b0afb599038acbdadd81058fc09413dd809208d2,0x12d5c84f4ddd50185f3ab94d90290e2d694d70495a99ebcd508a1c7e883d566,0x1840590f484049683840388f28455d3860588f1841489e0a60588f0844de0c0,0x180d2d504808080dcdb0592a09411bb809207b6d0980588f6844ddb8602e0c5,0x103d1ebdadd8103ace79abcc51deae78cc104d0e7f2d3d5108d87b3b50496ca,0x1aaa483dd0dccaaf3dd1eaf809db101ddf280e59533cbdadd9102b9d280e585,0x105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c74 : check b74 d74 = true := by decide +kernel
end

section
private def b75 : Box := ⟨![45711360,0,18284544,0,45711360,0,0,101580800,130023424],![54853632,18284544,27426816,9142272,54853632,27426816,27426816,105644032,130785280]⟩
private def d75 : Tree := packed [0x1c403bab2c404b2c1c402c680c4029ca0847280c02506c580800e06c580800f,0x1a2a30586b0d898ab05c4a0941edef09210e0d09804e2a6c404fe94c404e2a3,0x1e9f4e3d537c8ced3b502a3c1f9c3ad01f0cbf9c3a5049485a482db0195c79d,0x165d18413d8a0a604c3d0841fbd8060d0c0240af380800b09d3a7c0cdd502ed,0x104c3d6c401f6e58202f8b4c401cba48404c3d38403de82c465d28403de81c4,0x117fd8080039f4205e2c6d1fdd50792a99ae3d504c3d0941994b0920adaf098,0x18401d6c286019291c401c1b18408a8e0a603d8d08447c0c02c17fd808003b9,0x1028dc6c4038af68401c2d58205af948401d6c68603d8d384019292c401c1b2,0x18c80b4a101a5c280d48b03dfc8f2b2a305af90941889f09210e2c09816ecc6,0x108bea5e3add505a5c8c1b3d503ad829083bd02ffcdf2b2d763a280b4a90195,0x1c432c2c603c9c1c403ecd08451f0c02b0af380800b06c580800e09e7c0800f,0x148f6c404aad684159ac60286b5c402dc94c401ade4841596c60489f3c43bf2,0x1e3a507d9a7e482db028e89b9e2d706a480f48b0689a09416a8c0921aa8f098,0x1e6d1fdd5048ce2d695a549b2ced4d903c3d0d684d304b9a1f9c3ad03dacaa3,0x1a1c45c818454f0c403abb08453c0c02f17fd808003b917fd8080039f420885,0x1cee6844efac605a5b4c402ad96c603c793c402d8d2c44da3c601f3f2c602ad,0x103a8e280d48b03988c80d483038de8f2b2a306a780941081d09216bfe09805,0x193b50480a0a7c3ad04d7e6d692db02c592ab8adb738aa7e2d703b2a280b4a9,0x18080090ac185e3add5019ac29da5a5019ac9d68cd5028d88c1b3d503bcc7ca,0x10181928602af91c401a8e1840b99e0a604cdd0845890c02e0af380800b17fd,0x10896f0980e8dc605c7f6840180b5c405cee4840181968604bce38403d7f2c4,0x18132cdabac8b7ac480f48b0181cc80d4830487eb8ee2a305d5c09418f6c092,0x18cd505faa8c1b3d50282a29083bd01f4c18ef2df01a6cf80a5a1048acbdadd,0x1a60495e08451e0c02c17fd808003b94103b085e3add521e2d695b50595a9d6,0x1a48401efd6860495e38402e5f2c404828401efd28602e5f1c40481840881b0,0x18c80d48304eae8f2b2a305e1a09416bed0920e92c09805cbd684248a8605e1,0x197829083bd02ec92f2b2d702afac80c5a10188cbdadd810280a280d48b01b6,0x1f3808003df0af3808003a34205c585e3add503b889d68cd505fdc8c1b3d503,0x1d3f38403deb2c401a0b28602a1f1c42cf1840abbc0a603ff90844fe0c02d0a,0x1a305caa09415dbb09211fcb0981e9dc6059fc6842185c205c1b48410d6c603,0x1c0e18ef2df3cb280e58956f0af94c901fc8a80a4c36986d69c8b03b4a68ee2,0x14105a886d1fdd502f5e2d695b506aec99ae3d565a1f9c3bd029fa5a3e3ad02,0x1e791c407cee0a6048de08446f0c02c17fd80800906c580800e1988c08003cb,0x1dac601f2e5c202acd4c40387f4840191c68604aad3840284928401aeb28601,0x1b4a101d3ac80d48304db8b8ee2a305c8f09417cd809211e3909805bc968407,0x1b9c8eeb3d5028ecdf2b3b53f81d68bad5ca5c7e2df029aa2f3d2df01d3ac80,0x19dc0a603f7b0844ae0c02d0af3808003a34102d2a181fddd05d2869afdd506,0x1e6c4c403b6d484019ab6860482f38402d9f2c413d28401c2828602c5f18405,0x1a301caeeb9e28b05b9b0941a95f09210bbb09849fdc605b9b68401b9b5c201,0x1d68bad038482f3d2df0193ef80b589298280d48b0193ea80b48303ffa68ee2,0x18456b0c02617fd80800908cc869afdd50599c8eeb3d501c690d683b501be8b,0x10689f68401f6b58404e8e48404e8e38402fb828402fb818402e3b0a604e8e0,0x1c2f3d2df098acaadcd8108ae8b8ee2a30689f09421e1e09204c5e0985acd86,0x1f3808003a34204b4869afdd507d5abb3acd503dbcbcce3dd17e8eeb3d502c2,0x18401e492c402e4b28601e491c404b3e08434ebc04ed0c02f0af3808003df0a,0x1078686840780ab8601bd8a8604a8e58405e4d48402e4b6c602a1b3c401e3f3,0x180a4c320cbdadcc101a0e8b9d2cb07c6e68ee2a30786809479c09207baed86,0x1a4d5fbbd05a4c2f3d2df0bfac7c0a5a102b28f80b5890bd38aadcd810de0aa,0x10286869afdd50b8a8bb3acd50297e8eeb3d5059f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c75 : check b75 d75 = true := by decide +kernel
end

section
private def b76 : Box := ⟨![45711360,18284544,18284544,0,45711360,0,0,101580800,130023424],![54853632,36569088,27426816,9142272,54853632,27426816,27426816,105644032,130785280]⟩
private def d76 : Tree := packed [0x104ccb18412d9b0a604cd90845ce0c02506c580800f06c580800e0d8a80800a,0x190920ad7e09804cd968404c584c41ec68602ad83c401f9c384648604a5e284,0x1e7c0cdd506b6c9f4e3d515d19da3b527c8ced3b54da8cef2db04d5d09419f8,0x18402dce28403acf3864da28604e1a1840980c0a605959084018be0c02c0693,0x125f0b9b28b059590941cd8f0920786909803fae6846495c4038da4c4038da3,0x1db03d0888dbd95048c888dbd8502dc8ae78cc503fdcae78c8501e9cb8ee2a3,0x1d783dd2fe5f1e3d502d5f0c483d502c087c0cdd502b4e3cef3db01d4adcef2,0x1e28404b5838655f2860791c40585b1840ec8b0a6059090840183e0c02b67e8,0x1e2b3059090941cbda092058af09803b4f68403b4f484088686028b838403ac,0x1e79da3f503b6c3cef3db04f9cae78d8506ccc88dbcd503f0eae78c85108b8e,0x1908401b8c0c02a01f3838eddd511e6aeb3d502f6929493d501dba7c0cdd513,0x18202f2e4c401b0a68601e1f38402b492840694a3860185928605c2918405c2,0x1b29b04e8b0b9b28b05c290941d94809206b4b09803e4b684029c95c201dab5,0x1d0b9b3d508ab87c0cdd503bbc6f9e3db44e480f48b0ca8c9818c8502e0d0b9,0x14ae1f2bdd5028ec48985d504b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c76 : check b76 d76 = true := by decide +kernel
end

section
private def b77 : Box := ⟨![36569088,0,18284544,9142272,36569088,0,0,101580800,130023424],![45711360,36569088,27426816,18284544,45711360,36569088,36569088,105644032,130785280]⟩
private def d77 : Tree := packed [0x1229cc019f6c05dd0c02302c5c0801e4104ae80800e08dc80800e08dc80800a,0x1d2a6c402c9a5c204d2a4c404d2a38404d2a2c404d2a1c410f0e0a604d2a084,0x106b9a4868dd507fdc78ed3d502af8eb4ac8104d2a09419e5909209c6f09804,0x1ac93c403ac92c401ece2c603ac91c403ac90c44dc6c04dc0c02608dc80800f,0x1d70ed8eeb4ac8106d8b0942595b0920290980598f6c40598f4c401ece6c603,0x1868dd527c78ed3d503d9c8ab83b506d8a4ab93ad06d8a4abb2db03d9c8aba2,0x18604def1c4119ed0a604def084078cc02bc6c057d0c02d0af380800b0da2c4,0x1d684619ac66bc5c4059fc4c40ec6c616e68604def38404def2c40ec2c616e2,0x1b56685b6a2df06c3cccddcc102b6ceb4ac81059fc0941d92e09204d3b6c430,0x1f390c02c01e48396edd506c3c6d1fd9506e8c6b5a3d52bacd693b556a6abb3,0x183842cf182c40583c2862cf181c401aa9680a62cf1808440dcc002fa86c006,0x1982aafa6c407c5a68408a1aac60cebe5c42dbfc4c404db84840583c6862cf1,0x1b506d3e8ab83b50a8784abb2df438aaccddcc133a68094029cfde0921b93e0,0x180800908dc80800f0cd7c4868dd5438aa7c0cd95409d878ed3d503ff8df2b3,0x1adf2c602f191c40abeb0a601bec0c401b2d08402dd8050b6c039c0c02b13cf,0x19092059f86c401e9858201d8b4c403c6d48401ee968603b0f38403b0f2c402,0x1f3b57fabbe93ad02e688aba2d701f5edf2b2d70bcd8eb4ac8105e9d09420ae,0x1d0c02e0fa1808003df4109f7a396edd505ade6b5a3d503c6e2cc83bd15cff6,0x104ded38404ded2c40ba28602ae91c402aff18411f9e0a604de80840cdd806c,0x1a2d704dee0941aaae0920980e0981aecc604deb6c46af58204ded4840ad686,0x103ba84868dd501d68a8d8d9501caa7c0ccd506f0c78ed3d5018aaba3ad68ab,0x113cf80800d18c08095d501caaad4ad8101d6888dbcc122ebf3dd5084bcc3d5,0x103df828418b2c603fbc1c40fb4e0a603fbc0841cc6c05080c02e0d8a80800f,0x197d0981cfd8632fcc605aad68401e595c40598a48418b68604fff3841cc2c4,0x1abbeb2d701f7f19da2d707a3eae78d8101c2e798d3a105aad0941c8dc09204,0x196edd572cc9da5d506e7e8afecd548d3ab94d505b0c6b5a3d542e5b69bbd20,0x1e38402bbb2c401deb2840499e1c40aa880a603c7a0842fd6c04da0c02d55e3,0x1d2e0941fafc0922fed8604e5868401aeea8603b6a5840499e48435f6860499,0x1bd9502ab879abd915fc9818d810ac0aae78cc17eeeb4ac8102ddcac7b3a905,0x1c0c7c3f502bca6b5a3d526b2ab83d502ec82cca2df01888ff792d70895a79a,0x1e7c2c404e7c18412ced0a604c5f08413f6c05090c02f0fa1808003cf4101d6,0x1c403c5a68408fa8601cbc5c403f58404f9e48401d987865cd68604f9e38404,0x1a2c9818cd102b6aae78cc10ae6bed3a104fac09419c2b09202fce09801b596,0x182ab92df59cf80a5a105e8a9818d9570cae78d850feae78d810fe9818cd504,0x1a1a0a604dfc08449d6c036e0c02908dc80800f5d85c7c4d706d6878ed3d50c,0x1019db48401c9f7865af68604dfc38404dfc28401c9f3865af28604dfc18411,0x1aeb4ac8104dfc0941aaf909203c296c4019db68470a5c201e0b58203c294c4,0x18405ecc038e6c03fa0c02706cbe4868dd50894c78ed3d50393e9818c9505aa,0x1c402ffc48401a0c78665968604ff938404ff928404ff91841293f0a603c2b0,0x1a1eccddcd11faccddc910592aeb4ac8104ff90941bdeb09204ff968401ffd4,0x101e584868dd50899a78ed3d505a4a5b3ed9502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c77 : check b77 d77 = true := by decide +kernel
end

section
private def b78 : Box := ⟨![45711360,0,18284544,9142272,36569088,0,0,101580800,130023424],![54853632,36569088,27426816,18284544,45711360,36569088,36569088,105644032,130785280]⟩
private def d78 : Tree := packed [0x1d08412e6c05cf0c02608dc80800f06c580800e08dc80800a0d8a808003df41,0x104e5a6c404ded4c404ded3845ef4c603d882c45ef2c602f991c43290c403cd,0x1ad03c3e4abb2db01cba8aba2d704bbd19da2a305b9f0941ea580921382a098,0x1fcc006f6c053c0c02d0af380800b09cfe5e3add50381c8c1b3d50581c5a3e3,0x18403b68604bcb38404bcb2c402f38625c2860497e18410d3e0a6049aa0841b,0x101c880c4a904c8e094199ef0920da5909804bfe68403bac6029095c204bcb4,0x103efabc58d0786a7e883d544a5a3e3ad18e4abb2df178581f2d71b8eabb2d7,0x1840ab8d0a603af908445a0c02b17fd8080039f4106abc4f4ddd5028ad5f5a5,0x18466aac601fee5c204aee4840193a6860481e38403f0f28401e5f286039ea1,0x182c0b48b019b8f80b48301d9b0f292a3059de09415b0809210cc8098059586,0x101a6aaeb9bad5983f8c3ad01ffe4abb2df01cc90abd2d701ddc680a4a90185,0x1a0841bfd807880c02d0af380800b08dc80800f07f5a4f4ddd506c3c7e883d5,0x1c4c4768604b8d38403d7a2c461b28448a28603d9b1c417f1840fb1b0a603f1,0x1ad7da6abd2d704d4e09419f3b0920de3f0980eacc604b086c401eaa58204b9,0x1c4d4f3d506c384f4ddd55788afecd504c587e883d501e3ced3bd018eeaa3e3,0x1a603cdc08422cd804cc0c02b17fd8080039f41578ac2ed8136c5b5c3dd01bf,0x1a68401ece58204c494842e9686049683840496828476d28603cdc1840ef8f0,0x18680a4a91bc2c0b48b20af80b48304e0a09418e6b0920efa90980afcc604b9,0x1ddd50688e7e883d55ca29083bd019189b2d3ad0186e8aba2d750edf2b2d72e,0x1c402faa1841298d0a604d2e08454d0c02d09e7c0800e0af380800b0791a4f4,0x1e180980580a68401f885c405b3f4842fb68604d4e38404caf2c42dc2861de1,0x102ad80f49cd34ee580a4d30fa9f48cd1058fabdadcc105b3f09415e4c09207,0x1b8d2aba58d06d687e883d541c18ed3bd7ce9b9c3b511c7e3e3ad7ce5b6a2df,0x1eeb0a604ddb08450e0c02d1988c08003d54101d2d0d685a5058fa8e6ed9501,0x104ddb68402f4a58404fc848403f4838404fc82c42892867891c40197d1840a,0x1d103fcc9a7d2cb059b8080ddad05f2a09412a1d0920dffd09833ed86638c86,0x1ebccc3b53da9ee83ad238ae78d85058fcae78d8104a888c7ccd505be9380d4,0x1c051d0c03017fd8080039f4105aaa7bbd3d551f2c793d501ecc2f3b3bd028f,0x164f68604bd838403b4d2c449f28464f28602c4e18412c780a604bd80840f9b,0x1dde0920d9dd09801fdc62dfcc602cc8604f1d684019fe5c405b9e48401f786,0x1f080b5a102f2a9818d9560f49cd304efe480e4d302eeabdadcc105b9e09410,0x129088ce7e883d569a29083bd0190ad84a3b50190a5b6a2df04ecd080b5a503,0x18604b2838404b2828402ebc38658c28604b2818411b1e0a604b280846c90c0,0x19418b2a09206a0f09804b286840198f5c24fe58203a684c4018c848401c7e7,0x1d480d1d5059ae5e3add504cbc8c1b3d5038fc9818c9502c7cae78c8504b280,0x101a4a4bcc3d501aa]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c78 : check b78 d78 = true := by decide +kernel
end

section
private def b79 : Box := ⟨![36569088,0,18284544,9142272,45711360,0,0,101580800,130023424],![45711360,36569088,27426816,18284544,54853632,36569088,27426816,105644032,130785280]⟩
private def d79 : Tree := packed [0x1a1c404828184128e90a604c9b0840496c050d0c02508dc80800e06c580800f,0x10bdbc09804c9b6c401bff4c40389c48404d78602f68603e6f38404c9b28447,0x10b08dc80800a05ff85e3add507b5a8c1b3d509accddc9104c9b09419b3e092,0x1928447f1c403fba18411f5e0a604c3908417ed8005f6c04f80c0260af38080,0x191d09209d4809804c3968402a6d58204c3948472d78648a68604c3938404c3,0x12c17fd808003b941068d84f4ddd507c6e7e883d501e5accddc9104c3909419,0x18601f6c68604f2a38404ed828410828604ed81841399b0a603abe08448f0c0,0x1a30583f094128dc0920687f09801928cc60580b6c47f85820582a48402edd7,0x1e7cab2d713edf2b2d703c9eccddd9103c5c2c094a90291cccddc9142f0f292,0x10fd6c04ee0c02702f6a4f4ddd503c9f1aaf4d5098fc7e883d52084ab93bd08,0x1c4847b87864dc68604c7c38404c7c28404c7c1841286d0a604c7c08403ad80,0x1b3ecd502fbc8ccd2d504c7c09419a9b09205c5a09804c7c68402a3e5c404c7,0x108dc80800a08dc80800e04c7c8c1b3d501f68ccddd9101c4aeb4ad8105f3e5,0x104bdd1c411dfe0a6029690c402a7c0842f8cc00cb6c05a90c0270af380800b,0x19801ccf6c402f0e68402a3f5c204bdd48401f78601968604bdd38404bdd284,0x103b9410685c4f4ddd507bdc7e883d503eccddc9104bdd09418f2e0920ccef0,0x184048ef28447b286048ef184118890a6048ef08420bcc04ad0c02b17fd8080,0x115dca0920ae1909804d6a6840281d5c204e594840198b78601a7b686048ef3,0x18ee290a2df5aa2c094a969af8094a102b0eccddc910196a680c48b04ece094,0x184138cc072c0c02c078fc4f4ddd506cdc7e883d540edf2b3b56be8ab83b501,0x1b997866ca68604cad38404cad2842f838615928604cad1841293c0a604cad0,0x1cddc9104cae09419bbe09207ecc09804cad68417e5c401e8e4c402e1f48401,0x101d2a5e3add50593c8c1b3d504f1c6a7bd955e89818cd501f5eccddcd11ecc,0x117fd80800d07efc0800a0d8a80800e0fdf8080034101ffe4bcc3d52cc0b3d5,0x101e0d7866cc68604fc838404dfd28404dfd18413d6f0a6049990844bd0c02d,0x1dccb04ffc09415a5d092059bd09804ffb684669bc62ebac67895c404ffc484,0x179c9f48d9503a8c9f48d9103d2e9818cd54bc1e79cd3029baae78cc111c080,0x103b5423184f4ddd501cce5c7c4d707dde7e883d50780aba3bd02a9ef80a5a1,0x1840580c18411f690a601ebb0c401adf0844780c02f0af3808003cf0af38080,0x19805add6840182eb864aea8605ace48403de878602cef68605ace3840580c2,0x1cddc9101af9287b2a957d08ee2a30194e080dccb05add0940ef8e09203a5f0,0x10482ea80a5a152e9f48d9101cdb0afb58931a9818cd502cca9818cd105f8cc,0x1840798e08457e0c02836a4f4ddd50495e2d694d70aa587e883d512e1f9e2df,0x18401afcb8644b5840798e48402fbd68605c393840783828401bba3860798e1,0x1d3d50188e8efd2d50eb1c1bec2ab0c93e080dccb0798e09405b7b09206d4c6,0x1f2e495850c85cff7a4a509b58ccddc9123c880e48b04eaeeb4ac810da986e1,0x104f1d38404f1d28404f1d1840883c0a603f2c0844980c02f0bb18080034125,0x19274cd8601fdbc860283c684039eab8604b5d58405eeb4840286978638b686,0x1c505dcad87b3a94aea80d2d503f2aa80d2d104b98080dcd305eeb094149cd0,0x180a5a103b5f280e58908e1abdadd8526879abcd508ebe79abcd102b0a9818c,0x101b5ecaaf3dd01bbe79da3d701f9f0abb3b501aeef]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c79 : check b79 d79 = true := by decide +kernel
end

section
private def b80 : Box := ⟨![45711360,0,18284544,9142272,45711360,0,0,101580800,130023424],![54853632,36569088,27426816,18284544,54853632,36569088,27426816,105644032,130785280]⟩
private def d80 : Tree := packed [0x16fe0c02a06c580800e06c580800f04ae80800a08dc80800a0d8a808003df41,0x110c2d098058ed6c4058ed4c4058ed38404b582c43cd2c603be91c404d280c4,0x1db79a8cef2d750cbf9e2d301f2e79da2a305b9d0d898ab05ced0941da3f092,0x1b3b9e58903aa8d8cd55885c7c4d304a3e9f4e3d503e4e5a3e3ad029b81f9e2,0x1e0840edd804ff0c02417fd80800d08b2c7c0cdd547cc9da5a510d08ef58d03,0x19804dec6840194f58204f0e484048be38403d2a28403d2a1840db2f0a6048b,0x1e3d501ca83ced3bd01a5cdf2b2d70282eb8ee2a304f0e0941b8ec0920eb7e0,0x1f1840e80c0a6048dd0844bc0c02c0af3808003b54107e3c6d1fdd504a7e99a,0x1e68401d2d5820595b48454a78601bce686048dd38403b0f2840187e28603b0,0x1e3d2848b028b868ee2a30595b09417a7e0920bd5c09818ccc603be96c401be,0x1028fc3ced3bd01ded0d682d74de280b4a9018bea8094a101a8cccddc9101aa,0x1b0840ebcc050b0c02417fd80800d06c580800e07c3c6d1fdd5068cc99ae3d5,0x19804f7b6840195a5c204ecf4840494b38403c8928403c891840ca0d0a60494,0x1e3d501b1919da3b501c68290a2df02d78b8ee2a304f7b0941bb3d0920ecfa0,0x18403bcc04fb0c02e0af3808003cf0af3808003b54207f0a6d1fdd504a9a99a,0x1d48401a7e686048593840380b2842ba28603dba1c421d1840ceec0a603cfb0,0x1e68ee2a305acf09415fe909210acf09805acf684259ac643d5c25b94c404ac,0x1b556c1f9e2df01f9a5a482db01a0ca80a5a101b3f0afb5893186d6a4a902b9,0x1d0c02a17fd80800d04d1e6d1fdd502e4e2d694d7078fc99ae3d50285d0d683,0x18df7861ae68604f4f3840191a2c403e3d28404ddb18415aa80a604a1b08458,0x1eea9f48cd10f8f80a4c704f4f0941aa9909204f4d6840288f5c404f4d48401,0x1a3e3ad2d8f80a5a501fde9f48d952d89f48d9104c3cbdadd851e80f49cd706,0x1b0844ef0c02e0af3808003cf0af3808003b54260a3e3ed05d7a99ae3d501aa,0x18404fae48402ace7860188b68604fae38404c8c28404c8c184138380a603d3,0x18ee2a304fea09415eb80920691809863d6c404839684338b860cea86019e95,0x1a103f3c9f48d9501a7f0afb5891ec9f48cd504d9c9f48cd16fc8b9b3a95ce6,0x1c580800e3fc6d1fdd5028ea2d694d70780c99ae3d547a1f9e2df0185aa80a5,0x1b2c404a8a28424b1c404a8a18413ffa0a604ccd0845dc0c02306c580800f06,0x1d09419c6909209f2e09803b8f6c40193e68403b8f4c40193e48404ccd38424,0x1a604dfb0840adcc051a0c02917fd80800d05d9c7c0cdd50787e9f4e3d504cc,0x141f5c401e4c404ddd48464878604dfb38403eba28464838603eba18413fef0,0x1ac80b4a10191ac80d48325eb8ee2a304dfb09415a9909209fbc09804dfb684,0x1808003b54201e8c1b9cddd06d2e99ae3d504cf888dbd9501c88ae78cd50191,0x1867cf286058b818417a090a6058b808405fcc04eb0c02f0af3808003cf0af3,0x101e8e5c203d1d4c401b9b48402e2f78601eea686058b8384058b828401e793,0x1d2848b70e080dda5058b80940ae8f092029a8098028bd6c402ffb6841ebac6,0x1eae78cd501d08280b4a902f6ca8094a102ddcae78c9502e88ccddc9104d3c3,0x104beb08463c0c02b06c580800f09e7c0800e05b8c6d1fdd508af899ae3d570,0x18401a485c404d2c48416d68604beb38404bdc28416d28604bdc18413b8e0a6,0x18d9505aa888dbcd5048b8ee2a304d2c09419e6e09206fbf09803fea6c44096,0x1dcc1598ddaac812a88c2e3dd11e5e3b3d506a1a9f4e3d528ab8ed3b5698ae7,0x1d293860184f28604efb1841388b0a6058690844ea0c02d23cbb5ed816989ef,0x1f0980586968401a6c5840586948401d297860184f6860586938404efb28401,0x107d4e8ccd3d543a6b993ad43a6b9b2db66cb8ee2a30590f0940dcce09207e9,0x1950590a88dbcd502b8adabb4a901e68c80b4a102e28dabac8b01c3ac80d483,0x1a0840dcd8054d0c0250cbcc0800d1988c08003d5421bef80a5a10590a88dbd,0x1ff85840494a4840494a38420f2c403f3b28420f1c403f3b184128aa0a60494,0x1a6e0fcd504fcc9d3d2d50494a094178d909209bd90980494a68401aec5c401,0x1aeb28402a5c38604aeb18412fbe0a604aeb08464b0c02701cdc9c7e3d50593,0x106dbb09804aeb6841e85c27cd582029c84c40292b48402a5c78604aeb38404,0x14ae5dba3d505b0a7c0cdd503fb89f4e3d504cb89818c9504aeb094189e9092,0x1019c81cdcdd5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c80 : check b80 d80 = true := by decide +kernel
end

section
private def b81 : Box := ⟨![36569088,0,18284544,18284544,36569088,0,0,101580800,130023424],![45711360,36569088,27426816,27426816,45711360,36569088,36569088,105644032,130785280]⟩
private def d81 : Tree := packed [0x1f0a604e1b084258d801cb6c05a80c02604ae80800f08dc80800f08dc80800a,0x1820282a4c402df948404e1b38402d8b2c40289828402d8b1c40289818411a7,0x10897e78ed3d503f8aeb4ac8104e1b0941ab9b09206e2e09804e1b6c402d1d5,0x1c603d981c40db890a603d980c43396c055c0c02708dc80800e06cea4868dd5,0x18105c190941ecda0920586d6c40586d4c40a968604fcc38404fcc28401add2,0x18ed3d542adf2bbad0298e8ab83ad01d988aba2d70182adf2b2d709dbceb4ac,0x1c4018490842af6c05190c02b0d8a80800e08e2c4868dd51ac0c7cbed06a9c7,0x1c401f5e5c40583948420868604e3938404e3928403d2f1c40da1e0a602cee0,0x107d38ccddd8107d3879abcd10599f0941cf3909201d4909801cddcc604b9e6,0x1f4c78ed3d52a80aba3bd168caaf3b502a0ccaaf3ad6ce8aba2d7618df2b2d7,0x17bb1c4039d91840f9ee0a60498c08410fd802496c04ba0c02c53e4868dd505,0x1941ee9d092619c8604d5968402deb5840498c4840498c3847bb2c4039d9284,0x18109dee5b3ecd54ec5b3ecd164ceb4ac8501aac8ccd2d533a8ccd2d105c6a0,0x180800f01f3a0c7c3f501faa8aba3dd01e2a0c7c3d779adf2b2d70b8ccccddd,0x18602cdd1c4018fb1840dc6d0a603dd80843cb6c03fb0c02a08dc80800e0d8a,0x1059ba6c40284c5c202cdd4c402cdd4840194c6860486e3840486e28401bea2,0x1b553c8ab83ad01fda0abc2df7facab92d709e3eeb4ac8105c4d0941ee0d092,0x1c0842da6c04790c02908e9e4868dd506a8a78ed3d501b68df2b3b57388ab83,0x18403f1a48403f1a38401b1c2c402bfe28401cce1c402a4c1840da0e0a603ea,0x19abcd52b8eb4ac813dafc7b3a905d780941fc6f09269dd8605ad968403e0b5,0x103c9a0c7c3f517c0c7c3d703be80c7e2df03ccab92d70d81cae78d810bae87,0x101c3b1c40382918410c2c0a604c5c0840ddcc019a6c052f0c02c08dc80800e,0x105fda09804dde68402c7e5c404d1b48414d68604c9938401d782c402f29284,0x102d6c5b3ed9103d4eeb4acc56f88ccd39502a5e8ccd39104dde0941aa5c092,0x14df0c02f04aca78ed3d517edf2bbad18e4abb2df17f0abd2d703f1a5b3ed95,0x10198b78605a1c38401c882c403d9c28403d7a1840d9db0a604f5f08422f6c0,0x1afa4b0d2d305a1c0941be5b09204e9a68431fb865bda8602e2f58405a1c484,0x1810393a5e4d3d501ea85e4d3d101cae2fcd3ad01a5cac7b3ad2fcac7b3a902,0x1a5b3ed911d8f80b58d0290e79abcd527a79abcd106f48ae78cc501fdaeb4ac,0x18404fea28404fea1841290f0a604fea0844fd6c030e0c0240eca80a5a508c1,0x11bd9e09202bf96c402bf968401b0e5c201b0e58202bf94c402bf948404fea3,0x106f6c4868dd508c9a78ed3d507d68eb4ac8104fea094]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c81 : check b81 d81 = true := by decide +kernel
end

section
private def b82 : Box := ⟨![45711360,0,18284544,18284544,36569088,0,0,101580800,130023424],![54853632,36569088,27426816,27426816,45711360,36569088,36569088,105644032,130785280]⟩
private def d82 : Tree := packed [0x1b0840986c053d0c02706c580800e08dc80800f08dc80800a0d8a808003df41,0x1d0c48404d0c384148486019fc2c4039d92843692860486c18410d4a0a6049a,0x1ad03c8aba2d73bcdf2b2d704d1a09419dff0920cbcd09816dcc604ba86c404,0x1e490840edd807090c02e17fd80800906a885e3add506faa8c1b3d56ca8ced3,0x1c47285c279c58204a9848404adf38404adf28429d28603e491840efdb0a603,0x1a3ad018cc8aba2d777aae78c9104e7a0941ad9f0920d8bc098038cc604aab6,0x1dd1da5a383d505e8c4f4ddd541e29083ed04fda7e883d5388d84a3b551ed84,0x1f3808003df0af3808003a3426ea1858dd577aad3dd8177a9958cc172e4aac3,0x1c403b8f2843be286029ed18410a9e0a604e2e0841aed800f9bc057e0c02d0a,0x1940ed4b09211fca09801bac6c403fa968405a6c48421f6860584d38401cbe2,0x1ccd692d703ecd0af94d101b38a80acc30186a6d69c9301e5b2cbc2a905b7f0,0x1800e01d8e4f4ddd505cca1b9cdad0996e7e883d543e1f9c3bd6d86abd2d736,0x104e2c28403d7818412e4c0a6049a808412bcc051e0c02a17fd80800906c580,0x1d0920d91c09807f6c404e2a68407fac601c1c5c204ea94840fc68604e2c384,0x18df2bbad01f3a1e79cd31d8ae78cd124b080a4a1358eb4ac8104ea909414f5,0x1844ee0c02b0af3808003a341049de4f4ddd50290b1ab958d08b9a7e883d516,0x1c2059494842fc68604dcf38404cbe2840182e28602ad81840e9db0a6049ae0,0x18ee2a701b3b08ee2a3059dd09413cca09210c49098059dd68409cac60183a5,0x18d08f187e883d558919dabad57e4abb2df03aee0f49cd30f87a3b4a901ae90,0x1f1841489e0a6049680844de0c02d03d0c4f4ddd5018fb2d5d5a5029fd3abb5,0x1b6d0984ddd860590f68402e0c5840588f48455d7860588f3840588f2840388,0x1d0e7f2d3d50496ca80d395108d87d2d704808080ddad0592a09411bb809207,0x18d8101ddf280c4d502b9d280c4d11eaf80acc733cbdadcc503d1ebdadcc104,0x112f7c0a604e3f0847590c02c0dccab93dd05aaa3e3dd03ace79abd911deae7,0x1c201fc84c402e7f48466a78604e3f38404e3f28402e2e3867dc28604e3f184,0x1eaceb4acc103dae79abc9502d4aae78c8504e3f0941ac7c09204e3f6847885,0x1e3add504bec8c1b3d518c79abd9568cae78d8501b6ceb4ad814ce79abcd501,0x13ca3cd9dc5029ce4bcc3d504a0a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c82 : check b82 d82 = true := by decide +kernel
end

section
private def b83 : Box := ⟨![36569088,0,18284544,18284544,45711360,0,0,101580800,130023424],![54853632,36569088,27426816,27426816,54853632,36569088,36569088,105644032,130785280]⟩
private def d83 : Tree := packed [0x156d0c02606c580800f08dc80800e08dc80800a15e68080090d8a808003cf41,0x18604c8e38404c8e2843ae1c4048df184128bd0a6029ce0c402abf0840af6c0,0x1e78c9104c8e09419b0b0920aceb09804c8e6c43ae4c4048df48433f7861c86,0x1f0841efcc01696c052e0c0270af380800b05fe85e3add507b4a8c1b3d567ea,0x1f5c204e4f4840183e78647968604e4f38404e4f28404e4f18412fbb0a604e4,0x1e78c910481ceb4ac8104e4f0941acd809202b5e09803daf6c4018a868402b7,0x1a6038390844a80c02d17fd808003b94106bac4f4ddd507ff87e883d50287ca,0x18205c684840489e78602b1968605c6838405c6828417b28605c681840efce0,0x1a90fb3a798ab05c680940e9fa09204e0d0980391d6c402b4a68417bac65be5,0x1f080c58971a2c094a90184af8094a10893cae78c9104c680c48b03e0b287b2,0x1dd8067c0c02b06c580800f01f384f4ddd50585e1b9ccd70ad0a7e883d50585,0x1019297864ef68604d6938404d692840aa28604cbf1841298b0a604cbf08410,0x1d502a4aae78c9104d6909419faf09207a2909804cbf6c40194c58204d69484,0x1a4d693d504d0adf3d5048685e3add506afe8c1b3d514d0abb3ad0291e79abc,0x1e8c28404a99184139ce0a604edb0845180c02f1be0c1cdd50186cbd08d817f,0x19803fbf6c471b68402aff58404f5848401aea78646d68604f5838404e48604,0x1d3a102ca8a80d2d501b4aa80d2d103e5e080dcd304f5809410e1c09209aec0,0x102e6f280e589438bdadd8547ebdadd81028ec79abcd504f1a7f2d3d50fc6be,0x1a604b8b0846cc0c02a198caaf3dd01868f80a5a502dcc88dbd951ad280e58d,0x18204b8b48402e0d78658868604b8b38404b8b28401bdd38604b8b18411caf0,0x18cd103e4e79abc9504b8b09418d5d09206e2c09801a7b6c4039186840185d5,0x186e4c6c3d5039285e3add5059c88c1b3d573a79abd9569aae78d9101dccae7,0x1c02606c580800e06c580800f08dc80800a0d8a808003df4101c7c09aedd501,0x104cab384248604ca928412a28604b8818413a6b0a60191e0c403a6b0845cb0,0x1ad1888cef2d70cd19da2d704d2909419e4b0920aaaa09804cab6c404ccf484,0x1a6038e9084018ac0c02c05f9c7c0cdd506dd89f4e3d505f19dabad23e8ced3,0x196c46485c403fbe48403aad7864dc6860594c38404e0d28402dd8184098ce0,0x103fdeae78c9120d0b992a901e9eb8ee2a30594c0941cd5d0920784a098038e,0x1d502b1c3ced3ed01d5cdced3ad02d7aae78d9103c9e88dbcd5048f888dbcd1,0x1a602a690840183e0c02b688987c3dd3ac696d3d502cef0c893d502bea7c0cd,0x1968403c1948404a5c7865586860594f3840582d28429a2860397f1840dedb0,0x104f7cae78cd103d3eae78c9152cb8ee2a70594f0941cd7d09205b1e09803c1,0x1a3d502bbb0aae3d502c7e7c0cdd503a7c3ced3ed57c79da3d706c9e88dbd95,0x18605d1c18413aee0a605d1c0845190c028019481cdcdd50588ab83dd0ec5db,0x105d1c0940ced909205d1c68405d1c48402df878605d1c38405d1c28402df83,0x1d502bf8480d4a903a9ac80b4a106de879abc950493c480f48b02c992b498ab,0x106b089f4e3d537879abdd504bbeeb4adc1039be79abd95039be79abc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c83 : check b83 d83 = true := by decide +kernel
end

section
private def b84 : Box := ⟨![36569088,0,18284544,27426816,36569088,0,0,101580800,130023424],![54853632,36569088,27426816,36569088,54853632,36569088,36569088,105644032,130785280]⟩
private def d84 : Tree := packed [0x12b15e680800915e680800d0af380800b08dc80800e08dc80800f08dc80800a,0x1e3840493e28401f3c2c65ae1c402ce91840c88f0a603a8f0c44a86c041d0c0,0x1c0941f87a092059ca6c401d3f5c22ce58202ce94c402ce94840188c6860493,0x189afb68bad0199acaaf3ad02aaa6abd2d701bcecd692d70aeceeb4ac8105cb,0x1b0a604a380840686c051a0c02509a58396edd505f3c6b5a3d544ccd693b502,0x1d0920ae6809804ce96c404da948404da938404da928435c38604a4c18412d0,0x1b9c5ad6b908ed4d5088a87e883d5058880c4a901b8ceb4ac8104da909417d9,0x19dd28418e28602dec1840ae880a602d19084018da0c02a05b5c4f4ddd56b84,0x103a6a09818ecc602d196c40cb5c202c8c5820489c484058de786059dd38405,0x102d5edced3ad18e1e79ca90a9bc9818c9102c0eeb4ac81059dd0941cc3f092,0x117fd8080039f4201ede289e5d50381afe9e3d508cdc6d1fdd502a8c6f9c3ed,0x18604bbb18410f6b0a604bbb0840696c053c0c02614dac0800d17fd808003b9,0x1c09418f7c0920da3909804bdf6c404bdf48401b68604bcc38404b9828402c2,0x1bd8dd507c7e7bbd3d503b1f68bad01ed84a3ad0387dcc2d7028c9da2d704be,0x18605b6f38405b6f2841ac286059cc18409e0a0a603a1a0844aa0c02b069484,0x105b7f09411baa09208acd0980591b6c4019db5c205b6f484039de78601baa6,0x1b3d709f3c8c1b3d504cbc3e094a906bbc9818c913593a7b2ad05d0d3a7b2a9,0x10e0fa180800c02cae5e3add54fcc9085d503bad3b2d4d512e290a3d70aa3f2,0x18404e7a28401d9c1c40696e0a601d9c0c40185e0c0270af380800e0d8a8080,0x1a0941ada90920fffa09801b5e6c423e6843bd5c4029fb58404e7a48402de83,0x10181c986a3ad059aadced3ad06faa5b3ecd1148eb4ac8104aba8ccd2d104e7,0x1b9a0c411fd8021c6c04c90c02917fd808003d54165e084add503b2ed8693d5,0x10586a5840586a484048a938439a48604cd828462f1c4028fa1840ac280a603,0x1f2d2d5018eb08ee2d304bce7f2d2d10586a0941c86d092068eb09803b9a684,0x18003d54104a8aeece3ad01e28eb4ad8502f5aeb4ad810798c4c0ecd502f2a7,0x1c38405a3c28403f3c1840e81d0a6049ca0c419ad802ae6c053a0c02f15e680,0x198d2d105aab0941dcad0920f96c4048d968403fc85840584b48445878605a3,0x1d501a4a798d3d504a1c798d2d513e1c8d2d331c5c7d2d318eb8ee2d302bfe7,0x192ab83ad7aa3cdedd1018a89818d9563aeb4ad8507b0eeb4ad8106e783cdec,0x1d0c40387e0840f9d8008c6c00ea4c04cb0c02501c396edad3e82aaf3ed02ae,0x1c40387e684048aa584048aa48403ad9384048aa284048aa1840eeb90a60182,0x18a80800f05b684c0ecd506f8a7f2d2d5048aa09416d5c0920bd680980182d6,0x1c2c48404c2c38404c2c28404c2c18410b7e0a604c2c08419a6c04e90c0240d,0x1c8ccd39501f888ccd39104c2c094198e8092049bf09804c2c6c404c2c58404,0x1c880800b15e6808003cb4202eea5b3ed9502fca5b3ed9103e6eeb4acc505c3,0x10584e28401abf1c403aac1841180a0a604d6c08407ecc027f6c054d0c02b0d,0x1941bfe809203a5f6c401ddf68403c8a58404d6c48411f7860796860584e384,0x1e9818cd507d88eb4acc502f78798d3d103c58798d39502acc798d3910584e0,0x1e1840efbc0a604baa0846ef0c0295cc0b6a2ef6b83cded95068983cded9123,0x1a8a0920db5b098048ee684048ee48470c78604baa38401c8c28470c386048e,0x1b3ed9501d4a5b3ecd504c4a8ccd3d5019e88ccd3951de8ccd2d504c7a09419,0x102ada08095d551a4b0d3d55b80f1fbd331eab68bed3f86f9c3ed0492c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c84 : check b84 d84 = true := by decide +kernel
end

section
private def b85 : Box := ⟨![36569088,0,27426816,0,36569088,0,0,101580800,130023424],![45711360,9142272,36569088,18284544,45711360,18284544,36569088,105644032,130785280]⟩
private def d85 : Tree := packed [0x1a6c603e8e38402ff92c401d3d2c601ced1c402ce80c451a0c02d08dc80800f,0x192d7068de09413a980921af1e09803b1e6c4019ec68402c585c404d0a4c472,0x1c1b3d501cf8caaf3b5068ce4ab93ad01c4e8ab83a904ca80abc2db04d6ccab,0x185a52ea99ebd952eb1ab95892ea99ebcd504f986d684d32eb1aaf4c9018488,0x1c2a0a601f380846f80c02b13cf80800913cf80800d068dc5e3add504f98bd6,0x132f5820490f4c42b848402c8f6c601f3838401f382c402c8f2c601f381c407,0x1b682f704bbc2cca2df058c80941ca6a092158cb09879c6c403c2b6846aa5c2,0x182a4d883d507f584868dd501b4e78ed3d502faecf683b502978bbe93b556a0,0x1f28602e1b1846cb0a6039280843da0c02c0fa1808003a34101a6a0a49dd502,0x19805b5f68401c7f5c202f5b4c402e8d484028ff68603a6838402f5b2c402a3,0x1c4a902c9d1e3e4a102f8e2c0b48b05efd1b582a30688f09411af8092178ae0,0x1ffcee2a3b502c18aaba3b557caeb9bad04bb82cca2df0d9293c2d702f8e4b9,0x1c04380c02e0fa1808003cf0fa1808003b5420ab5a4868dd504eca78ed3d501,0x1e3968603c9a38402d8c2846ae28602e2e1c46ea18405d0f0a602fa808407fc,0x1f1b582a305daf0941786f09214c5909805a6868403cac62cb5c205a9848401,0x101cceaaba3b501c8c2ab92df01f186abd2db02e08a80a5a147adaba58904b6,0x105c6e4f4ddd5038fc7cff4d717eafbdcd506c887e883d501f2eee2a3b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c85 : check b85 d85 = true := by decide +kernel
end

section
private def b86 : Box := ⟨![36569088,0,27426816,0,36569088,18284544,0,101580800,130023424],![45711360,9142272,36569088,9142272,45711360,36569088,36569088,105644032,130785280]⟩
private def d86 : Tree := packed [0x1c2c44dd3c602efa2c601dff1c401dff0c47ab0c02f13cf80800908dc80800f,0x1b98098478cc603fb96c475a5c401fce4c402aca48401d0b6c602dbc38402db,0x180b683b705b78785b3ad03bfe0abc2db04b6ccab92d705dbe0941fe1b09213,0x18101bcc4d2acd57e86f6ecc1508096a3dd08fd84f4ddd501ed82cc83bd01ae,0x1808003df0fa1808003a3427e87eabd95019ba98abd8521aadead8158cddaac,0x194f6c603e8b38402eff2c402c892c62491c402b590c40cabc04af0c02d0fa1,0x18b069dc09410dee0921cc3809879ecc616c40483b684028be5c404fda48401,0x1abb3b501d68986cbad05fae6abb3ad04eaa0abc2db039ceaabc2d724c2c0b4,0x190c4f4ddd506b38dab95a53c89ab94d905f784e2a4d302b2a7e883d5038ad0,0x1bc90c406bc804cf0c02d0d8a80800f0d8a80800e029780800c0fa180800b05,0x102d1d5842eb4c404abc48401ee86c602f7c3c458e2c401a9b2c601fdb1c403,0x1db02d2eeabb2d72e8f8094c906b3c0940ded80921e83b09804e5c6845fe5c4,0x184d90781cabdc4d302a787e883d503c4eeab93b505ef82aaf3ad06f8a4abb2,0x19691c4049690845a90c02b03dda4f4ddd507e8e7cff5a52e8a8d8d9567adab,0x10acdb098048d9684698b864caa860683b58404a5e4840386b3c4048d92c404,0x18d9521aae78cc504d0cdab94c30989aae78cc12080dca30694b09415ae9092,0x185b6a2df398ab6a2db03c5c8aba2db04adcaabc2cb04d0c6d685a107d8c981,0x1d2c403d5e1c402a490c401b1d08455f0c02c04df8eab93b503ecc2aaf3ad10,0x1c1e0920deb90987cec8603d5e684039b8605abf58404a9b48402deb38405b1,0x18d8104c3e9818cd502f3e9818cd104f7a6d684c307abc5c7d2cb0694a09414,0x1ab93bd0583f2ab83b503b7e7f69bad04f78dab95a103f8cae78d9103b8eae7,0x1c402c0d0c451e0c02b0d8a80800e0d8a80800f2396edb522c2aaf3f501c5a4,0x19804cf868404fbf58404cf848401e5b6c603b5f38403f492c41c82c601dba1,0x1a2cb04afa9f48d9104afa9f48cd104afadab94c306b1f09412c0a09214e9e0,0x1e883d5038baeab93b50692e4ab93ad04fbc4abb2db02bceeabb2d701d5c8ab,0x1e781c403d1f0845ab0c02d01f884f4ddd5068faabdc5a501e081b9ccd77487,0x101b28d8629fc8604d8e684069bc58403f0a48406868603b3c384058bc2c404,0x1d3058bc6d684c304f7cac7b3a904d6c5c7d2cb06a7909414efc0920be2d098,0x1ab95a103dfc9f48d9501ac89f48d91059aaae78d8107c1e88dbcd50183ab94,0x1f0845480c02e55c5b69bbd01e1c4ab93bd49a8ab83ad04db8eabb2d7058ccd,0x1ca86059db58403ee94847ab7860194968604adf38404e6e2c40596f1c402e0,0x15e86bed2d301f1aac7d2cb0697c09412e2b092108980980494868426fb865d,0x1f48cd501d6a9f48cd128af8094c90591cdab94c307dca5c7b3a960a887d2db,0x1a2ab93d70281a4abb2df02f7d2aba2d705ce86d685a106e0e88dbd9505ce89,0x101edc08401fc804890c02d0d8a80800f13cf808003b913cf8080039f4201f4,0x10fc5c402c1858404f5b48401b8b68603bd838402fbd2c404b481c40a9490a6,0x1c0b58902f78ae78d810286e887b3a905f2e0941393e0921282e09804f1c684,0x1f8a2cc83bd78c0b683b702f0e2cca2db01feeff792d703ecebb7b5a101d6cc,0x18bc04ab0c02e01c9c4868dd504f3849684d703c7a99ebcd504fb878ed3d501,0x103dde58403dde4843ec68603ead3840389a28403e7e1c402adc0c424ac800f,0x1a340a887d2cb05eba09404e1c0921ca3a0981aed8604bca68405ab865eda86,0x1dc95a1018287c0b58966acc094c909bbabb7b4c305cae387b3a901f0e0d293,0x1049b878ed3d502fcc0b682f703ff82cca2df01bd8785d2db09cac5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c86 : check b86 d86 = true := by decide +kernel
end

section
private def b87 : Box := ⟨![36569088,0,27426816,9142272,36569088,18284544,0,101580800,130023424],![45711360,9142272,36569088,18284544,45711360,36569088,36569088,105644032,130785280]⟩
private def d87 : Tree := packed [0x1c40ad1c0a602d7e0840cbd806b90c02b0fa180800b13cf80800d08dc80800f,0x1c40385c201d9f58204b1d48401d9f68602d7e38402d7e2c401d9f28602d7e1,0x1f2ab83b5028a89a282d701a9cbf4d2d704efa0941b86b0921384f09804b1d6,0x1d53d80c5c3dd018ca4caa3d50797c4868dd503a6c78ed3d5038ce4ab93bd26,0x1b3a28604f2f1840ec080a6039490843f80c03013cf8080039f410190e092dd,0x111a5c279e58205b1948403f8978602d0d6860589a38404f2f28401fec38601,0x1e3f2a379c080dca305b190940bddb09205d9b0980190dcc604cda6c45ee684,0x14fe2cc83bd45acf682d705bb82c094a903f3cccddc91018ae2c0b48b039391,0x10fa1808003b54103b3a4868dd503fd8afbdd9503fd93a1e4d509c5878ed3d5,0x186059193840588928441b38633f2860588918412b1d0a602eba08445a0c02e,0x1ce909204ca809827dcc6059bc6c44795c209d582059eb48403cfb78602aee6,0x1e2a2d7059bc2c094a9069c8ccddc91279287b2a9018bd1b582a3059eb0940e,0x101f6c4f4ddd50182ebeafd9504dc93ab94d509e7e7e883d51ac4ab93bd18ce,0x1862e8ac3842e8ac2842e8ac18465cdb0a624b7f08409cfe0c02d0d8a80800f,0x138d4e09402bae590922ab4c68407b385c426de95842e8ac48409a7a7862986,0x1954dc789818d9103e68ae78d811b98c9818cd156918ae78cc528edaac7b3a9,0x1ac810699f088b3d502f48aadf2d704e6c0abc2df19e790abd2d71b98c9818d,0x18403aec0a604eaa0847bc04df0c02d04e4899ebd810eedc2d1d3dd04cdadda,0x105d9e58405d9e48403bbf78601a1c68605d9e38402d0c2c40389a28402c8c1,0x1b3a9078185e4d2d305d9e0940facf09206ea909804ada6840384bb8634fa86,0x1aa80b5890bb3c9818cd518c9818cd103ed8dab94c306a2c5c7b3ad03b7e5c7,0x10588c6d685a104dbe79abd9101cf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c87 : check b87 d87 = true := by decide +kernel
end

section
private def b88 : Box := ⟨![36569088,0,27426816,18284544,36569088,0,0,101580800,130023424],![45711360,9142272,36569088,36569088,45711360,36569088,36569088,105644032,130785280]⟩
private def d88 : Tree := packed [0x10283f1c4078ff0a60283f0c479a0c02e08dc80800e08dc80800f0d8a80800c,0x1f6c430a5c2029384c40298b4844fd78607d68604cff38404cff28402a282c6,0x1ee8cab92d701d0efb682d702ceaae78c9105c0d0941ecae0920e96b09804a5,0x18bc3d50991a5e3add507e99ebd954980aba3ed058aa8ab83ad40e1d5fadb02,0x1a6018890c02913cf80800901af89a79d8501b6eac0acc101d9c5a3d3d52eb0,0x18203d6a48405b6a78601f3c68604d9d38404d9d2840fa28602f8b1840e89f0,0x10aeccae78c9104d9d0941a8ed09202cda0980facc603c786c424a5c2038ee5,0x1d502f9cfc5c3d502a6d480d1d505fac4f4ddd502f6a7e883d502a5d1f69bad,0x1f090a604cab084119d805080c02d0fa1808003df0fa1808003a34201e4bcc3,0x112c58205c4948402ad978601a2d68605c4938405c492840ca28602b3e1840d,0x18ae78c9118d2a3c2ad0496d2a3c2a905ced0940bf880920c8b809805ced6c4,0x1d71ccee2a2d70180aae78d91068891e3e4d1068884b9c4ad6f84b9c4a903da,0x18475d0c02a0fa180800b08dc80800e018cc4f4ddd50ab5c7e883d528eaabc2,0x104c9b4840381878601c6868604c9b38404c9b28404bfb18411e780a60193d0,0x1bd9506828ae78c9104c9b09419b4a092048ad09804aec6c410f684028fd5c2,0x101f384f183d50df0fc83d503ffa4f4ddd505d387e883d51488ab83ad5f879a,0x1ea90843690c02c13cf808003b913cf8080039f4201df8185ddd55f8bb3fcc1,0x1c4840792978603e7968606bc838405f2a28403cba28602d3b184058b80a602,0x1e3f2a3058ac080dca306c7c0940495b092019196c405a4a68403dbc5c206c7,0x18ac7cbad05e7c2c094a90ea4aae78c9105e7c2c0b48b0796d1e3f2a7039ab1,0x1c2d08446e0c02f09d5c4868dd50196c4e983dd09da878ed3d508acf683b51c,0x186958404a0948402e0878608e6860591c3840591c2840295b18404cab0a604,0x1bacfc7d2d3048a8080dcd305dc809412bfb09210d4c098048996840d8b8604,0x101c9a798d3d504beaac7b3ad01da8ac7b3a90195a0c7d2db039ac4b0d2d301,0x195a105a6879abd956ccf80b58d02abaf80b58904dda79abcd501c8c79abcd1,0x18404f4a28401c4a1840b9e90a60eebc001b5e0c02701e2e0aba3ed02b28dab,0x101fc909802eb96c402b2e5c201d8858202eb948406fda7860189868604f4a3,0x1fb85e3add50492a4ab93ed0dfac9818c9101d0ceb4ac8104f4a0941ba2c092,0x105edc1debdd50483909193d503]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c88 : check b88 d88 = true := by decide +kernel
end

section
private def b89 : Box := ⟨![36569088,9142272,27426816,0,36569088,0,0,101580800,130023424],![45711360,18284544,36569088,9142272,45711360,36569088,36569088,105644032,130785280]⟩
private def d89 : Tree := packed [0x1e3c403aec2c42da2c603bda1c4048da08458c0c02d08dc80800e08dc80800f,0x1a0941692b09219c99098038df6c401a4c68401f085c40484f4c42dc48402f9,0x10584ecaaf3b503e080aba3ad0385c4abb2db4aacab92d7059588aba2cb05fd,0x123a99ebd9523b1ab958923a99ebcd503dfebd684d323b1aaf4c979c8c1b3d5,0x1a602ba908460e0c02d13cf80800d13cf80800907a185e3add503dfe6d685a5,0x10195e58204b2b484029ba68602979384029792c401f8b28602ba918408d1d0,0x1ecf682d74080dca30583b0941bf5a09214a8f0980299a6c40299a6842395c2,0x1d502ffc78ed3d503d0e2cc83bd65e0b683b762c5eb8adb029a8bbeb2d701b9,0x1b0c02a0fa1808003b54101b9c084fdd52b809c93dd67a4bde3d507adc4868d,0x1a9e484029d9686038cd38402db828401f2c2860385c18434f0a603b7a0843c,0x1e4b9e48b05fff1b582a3068790941283c0921795d09805e2968401c0a58205,0x1ba8aeb8adb02e9caabc2d70187eee2a2d702bae2c094a902baf1c094a10394,0x1a1808003df0fa1808003a3420aba84868dd504d4e78ed3d504baa2cc83bd01,0x1ddf2840381838602c9828604d5e18412bfd0a605898084069d804790c02e0f,0x105bdf094109e909205f1809826ccc605b9868405bdf4844ea68602e2f38404,0x1b3ad608ee2a2d702f08dab84c9039aaa80a4c306828ccddc85019bd1b582a3,0x103b782a89db501d8c7cff5b57acafbdd9509fcc7e883d526c2aaf3bd10c6ab,0x102d7e0840cbcc06b90c02b0fa180800b13cf80800908dc80800e7fa4f4ddd5,0x103858204b1d4c401d9f68602d7e38402d7e2c401d9f28602d7e1c40ad1c0a6,0x1038ce4abb2df26f2aba2d704efa0941b86b0921384f09804b1d68401d9f5c2,0x1dd018ca4caa3d50797c4868dd503a6c78ed3d501a9cbf4d3b5028a89a1e3b5,0x1f1840ec080a60589a0843f80c03013cf808003b9410190e092ddd53d80c5e3,0x1a4c45ee48401fec78601b3a6860394938404f2f28403f8938602d0d28604f2,0x180dca305b190940bddb09205d9b09805b196840190dac679e5c211a58204cd,0x14fe2cca2df018ae2c094a905bb82c0b48b03f3cccddc85039391e3f2a379c0,0x1a34103b3a4868dd503fd93a2859503fd8afbdcd509c5878ed3d545acf683b5,0x1928403cfb38602aee2860588918412b1d0a60591908445a0c02e0fa1808003,0x18098059eb68427dac609d5c2479582059bc4c441b78633f68602eba3840588,0x1c2c0b48b069c8ccddc85018bd1b582a3279287d28b059eb0940ece909204ca,0x1d504dc93abb5950182ebeafcd509e7e7e883d518cee2a3b51ac4abb2df059b,0x18616a2862defd184699cb0a62defd08409caa0c02c0d8a80800e01f6c4f4dd,0x12defd6840ad785c422c7d58407ab94c4239cc48424e0f3842defd28408e9e3,0x1aae78d91669cc9818cc50aeaeae78cc126cdeac7d2cb38c3e09402ba86b092,0x106f0909f93d561c9e9e3b5059ea0aba3bd19fe90abb3b51cbea9818d9554c9,0x1c40389a18403aec0a605d9e0847c804df0c02d03f6cddaac810fda82c2f3dd,0x105d9e68405d9e58404ada48404eaa38402c8c28403bbf38601a1c28602d0c1,0x106a2c5c7d2db03b7e5c7d2cb05d9e0940facf09206ea90980384bd8634fc86,0x18d9518c9818d8501cfaa8094c904dbe79abcc50588c6d684c3078185e4d3a5,0x103ed8dab95a10bb3c981]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c89 : check b89 d89 = true := by decide +kernel
end

section
private def b90 : Box := ⟨![36569088,9142272,27426816,9142272,36569088,0,0,101580800,130023424],![45711360,18284544,36569088,18284544,45711360,36569088,36569088,105644032,130785280]⟩
private def d90 : Tree := packed [0x18402b6a1c402b4f1841391f0a604eb90846ed0c02d08dc80800f08dc80800e,0x106db809804ebd6c45ae5c23b858204eaf4c433c404eae38402b5f2c402b5a2,0x1b3d5018aebabad0184abb2db018cab92d701d9cae78c9504ebd0941af2a092,0x1811ba580ccd501d9ca9f9cc114a58bf3d52ffdb3d504d685e3add5079888c1,0x18601e5e286049ff18410ea80a6049ff0846ff0c0280fa180800b01f4ea9f9d,0x101adb5c201888582049ff4c403a9b78601e5e686049ff384049ff28403a9b3,0x1f4ddd505b387e883d506d2eae78c95049ff09417cdd09203bab098049ff684,0x180c02d13cf808003b913cf8080039f4201b4a08095d501fea4bcc3d504c584,0x1d68605e6a38405a2c28406b6b38603c2d28605a2c18404a7a0a605e6a08430,0x180dca305f5f09405ece68403ae95c207c5823be4c405b1848406b6b78603c2,0x182cca2df05f682c094a90ceceae78c9505f682c0b48b09c2d1e3f2a30597a0,0x180800e08d9a4868dd54584e9a3dd4ca4e983dd08ecc78ed3d50d8cf683b50d,0x18413b890a604f1b0c402f08401ebc072f0c02b04ae80800f08dc80800f0d8a,0x1c47bc5c263b4c40490f48411e68604f4a38404f4a2c401b2c610b28604f4a1,0x1d507ce88c1b3d502b8eae78c9504f4a0941ba2b09204d8c09814dcc604f4a6,0x180841496c04fb0c02511c1c5bdd502a3ebfd8d8102b8e8c4bcc1048085e3ad,0x1c404e3848401b6d78604e3838404e3828401b6d38604e3818412f3d0a604e3,0x1eccddd8106fb879abcd501ecaa80d2d504e380941ac2a09204e3868402e8e5,0x1e18408b3a0a60583d08423b6c04980c02f03f4c8c1b3d502eda9818d950583,0x19204bda68403dd858404bda48402e6d7860583d38405cbe28402e6d38605cb,0x1b0d2d740efc7d2d741c5e4d2d303bcaac7d2cb3e8080dca305cbe09417bed0,0x1ac8103ddc798d3d51da4b0d3b540efc7b3b503bcaac7b3a941c5e4d3a51da4,0x1800d410285edab95a107cce79abd9507cce79abcd50285edab94c305c2ceb4,0x192c403e892842091c403e89184108c90a60488908421dd8052d0c0240dc880,0x188909416c9f0920ad18098048896842095c403e89584048894840488938420,0x1059fa5b3ecd506dba8ccd2d504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c90 : check b90 d90 = true := by decide +kernel
end

section
private def b91 : Box := ⟨![36569088,9142272,27426816,18284544,36569088,0,0,101580800,130023424],![45711360,18284544,36569088,36569088,45711360,36569088,36569088,105644032,130785280]⟩
private def d91 : Tree := packed [0x19ce384049ce28403c3a38601cb9286049ce18410ddf0a6049ce08471f0c029,0x1f0e09802aae6c401f2868401b7d5c26cf582049ce48403c3a78601cb968604,0x1c5cfb3d502c585e3add505d788c1b3d50786c9818c95049ce09417bcc09203,0x102fea1bdfdd501e8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c91 : check b91 d91 = true := by decide +kernel
end

section
private def b92 : Box := ⟨![36569088,18284544,27426816,0,36569088,0,0,101580800,130023424],![45711360,36569088,36569088,36569088,45711360,36569088,36569088,105644032,130785280]⟩
private def d92 : Tree := packed [0x1c08474b0c02e08dc80800e08dc80800f04ae80800c0d8a80800a08dc80800c,0x1c58204afd4c4019d86c602f6d3c402f6d2c41db38604c1c184088090a604c1,0x1c8aba2db01d98ae78c8505b5d0941e8d90920ea6c0980289e6c402a5868427,0x1d522899ebcd525c0abc3db018688c1b3d502f28caaf3b501e880aba3ad04d8,0x18eed910188eaa3cd81019eaaa3ccc101b8a585d3d5139283a3d508c3c5e3ad,0x10491f38601d9828604cbb184108490a604cbb0847da0c02813cf80800d37c9,0x104cbb09419bfa09203dfe09804c7868402b3e582048694c428b38404869284,0x1ec83d50595c4f4ddd50490c7e883d50bafebb2db7fa785d2db08a3eae78c85,0x1e0a605dcc08442e0c02a0fa1808003b54101fde0cfadd501e2c4db93d56fb0,0x1a58205dcc4844ef686039183840391828403b3b38602f2828605dcc18410c2,0x18501a3d3a798bb02a9b3a798ab05dcc0940d9ad09201f4c09805dcc68401a4,0x1e883d547af8094c903acadab94c303f3c2c094b902e4f1c094a10adaaae78c,0x1cd90a604ddc0840189f0c02913cf80800d08dc80800e03b3a4f4ddd50acea7,0x103a1c5c21fd58203b7d4c411a68802b2d38405d2c38601f1c28604ddc1840d,0x102cbf1f6a2db0ba58ae78c8504ddc0941aa4a09202c7b09803c8f68411aac6,0x1b54202c9c0a68dd50dc4ce83d50395f0aee3d505f8a4f4ddd502afa7e883d5,0x18605c491840df090a605c49084119cc05080c02d0fa1808003cf0fa1808003,0x1809805c4968412c5c205ced4c40ca68604cab38402b3e28402ad938601a2d2,0x184b9e48b03da8ae78c8518d2a3e29b0496d2a3e28b05ced0940bf880920c8b,0x183d51ccee2a3b528eaaba3b5068891e485850180aae78cc5068884b9e49b6f,0x1838608e2860591c18404cab0a60591c08446e0c02f018cc4f4ddd50ab5c7e8,0x1b09210d4c0980d8d8604a09684048695840489948404c2d3840295b28402e0,0x1a501bacfc7b3a504beaac7d2db01da8ac7d2cb048a8080dda505dc809412bf,0x1bcd502abaf8094c902b28dab94c301c9a798d3d50195a0c7b3ad039ac4b0d3,0x171f0c02901e2e0abc3db04dda79abd9501c8c79abd856ccf8094d905a6879a,0x1cb9686049cd384049cd28403c3938601cb9286049cd18410dda0a6049cd084,0x1bbe09203f0e098049cd6846cf5c201b7d58202aae4c401f2848403c3978601,0x19dd501bfc4dea3d50391e5e3add505fbc8c1b3d50786a9818c95049cd09417,0x1f1e3860184c28604e6d1840aeb80a604e6d08410cc8001b2a0c02702b5c0d6,0x1d0941ad6e09204f7f09802dea68401d685c202adc58202dea4c401b5e28406,0x103f690c0a3d504e385e3add50490e4abb3db0de3c9818c850daeb4ac8104e6,0x1e386018e928604cca1841299f0a604cca0843f86c03580c02704eaa0dbedd5,0x19419c4a09204cca68404cca484038ae786018e968604cca38404cca284038a,0x1c8c1b3d5048be79abd95048be79abcd50289c79abc9502ccceb4ac8104cca0,0x10289a5e3add5078f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c92 : check b92 d92 = true := by decide +kernel
end

section
private def b93 : Box := ⟨![36569088,0,18284544,36569088,36569088,0,0,101580800,130023424],![54853632,36569088,36569088,73138176,54853632,36569088,36569088,105644032,130785280]⟩
private def d93 : Tree := packed [0x1f6c030f0c02115e680800915e680800d0d8a80800b15e680800c1a9480800c,0x18096c40281b5c261b5820580948405809384058092841297f0a6049ef0844f,0x18003df4106f984868dd508ccc78ed3d507d98eb4ac81058090941be4b09205,0x191928403ecf1840fa090a601f5c084089bc0018290c02806c580800e0d8a80,0x1e3d09802b9f6c401b3968402f8e5c201f1d4c401fba48464d7860491938404,0x185e3add501bd8cab8bed03e588c1b3d501c9a79abc9104cbc09419bfe0920e,0x1e4c05090c0240bb180800d0bb18080034201fbc0d4fdd5029dcd9f93d505cd,0x10483848402db938404838284048381840ff7d0a603faa084089d8002abc019,0x1d506ec87f2d2d50483809416ad90920bc1a09801d5f6c402ad968404838584,0x1c28602bfb184049cf0a60196f08401c1c0c02a0d8a808003cf4105acc4c0ec,0x1d0920196f6c401e6d58202bfb48406eca7867dd68605a9c38405a9c28401a8,0x1950deda79abc9103baaeb4ac810182c094d2ab01eb85e4d2a905a9c0941c8a,0x19eb5d516e1ddcdc702859085a3d5039bf2ada9d705d4aaa3e3ed07a8879abc,0x1929184149fe0a60280f0843af0c02915e6808003b915e68080039f420394c2,0x11780f092058eb684058eb48402f093dc4ec7867fa686058eb384058eb28404,0x1e58094ad03f1879abc910193ceb4ac8579eeb4ac8101bac080dcd7058eb094,0x1a785e3add507f5e8c1b3d504c6e79abd9101d1e79abcd101baceb4acc101f8,0x18407d6b0a6028e90840c94c001a9d0c0240d8a808002ab0d8a808002914202,0x10585c0941c82909206c99098028e96c4028e94840585c38403ec9284028e91,0x1ed049cadc1c3d502c9cdced3ed08c7c5b3ec9105b28eb4ac8103c788ccd291,0x1c01ce4c056b0c0270dc880800d08dc808002ab08dc808002914303a5a7d5b3,0x1980580a6c40580a48404a1b38404a1b2840580a184129880a60580a0841dc6,0x1b4ac8106878798d3d537c798d2d102a3e798d2910580a0941be4d0920485b0,0x103f9aeb4adc50390c3cded95608eb4ad8503dcc3cdecd1018aae]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c93 : check b93 d93 = true := by decide +kernel
end

section
private def b94 : Box := ⟨![36569088,36569088,18284544,0,36569088,0,0,101580800,130023424],![54853632,73138176,36569088,73138176,54853632,36569088,36569088,105644032,130785280]⟩
private def d94 : Tree := packed [0x1e680800d15e68080090d8a80800b15e680800a1a9480800a11b88080029541,0x18094c401dee38405809284058091841297f0a6058090844ff6c030f0c02215,0x1ccc78ed3d507d98eb4ac81058090941be4b0920580968461b5c20281b58205,0x10492e08408cc80018290c02806c580800f0d8a808003cf4106f984868dd508,0x102f5d58202bae4c401b5948401f8c38403f0828460d3860492e1840fac90a6,0x1f1c8c1b3d501c1a79abc8504cae09419bc80920edab09801faa6c401f5d684,0x10bb18080074201f580d2bdd50297ecffc3d505cce5e3add501b5ecaafbdb03,0x184048381840ff7d0a602db9084089cc002ac8019e5805090c0240bb180800b,0x116ad90920bc1a098048386840483858401d5f4c402ad94840483838403eda2,0x1acb08401b5e0c0290d8a808003df4105acc4c0ed9506ec87f2d39504838094,0x1d6c4c47ac68601d6c38402d0f28405ed83860181928605acb18401d190a605,0x1ac8102faa094d2ab01be85e4d28b05acb0941cb9a09202d0f6840184d5c201,0x1bbe5d505a1efd5b3d505b6eaa483db05a8a79abc950faec79abc8503f0eeb4,0x1e0a6058eb0843af0c02815e6808003b915e68080039f423281f4cdf101d7a0,0x18eb684058eb4840280f3840492928402f091dc4ec3867fa286058eb184149f,0x193ceb4ac917c879abc8502b4aeb4ac8101bac080dcb5058eb0941780f09205,0x102a785e3add507f5e8c1b3d504c6e79abd8504c6e79abcc501f8e580b49b01,0x1a184089bf0a605f2a0841ab6c0018bc0c02a0d8a808002890d8a8080029542,0x1a0941fd0c09202e8a68401c184c446f48401a7a6860287e38402e8a28405f2,0x1c2c5b3ec950198ceb4ac9108b6ceb4ac81018e8798d28b04b3a8ccd28505f2,0x1d53493cad5d104e8cce2e3d506948dcef3db02fe85b3ed9502fe85b3ecd503,0x1c6c01ce58056b0c02508dc808002890dc880800b08dc80800295433480acad,0x1b0980580a6840580a4c40580a3840580a28404a1b184129880a604a1b0841d,0x1b4acc101d78eb4ac8106b3a798d3d502af8798d3950580a0941be4d0920485,0x103cd83cdedd503a083cded95048cee]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c94 : check b94 d94 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨23,2,true,36569088⟩,⟨26,5,true,36569088⟩] hb (by decide +kernel)
  rcases box_cases_on 4 36569088 hN with hL | hR
  ·
    rcases box_cases_on 5 18284544 hL with hL | hR
    ·
      rcases box_cases_on 4 18284544 hL with hL | hR
      ·
        exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
      ·
        have hN := bounds_sound hv [⟨25,6,true,54853632⟩] hR (by decide +kernel)
        rcases box_cases_on 2 18284544 hN with hL | hR
        ·
          have hN := bounds_sound hv [⟨13,0,false,46727168⟩,⟨9,3,true,54853632⟩] hL (by decide +kernel)
          rcases box_cases_on 1 36569088 hN with hL | hR
          ·
            rcases box_cases_on 0 59932672 hL with hL | hR
            ·
              exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
            ·
              have hN := bounds_sound hv [⟨23,2,true,13205504⟩,⟨26,5,true,13205504⟩,⟨9,3,true,49774592⟩] hR (by decide +kernel)
              rcases box_cases_on 3 24887296 hN with hL | hR
              ·
                exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
              ·
                exact check_sound hv b3 _ (rebox hR (by decide +kernel)) c3
          ·
            exact check_sound hv b4 _ (rebox hR (by decide +kernel)) c4
        ·
          have hN := bounds_sound hv [⟨23,0,true,54853632⟩] hR (by decide +kernel)
          rcases box_cases_on 1 36569088 hN with hL | hR
          ·
            rcases box_cases_on 3 36569088 hL with hL | hR
            ·
              rcases box_cases_on 1 18284544 hL with hL | hR
              ·
                rcases box_cases_on 6 27426816 hL with hL | hR
                ·
                  exact check_sound hv b5 _ (rebox hL (by decide +kernel)) c5
                ·
                  rcases box_cases_on 4 27426816 hR with hL | hR
                  ·
                    exact check_sound hv b6 _ (rebox hL (by decide +kernel)) c6
                  ·
                    exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
              ·
                rcases box_cases_on 6 27426816 hR with hL | hR
                ·
                  exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
                ·
                  exact check_sound hv b9 _ (rebox hR (by decide +kernel)) c9
            ·
              exact check_sound hv b10 _ (rebox hR (by decide +kernel)) c10
          ·
            exact check_sound hv b11 _ (rebox hR (by decide +kernel)) c11
    ·
      have hN := bounds_sound hv [⟨26,0,true,54853632⟩,⟨9,3,true,54853632⟩,⟨11,4,false,18284544⟩,⟨13,2,false,10158080⟩,⟨8,6,true,54853632⟩] hR (by decide +kernel)
      rcases box_cases_on 1 36569088 hN with hL | hR
      ·
        rcases box_cases_on 2 23363584 hL with hL | hR
        ·
          have hN := bounds_sound hv [⟨13,0,false,41648128⟩,⟨9,3,true,41648128⟩,⟨13,4,false,23363584⟩,⟨26,5,true,31490048⟩,⟨25,6,true,49774592⟩] hL (by decide +kernel)
          rcases box_cases_on 1 18284544 hN with hL | hR
          ·
            exact check_sound hv b12 _ (rebox hL (by decide +kernel)) c12
          ·
            exact check_sound hv b13 _ (rebox hR (by decide +kernel)) c13
        ·
          have hN := bounds_sound hv [⟨23,0,true,49774592⟩,⟨8,6,true,49774592⟩] hR (by decide +kernel)
          rcases box_cases_on 1 18284544 hN with hL | hR
          ·
            rcases box_cases_on 3 27426816 hL with hL | hR
            ·
              rcases box_cases_on 3 13713408 hL with hL | hR
              ·
                exact check_sound hv b14 _ (rebox hL (by decide +kernel)) c14
              ·
                exact check_sound hv b15 _ (rebox hR (by decide +kernel)) c15
            ·
              exact check_sound hv b16 _ (rebox hR (by decide +kernel)) c16
          ·
            exact check_sound hv b17 _ (rebox hR (by decide +kernel)) c17
      ·
        exact check_sound hv b18 _ (rebox hR (by decide +kernel)) c18
  ·
    have hN := bounds_sound hv [⟨25,6,true,36569088⟩] hR (by decide +kernel)
    rcases box_cases_on 2 18284544 hN with hL | hR
    ·
      rcases box_cases_on 1 36569088 hL with hL | hR
      ·
        rcases box_cases_on 1 18284544 hL with hL | hR
        ·
          rcases box_cases_on 5 18284544 hL with hL | hR
          ·
            rcases box_cases_on 6 18284544 hL with hL | hR
            ·
              rcases box_cases_on 3 36569088 hL with hL | hR
              ·
                rcases box_cases_on 2 9142272 hL with hL | hR
                ·
                  rcases box_cases_on 1 9142272 hL with hL | hR
                  ·
                    rcases box_cases_on 3 18284544 hL with hL | hR
                    ·
                      exact check_sound hv b19 _ (rebox hL (by decide +kernel)) c19
                    ·
                      rcases box_cases_on 5 9142272 hR with hL | hR
                      ·
                        rcases box_cases_on 0 54853632 hL with hL | hR
                        ·
                          exact check_sound hv b20 _ (rebox hL (by decide +kernel)) c20
                        ·
                          exact check_sound hv b21 _ (rebox hR (by decide +kernel)) c21
                      ·
                        exact check_sound hv b22 _ (rebox hR (by decide +kernel)) c22
                  ·
                    rcases box_cases_on 5 9142272 hR with hL | hR
                    ·
                      rcases box_cases_on 6 9142272 hL with hL | hR
                      ·
                        rcases box_cases_on 0 54853632 hL with hL | hR
                        ·
                          exact check_sound hv b23 _ (rebox hL (by decide +kernel)) c23
                        ·
                          rcases box_cases_on 3 18284544 hR with hL | hR
                          ·
                            exact check_sound hv b24 _ (rebox hL (by decide +kernel)) c24
                          ·
                            exact check_sound hv b25 _ (rebox hR (by decide +kernel)) c25
                      ·
                        exact check_sound hv b26 _ (rebox hR (by decide +kernel)) c26
                    ·
                      have hN := bounds_sound hv [⟨26,0,true,63995904⟩] hR (by decide +kernel)
                      rcases box_cases_on 6 9142272 hN with hL | hR
                      ·
                        exact check_sound hv b27 _ (rebox hL (by decide +kernel)) c27
                      ·
                        exact check_sound hv b28 _ (rebox hR (by decide +kernel)) c28
                ·
                  have hN := bounds_sound hv [⟨23,0,true,63995904⟩,⟨24,4,true,63995904⟩] hR (by decide +kernel)
                  rcases box_cases_on 1 9142272 hN with hL | hR
                  ·
                    rcases box_cases_on 3 18284544 hL with hL | hR
                    ·
                      exact check_sound hv b29 _ (rebox hL (by decide +kernel)) c29
                    ·
                      exact check_sound hv b30 _ (rebox hR (by decide +kernel)) c30
                  ·
                    rcases box_cases_on 3 18284544 hR with hL | hR
                    ·
                      exact check_sound hv b31 _ (rebox hL (by decide +kernel)) c31
                    ·
                      exact check_sound hv b32 _ (rebox hR (by decide +kernel)) c32
              ·
                rcases box_cases_on 5 9142272 hR with hL | hR
                ·
                  rcases box_cases_on 6 9142272 hL with hL | hR
                  ·
                    rcases box_cases_on 3 54853632 hL with hL | hR
                    ·
                      rcases box_cases_on 2 9142272 hL with hL | hR
                      ·
                        rcases box_cases_on 3 45711360 hL with hL | hR
                        ·
                          exact check_sound hv b33 _ (rebox hL (by decide +kernel)) c33
                        ·
                          exact check_sound hv b34 _ (rebox hR (by decide +kernel)) c34
                      ·
                        exact check_sound hv b35 _ (rebox hR (by decide +kernel)) c35
                    ·
                      exact check_sound hv b36 _ (rebox hR (by decide +kernel)) c36
                  ·
                    exact check_sound hv b37 _ (rebox hR (by decide +kernel)) c37
                ·
                  exact check_sound hv b38 _ (rebox hR (by decide +kernel)) c38
            ·
              have hN := bounds_sound hv [⟨25,4,true,54853632⟩] hR (by decide +kernel)
              rcases box_cases_on 3 36569088 hN with hL | hR
              ·
                rcases box_cases_on 4 45711360 hL with hL | hR
                ·
                  have hN := bounds_sound hv [⟨13,0,false,37584896⟩] hL (by decide +kernel)
                  rcases box_cases_on 5 9142272 hN with hL | hR
                  ·
                    exact check_sound hv b39 _ (rebox hL (by decide +kernel)) c39
                  ·
                    exact check_sound hv b40 _ (rebox hR (by decide +kernel)) c40
                ·
                  have hN := bounds_sound hv [⟨25,6,true,27426816⟩] hR (by decide +kernel)
                  rcases box_cases_on 5 9142272 hN with hL | hR
                  ·
                    exact check_sound hv b41 _ (rebox hL (by decide +kernel)) c41
                  ·
                    exact check_sound hv b42 _ (rebox hR (by decide +kernel)) c42
              ·
                exact check_sound hv b43 _ (rebox hR (by decide +kernel)) c43
          ·
            have hN := bounds_sound hv [⟨26,0,true,54853632⟩,⟨16,3,true,54853632⟩] hR (by decide +kernel)
            rcases box_cases_on 3 27426816 hN with hL | hR
            ·
              rcases box_cases_on 0 45711360 hL with hL | hR
              ·
                have hN := bounds_sound hv [⟨13,4,false,37584896⟩,⟨25,6,true,35553280⟩] hL (by decide +kernel)
                rcases box_cases_on 1 9142272 hN with hL | hR
                ·
                  exact check_sound hv b44 _ (rebox hL (by decide +kernel)) c44
                ·
                  exact check_sound hv b45 _ (rebox hR (by decide +kernel)) c45
              ·
                have hN := bounds_sound hv [⟨26,5,true,27426816⟩] hR (by decide +kernel)
                rcases box_cases_on 1 9142272 hN with hL | hR
                ·
                  rcases box_cases_on 4 54853632 hL with hL | hR
                  ·
                    exact check_sound hv b46 _ (rebox hL (by decide +kernel)) c46
                  ·
                    exact check_sound hv b47 _ (rebox hR (by decide +kernel)) c47
                ·
                  exact check_sound hv b48 _ (rebox hR (by decide +kernel)) c48
            ·
              exact check_sound hv b49 _ (rebox hR (by decide +kernel)) c49
        ·
          have hN := bounds_sound hv [⟨15,3,true,54853632⟩] hR (by decide +kernel)
          rcases box_cases_on 3 27426816 hN with hL | hR
          ·
            rcases box_cases_on 2 9142272 hL with hL | hR
            ·
              rcases box_cases_on 1 27426816 hL with hL | hR
              ·
                rcases box_cases_on 0 54853632 hL with hL | hR
                ·
                  exact check_sound hv b50 _ (rebox hL (by decide +kernel)) c50
                ·
                  exact check_sound hv b51 _ (rebox hR (by decide +kernel)) c51
              ·
                rcases box_cases_on 0 54853632 hR with hL | hR
                ·
                  exact check_sound hv b52 _ (rebox hL (by decide +kernel)) c52
                ·
                  exact check_sound hv b53 _ (rebox hR (by decide +kernel)) c53
            ·
              have hN := bounds_sound hv [⟨23,0,true,63995904⟩,⟨24,4,true,63995904⟩] hR (by decide +kernel)
              rcases box_cases_on 1 27426816 hN with hL | hR
              ·
                rcases box_cases_on 0 50282496 hL with hL | hR
                ·
                  rcases box_cases_on 4 50282496 hL with hL | hR
                  ·
                    exact check_sound hv b54 _ (rebox hL (by decide +kernel)) c54
                  ·
                    exact check_sound hv b55 _ (rebox hR (by decide +kernel)) c55
                ·
                  exact check_sound hv b56 _ (rebox hR (by decide +kernel)) c56
              ·
                rcases box_cases_on 0 50282496 hR with hL | hR
                ·
                  exact check_sound hv b57 _ (rebox hL (by decide +kernel)) c57
                ·
                  exact check_sound hv b58 _ (rebox hR (by decide +kernel)) c58
          ·
            rcases box_cases_on 1 27426816 hR with hL | hR
            ·
              rcases box_cases_on 2 9142272 hL with hL | hR
              ·
                exact check_sound hv b59 _ (rebox hL (by decide +kernel)) c59
              ·
                exact check_sound hv b60 _ (rebox hR (by decide +kernel)) c60
            ·
              exact check_sound hv b61 _ (rebox hR (by decide +kernel)) c61
      ·
        have hN := bounds_sound hv [⟨15,3,true,36569088⟩] hR (by decide +kernel)
        rcases box_cases_on 1 54853632 hN with hL | hR
        ·
          rcases box_cases_on 1 45711360 hL with hL | hR
          ·
            rcases box_cases_on 2 9142272 hL with hL | hR
            ·
              rcases box_cases_on 6 18284544 hL with hL | hR
              ·
                rcases box_cases_on 5 18284544 hL with hL | hR
                ·
                  rcases box_cases_on 3 18284544 hL with hL | hR
                  ·
                    rcases box_cases_on 5 9142272 hL with hL | hR
                    ·
                      rcases box_cases_on 6 9142272 hL with hL | hR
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
              ·
                exact check_sound hv b67 _ (rebox hR (by decide +kernel)) c67
            ·
              exact check_sound hv b68 _ (rebox hR (by decide +kernel)) c68
          ·
            exact check_sound hv b69 _ (rebox hR (by decide +kernel)) c69
        ·
          exact check_sound hv b70 _ (rebox hR (by decide +kernel)) c70
    ·
      have hN := bounds_sound hv [⟨23,0,true,54853632⟩,⟨24,4,true,54853632⟩] hR (by decide +kernel)
      rcases box_cases_on 1 36569088 hN with hL | hR
      ·
        rcases box_cases_on 3 36569088 hL with hL | hR
        ·
          rcases box_cases_on 2 27426816 hL with hL | hR
          ·
            rcases box_cases_on 3 18284544 hL with hL | hR
            ·
              rcases box_cases_on 3 9142272 hL with hL | hR
              ·
                rcases box_cases_on 4 45711360 hL with hL | hR
                ·
                  rcases box_cases_on 0 45711360 hL with hL | hR
                  ·
                    rcases box_cases_on 6 18284544 hL with hL | hR
                    ·
                      exact check_sound hv b71 _ (rebox hL (by decide +kernel)) c71
                    ·
                      exact check_sound hv b72 _ (rebox hR (by decide +kernel)) c72
                  ·
                    exact check_sound hv b73 _ (rebox hR (by decide +kernel)) c73
                ·
                  have hN := bounds_sound hv [⟨25,6,true,27426816⟩] hR (by decide +kernel)
                  rcases box_cases_on 0 45711360 hN with hL | hR
                  ·
                    exact check_sound hv b74 _ (rebox hL (by decide +kernel)) c74
                  ·
                    have hN := bounds_sound hv [⟨26,5,true,27426816⟩] hR (by decide +kernel)
                    rcases box_cases_on 1 18284544 hN with hL | hR
                    ·
                      exact check_sound hv b75 _ (rebox hL (by decide +kernel)) c75
                    ·
                      exact check_sound hv b76 _ (rebox hR (by decide +kernel)) c76
              ·
                rcases box_cases_on 4 45711360 hR with hL | hR
                ·
                  rcases box_cases_on 0 45711360 hL with hL | hR
                  ·
                    exact check_sound hv b77 _ (rebox hL (by decide +kernel)) c77
                  ·
                    exact check_sound hv b78 _ (rebox hR (by decide +kernel)) c78
                ·
                  have hN := bounds_sound hv [⟨25,6,true,27426816⟩] hR (by decide +kernel)
                  rcases box_cases_on 0 45711360 hN with hL | hR
                  ·
                    exact check_sound hv b79 _ (rebox hL (by decide +kernel)) c79
                  ·
                    exact check_sound hv b80 _ (rebox hR (by decide +kernel)) c80
            ·
              rcases box_cases_on 3 27426816 hR with hL | hR
              ·
                rcases box_cases_on 4 45711360 hL with hL | hR
                ·
                  rcases box_cases_on 0 45711360 hL with hL | hR
                  ·
                    exact check_sound hv b81 _ (rebox hL (by decide +kernel)) c81
                  ·
                    exact check_sound hv b82 _ (rebox hR (by decide +kernel)) c82
                ·
                  exact check_sound hv b83 _ (rebox hR (by decide +kernel)) c83
              ·
                exact check_sound hv b84 _ (rebox hR (by decide +kernel)) c84
          ·
            have hN := bounds_sound hv [⟨23,0,true,45711360⟩,⟨24,4,true,45711360⟩] hR (by decide +kernel)
            rcases box_cases_on 1 18284544 hN with hL | hR
            ·
              rcases box_cases_on 1 9142272 hL with hL | hR
              ·
                rcases box_cases_on 3 18284544 hL with hL | hR
                ·
                  rcases box_cases_on 5 18284544 hL with hL | hR
                  ·
                    exact check_sound hv b85 _ (rebox hL (by decide +kernel)) c85
                  ·
                    rcases box_cases_on 3 9142272 hR with hL | hR
                    ·
                      exact check_sound hv b86 _ (rebox hL (by decide +kernel)) c86
                    ·
                      exact check_sound hv b87 _ (rebox hR (by decide +kernel)) c87
                ·
                  exact check_sound hv b88 _ (rebox hR (by decide +kernel)) c88
              ·
                rcases box_cases_on 3 18284544 hR with hL | hR
                ·
                  rcases box_cases_on 3 9142272 hL with hL | hR
                  ·
                    exact check_sound hv b89 _ (rebox hL (by decide +kernel)) c89
                  ·
                    exact check_sound hv b90 _ (rebox hR (by decide +kernel)) c90
                ·
                  exact check_sound hv b91 _ (rebox hR (by decide +kernel)) c91
            ·
              exact check_sound hv b92 _ (rebox hR (by decide +kernel)) c92
        ·
          exact check_sound hv b93 _ (rebox hR (by decide +kernel)) c93
      ·
        exact check_sound hv b94 _ (rebox hR (by decide +kernel)) c94

end CycleMassBox

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  CycleMassBox.fromMass CycleMassBox.closeModel