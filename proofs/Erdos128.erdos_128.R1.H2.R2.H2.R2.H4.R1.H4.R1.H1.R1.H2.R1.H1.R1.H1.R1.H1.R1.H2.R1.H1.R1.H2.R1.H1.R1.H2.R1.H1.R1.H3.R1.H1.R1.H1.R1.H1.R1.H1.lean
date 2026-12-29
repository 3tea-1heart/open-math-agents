import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Adapted the rational certificate checker by @bigdegenenergy from PR #396623.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4404d864c65911bfd272b733014a32e7f69da60/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Changed the initial intervals and model membership proof. The subdivisions,
-- selected inequalities and Farkas multipliers below are new for this branch.

/-! Cover the input region by axis splits and derived bounds. At each of the
230 leaves a nonnegative combination of linear inequalities contradicts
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

private def initial : Box := ⟨![0,0,0,0,0,0,0,101580800,130023424],![36569088,73138176,36569088,73138176,73138176,73138176,73138176,105644032,130785280]⟩


set_option maxHeartbeats 1500000 in
private lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initial v → False) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi s0Hi s2Hi hsum ak kb cover top sp qb rLo rHi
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
    rw [show (initial.l 2:ℚ)/denom = 0 by decide +kernel, show (initial.u 2:ℚ)/denom = 9/100 by decide +kernel]
    exact ⟨(sp 2).le,s2Hi⟩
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
private def b0 : Box := ⟨![0,0,0,0,28442624,0,0,101580800,130023424],![18284544,73138176,36569088,73138176,73138176,73138176,18284544,105644032,130785280]⟩
private def d0 : Tree := packed [0x11e84808003b90ccc808003b516a4808001f204ec808001ee1a94808001b74a,0x1131e84808001d11b90808001f209d8808001ee15a8808001b705e8808001ea,0x11c80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c0 : check b0 d0 = true := by decide +kernel
end

section
private def b1 : Box := ⟨![18284544,0,0,0,46727168,0,0,101580800,130023424],![36569088,54853632,18284544,36569088,59932672,54853632,18284544,105644032,130785280]⟩
private def d1 : Tree := packed [0x1800a0d8a80800a08dc80800c17de808003df02b6808001ee0b92808001ea43,0x182c6049ac1c404c090c448f6c048f0c02a0d82a0800e02a6c0801c4106c580,0x1059ab6c440aac64b858201bce4c4039db48402b6e6c602e3d3c402e3d2c449,0x107d486c482db01f3888782d76decd1a2d30ed8ceb4ac8106cde09424dab092,0x180090cd3a3a3add501dea6bfa3d503ed85ad93b504e6c5ad93ad618ced93a9,0x109dab0a604a7d0c450d6c03680c02919b7808001f205c9808001ee420ea580,0x1f48ac60398c58203f6b484038bc68602df838402df82c401c2e2c604a7d1c4,0x1c482db0285e88782d70ae1ceb4ac8105aac0941dd080923ffcc605aac6c401,0x18003df4108cfc283add507bac5bdf3d50285e2fbebbd01a58aa7ebb50391c6,0x1938402ec92c479a2c603f1c1c409c380a603f1c0c44bb6c03df0c02814cb80,0x186aeb4ac8105f6b09420f5809205cab6c401cd958204eae48401fed6c602ec,0x1a3d555a3b5abbd03b4c483e3bd058bf1dbb5028ac6c482db03b1e88782d70c,0x1a1c404d9a0c403ecc05296c05190c0290bef80800e0ab083a3add504c5c6bf,0x1ae909204d9a6c412dac670858204c6d4c401c296c6039793c4039792c404d9,0x1b2df069d8b8dd2db01ffe88782d70395d287e2ab0ed2aeb4ac8106dce09425,0x1a58080090cce83a3add502cbe6bfa3d502df8483e3b503998483e3ad6ea1fa,0x1eab0a604bcc0c41fbcc051f6c03fb0c02819b7808001f205c9808001ee420e,0x1c41feac60394a58204ea84844db6c803b2838404bcc2c44db2c604bcc1c40f,0x182fbebbd2fe1fab2df6b888782d709e18eb4ac810589f0941c9aa0920589f6,0x196c037e0c02c09e7c0800a14cb808003df4107e8e283add508c3c5bdf3d56b,0x13096c601d19686039cc384039cc2c470828604add1c40ae4e0a604add0844d,0x191ceb4ac8105d1a0941fa7a092059dd6c42afbc653cac602a5c58204ded484,0x183e3bd12ebf1dbb535ae83e3b502a2a8e992db01e0888782d755e9c0ecc10a,0x1c40f89f0a6058680842ec6c04ce0c02b098e83a3add506d4c6bfa3d502c7a4,0x1e6c402a0c68454e58201bdf4c403c9a48404c0d3846482c403dcd284058781,0x1a1fab2df648b8dd2db0484e5badcc507b98eb4ac8105a3b0941da8809202d7,0x1f0bd8103f8a3a3add507f886bfa3d52dc483e3bd28f383e3b936ce83e3b50b,0x119b7808001f20ea5808001ea4205c980800b0bef80800e13cf80800a01ccea,0x103eea1c41fd1840ec5d0a603dce0c43190840bfcc02eb6c017a58053d0c02b,0x1941de3f092049b86c40385e58205ae94c40d9686048df384048df2c40d92c6,0x1049f85bdf3d57093cb83d502c0c1a7e3b526e6b2d2df0bf7aeb4ac8105ae90,0x1840eb4f0a604ba90841fc6c018858051c0c02a09c7c283add50284ed99c3dd,0x196c402d1a582058fd4c412f68604a7938401b7c2c402efd2840483c1c436d1,0x1018ba483e3b537c6b2d2df0781ceb4ac81058fd0941cbaa0920591e09804ba,0x1d6c00bb5804080c02808a083a3add57dadfabbdb0692e6bfa3d545c887c3b5,0x196f4c402ebb48403f583840482a2840482a1c40ce0d0a60482a084028c803b,0x1b0a48dccd509a8eeb4ac8105d890941fcdb09203aed6c453d6840195b58401,0x1c5808001c14102a3888783dd03abe6b2b3d703b6ee94a3d5039eeeb4ad810b,0x196928404d8b1840ef280a604d8b08413a6c02ca58054a0c0250bef80800e06,0x1d0920abed09804d8b6c401e685c20180a58204d8b4c4049bf38403c2a2c401,0x11bc5804be0c02806d8e3a3add508a4e6bfa3d502c3eeb4ac8104d8b0941a87,0x1848404cbb3840593828421b1c404f1d18410ac80a621b0c404f1d08425e6c0,0x19105b3c5bcd3d504aea5bcd2c5059380941ccd90920593868401a9f5840593,0x1800a029ee1b3fdd503a7eeb4ad9103a2ceb4ad8105b1c1b3fcc503a2ceb4ac,0x184018c91c403f481840ff0b0a602a6c0c402d9d0843cf6c03b80c0270d8a80,0x1d0920580a6c402fe85824da4c404b384840196b78651a6860580a3840580a2,0x12a0791c3a3add508eb86bfa3d502aceae78c9106c3aeb4ac810580a0941be4,0x1c403a5d38401ada48602f1e28402f1e1840dbbe0a6049f808454b6c02680c0,0x180941de8c09201d0f6c402ce9684049f8582049f848401e997867df68679b3,0x102a086b2b3d701e8e6bfa3d562ae94a3d503d2aae78c910986aeb4ac8105af,0x10a92a3a3add5049ec88783dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c1 : check b1 d1 = true := by decide +kernel
end

section
private def b2 : Box := ⟨![18284544,0,0,0,59932672,0,0,101580800,130023424],![36569088,24887296,13205504,36569088,73138176,54853632,13205504,105644032,130785280]⟩
private def d2 : Tree := packed [0x18003b905e8808003b51d88808001f23e808001ee560d8a8080090d8a80800e,0x1f4808003b905aa808003b51dc6808001f27c808001ee05e8808003cf22b280,0x104ec808003b51e84808001f201ba808001ee099a808001ea05aa808003cf21,0x1b51ec2808001f201f8808001ee0a96808001ea04ec808003cf21b6808003b9,0x1c4059cc04f8c8022d6c057c0c02b04ae808003cf20f8808003b904ae808003,0x1858205f9b484039cd78615f6c605f9b3843cf2c403d9d1c4159fa0a6068fa0,0x1e8c9d4a10c90eeb4ac81068fa09402d2a092068fa6c4039cdbc615fac604c5,0x103f8a1c68dd505b8f1e3f5d506b9a1889cdb0b9ce58bf3d55ae9d1c3d50ba4,0x1fab1c40bebc0a605aaa0c412ecc037f6c056a0c02b1fdd80800d08dc80800c,0x15aaac602a9f58203ad84c401a2f48401e1f6c603c8b3842ff4c60398c2c404,0x192df03c3e9d9d2db30f1a892ab09eeceb4ac8105bfe0941ec6809205aaa6c4,0x1808003b54408d2a3c89dd50781a6dcd3d50288c7a7f3b506e2d2a3b52aa29c,0x1e2c204be81c407bfb0c45fd0c02e01e8c0801c4dc080140393808003cf0393,0x196c404d4ebc601de8ac601b7e58205e1b48404d4e7c601f0b6c605cf838413,0x1d0b2d307c98ecfe2ab0ca4a4e984a10dc18eb4ac8107dfe09408f6a09203d4,0x1d9c79dbbad01efa5b5f3ad7fd287cba503c2e8e9e2db05c5e7de82d503b3ca,0x102fb82a89ddd0292a08d8ddb09a0a3c89dd50797a1ad8cdb03b3a6dcd3d501,0x1b38422d18e04ece28404ece1c411d1b0a60583b0c41a9cc02fe6c05480c028,0x1b4ac810583b0941bf690920583b6c402cfb5820583b4845ae7863186860583,0x13382a89ddd06b7c4e89dd53fa5dbf3dd07fbc7de83d501b5cae78c91069b8e,0x103cf22b2808003b905e8808003b51d88808001f23e808001ee580d8a808009,0x1808003cf21f4808003b905aa808003b51dc6808001f27c808001ee05e88080,0x1b6808003b904ec808003b51e84808001f201ba808001ee099a808001ea05aa,0x11ec2808001f201f8808001ee0a96808001ea04ec808003cf19d6808003df21,0x152a6c040f0c02e04ae808003cf18da808003df20f8808003b904ae808003b5,0x1c1ce0380d78618b686068ee38403cd91c413dac0a606a7a0c40accc02ffc80,0x1a10cc1eeb4ac8106a7a094069fa6c403cd9b8632cac604a6f58205f4e4844c,0x10fe1d69bbb7d86978bb5018988f3e2db14e6bfa2d506eeb4ad810ccec8c9d4,0x115e6808003df4103d0c1c68dd5068ad1e3f5d5079aa1889cdb0b99858bf3d5,0x1840199a4c601d9828401f4c1c40abbf0a603f8b0c4019d90c02c05f7c0800a,0x19205b9d0981bccc603e7c6c401b48bc60199fb8601f6f58205cbc48403e7c3,0x1bd378c9d93b90697a9818cc1049aceb4ac8101d3a298d2a305cbc0941ec6e0,0x1e7bd9d75c9adbd850485ec8ee3dd09cbe4e89dd501a287de83d5039185b5f3,0x1c40aa9f0a6048bb0c407cc8049c6c039f0c02d0fa180800908dc80800c178e,0x1039beb8601aeb58205cce484018bf68602f3c38401e9f2c4018a828403ffe1,0x1e2df06b8c9818cc10792ceb4ac811da798d2c305e7c0942085b092049396c4,0x199e59504abe784d3d501ada3ab83bd0297f2f2a3b901e38bcbf3b50297e3e9,0x10488a08422b6c042b0c02b13cf808003df410ac1b9cddd09f5c3f9cdd50bd2,0x146fa8601bfe58205e5848403c1f384038eb284038eb1c40ce190a6018aa0c4,0x1aeb4ac8102bb86bed2c36be1bed2a305e5d0941de5f0920592c68402cfeb86,0x1d570b299e59560809ba3df058bc7de83d503e0a2f5f3bd05a9c9818cc10688,0x19284058091c411c680a6058090c43fc6c04eb0c0296ea2a89ddd07f184e89d,0x192058096c4309b860d8a8601f7958404b7f4843097860d868604b7f3840580,0x106a582fadcd50184eeb4ac8104d686d7d3d504a5e6d7d2d5058090941be490,0x15c82faddd560a5b3edd106fcceb4ad81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c2 : check b2 d2 = true := by decide +kernel
end

section
private def b3 : Box := ⟨![18284544,24887296,0,0,59932672,0,0,101580800,130023424],![36569088,49774592,13205504,36569088,73138176,54853632,13205504,105644032,130785280]⟩
private def d3 : Tree := packed [0x18003b51d88808001f23e808001ee13b0808001b75a0d8a8080090d8a80800e,0x1c6808001f27c808001ee12f2808001b705e8808003cf22b2808003b905e880,0x112b4808001b7099a808001ea05aa808003cf21f4808003b905aa808003b51d,0x1ea04ec808003cf21b6808003b904ec808003b51e84808001f201ba808001ee,0x103b904ae808003b51ec2808001f201f8808001ee11f6808001b70a96808001,0x1800f08dc80800c11e6c0800a13c48c8013c486c01404ae808003cf20f88080,0x192c402fca1c404b1b0c413dc8020e6c012e58057c0c02b06c580800e039380,0x115b4e09804b1b6c448bac66dd58203e984c44bd6c603e5e38401b594c601e4,0x1fd8e9e93a501f5e282c2df059acc9db2db03c8aae3a2ab05c1b0941ecec092,0x1d0c0280fa18080090a9384e89dd52aa09ba3df02a0e7de83d50ceaa3fba503,0x18403c5b3843ff4c60385c2c40385c1c40cb780a603c5b0c406b6c01f958051,0x1c2df01a6eeb4ac8104e8c0941ae1809210faa09804aba6c401e0a58204c284,0x1e383f9cdd57ac09ba3df7b88fba3dd02b9a784d3d501f9a0b1d3b501cbe282,0x18e3084c603ec828403ec81c40fb4d0a6049c80840486c015958051a0c02808,0x1df04cfa09419d4d0920ee0a09804cfa6c401fac58204c29484049c838407c1,0x106ff84e89dd534a5dbf3dd1f8a9ba3dd05c1c7de83d54ca7a7f3b566c282c2,0x1d5f1c40dada0a603f5c0c424dcc012e6c019e58057a0c02b1fdd808003cb41,0x10db2a09803f5c6c402acc5c204f0b4840eb68603e793841fd4c603c7c2c403,0x1d501d887a7f3b53ac2d2a3b5418b94d2df02e78eb4ac8104f0b0941b8cf092,0x153b0c02a039380800f08a9a3c89dd501b7d0f09bdb12ab94b3d704a2c6dcd3,0x1860180c48603d8a28403d8a1c410bbd0a601cef0c40389e0840db6c016f580,0x18990920a91c09804d8d6c402bfb58204d8d4842ba78617b68604d8d38424e5,0x1e89dd5028185dbf3dd05e6a7de83d556cae78c9101adceb4ac8104d8d0941a,0x110a5b0a678a0c403dad0841ee6c018b5804df0c02e1fdd808003cb4106c9a4,0x1c58204eca48478978627c68604eca38474b48603de828402c8d1c40195b184,0x101f0aae78c910898aeb4ac813481c8d3a50598a0941cdef09204d2f6c403a2,0x1dac3dd01bea99ef3dd01a590e7b3dd05c7c6dcd3d5048eb4acc10485b3ec93,0x1c1c08003b905f7c08001c11189c08002952ec08001b84408b9a3c89dd511a4,0x147c48601b7d284039791c4078590a603ded0c420cc804eb5800186f0c02a22,0x1058ff0941cbbd09214c4c09802a2a6c403f6e5c203ded48402d68603dbf384,0x1aa8e93dd3dade183d552aeb4ac8105a393a2b503b9c393a2a5029ca080dbdf,0x13e808001ee13b0808001b75d0d8a80800903bf8994f3db0a9fe4d68dd501d5,0x1ee12f2808001b705e8808003cf22b2808003b905e8808003b51d88808001f2,0x18001ea05aa808003cf21f4808003b905aa808003b51dc6808001f27c808001,0x1808003b904ec808003b51e84808001f201ba808001ee12b4808001b7099a80,0x1f8808001ee11f6808001b70a96808001ea04ec808003cf19d6808003df21b6,0x1cf18da808003df20f8808003b90fdf80800704ae808003b51ec2808001f201,0x18050d0c02815e6808003df10db8080074213c48c8013c486c01404ae808003,0x1a2e3842da48603f5c28403f5c1c40efec0a602f0c0c401b2a0841ea6c01395,0x103ede7cad2d5059a80941cf3e09204d9a09804a2e68402eca58404a2e48404,0x101eec09ba3df5aca9ba3dd0292cde9e3d507c38eb4ad8108f8e48dccd5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c3 : check b3 d3 = true := by decide +kernel
end

section
private def b4 : Box := ⟨![18284544,0,0,36569088,46727168,0,0,101580800,130023424],![36569088,54853632,18284544,73138176,73138176,54853632,18284544,105644032,130785280]⟩
private def d4 : Tree := packed [0x1b51ad2808001f23e808001ee540d8a80800911b8808002ab11b88080029142,0x18003b51b90808001f27c808001ee089e808003cf22b2808003b9089e808003,0x1808003b51bce808001f201ba808001ee07e0808003cf21f4808003b907e080,0x1e4808003b51c8c808001f201f8808001ee07a2808003cf21b6808003b907a2,0x19480800c04ae80800f13c48c8013c486c01406e4808003cf20f8808003b906,0x1a981c410ecc0a604fc90c44c96c047d0c0271ad2808001f24104ae80800b1a,0x102f2a58204c5948401a1d7863aa68604fc938454c18e01d3a4c603a9828403,0x1dd03edc78ed3d502c3a79abc9106e2ceb4ac8104fc90941bceb09204fc96c4,0x1c0a604f790c453b6c040e0c0241ec2808003b94107a084868dd504cfa5dbf3,0x196c402ddd58204f7948401acd7863e968604f7938404f7928402dfd18410db,0x1868dd508bd878ed3d502d9a79abc91069eceb4ac8104f790941bb2b09204f7,0x1b2840680a601a0c402c396c010c02508dc808002ab08dc808002914206ecc4,0x1c798d29105a0c0941d92e09201a6c40189860999a6860599b3840185860599,0x1e6d5f5ed0abd809b9bef1583cded956dab84d105aeb4acc113eeb4ac811ce1,0x1f480a603e4c0c4019cf08456e6c039a0c02a3e808001ee1ec2808003cb4203,0x1b5820581b48474e7862a86860581b38411a48604f0828422d1c404cdb1840f,0x1d3d501e9c79abc910784eeb4ac81058890941c90b09204ed96c414a68402ee,0x10796c4868dd51ec8e8c3dd11cfb5f3dd08a6c78e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c4 : check b4 d4 = true := by decide +kernel
end

section
private def b5 : Box := ⟨![23363584,0,23363584,0,28442624,0,0,101580800,130023424],![36569088,36569088,36569088,18284544,41648128,20824064,18284544,105644032,130785280]⟩
private def d5 : Tree := packed [0x102b783c402b782c402e0f2c602e991c407dba0a602e990c473b6c041d0c028,0x1d70cafceb4ac8105fa80942189c09205ca86c401a7a58205ca84c4039386c6,0x186bfa3d505838be7c3b501a38be7b3b564abcbc2db41ebcbc2d705808d99d2,0x10ad3c3a3add503ef]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c5 : check b5 d5 = true := by decide +kernel
end

section
private def b6 : Box := ⟨![23363584,0,23363584,0,28442624,20824064,0,101580800,130023424],![36569088,36569088,36569088,9142272,41648128,41648128,18284544,105644032,130785280]⟩
private def d6 : Tree := packed [0x1c603bdf1c403b5d0c43d802586c01df5c04fd0c02b08dc80800a04ae80800f,0x1d0e0980adcc603f0c6c40181b58203fb94c465a6c60395f3c40395f2c42cd2,0x1b299c3a904eda799d2d702f49299d2d305a28eb4ac8105eca09420bd809210,0x1420ea58080090bd8c3a3add575a0b683f502d7e2e7ebbd0282c799dbad04a9,0x1c40b9480a60393b0c40b8c805de6c03e90c02a10db808001f20ea5808001ee,0x18204d4a4c452f4840293e6860393b38401bcc2c401d6f2840293e2c60393b1,0x1c799d2d702de8899d2d70bf7ceb4ac8105cbb0941f86c09205a796c40292b5,0x1e5c03ac0c02909c7e283add505f3e5bdf3d548c399d3b703df93cb93b501c9,0x1029fb2c4018792845a828601e4a1c401c2a1840b86a0a603a6c0844086c00c,0x18eb4ac8105e7f09420a4f09205e7f6c402acf5820480c4c45a868603a6c384,0x1cfe3a3add5018de0b683f503aec2e7e3dd01d1a2e7ebbd0582e799d2d70dc0,0x1c401fcb2c6039de1c4039de0c44b86c04b80c02f08dc80800a0ef2c0800e0b,0x122d1d09205b6a6c401a295c4059484c401eb96c601e6d3c40182c38403af82,0x1c093ad06bbc2e7e2db04b18bcbc2d701bfeccddd810dfe8eb4ac8106f0c094,0x1c4c95feeb9d4c357c6bfa3d53fc4f3c3b55291c0a3b502aef1c093b506de82,0x10ea58080090ac5c3a3add50195c1a6edb51ac9989d9501bfe6debcd55feeb9,0x10a9cf0a6038280c41ffc807296c03ac0c02b10db808001f20ea5808001ee42,0x18205aab4c402b8d68602dab3c417b38402f1e28402a8a2c602e8a1c419f184,0x1abcbc2d702fd8d99d2d70ca48eb4ac8105d5b0941fbdd09205aab6c401fdc5,0x10f09ebc283add505baa5bdf3d5048bedf2b3b565d0fa93b55fed99cadb0194,0x1c6028781c401c1d18408e8d0a62cc0c4039ca08452f6c045d0c02c06c58080,0x19421e7c09205de86c42e85c40597f4c402c6e6c602d193c402d192c401cfa2,0x1e9b2f2db02afead9cadb0388a9b2f2d703a0eccddd8109a4aeb4ac81068b80,0x12c07d9a3a3add503a0e5efecd503e0e6bfa3d504a6f1c0a3b566f1c093b561,0x193e2c437f2c60be28602e0a1c4019ca1840ac7c0a603fcc08436d6c04de0c0,0x1b4ac8105c6b0941eeae0921cbc8605c6b684048ce58404c094c40393e3c403,0x1cd99cadb02b0cbcbc2d70a95abdadd810290e6dadcd50884c6dadcc5018fee,0x1f2c08001ce4102e2e7e3dd02f0c6bfa3d502d8f1c0a3b5019eabcbc2db0196,0x12d11b0a08001d10dcfe08001ee0dcfe08001ea4311b0a0800d08dc80800a0e,0x1d6c603a1b3c403a1b2c402bff2c603a091c403a090c44d86c005c5c04bc0c0,0x10ba2ceb4ac8106c1c09421d79092729cc604edf6c401d7e5c405cdd48402be,0x1ad93ad06c0a0adb2db039bcab1e2d74ec9ab94c94ec9aba4c302f9e8a0ecc1,0x1e2a58dd503a3c9989d95018b85d9b3d501c880adbbb7039485d9b3b506c2e5,0x127c2c603ed81c403adb0c414dc8033b6c00bf5c05390c02d029780800c08c4,0x10cb3809801a4bcc603e9e6c402e5c5c40494c4844ca6c603c8a38403c8a2c4,0x1cfcfd9c3a9038ac2e7e2db04c9abcbc2d706bdaccddd8105f3809420e2d092,0x1add506bda6debcd55ea6bfa3d501cb8399c3bd01cae580bbad76a5d9c3ad04,0x1c402ded0c4108c8067c6c035a0c02b0ea5808001ee410ea5808009058a83a3,0x19205ad96c422fa8604ebd4840385c6c602898384028982c402aea2c602e091,0x105a482e7e2db05b68bcbc2d701ac8ccddd810ee68eb4ac8106e4909425d6f0,0x1bcd501ed85bdf3d501d5a399d3b7049db2ab9bad03c8c5ccb3ad1cb1e6a3a9,0x1edc0a602b3c0c40197d08425a6c00695c050c0c02c0bdba283add501ac85be,0x102a5d5c404f2848449c6c65db68603cba38403cba2c401a6f2c603cba1c40c,0x101bdcd99d2d707e4eccddd8105b0d0941df1c0920486f0986ebcc60595f684,0x12c01b7e3a3add507e4e6debcd504de86bfa3d502cde399c3bd01d88bcbc2d7,0x1e68603c1d38403c1d28473f28603c1d1c40bb390a603c1d0844596c03ae0c0,0x105e4b0942091c09201c1fc867096c403e196840384d5845694c403dfb48423,0x1b7029fabcbc2d70bc8eccddd810b88e4d49cd501d5eeb4ac8101a0a881d2c5,0x13ce0b683f504c4c2e7e3dd18e2e7e3d7028dc2e7eb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c6 : check b6 d6 = true := by decide +kernel
end

section
private def b7 : Box := ⟨![23363584,0,23363584,9142272,28442624,20824064,0,101580800,130023424],![36569088,36569088,36569088,18284544,41648128,41648128,18284544,105644032,130785280]⟩
private def d7 : Tree := packed [0x1d2c602e2c1c408e5a0a602e2c0c45fd6c040b0c0290ef2c0800e04ae80800f,0x1ee86c401a88582059984c45586c6018286860383f3c43e938403c2828402b6,0x1ef80abad03a5a799d2d702f1e899d2d70c9ceeb4ac8105ee809420c6d09205,0x108dc80800a0ef2c08001ce410ac3c3a3add503d6a6bfa3d529e8e4ebad04d5,0x1838428b2c403b3d28401f592c602c4f1c402d480c44cf6c012b5c03ca0c029,0x10ff58eb4ac8106ed80942688a09204d3a6c4018ab58204c994846d968603dc,0x1ebbd02e5cbcbcbad5aed99c3ad03f7e6b2abab06d58799d2d702d1d299d2d3,0x10ce1b0a62ec0c403c8e08438b6c010f5c03bb0c02b0dda83a3add503ef82e7,0x1a6c40189c5c41ec4c403d8e48439978624868603f7a38403f7a28403f7a184,0x18eb4ad810b8382edccd50a928eb4ac8149e6cdd2d505cdd0941f93909203f7,0x10a0ef2c0800e02b5a0b683f503a6a2e7e3dd03ace2e7e3d772accddd91029a,0x102a5838402c3f2c402e4b2c602b7d1c402b7d0c464a6c038e0c02a08dc8080,0x18106e7f09425ec8092059c86c42be5c21ef88602d284c402aba48402d8a6c6,0x1c093b50587e7c093ad04a482e7e2db6ec6b2aadb05a5cbcbc2d70fb8ceb4ac,0x1bf808439e6c04ce0c02a0da5e3a3add50181a6bfa3d503f491c0a3b501bcd1,0x10492e4c42ca48404bf83846ba2c403d3e28402c8c1c401f6c1840ea1c0a604,0x1b4ac81038ac89ad2d505c2c0941ed5a0925edcc604bf86c402be85c420d584,0x1bde0b683f5028382e7e3dd028782e7e3d70b858ccddd8109e3a4f48cd54bae,0x10dcfe08001ee0dcfe08001ea4311b0a0800d08dc80800a0ef2c08001ce4101,0x1cda2c602edb1c40a8db0a602edb0c450b6c00cc5c042b0c02b11b0a08001d1,0x1f3c09420e5c09205bad6c42de58405afb48402afd6c6038b8384038b82c402,0x1b73baaad93ad0286cab1e2d703948aada2d703e288a0ecc10988ceb4ac8105,0x180800c06e9e2a58dd503e289989d9504a285d9b3d503fee0ad93bd4aa0ada3,0x1e6b38404e6b2c427c2c60390b1c40acbd0a60390b0c435e6c04890c02c06c5,0x11ca4b09201e9acc6048496c402a2b58404e6b48402dcf78650a6c66c968604,0x199d2d705b9eae78d910380eccddd8108bac6ba9cd1019eceb4ac81058bd094,0x13ee6c03df0c02c2a82e7e3d705a8c6bfa3d503ac8ad9c3ad76cbcbc2d7718d,0x1b48402d4d7860592938432c40591e28402a781c43ba18409afe0a602e2a0c4,0x1c79cd102b2eeb4ac8105baf0941eaad092028cccc603a5b6c40285858403e9,0x10acbcbc2d77bed99d2d705a9a9f48d9105cccccddd8103a8a5c79cd507cdc5,0x10580e08432f6c00e85c04790c02b049aa2e7e3d704c6abcbcbad19ad99c3ad,0x123d7860cf6860580e3840580e28423d3860cf2865db1c404a3b184109fd0a6,0x1d504ad86cdd2d50580e0941be8809201ebb6c40395c68402d9f5840580e484,0x147a79abd9508a18ccddd8107b0c2edccd501a48eb4ac8104cde599d3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c7 : check b7 d7 = true := by decide +kernel
end

section
private def b8 : Box := ⟨![18284544,0,18284544,0,41648128,0,0,101580800,130023424],![36569088,36569088,31490048,18284544,54853632,27426816,18284544,105644032,130785280]⟩
private def d8 : Tree := packed [0x1ee19d6808003b90ec4808003b514ac808001f2099a808001ee520d8a808009,0x101ee099a808001ea1998808003b90e86808003b514ea808001f209d8808001,0x18001ee0a96808001ea18da808003b90dc8808003b515a8808001f20a968080,0x10f13c48c8013c486c014189c808003b90d8a808003b515e6808001f20ad480,0x1f2c603eea1c4048fd0c427c6c057a0c0294dc0801c4108dc80800a04ae8080,0x101828cc603f8c6c43bc58204fac4c401b996c603c1b38421b4c603a082c46a,0x1ad02c1a5b5f3ad03f4e3cef2db04aac1d6a2ab05a7e0941dc0909212d68098,0x161d0c02906c580800e08ece4e89dd504caa7de83d502d7ccd2a3b531caeb9b,0x1b6c603c493c401a7c4c601dbd2c42dd284039f81c404c6d0c413dc802d86c0,0x1d6a2ab029e85eb9aab05b5d0941e8dd09214c3b09804c6d6c404c6d4c40182,0x1a7de83d501b1c5fcd3b502c191caf3a503b0aaa482db02a0afb5fadb02fceb,0x10293a0c402ef80840cdc802ca6c055e0c0290fa180800909dda4e89dd502ef,0x1c428e582058294c431e68604d0c38404d0c28402c191c402c19184109ee0a6,0x18bcbf3b55deaa482db18efb5fadb08bceeb4ac81059aa0941cf59092058be6,0x1b0a604cb80840cc6c05cc0c02c07cda3f9cdd507fe8784d3d531abe3e3b532,0x1a6c40ce6840294b58204c6e4c404baf38404baf284029f91c402abf18410a5,0x183b50cecd2a3b520aaa482db3acae78c8504cf809419d3a0920caef09804be,0x1c53ac7878dc125acbaad8104f9e4e89dd525a6c68cd507c1c7de83d50b8ed7,0x1c0c407ac801c86c068c0c02706c580800e08dc80800a42a08095d50ee0e4cd,0x185c6c440cac604c4f4c4019e86c603e7c3c40e84c6039ed2c404c8a1c40585,0x101c1f1caf3a503fde6f9e2db068db1caf2a3059dc0941d87a09211ccf09805,0x1c44df6c04c90c0290fa180800908abe4e89dd505bdc7de83d501bb8592a3b5,0x101f2c48402b3a6c601c193c40188d38402c9e2c4018382c603f9f1c403f9f0,0x101c1abe282d70edfeeb4ac8106e6809425e1c09204fd86c42ae582038ac4c4,0x1cdd501848784d3d504e6cbcbf3b50593c3ab83ad44e0a482df07f3e6f9e2db,0x10391f2c428b2c603dbd1c403ecc0c42f86c05290c02c06c580800f0d9de3f9,0x1f0920ddbe09804eda6c402aca5c40494f4c47296c655b3c402cdb38410f4c6,0x1ad059485a482db0281ca8ca2d702c583f2caab05a8eccddd8105f4e09420eb,0x1e89dd505a8e7b4dcd502c28cd2a3b501dea79dbbad5beaeb9bad01f8a5b5f3,0x1c40d92c604b4e1c40bb780a604b4e0c42cb6c05590c02d0bef80800b06c0e4,0x1c40481d68403a495c401c7f4c402f9f484019e86c6039ea3c405c38403a3e2,0x1db0287c9adf2d708c8ebdadd8105b8c0941e9db09204be809809ecc601b6f6,0x1c89dd508c8e783acd50382a6dcd3d5028ecda2b3b5548aeb9bad02c8c6f9e2,0x191a1c40d9ca0a60392d0c47ed0842b96c056c0c02d1781808003b94101a6a3,0x1038195c402e9d4c401ece48401a2d6c602ba93c479d38403b3e2c44592c604,0x101eeead1d2d708baabdadd8105aa80941dcce09203daf0982b9cc605aa86c4,0x19dd508baa783acd503d5c6dcd3d502c5aed783b5019be59582db628dcedadb,0x1c401bff1840cacd0a6048aa08408dc8031e6c04090c0290bef80800b7c83c8,0x19211a3e098048aa6c40298a58204b8b4c447e68603c2c38403c2c28402cab1,0x1dcd3d55fcda2b3b5018ca983e3b52f80ebb2df62cdcef2db04d9f0941a8fc0,0x10eec8048e6c042a0c02a1781808003b94107c8e3c89dd55e8ab5fbdb05bbc6,0x1e4a68603abc38403abc2840182a28602c7f1c401c5d1840cb6f0a6048dc084,0x1cad1d2d70ac3eeb4ac8105d0c0941fa2c092058fe6c402819582058fe4c401,0x10686a6dcd3d501fbeed783b501ccecd2a3b5019cecdf82db01f4b0e7badb37,0x1099ce3c89dd5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c8 : check b8 d8 = true := by decide +kernel
end

section
private def b9 : Box := ⟨![18284544,0,18284544,0,41648128,27426816,0,101580800,130023424],![27426816,36569088,31490048,18284544,54853632,54853632,18284544,105644032,130785280]⟩
private def d9 : Tree := packed [0x109d8808001ee19d6808003b90ec4808003b514ac808001f2099a808001ee55,0x1ee099a808001ea1998808003b90e86808003b519d6808001d114ea808001f2,0x101ea18da808003b90dc8808003b51998808001d115a8808001f20a96808001,0x18003b90d8a808003b518da808001d115e6808001f20ad4808001ee0a968080,0x113c48c8013c486c014189c80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c9 : check b9 d9 = true := by decide +kernel
end

section
private def b10 : Box := ⟨![27426816,0,18284544,0,41648128,27426816,0,101580800,130023424],![36569088,36569088,31490048,18284544,54853632,45711360,9142272,105644032,130785280]⟩
private def d10 : Tree := packed [0x1daa0c41cbd800b8c8026f6c05e90c02a029780800f0fa180800908dc80800a,0x1be958201e9e4c402f0b48443a6860496f3840496f2c404daa1c40ed4f0a604,0x1fbb50186c1f9e2db04f68eb4ac8104fda0941bd4b09206f1909804daa6c402,0x1e6c053e0c02d07c0c3f9cdd506fdc784d3d53ba2ab9bbd468388e3b73eb08e,0x1018cb68603eae38403eae2c453a2c604a3f1c40dba90a604a3f0c403bd802a,0x1ac80941dd7d09202cc909801b08cc6058d96c4028b85c401afa4c403c7f484,0x1ab83bd11e388e3b76ce3cef2db0c8aeb8adb01cc88b792d707f3edc0dd8105,0x19780800f13cf808003df416183f9cdd507f3e5d6ecd505e18784d3d5028783,0x10496c2c404bbb1c40fa0b0a602c290c401f9a0841cfd8014b6c05f80c02902,0x119d0a0920df3b09804bbb6c4029bb58202cbd4c401efe4842586860496c384,0x1d506e9a7de83d52682ccabbd268090dbb71cf1f4abb54a81f9e2db04cec094,0x1b881c40fafa0a604b880c402dd8027d6c05490c02d0bef80800b06cba4e89d,0x1c401e4f5c401d9b4c403a0b4845f9686049ac38403dfe2c43ae28441d2c604,0x101a2c68382d707f1cdc0dd810597b0941ce5b0920280809801bfbcc60589c6,0x1c89dd507f1c5a68cd506bf86dcd3d501bea2f5f3bd3aa3cef2db018aeb8adb,0x103f1f1c40ebbe0a60387f0c46a90842786c050b0c02d1781808003b9412683,0x1c8c6c401eca5c4059be48401bef68603dce38402cdf2c4018f828401a9e2c6,0x1d2d7019ceabee2d70889edc0dd81059cf0941d84909201dae09802a7bcc604,0x189e5a68cd506cda6dcd3d501f9a2f5f3bd0184c095c3b733c3cedadb0786ec,0x1c404dfd08414bd8022e6c05aa0c025029780800f0fa18080091483c89dd508,0x1c402dba58202b6c4c402b6c48404dfa38404ed828404ed81c41182e0a60db0,0x1a3f9cdd508afa784d3d5059aceb4ac8104ed80941af9e09204d4809804ed86,0x12f928602c5d1c40296c18410c7e0a604dc908404bc802f86c04bb0c02b06e1,0x19201c39cc6058686c40be68401bc85c4058ba4842f96c804dc938404b0b284,0x192d7278ed782d707e3adc0dd8107e3a5b3ecd54c8eb4ac810599c0941cf1c0,0x10bef80800b029780800f13cf808003df4107bba784d3d55ea3ab83bd4488b7,0x1b2841dd2c604e5b1c411c0b0a601c5f0c4039fb0840bcd802ac6c057a0c02a,0x1a0941c8c90920582f6c402e2f58203acd4c401d6a4841dd68604cfe38404e5,0x186dcd3d53b82f5f3bd30c3e3b528a4adf2d712e9ccb2d708abeeb4ac810587,0x1c0a604b5f08410dd8024f6c050f0c02a1781808003b94107a7c3c89dd508ad,0x1a5c582059394845db68603d1b38404b5f2845db28602c9d1c401eca1841195,0x1f2d75ae7b6d2d521eeb4ad8108b2aeb4ac81059390941cce809204f1f6c402,0x1c050d0c02c07cae3c89dd507a6e6dcd3d5018ce2f5f3bd2e8095c3b778a7ca,0x1a48404a2b38404a2b284038fa1c4019391840fcbf0a604a2b08408cd8028d6,0x1f588ccd2c505c4b0941edfb09201908cc604c1b68402c8a5c401a894c402fa,0x1d53e8ed782d70496edc0dd9106e0adc0dd8106e0a5b3ecd503adc5b3ecc501,0x101d38ab5f3dd019888eff3d72dc7de83d502dff2b793]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c10 : check b10 d10 = true := by decide +kernel
end

section
private def b11 : Box := ⟨![27426816,0,18284544,0,41648128,27426816,9142272,101580800,130023424],![36569088,36569088,31490048,18284544,54853632,45711360,18284544,105644032,130785280]⟩
private def d11 : Tree := packed [0x154d0c02d15a8808001f2410bef80800b06c580800f0fa180800908dc80800a,0x1b38402dcd2c401b0e2840df2c604e0d1c40ee5a0a604e0d0c40cac802ee6c0,0x1a7c0941dbfa09201b0ccc6058bf6c40293d5c425b4c404c99484619686048d,0x1fbb53ad2f2a3b501a6c5a482db56e7d892d708e78ccddd8101a4eeb4ac8105,0x1a0c02d1781808003b94108e785a68cd50682e683a3d5018e82ab9bbd1eed9c,0x18402c2b2c401aef2845bd2c604a981c40dbf80a604a790c40e9c8031e6c054,0x105aed0941de6a09201f49cc604e0b6c402a6d5c40584d4840193b68603f1a3,0x1a2c2db29a8cedadb019f88df92d708f1accddd8101a6aeb4ac8142b2f2a3a9,0x1410bef80800b08f1a5a68cd5068fe683a3d501f183ab83bd35e388e3b75883,0x1d8e28404c7b1c40ea8a0a604c7b0c40d8c803096c051d0c02c15a8808001f2,0x13adcc605b8e68401b8b5c401c2d58404c7b4844b868603fcc38402a3e2c401,0x1019686f9e2db6989adf2d709d7abdadd8101b88eb4ac8105b8e0941e9ec092,0x103b94109d7a694dcd503ffe683a3d56982ab9bbd01a8cd9cfbb579c0a482df,0x1b28406d2c6049391c407e3a0a603e790c4129c803bb6c04fb0c02d17818080,0x1ed860190ec8604dd96c404bba5840499e48448c68603d1a384028cf2c401c4,0x1f0a5f2d70bf3cbdadd8101dceeb4ac81038bcfc7b3a905f7809420f8c09202,0x1410bee8694dcd53fe2ab9bbd03c8f08efbb5039cadcedadb7eaad1d2d70188,0x10f91e0a604abf0c427e6c052b0c02d0bef80800b06c580800f13cf808003df,0x1e58401a1f4c403c9e4845996860492c38403afa2c463a2843fe2c604abf1c4,0x1d708d7accddd8105a1c0941d9dd09201bfb0987fccc6059f968401c985c46e,0x1bde6dcd3d501a7e2ccabbd20a2f5f3bd29c5a482db2ccfeb8adb01c3a7d892,0x1a6c0a6039190c459d08426a6c04fe0c02d1781808003b94108d7a694dcd505,0x185c404f6e484019fb68603d7b38402bbb2c4019c8284018bf2c603eaf1c40e,0x1b282d708d8eccddd8105a6a0941db8b09201f4809801a2dc860587c68402d2,0x1d50591e6dcd3d502ad82f5f3bd11e095c3b744c8cedadb01d9c8df92d742ad,0x1a60189a0c402def08427b6c04d90c02d178180800d1783c89dd508d8e694dc,0x1858404adc4844f868603dec3840296e2c401c7e28445b2c603e891c40dd480,0x18fd0a5f2d70bd38bdadd8105c5f0941ee7d0924fdd86329c8605c5f68403cd,0x1d501e7e6dcd3d501e8b29bd3d501b5c2ccabbd3c8dcedadb01838ad1d2d702,0x1c438808406cc802986c053a0c02e0bef808003b5410a83c89dd50ab3e783ac,0x1f4845ee68603e3f38402d2d2c40191a28414e2c604adf1c40ed780a603f5f0,0x1818cc105aee0941de7b092019d909821bc8605aee68416db8603a9a58404cc,0x101f1a2ccabbd10c0a482df019486f9e2db01f1a9adf2d709b8abdadd812da9,0x1840fded0a604be9084018c802bb6c049f0c02909b8a783acd503ebe6dcd3d5,0x104be968401edd5c40198e58404be948403d5938404be9284029f91c4029f91,0x1edd50aeaaccddd8109a0a5b3ecd503d6a8ccd2d505bad0941ea9909229ec86,0x101b48ab5f3dd019b88eff3d7028eb2b793d50b83cd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c11 : check b11 d11 = true := by decide +kernel
end

section
private def b12 : Box := ⟨![18284544,36569088,18284544,0,28442624,0,0,101580800,130023424],![36569088,73138176,36569088,18284544,54853632,54853632,18284544,105644032,130785280]⟩
private def d12 : Tree := packed [0x172d6c033b0c02613ee808001d10b92808001ee0b92808001ea4313ee80800d,0x18294c40582938470828441d38617d286058291840ff6b0a6058290841cfc80,0x183a79abc8507e6ceb4ac81058290941befa092058296c43ec5c202c0d58205,0x118f980800a20ba808001b70f82808003b5420794a3a3add508eea6bfa3d501,0x103b90ec4808003b514ac808001f2099a808001ee520d8a8080090d8a80800e,0x18001ea1998808003b90e86808003b514ea808001f209d8808001ee19d68080,0x1808001ea18da808003b90dc8808003b515a8808001f20a96808001ee099a80,0x113c486c014189c808003b90d8a808003b515e6808001f20ad4808001ee0a96,0x10581f08418ac804586c00ec58045f0c0240bef80800b1598c0800a13c48c80,0x1049ab6c467c68402f4d5820581f4c4039083840581f2840581f18411cc90a6,0x1808003b941078ae3c89dd508e2a6dcd3d5088aeeb4ac810581f0941bee8092,0x104bca38403edb18412b490a604f9a084299c805fc6c001d5803ad0c0221781,0x1d3a6dcd3d507fd8eb4ac8104f9a0941bbdf09204f9a6c402efd58204f9a4c4,0x1a0841b96c02ac58048a0c024088ec08001c1410bef80800b06fec3c89dd508,0x1c201a9f582039c94c401e7948403a693840583a2840583a18411d1a0a60583,0x1e3c89dd508e586dcd3d5088daeb4ac810583a0941bf680920583a68401cbd5,0x104faf18412baa0a604faf08432b6c01ad5803f80c0221781808003b941078c,0x1ceb4ac8104faf0941bc7809204faf6845ec5c20292858204faf4c404e7a384,0x1a5f0a60581b0840ebc8047a6c039e0c0260780e3c89dd508d686dcd3d507ff,0x1b0941beba0920581b68403abd5840581b4840299d3840581b2840581b18410,0x19cd513a1e79cc517eeb4ac9103abc5e4d3d505f3c5e4d2d50fc5e4d2c50581,0x180800b07c1808001c1158980800b09f7808001b4440987aeb4ad81079581e7,0x1b2838402c1c28405a3918408ab90a605a3908432e6c037d5804890c02d13ee,0x1c7cad29502b2a7cad28506c7e09423dcd09202c1c68402b1e4c402acb48404,0x1d504d0eeb4acc16f8eb4ac910291aeb4ac8158a196d2b503e18196d2a501ae,0x193db03bbaeedbbdb0583848dcdd5039ac48dcd9504d0eeb4ad81039ac48dcc,0x156a7de83db03fb92b7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c12 : check b12 d12 = true := by decide +kernel
end

section
private def b13 : Box := ⟨![18284544,0,18284544,18284544,28442624,0,0,101580800,130023424],![36569088,54853632,36569088,36569088,41648128,54853632,18284544,105644032,130785280]⟩
private def d13 : Tree := packed [0x1800e06c580800a0d8a80800a13ee808001d10b92808001ee0b92808001ea43,0x18401f3f2c401e9f28402a1d2c602d1c1c402cea0c45ff6c03d80c02909f780,0x1908eb4ac8106e4c09425d9b09204f396c448f58204f394c40195b68603dde3,0x1ad0481abe7b3ad01bad3a7b3a903c9c0cec2db05fdebcbc2d71f90acaaab0f,0x101f20ea5808001ee420ea58080090d8383a3add501d7e6bfa3d504a58be7cb,0x1ea868604b2938404b292c40fc5f0a603ab90c4018086c01fc0c02310db8080,0x1912aceb4ac8104b2909418b3809204b296c402f9b58204b29484059eb78602,0x18001ee4210db80800d03a2c0800a06c7c283add5088fc5bdf3d50abceae78c,0x10380d1840ad1a0a60380d0c44ca6c010c5c033d0c02910db808001d10ea580,0x105c8a6c401f485820592e4840292a6860380d3840380d2c40bb2c80286f286,0x120b3cb83b50294ea80b2d702fac9cb92d70cb3ceb4ac8105d880941fccb092,0x186c075c02f80c0290ea580800b09f7e283add505a0a5bdf3d50484b3cb93b5,0x1b5c68602ebe38402ebe2c409c2c802ac92c602ebe1840a87c0a602ebe0c457,0x1abd9e2d70cbdaeb4ac8105e49094208ff09205a1a6c40289e58205a1a48402,0x109ffe283add505dbe5bdf3d504c0c399c3bd2ad3cb83b502bde8b5f2d702ad,0x104c3c3dc02b9868604c4e38404c4e2841185a0a602ffb0c43ed6c022c0c023,0x109878ae78c915daeb4ac8104c4e094199ac09204c4e6c402dac58204c4e484,0x190d0a62bd480c4078af6c05af5c002cc80c02906bce3a3add5088286bfa3d5,0x18609c4d6862bd483842bd482841c8aa3860487f2c60ad182862bd481840192,0x1879c852bd4809401f2c4c0923f8af0982bd486c41a86b5822bd484841496c7,0x193e0846596c02a90c02a3ea583a3add54d8fe6bfa3d528ad89bacc950fe7cd,0x163a68604dee38404dee2840286d3866dc28604dee1840f86a0a603cb90c401,0x104dee0941aab809204dee6c479e5c201f0b58202c2a4c4029cc48401f58786,0x1c02a06e1e3a3add508b086bfa3d503ea888dbc95238bdadc8505bdaeb4ac81,0x1dfe28478e38601c2b28604dfe1840f8990a601eca0c402f3b0847cc6c030d0,0x1b0909204dfe6c43b95c202afc58204dfe4c40192a78601d0968604dfe38404,0x1c6bfa3d554a5b3ec95338ae78c9105ceeeb4ac8102ee88ccd29504dfe0941a,0x106e383a3add508b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c13 : check b13 d13 = true := by decide +kernel
end

section
private def b14 : Box := ⟨![18284544,0,18284544,18284544,41648128,0,0,101580800,130023424],![36569088,27426816,31490048,36569088,54853632,54853632,18284544,105644032,130785280]⟩
private def d14 : Tree := packed [0x18003b514ac808001f2099a808001ee520d8a8080090d8a80800e06c580800a,0x1808003b90e86808003b514ea808001f209d8808001ee19d6808003b90ec480,0x1da808003b90dc8808003b515a8808001f20a96808001ee099a808001ea1998,0x1189c808003b90d8a808003b515e6808001f20ad4808001ee0a96808001ea18,0x1a603d6b0c439f6c03fb0c02a0bef80800b03a2c0800a13c48c8013c486c014,0x18401d2868603d6b38431b2c403a5828401d282c602d2c1c40183f1840cf2c0,0x1f2d70aa6eeb4ac8105c7d0941ef1c09205a8c6c40288e58201aa94c403feb4,0x1a3c89dd5069dc6dcd3d5029a8da2b3b5018aa983e3b502a7c0a482df7cc9ad,0x1c44ff1840bf690a602caa0c44ff0843bb6c03ed0c02a1781808003b9410983,0x101e3a5820197e4c40497a4840294f686039a9384039a92840294f2c602caa1,0x1b5019aead1d2d7038f90a5f2d70af7eeb4ac8105d890941fcdb09205af86c4,0x180c02a0bef80800b09cac3c89dd505aca6dcd3d503a7eed783b50182acd2a3,0x18403ede28401b582c603a3e1c44a81840dc4c0a603a3e0c44a80843ef6c043,0x105bdd0941eba809205a2e6c40297c58202bef4c402e3f48401b5868603ede3,0x1dcd3d501f38da2b3b5778983e3b501fee0a482df6ba9adf2d709feeeb4ac81,0x10e9e80a603e9d0843ad6c03790c02b1781808003b94108e0c3c89dd506c9e6,0x182058384847bd3dc71a7860299a68603e9d38403e9d2840199b28603e9d184,0x1d703d9eae78c9106cbaeb4ac810599f0941cf38092058386c427f5c201eeb5,0x183c89dd506c686dcd3d501eaeed783b5488cd2a3b555ead1d2d701dd90a5f2,0x1d6808003b90ec4808003b514ac808001f2099a808001ee550d8a808009089a,0x11998808003b90e86808003b519d6808001d114ea808001f209d8808001ee19,0x1b90dc8808003b51998808001d115a8808001f20a96808001ee099a808001ea,0x103b518da808001d115e6808001f20ad4808001ee0a96808001ea18da808003,0x10fa180800915e6808003df4113c48c8013c486c014189c808003b90d8a8080,0x18406d2c404f4e28404fbb18411b5a0a602c9c0c402b1f0842396c04b90c028,0x1d504fbb0941bc9e09204fbb6c401dfc5c404fbb484019c978654b68604fbb3,0x1d3d502b8aae78d910382ceb4ad8106fcc5b3ecd5029c8eb4ac8101ce88ccd2,0x190a0a665f0c40495a08404dd801bc6c04fe0c02b13cf808003df4106b7c784,0x104fb96c401df85c404fb94847497863ee68604fb938404fb928404fb918412,0x185b3ecd101ebceb4ac855e88ccd2d57888ccd2d104fb90941bc8e09221a098,0x10d8a80800e06b8a7de83d501e8aae78d9103bdaeb4ad8105a485b3ecd501b8,0x1ee19d6808003b90ec4808003b514ac808001f2099a808001ee520d8a808009,0x101ee099a808001ea1998808003b90e86808003b514ea808001f209d8808001,0x18001ee0a96808001ea18da808003b90dc8808003b515a8808001f20a968080,0x10a13c48c8013c486c014189c808003b90d8a808003b515e6808001f20ad480,0x1e6e28404e6e18410ed80a604e6e0844fa6c03980c0250bef80800b09e7c080,0x1909204e6e6c402e4f58202b3b4c402b3b484029987860197e68604e6e38404,0x14106e4a3c89dd508b386dcd3d504b28ae78c9104b9eeb4ac8104e6e0941ad7,0x1e38404cee284018a9184119690a604cee0843ff6c030b0c0261781808003b9,0x1809204cee6c447c5c2028fb58204cee48402d5a3dc01a887860293868604ce,0x12806c2c3c89dd5088986dcd3d507faeae78c9101bceeb4ac8104cee09419d2,0x1f68604e2c3844bd486049782840497818410dea0a604e2c0845096c03780c0,0x18104f6c0941baeb09204e2c6c402e2e5820280b4c402e2948402a4b786019d,0x1a4e89dd572c6f9e3dd4ccab5f3dd06cda7de83d504c8eae78c9104a2eeb4ac,0x1ffd28404ffd18410a090a6029790c402e8c08404dd8041a6c04690c02907a6,0x1ffd0941be1c09204ffd6c401ba858404ffd48401c9e7866d868604ffd38404,0x103c1aeb4ad8105c4a2da9cd502ce8eb4ac8105c7a6bed3d503be86bed2d504,0x101c3e2da9dd50393cae78d91]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c14 : check b14 d14 = true := by decide +kernel
end

section
private def b15 : Box := ⟨![18284544,27426816,18284544,18284544,41648128,0,0,101580800,130023424],![36569088,54853632,31490048,36569088,54853632,54853632,18284544,105644032,130785280]⟩
private def d15 : Tree := packed [0x103b514ac808001f2099a808001ee520d8a8080090c8e80800e189c80800b41,0x18003b90e86808003b514ea808001f209d8808001ee19d6808003b90ec48080,0x1808003b90dc8808003b515a8808001f20a96808001ee099a808001ea199880,0x19c808003b90d8a808003b515e6808001f20ad4808001ee0a96808001ea18da,0x1b283c404b2828404b281840fd6f0a604b280c421cc800198c6c03080c02618,0x1809418b1f09204b286c4038ab58201caa4c402e7d48404d3c78602c1d68604,0x1c036b0c02906d6e1c68dd508a2858bf3d509a78ae78c9101caaeb4ac8104b2,0x1a2f6862de3c404adf38474948603e7d28403e7d18410c690a604dbd0845486,0x1ac8104faa0941bc3c09204dbd6c402f5a582029cd4c402bf848402adc78601,0x184e89dd501b086f9e3dd75aab5f3dd05e2e7de83d504db8ae78c9104c8ceb4,0x104c5d284058ea18410cfe0a6058ea08457b6c037d0c02419988080034107d7,0x1d3d503c384d8d2d5058ea0941cb2f09204c5d6c448e684058ea484058ea384,0x103d7a0b3edd505818eb4ad810497c0b3ecd505d8ceb4ac8106c5a4d8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c15 : check b15 d15 = true := by decide +kernel
end

section
private def b16 : Box := ⟨![18284544,0,18284544,36569088,28442624,0,0,101580800,130023424],![36569088,73138176,36569088,73138176,54853632,54853632,18284544,105644032,130785280]⟩
private def d16 : Tree := packed [0x111f6808001f2099a808001ee500d8a80800911b8808002ab11b88080029142,0x1b910bc808003b512b4808001f209d8808001ee19d6808003b910fa808003b5,0x101ee18da808003b90ffe808003b512f2808001f20a96808001ee1998808003,0x113c48c8013c486c014189c808003b90fc0808003b513b0808001f20ad48080,0x1e6c00694c037e0c02411f6808001f2410d8a80800b1a9480800c04ae80800f,0x1d7858204eb94840296b78664a68604eb938404eb928410b380a604eb90c460,0x108a8c78ed3d504ace79abc9105a2aeb4ac8104eb90941aeff09204eb96c402,0x1108ec0a604e0b0c45ec6c013e4c036e0c02415e6808003b94106dc84868dd5,0x1b4909204e0b6c402d1958204e0b48402fcd7860189968604e0b38404e0b284,0x1914206cd84868dd50896878ed3d505f9a79abc9104abceb4ac8104e0b0941a,0x1758605999284528604a0a670c402c396c010c02608dc808002ab08dc808002,0x116aeb4ac811ce1a798d29105a0a0941d93f09276c479860999b68605999384,0x11a9480800c02e6d5f5ed0abde09b9bef06c3cded95028eb4ad810ee3cdecd5,0x1b0c472a6c02e90c02411f6808001f2410d8a80800b08dc80800e08dc80800a,0x1a5c20188a58204e6c48402aca7866c968604e6c38404e6c28410a380a60480,0x1a0c78ed3d504d8c79abc910585aeb4ac8104e6c0941ad5f09204e6c6c401cc,0x1b28410ad80a604aac0c46bf6c031f0c02715e6808003b94106d5c4868dd508,0x104e9b6c47df5c201ff85827bc88603edf4c40291e78662d68603edf38404e9,0x17ce0b5f3f5069ae78ed3d504a3c79abc9106908eb4ac8104eae0941aedb092,0x104e8c2c40f95f0a60489f0c4018fc6c02f80c02807bb84868dd57ce0b683f5,0x1a092569c8602c9c6c4029f968453b58404e8c48402d2e7865bc68604e8c384,0x1d506e8a3cdecd104c6aeb4ac8106f4e5e4d3d501b5c5e4d3d104e8c0941ae1,0x1038dc0c401efa08469d6c02ee0c02905a5c5b3ed9501f7accddd8534c3cdec,0x1c404fce4840180e786018ce68604fce38404fce2845eb28619a1840fd5d0a6,0x1deeeb4ac8106f0a5e4d3d503f7a5e4d39504fce0941bd1e0925ebc8604fce6,0x1dc80800291420389c1e79dd503e0a1e79d950281c79abcd102f0aeb4acc104,0x1feb2840982c81bc18401bfa0a63ce0c402abb6c004c0c02708dc808002ab08,0x1910685f09421cb8092098c863ce6c43ce4840398a78603b7b68605feb38405,0x19b9bef79c1e79dd50b92a1e79d950199ceb4acc1059caeb4ac8111e08798d2,0x10b92a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c16 : check b16 d16 = true := by decide +kernel
end

section
private def b17 : Box := ⟨![23363584,0,23363584,0,28442624,0,18284544,101580800,130023424],![36569088,13713408,36569088,18284544,41648128,20824064,36569088,105644032,130785280]⟩
private def d17 : Tree := packed [0x16886c041c0c02e0ea58080019d10db808001f20ea5808001ee430ea5808009,0x1c403b7f6c60bd3c402d3838402bf82c402e7a2c603afa1c403afa0c417dc80,0x10191d199d2d70e928eb4ac8106c5e0942197a092069086c401959ac60581b4,0x1d3b501d7aa8093b505bdb299d3a506dd869cd2db1ab2f2aadb049785bdf2d7,0x10b938283add554cbf9d5a160acf7b5892287d9ccd501f8e5bdf3d502eea899,0x102b7e2c402a8c2c602def1c402def0c45e86c008c4803fe0c02a03a2c0800a,0x18106e8e09425f0b0920587b6c43af5c20587b4c402cfd6c60294d3c4239384,0x1ebad04e7a1e7b3ad01b2c0b682f7039ec2e7e2df05bde68d82db0fa9aeb4ac,0x1808001f2410ea580800b0d98e3a3add501aec6bfa3d5059dabe7b3b50aa3ce,0x1e3c402aee2c402a782c60381d1c402ccd0a60381d08467a6c034d0c02a10db,0x1909423a5a0920399b6c4028fb68464fac601b785c204c3e4c402fa86c602ae,0x1a1c1e7b3ad03b5c2e7e2df04c7c9b2f2db0198d199d2d70ec1ceb4ac8106ad,0x102848033d0c02a10db80800d0bd0a283add503f8a5bdf3d504aaa899c3b503,0x10588f4c402dff6c602a983c402a982c402d192c602b7e1c402b7e0846ae6c0,0x103ecd2f2aadb1091eeb4ac8106dfc09425bd8092039db6c401ebc6845f95c2,0x1f3d543cbe7c3b504fcabe7b3b504d281e7b3ad01d180b682f704d4a7b2d2db,0x1a181840ce8b0a603ddb08406b6c01f94805bb0c02d0cf7a283add5028685bd,0x101c0e5c204c3f4c40184f68603b4e38402c892c46cd2845ca28602bcb1c401,0x18be7b3b501b8c2e7e2df51a9b2f2db04e3f0941ac7b0921087c09804b9d6c4,0x18aca94ccc105aae3a3add5018ac79bdd95068886bfa3d5018f8be7c3b5018f,0x10196c08095d501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c17 : check b17 d17 = true := by decide +kernel
end

section
private def b18 : Box := ⟨![23363584,0,23363584,0,28442624,20824064,18284544,101580800,130023424],![29966336,13713408,36569088,18284544,41648128,41648128,36569088,105644032,130785280]⟩
private def d18 : Tree := packed [0x1d0c41dcc803da6c059c0c02c0ea58080019d10db808001f20ea5808001ee43,0x1f3c4c402fb84846796860487b3840487b2c445f2c604a8d1c40eaec0a604a8,0x109c18ae78d817f8eb4ac8105b3b0941e8190922afcc605a286c40384e5c401,0x1a5bdf3d522e399d3b701abb3cb93b53ca69cd2db6ed2f2aadb018ad199d2d7,0x109c187d9ccd504dd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c18 : check b18 d18 = true := by decide +kernel
end

section
private def b19 : Box := ⟨![29966336,0,23363584,0,28442624,20824064,18284544,101580800,130023424],![36569088,13713408,36569088,18284544,41648128,41648128,36569088,105644032,130785280]⟩
private def d19 : Tree := packed [0x1846596c038d0c02b10db808001d10ea5808001ee4210db80800d03a2c0800a,0x102ecc6c602c5a3c402c5a2c402ecc2c602c5a1c408ff90a601a680c4019f90,0x1a7acc109b3eeb4ac81068cb09421efc0923bacc604f6c6c469b4c404daf484,0x1c5bdf3d503cc93cb93b502b2b3cb83b5019080b682f703d2d3cb92d703c48a,0x1c02d0ef2c0800e04ae80800c0ea580800b07aaa283add503c488d4dd9504ee,0x1e4c402a396c602d6e3c402d7c2c4018a82c603f0e1c403f0e0c44fb6c04fb0,0x1c10af68eb4ac8106c8a09424aef09204c9b6c431a6845aaac601d1b5c404c1,0x1f2a3b505af82c093ad07e1c68d82db11c5bdf2d70282d199d2d704ad8aa7ac,0x108a8e283add501c09695b504abc7f89d9504edb5f58901c5a5bdf3d503d4ad,0x103fde3840488d2c40190b2c6049781c405d0e0a603f0c0c43ce6c05280c02b,0x105df90941ff4909201f09c8603b7a6c459cb8604abc5840593c484019ee6c6,0x199c3ad01bfcbf9c3a903ad868d82db0c8ee8a0ecc148eeb4ac812aa9dbc2cb,0x1e1f08448a6c038d0c02b0adc89f4dd9502e7a5bdf3d502c093cb83b50390a8,0x1f7d48402ce978601abf68604e6e38404e6e2c415c2c804e6e1c4118090a601,0x105a3e8c0dcd504a2eeb4ac8104fdf0941bd7c09212ecc604f2a6c404c4c404,0x1a2c5bdf3d5178399c3bd13f3cb83b51782e7e2df059ca9818d9107cae78d81,0x1ddd0a603bb80c42b86c05080c02b0cb4e0800e0ef2c0800e02d98283add507,0x1843a9b86059b8584059384844a96c603a1b38403dcc2c46bd2c603bb81c408,0x10cc7aaa7acc102a38bf1d2cb05e9c09420add092019080980185f6c403a0e6,0x199fd95748399c3dd0193aed3f3b503c2eed3e3b57d89a7cbad02808399f2df,0x1d38404cee2c43fa2c6048fd1c404d6b0a6048fd08422b6c056c0c02b0bd388,0x120f6b09202c490983a9c8601c5f6c402cef68405d5b58404d2b48416c60382,0x18291c093b57ea7c093ad0ca399f2df0beda9a48cc105e0e8f5d2cb05f6d094,0x1a602b4b08417b6c0018af0c02a0beda9989d9540c399d3d702e5f1c0a3b503,0x1c68434ab8605d1858404f3b48401d793840287e2c406b1c40281b18403c8c0,0x10c8ac8a0ecc16cc3c7f2e30289a5f982cb05d180941fa5d09201aeac86048b,0x181039af0bea3b503aeacddd2d701f5a399c3bd02e3e399d3b70ba28ae78d81,0x1a08463a6c03b80c02b10db808001d10ea5808001ee4210db80800d24eddffc,0x1a5b6c605c3c402edf38402f3a2c401dfb2c645f28602f3a1c40aa2b0a602f3,0x1c98aa7acc10996ceb4ac810684809421c0f09204e386c435d68405abc4c402,0x104f5c5bdf3d5039593cb93b501dbb3cb83b501b180b682f70399d3cb92d703,0x14cc0c02c0ef2c0800e04ae80800c0ea580800b0792c283add503c988d4dd95,0x18401a7b6c603b483c403b482c44d82c6048eb1c407ddb0a6048eb08438e6c0,0x1ac8105f7f09420fda09201e2e6c402f8d684198ac611ba8603f2858404f994,0x1f2a3b502b982c093ad019a82e7e2df03ede9b2f2db09c38aa7acc103a3ceb4,0x1aab0843cc6c051f0c02d01d8c283add509c387f89d9502b385bdf3d5038aad,0x18404e5848436f6c60396a3c404a3a2c436f2c604a3a1c407c6e0a678f0c403,0x1a4a9dbc2cb05ea909420b1a09201be8c8602a5f6c401fdc6841abb86048cc5,0x1bd02d5b3cb83b50aeb8ae78d810aeb86f4acd534e8a0ecc101beeeb4ac8104,0x110f8c0a604e4d0843ed6c03d80c02c3ba399c3dd0380a5bdf3d502d2c399c3,0x18402b6978671b68604e4d38404e4d2c401aec38637e28601f681c402eed184,0x1fc8eb4ac8104e4d0941acbb09202b086c402b4d6840efa8601c4c58404e4d4,0x1d5079ca7d3fd95498ae78d8103a6a7949cd5028fa8c0dcd102b08aa7acc101,0x1840a87c0a603d880842af6c04cd0c02c0cb4e0800e0ef2c0800e06c0a5bdf3,0x104ed85840595a4844bc68603a3c38403b8c2c41fb2844bc2c603a7e1c43091,0x1aaa7acc10282abf1d2cb05e280942083f0926ab0983486c403efb68446ab86,0x1c48899fd9501cda399c3dd01c8eed3f3b503b4aed3e3b501b3e399f2df0cd0,0x1e3c62bc2c63ef1c403efe18406c880a63ef0c403efe0842786c052f0c02d0b,0x102c2f09820fc8604aee68405a1858404d1a48420f6c602f5838404aee2c41a,0x10396b1c093b535c7f7ccc50b83a9a48cc1059e88f5d2cb05e6c094209db092,0x1bc8032f6c04d90c02e0bb8e9989d954cc399c3dd3ee6bfa3d502ccf1c0a3b5,0x185a48402b8a38404adf2c455f38601e191c402cce184068f80a604adf08405,0x1f982cb05eac09420b2f09202b1f09843bd860187bc8604adf68404df958404,0x1eae78d9101abe9bacd85088faae78d8108b4a6f4acd503a0e6f4acc505bae5,0x10191a0b5f3f520c2e7e3d702f982e7ebbd02d5c2e7ebb703a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c19 : check b19 d19 = true := by decide +kernel
end

section
private def b20 : Box := ⟨![23363584,13713408,23363584,0,28442624,0,18284544,101580800,130023424],![36569088,27426816,36569088,18284544,41648128,41648128,36569088,105644032,130785280]⟩
private def d20 : Tree := packed [0x1c02b0ea58080019d10db808001f20ea5808001ee430ea580800909f780800e,0x101f7c28402c0e2c602ecb1c407d2b0a602ecb0c41aac8079e6c004c4803780,0x105f9b0942185c09205ada6c401cde58205ada4c40398f6c60294b3c41d82c4,0x1d3b502b0aa8093b501b08ce7e2db2df199d2d704d3f3cb92d70daaeeb4ac81,0x1808001f2410ea580800b09e7c0800a0ad7c283add504b6e5bdf3d50481a899,0x1b4d2c401eba28603b9f1c408c4d0a603b9f0845ef6c007e48035e0c02a10db,0x1c7e09203b4d6c401f0d6842cdac60285d5c204f8d4c402f0c6c602b4d3c402,0x1a3b502e48899c3b503d6c2e7e2df028accd892db0cdaaeb4ac8105eea09420,0x16696c004948030d0c02a10db80800d0a978283add505d0e5bdf3d502a48a80,0x1a5d4c4038df6c60297f3c40297f2c402bdf28602e7e1c407dec0a602e7e084,0x1f3cb92d70db2aeb4ac810681c09421b2e09202e2a6c402c3b68401dbb5c205,0x104dcc5bdf3d503e4ebe7c3b502b78be7b3b55da0b682f7019feba7f2db049e,0x1c28402a491c402a6e18410e690a604caf0842ff4805ba0c02d0adda283add5,0x10aded09804caf6c40bdac601c385c203d784c47bb4840eb68604bcc38404bc,0x1e7b3b50be2e7e2df10aeb9f2db0cccd892db5daeb4ac8104d790941a80d092,0x10284ca93fcc104f783a3add50284c79bdd9507b1e6bfa3d515ebe7c3b515eb,0x18408bf80a603d4f0845d86c00ee48035c0c02b10db808001f2410ea580800b,0x184029185c20581e4c402cee6c602b393c402b392c401acf28617e1c403bd91,0x1f299f2db01e0effdb2db0d97eeb4ac8105fa9094218a909202cfd6c402b296,0x10ac8a283add504f4a5bdf3d502adca80a3b502efe899c3b503b3e2e7e2df62,0x1f2c1c402829184058c80a604f4d0840192b6c00284801cf0c02c10db80800d,0x1cac6029bb5c203e384c402d8b6c601b8a3c401b8a28404e5938601d9a28602,0x104e6af9cc2db09caaaadcc8505dfceb4ac8105ccf0941f8ea0920490c6842d,0x12b0a8fa283add503f985bdf3d502aaebe7c3b502aaebe7b3b50292cecbb2db,0x192e28401a0938619e286049ed1840be8e0a6049ed0843686c022e4803ee0c0,0x1cfc0941f9db092029fe6c401c5d68401f3d5c205cfc4c452d6860392e38403,0x102bcebe7b3b501a6e399f2df0297f299f2db02c0aaadcc850aaeaeb4ac8105,0x1f20ea5808001ee430ea58080090abc83a3add502b1a6bfa3d502bcebe7c3b5,0x1e1841086a0a604c4b0c442bc805d96c04ee0c02c0ea58080019d10db808001,0x102a595c404f0a4842c86c8049fd38404c4b28446a38648b2c60198c1c403ab,0x1cae78d8108e087cddcd50196ceb4ac810594d0941cd6a0922becc60594d6c4,0x1800a05df85bdf3d55893cb93b554d199d2d74c93cb92d7018cc88dbd8507d3,0x1f8d08443c6c038c0c02b10db808001d10ea5808001ee4210db80800d09e7c0,0x129f6c802cbf38438f2c4048bd2840399f386019bf28604f8d1c41086f0a604,0x1cddcd503f8eeb4ac8104f8f0941bbbd09204f8d68429fac648b5c404c4c4c4,0x1d516e0b683f516e0b5f3f506e2e5bdf3d5688ba7f2db06b3e88dbd8506b3e7,0x1c1c403adf1840ab3a0a604acc08430d6c048b0c02d0ef2c0800e01d0a283ad,0x11ffbf09203f8c68461db8604cbd584059ac48403bfa38402f782c428d3867e,0x1bae88dbd8522a7cddcd50cb18aa7acc1018ec0a8d2e75b8aa8d2c505e1d094,0x1dd02e3b1c0a3b501e1d1c093b5118399f2df02e8eeb9f2db0986c88dbd9502,0x1048691c40984d0a603d1808406cc803786c04ec0c03002a19eadd922c399c3,0x19209dd8601819c8604ca86840488f58404b6a48404b9b38402c6e2c431b286,0x1b4ac9129aeb4ac815ae5a8d3a57ae8dbd2d50486cf9cc2c705fbc09420cf80,0x10bebcae78d8109aec5c79cd511acaff4c901f4c5c79cc50dca9cb4c302938e,0x1d08449d6c039c0c02c03e5a399c3dd05c399c3bd02feeeb9c3b906c88dbd85,0x18403e5f4c403e5f3840397c28402c7a38601beb1c403f0a1840cdac0a605ae,0x1ac910ec9a1d2d502e7c9a1d2c505b0e0941df2c09203f886845cba8602afa5,0x1e6e0fd8505baeae78d810895e6a0ccd518aaa7acd10186c6a0ccc502aceeb4,0x101cae0b683f501cae0b5f3f50391d299f2db05a6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c20 : check b20 d20 = true := by decide +kernel
end

section
private def b21 : Box := ⟨![23363584,27426816,23363584,0,28442624,0,18284544,101580800,130023424],![36569088,54853632,36569088,18284544,41648128,41648128,36569088,105644032,130785280]⟩
private def d21 : Tree := packed [0x1019d10db808001f20ea5808001ee1781808001b7440ea580800909f780800e,0x18401dfd28603bba1840ca0f0a603bba084319c807ca6c02fa0c02b0ea58080,0x19af6c425a5c202879582059af4c464b6c87ba68601f0e3c401cab38403bba2,0x175ea8093b544d199d2d702faf3cb92d70baf8eb4ac8105b8a0941e9bf09205,0x101b7420ea580800b0d8a80800f098de283add506bbc5bdf3d502c9c899d3b5,0x1e28603a8c1c40bded0a603a8c0846896c032a0c02910db808001f217818080,0x1a7a68401fac6029cf58205a5b4c445c6c801b9a6c603a8c3c403a8c28401fe,0x181c899c3b558ece7e2d703a591e6b2d70bd5eeb4ac8105c1f0941ed1a09205,0x1a603a4a0844996c035c0c02909ace283add50690e5bdf3d502f8aa80a3b501,0x1c419c6c801ed968601f6d3c401add38403a4a2840286d28603a4a1840bcfd0,0x103a4d299d2d70b828eb4ac8105d4e0941fbaa09205aaf68401f5958205aaf4,0x1b74109be83a3add505d5c6bfa3d502ffcbe7c3b5018debe7b3b568effdb2d7,0x18404a0d18429b1860e9f80a604b2a08426d6c01fb4804bf0c02b15e6808001,0x105bb80941eabb09204b2a68402a8b58404a0d4c401c4d3c402dc838404a0d2,0x1ed8504f7aeb4acd152e8c0dcc3018f8eb4acc104eb8eb4ac8102ecc798d385,0x1a0c02901e3e0b683f502b082e7e3dd0291c2e7e3d705fee3cded9503f4a3cd,0x1fbf38475d28476c3865a828604fbf1840fe2c0a604fbf0841cdc806986c033,0x1d2c504fbf0941bccb09204fbf6840197ea860187a58402c4c4c402b7b48404,0x1b3ed9501b5a4f48cc505fceaa7acc102c9aeb4ac8107e9a5b2d3d50187e89a,0x107e9e5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c21 : check b21 d21 = true := by decide +kernel
end

section
private def b22 : Box := ⟨![23363584,0,23363584,18284544,28442624,0,18284544,101580800,130023424],![36569088,54853632,36569088,36569088,41648128,41648128,36569088,105644032,130785280]⟩
private def d22 : Tree := packed [0x1808001f20ea5808001ee430ea580800909f780800e06c580800a0d8a80800a,0x1c602cfb1c409a3a0a602cfb0c407bc806d86c031b0c02c0ea58080019d10db,0x1b1d5c25ba58204f2d4c40ba786038b868602cfb3840299e2c435e284038582,0x1d3cb92d716cae78c910c82aeb4ac8105d4b0941fb8b09205d4b6c461eac601,0x103a2c0800a09de8283add505e4a5bdf3d504c6c899d3b501e3b199d2d704a6,0x10384b1c40adee0a60384b0845de6c033f0c02a10db808001f2410ea580800b,0x1f5c2699582059fd4c401c484029ce6860384b3840384b2c401f4e2c6288286,0x10490a2e7e2df29b199d2d70c95aeb4ac8105d7f0941fcc809205a196c401aa,0x1c02a10db80800d09dfc283add505f8a5bdf3d502ae8a80a3b5028bc899c3b5,0x102ecf2c40be2c802adc28602ecf1c40a8bc0a602ecf08404abc06486c02f80,0x105dfd0941ff6d092049cc605a1f6c4028785c205a694c402b9a68602ecf384,0x1f3d503a1cbe7c3b501d18be7b3b57380b682f703f793cb92d70cb4ceb4ac81,0x1e2c802f1f1840eef90a603fae0845696c027a0c02909f8e283add505d4c5bd,0x1f09204e0b6c402afa5c204e4f484038b978602bb968603fae38403fae28465,0x1b3b512e0b682f701b8e2e7e2df0696aae78c9104a0ceb4ac8104fba0941bc8,0x104d3c08462b6c026d0c02a07d383a3add50781e6bfa3d579ebe7c3b55aebe7,0x104d3c384019d82c403b6c284029fe3860188828627b1c404ac91840fc9a0a6,0x19419ec909204d3c6c402a3e5c23fd58203e6b4c46d9484029fe78601888686,0x137f0c02d06d1c3a3add5089c86bfa3d504bfc9bacc9504e18eb4ac8104d3c0,0x186049ac384049ac2c40293b1840dadb0a6029680c40284c0845486c003b5c0,0x1ac8105c2f0941ed7a0924dac86049ac6c401fb9584049ac48401db878642e6,0x1b38ae78d8105e8c6dadcd50480c6dadcd14acaa7acc552aaa7acc102e2aeb4,0x1e6c03180c02b01f380b5f3f502d182e7e3dd02cbe2e7e3d704d2e79abd9506,0x18bf3c402e7938404f38284018fd3863a928604f381840fc6d0a604f380845e,0x1f380941b9bc092038cc6c401e6d684019ba4c403d7e484028e87867eb68602,0x1d505cce4c0ed95029fa88dbcd553aae78cd101a9cae78c910584aeb4ac8104,0x1dcf0a604fa80846f96c033d0c02910fa80800b4101c183a3add508a5a6bfa3,0x1e0c4c40399c48402b0978601a4a6860482c3c477d38404fa828404fa81840f,0x1ac8106abc5e4d3d502f5a5e4d39504fa80941bc2c09203d4b6c401a5d68401,0x103c8e1e79dd503d581e79d9504c18eb4acc104e0aae78c910188ceb4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c22 : check b22 d22 = true := by decide +kernel
end

section
private def b23 : Box := ⟨![18284544,0,10158080,0,41648128,0,18284544,101580800,130023424],![36569088,24887296,31490048,36569088,54853632,13713408,31490048,105644032,130785280]⟩
private def d23 : Tree := packed [0x1b90ec4808003b50d8a8080019d14ac808001f2099a808001ee530d8a808009,0x101ea1998808003b90e86808003b514ea808001f209d8808001ee19d6808003,0x18001ea18da808003b90dc8808003b515a8808001f20a96808001ee099a8080,0x1c486c014189c808003b90d8a808003b515e6808001f20ad4808001ee0a9680,0x1c048f6c04fe0c02a0de7808003cf1589808001f24209f780800b13c48c8013,0x13ca6c63ee3c403b9c3840382d2c475d28404b4c1c40d97f0a604b4c0c4289c,0x1c787f392df0bc48eb4ac8105bce0941eb5809204b4c6c402cab5c205bce4c4,0x18dd5158ab5f3dd01ab85f6abdb0c8396c3d704a0868da3d50392b3c5d39501,0x11cc6c00ff48056c0c02f08dc80800c05f7c0800a18f9808003b94109d3c2e6,0x13ce48403d1b38403f5b2c40df3c603a2c6048ab1c4048bc0c417bcc001fc80,0x1f9908fc2cb05c4a0941cf7f09216c0e0980488a6c459fac64bc5c202f884c4,0x1d503c5a592a3b503a4d1caf3a502d6af95e2db47c99192db01fd86c9a2d704,0x12b0fa180800902fbe0800a0a9c84aafdd51be1cf95a550edd8f58919caa68c,0x19cd2c401eea2c603ccd1c40bc890a603ccd0c40ebcc049d6c004948042e0c0,0x18e909205baf6c432aac601fce5c2038684c40282c484029ea686039cd38403,0x188e3b501ede382b3b503dcc4afe2df6086e092db0acd8eb4ac8105cce0941f,0x1e0a604bcb08432bcc00cc6c059b0c027099e83bbddd505f586d3a3d501ea83,0x102b4a5c204bcb48405978602e68604bcb3844c82c403f0b28404bcb1c410db,0x107cea7acd3d50aaae78c9104bcb09418ec80920da1b0980381f6c401bac684,0x103e28604f4f18411cff0a604f4f08408fcc035f6c04ac0c02c069384aafdd5,0x1c60287c5c20197e4c403dd948401e197867db68604f4f38467d2c4048da284,0x183e9ca9c9503c2aae78c9102fdaeb4ac8104f4f0941ba5c09204f4f6c40baa,0x10a08dc80800c0183e8b6dd810183ebebccc105e7c4aafdd5089187acd3d501,0x1c40ad2d0a60493d08416fcc03fe6c00c84804b90c02a0fa180800908f3a080,0x19204ecc6c401ffe5c205a184c401f0d6c602fbf38402fbf2c458f2c60493d1,0x1b502f7e4afe2df01cfb38fb2db60cbc1c2db0bf4aeb4ac8105e5e094209980,0x1c00db6c074c0c02c0aafc3bbddd503d5c6d3a3d502a2e388e3b502a7c382b3,0x126b4843cc68603e8b38403e8b2c404a581c40ea1e0a630e0c403f4a0842ccc,0x1a3b5798bc1c2db04e180941ab790920ecbf09804a586c401df95c2049184c4,0x182f4d3dd05b384aafdd501a0e6f6ed953e84afe3d7059fe7acd3d5019e8592,0x1841e9cc03786c00ec4804ea0c02a0fa180800977a096bdd501a0ebc0bcc178,0x1a7f4c421848462b68603c1938403c192c403f8e1c42ae1840ccbb0a604a3c0,0x1b3b502b4e7a1f2df0be98eb4ac8105d280941fab909204a3c6c4029995c205,0x1c0800d0aa5e3bbddd501c4e1ecd3db02fbc6d3a3d50285e388e3b50289e382,0x1da938403da92c404f1f1840decd0a604f1f0842afcc02ea6c051b0c02916b3,0x1ac8105baa0941ea7809204f1f68402c1b5c201d4a4c4039dd4840197e68603,0x18cc5fcd3b501a38592a3b566e3f092df54b3d7a2db01dbad9992db0aa28eb4,0x1c050a0c02e0cbcc08003cf0cbcc08003b54208eee3a9cdd506a1e6c4a3d501,0x1e3968603d8b38403bce2c43ba2860580a1840ec1a0a60580a084208cc02b96,0x18509e3aeb4ac8105c4f0941beaf09205b6968401bc85c204d694c465b48401,0x10288e29d93b56bc2ab92df02c2c4dfc2db0a8becd2db2e88b89da173efb4f5,0x1c0c02807e3c3a9cdd53ac18ebcdb1ac8a3acd5069e86c4a3d501bdc38eb3b5,0x18670a68604f3838404f3828404f3818411c9c0a604f3808411dcc03a86c049,0x1ac8104f380941b9bd09203bb96c401b7f68467a5c42d94c404c5f48401cff7,0x10897c7acd3d506e5c4e0dd9502fecae78cd121aae78c9104e0eeb4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c23 : check b23 d23 = true := by decide +kernel
end

section
private def b24 : Box := ⟨![18284544,24887296,10158080,0,41648128,0,18284544,101580800,130023424],![36569088,49774592,31490048,36569088,54853632,13713408,31490048,105644032,130785280]⟩
private def d24 : Tree := packed [0x1b50d8a8080019d14ac808001f2099a808001ee13b0808001b7570d8a808009,0x103b514ea808001f209d8808001ee12f2808001b719d6808003b90ec4808003,0x18001f20a96808001ee12b4808001b7099a808001ea1998808003b90e868080,0x1808001ee11f6808001b70a96808001ea18da808003b90dc8808003b515a880,0x1800a13c48c8013c486c014189c808003b90d8a808003b515e6808001f20ad4,0x14bc6c004c5804880c0280de7808003cf1589808001f24209f780800b11e6c0,0x105a1f4c403de838402b2c2c401abc28403de81c40cbff0a603de80c42cacc0,0x19193c5d3950dc18eb4ac8105d3d0941fb4a09201e7a6c401f6d68403a695c2,0x1f9808003b9410ba7a2e68dd503c2eab5f3dd0280c396c3d701898ec5d3d503,0x1bcc019dc805c86c001948045a0c02a0fa18080090eeae0800a08dc80800c18,0x1f5c20583d4c401ad96860399f3840399f2c404c781840bbec0a604c7808420,0x10289c4afe2df5190a2a2db0bd28eb4ac8105ddc0941feb809204c786c402ae,0x12c0a91e3bbddd50289c49d83db03fdc6d3a3d501e7e388e3b501ebc382b3b5,0x103f2f28441a1c403caf1841d81860ec8f0a604c2a084259cc00896c073c0c0,0x104d5e09419f980920df1c09804c2a68401fdc5c204bf84c40c868603f2f384,0x1c4aafdd505c7a7acd3d50198a592a3b532d0a2a2db5aa5f49d856caadad283,0x114ac8007b6c027c5805fa0c02c78e0a18dd55aabbdacc10193a0cec3dd05d3,0x101a0d5c4049184c4049183840481f2840fa38604abf1840eb3b0a604abf084,0x102eaec92d535caec92c51ea1c492a704bb809418e490920ddec098048fe684,0x181d193db04f0a7acd3d552b2ad93d506e0e4d7ad9501c4d7ad8574c8849395,0x1f3c28403acd18411cba0a604f3c08414ccc04aa6c040b0c0281ea195e3dd54,0x1f3c0941b9eb09243c6c404b0968404f3c48402a3a786019da68604f3c38404,0x19504c6cae78cd119aeb4acc10583aeb4ac8106ef8696d3d50290c696d39504,0x1070ed3c08001c11189c0800295098ac08001b84502f882a7cdd5048be2a7cd,0x10e84f0a603fce08416fc8006b6c02d85804c80c02719e5c08003b90ee38080,0x10d95d09803fce68403ee858434f4c403c7f48403fce38403fce28403fce184,0x1dd14c4f1b3d709b2b4d3d505ddc3babd9506dda789d3950487809416c38092,0x114c6e283]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c24 : check b24 d24 = true := by decide +kernel
end

section
private def b25 : Box := ⟨![18284544,0,10158080,0,41648128,13713408,18284544,101580800,130023424],![27426816,24887296,31490048,36569088,54853632,27426816,31490048,105644032,130785280]⟩
private def d25 : Tree := packed [0x119d6808003b90ec4808003b50d8a8080019d14ac808001f2099a808001ee53,0x1ee099a808001ea1998808003b90e86808003b514ea808001f209d8808001ee,0x101ee0a96808001ea18da808003b90dc8808003b515a8808001f20a96808001,0x113c48c8013c486c014189c808003b90d8a808003b515e6808001f20ad48080]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c25 : check b25 d25 = true := by decide +kernel
end

section
private def b26 : Box := ⟨![27426816,0,10158080,0,41648128,13713408,18284544,101580800,130023424],![36569088,24887296,20824064,36569088,54853632,27426816,31490048,105644032,130785280]⟩
private def d26 : Tree := packed [0x10d90d0a604a480c427ccc057b6c04aa0c02a0de7808003cf1589808001f242,0x1f6c402ca85c20593f4c40183f68603f6938403f5f2c422845682c604a481c4,0x199e7f392df4f849692df5bed9fb2db0acaeeb4ac8105bac0941ea8b09204f9,0x108ee82e68dd506dea68da3d572cbfaa3b501c986e7b3b501]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c26 : check b26 d26 = true := by decide +kernel
end

section
private def b27 : Box := ⟨![27426816,0,20824064,0,41648128,13713408,18284544,101580800,130023424],![36569088,12443648,31490048,36569088,52314112,27426816,31490048,105644032,130785280]⟩
private def d27 : Tree := packed [0x1d7f0c402ecc034f6c01394804780c02f0fa180800902fbe0800a08dc80800c,0x104d086c425f5c40598b48401edf6c602e5c38402e5c2c47bb2c603d7f1c403,0x1c9a2d70e90b582d7188bdadcc10a9f8eb4ac8106bdb09422b1f092078ae098,0x10ea9b6ecd537a6d3a3d504e5ebcbf3b505cb83ab83ad07afe6e092db01e286,0x1c043f0c02c16b3c0800d0bf883bbddd521abaff5a11888d4dd9537aee88589,0x1c404c4948402b8d6c602df838402df82c401d6e2c603c181c403c1808443f6,0x1ebdadcc10c8d8eb4ac8106ddb09425b1c09201d3c6c403c496846ccac657b5,0x101b5aaeb9bad04eb85b5f3ad18e2ccf2df0782859fd2db0394f080c2d702b9,0x10cbcc08003b5420abde3a9cdd502b9e8c1fd9501cea6c4a3d502e8acd2a3b5,0x1f38402d592c454b2c604e781c40fc8d0a602ff90c44dc0c02f0cbcc08003cf,0x1e6c402daf684019b9b8647ba86019d85c405cad484019b97c6029796c603fa,0x1b2a7c8b5a102e2eebee58905d2ceb4ac8105f8c0940cba809209f6e09802e2,0x102b6aa99a4d308bda6c4a3d501adadcca3b501f2a9dd93b50385c4dbc2db05,0x18001ee4116b3c0800d0fa180800979e3a9cdd504fd85b8c4d7039888a3acd5,0x1e2c402a7b2c6038aa1c406d0b0a6038aa08410bc8068d6c032e0c02b0ae3c0,0x1f3809205b1d6c430aac601cba5820581a48403c8e6c60194d3c454938401e8,0x1cbf3b503dea2ccf2df02c387f382db70b080c2d70da2eeb4ac81068d809421,0x18003cf0cbcc08003b5420af2e2bafdd504bde5eaf3d503f5cbe3e3b502bbcb,0x16b82c605d3e1c40ba0d0a603b8b0c401ecc005ec8030e6c04dc0c02f0cbcc0,0x1c6909206a496c401b89ac60586d48403c096c60193b3c401eba38402fed2c4,0x18bf2db77ecab92d701e6e7c8b5a10488cebee5890cedceb4ac8106b7b09416,0x1018fc7b4dcd507efa5eaf3d54ea9d1cbb5038aca8ce3b55d88a183b505aaa7,0x103efd08408fcc03996c043f0c02c16b3c0800d04da82bafdd504dfe1ad8cd7,0x1058bc4847ff6c601a8d6860386f3840386f2c401bfe28603efd1c40bb590a6,0x1f080c2d703b8ebdadcc107d1eeb4ac8105f0909420d2d09205afb684478ac6,0x1058ea6c4a3d502bcaed783b501cd8cd2a3b5029982ccf2df01d1c7f382db66,0x19c8053f0c0300cbcc08003cf0cbcc08003b54206d283a9cdd503b8e8c1fd95,0x1b2c6c604db938401e292c4019ad2c604d0a1c412c2e0a604f3808403acc00d,0x1c0920ba4809803e7f6c401ffc684438bc65aaac658a5c405b3a4844387c601,0x1f2db788cab92d706eaa1cbb5a501b8eebee5890582ceb4ac8105e7b0940ab1,0x1b8e8a3acd507f08efad4d30a9ea6c4a3d501b0cdcca3b570e2ab92df2fe78b,0x1847ba2c403fda28404f8c18411dd90a604f8c08404dcc02ca6c04b90c02901,0x1ba909204f8c6c4058b86408a8601a695c404f8c48401edb78660968604f8c3,0x1d3d5079ac79abd9503dae88dbcd103c9ebdadcc101b4eeb4ac8104f8c0941b,0x107a4e7ac]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c27 : check b27 d27 = true := by decide +kernel
end

section
private def b28 : Box := ⟨![27426816,12443648,20824064,0,41648128,13713408,18284544,101580800,130023424],![36569088,24887296,31490048,36569088,52314112,27426816,31490048,105644032,130785280]⟩
private def d28 : Tree := packed [0x13280c02c0ae3c08001ee4116b3c0800d0fa180800908f3a0800a08dc80800c,0x101f2a2c401b2a28603e8818406f2e0a603e8808401dcc0159c806c86c05480,0x121e3d092059aa6c428eac601dc858201add4c403c3f48403a896c601f2a384,0x1e3e3b50382abcbf3b502e4c2ccf2df03ebeac5e2db0d8baeb4ac81068aa094,0x1e0c0300cbcc08003cf0cbcc08003b5420adfc2bafdd504ed85eaf3d502fcab,0x1c4019bd2c605a3d1c4128180a601b7a0c403ecb084109cc01b8c8027d6c055,0x1e09410b8e09206b0e6c43ddac61f8a8605e2c48401daf6c604e4a38401b4d2,0x1db7fccab92d701b1acd49da10ccebee58905fbf287d5850ce2ceb4ac8106b0,0x1b4dcd506ebf3dbb4d30ac1e5eaf3d501fcca8ce3b5019b82ab92df7ec9bca2,0x1da9184119ed0a604da9084068cc046a0c02d16b3c0800d029fe2bafdd54de7,0x105f9d68448dac611a58205b0948401a7b68604d1b38401b2f2c4019fd28604,0x1c2d706b78093fda504c8adfd8506a68eb4ac8105f9d0940f99e0920a9be098,0x193e1d4d309ffc6c4a3d501bdced783b501b4a2ccf2df17cac5e2db018b9080,0x15580c02f0cbcc08003cf0cbcc08003b5420296a3a9cdd503bdd3e5f4d902fe,0x1938401b2d2c460828603b691c401d0818413ec90a60586908414fcc012dc80,0x1940ba1c0920daba09822e6c405b4a6842aeac635a5c405bbc4846086860586,0x159a2ab92df48ccab92d701c88cd49da106aeb287d5850480eeb4ac8105d780,0x180800904a5d3e5f4d949c8a3acd50387b3dbb4d30ac3c6c4a3d56acdcca3b5,0x182845aa1c404acc1840eb7c0a60586e0846cc030ec804ab6c04f90c02b0fa1,0x1b0941ce5e0920586e6c401848ac63eea8601f3d5c404bbf484048383840483,0x10287edf1f2db02b4a7918d9505e3e7918d8508988bdadcc1558eb4ac810597,0x1a604a4808401ccc02096c047e0c02e06c7c6d3a3d538cbe3e3b539abcbf3b5,0x18401b9aa8602b595c4048db48403d2f38403d2f28414d1c4048fb1840dd1b0,0x10691b1b5850b84cbdadcc162a5dd92c705d0b0941ed3e09201eae09804a486,0x192ad93d5758ed783b54084afe2df09cae7918d951c90aca58901b3e7918d85,0x1a604e8e0844896c03ea0c02701c2e983e3dd01a2a1ecd3db5ec4afe3d702f3,0x18a866ed58404d1948402b0b7867ba68604e8e38404e8e28404e8e18411a4c0,0x1dadcc102fdceb4ac8107f4a5fdd3d504e8e0941ae2b09204d096c418d6846b,0x107a384e0dd9504e0e88dbcd102c2ab]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c28 : check b28 d28 = true := by decide +kernel
end

section
private def b29 : Box := ⟨![18284544,24887296,10158080,0,41648128,13713408,18284544,101580800,130023424],![36569088,49774592,31490048,36569088,54853632,27426816,31490048,105644032,130785280]⟩
private def d29 : Tree := packed [0x1b50d8a8080019d14ac808001f2099a808001ee13b0808001b75a0d8a808009,0x103b514ea808001f209d8808001ee12f2808001b719d6808003b90ec4808003,0x1808001ee12b4808001b7099a808001ea1998808003b910fa8080070e868080,0x10a96808001ea18da808003b90fc08080070dc8808003b515a8808001f20a96,0x103b90dc88080070d8a808003b515e6808001f20ad4808001ee11f6808001b7,0x1c0800e11e6c0800a0bef80800f08dc80800c13c48c8013c486c014189c8080,0x1cef28402d281c40187e18408c9f0a603d9e0840b8c8048e6c03dd0c02d09e7,0x120e9e09203d9e684028feb867c8a8603e1858405bcd48434d3c403c1e38402,0x1f49d9501c4e5f49d8501c4ebdadcd10d858bdadcc102cf8c9d93a505f4b094,0x1e8aacefbdb038ccaaa93b501a982d892df6cf0a6d2db01bec39acdd508e5a5,0x103b9c2840297e1c402b891840cb4b0a604d08084109c804796c045c0c02d02,0x1941eab809204d0868401839b8667da8602dbe58405b0f4840499b3842b82c4,0x10b8aaaadccc179eeb4ac8104bde5e9d3d50180e5e9d3c569ec9d93a505baf0,0x101b843588ed783b50195a2d892df01d78df1b2bb09a9c5f49d9525caadccd1,0x1c7d08425ec8044a6c029958044e0c02c19e5c08003b9089e808007098ac080,0x1d7a09206c7d68403beca8603b6958404ebd484059eb38406c7d1841890a606,0x1c4f3b50bb6e6a6dba545e4c4f3a501848393a3a50cfda6afd2db06d2809418,0x106a1c8b5f5950497a8b5f58521e2c7bcdb0686abdadcc107cc8eb4ac8115e4,0x1ee1781808003cb06a6808001b814cb808001b74402cfe0e0edd51bc0e0edc5,0x1b1860bdcc0a603ffd08407acc00c8c803b96c003a58049f0c02c07ff808001,0x1d68401c4bb860196fa8603b1a58405c0b48404a2b38403b1a28403b1a1c424,0x1dadcc102bc87b4f3b501e2a7b4f3a5019ce9a6d2d305c0b0941ec9a09203ff,0x180800342049ea6e7b3dd08c4e4cdfd9502bc84cdfd8501f3abdadcd10bcdcb,0x1e2938404e2928404e291840fd0d0a604e290840184d6c0230ec480800515c7,0x108dfc488d3d504e290941abdf09204e2968401b4eb8602bcba8604e2948404,0x106eae2a7cd9576b185dd9509e5ebdadcc101dc8eb4ac81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c29 : check b29 d29 = true := by decide +kernel
end

section
private def b30 : Box := ⟨![18284544,0,10158080,0,41648128,27426816,18284544,101580800,130023424],![36569088,49774592,31490048,36569088,54853632,54853632,31490048,105644032,130785280]⟩
private def d30 : Tree := packed [0x103b50d8a8080019d14ac808001f2099a808001ee560d8a8080090bef80800a,0x18003b519d6808001d114ea808001f209d8808001ee19d6808003b90ec48080,0x1808001d115a8808001f20a96808001ee099a808001ea1998808003b90e8680,0x1e6808001f20ad4808001ee0a96808001ea18da808003b90dc8808003b51998,0x103df4113c48c8013c486c014189c808003b90d8a808003b518da808001d115,0x10bc0c0800b07ff808001ee41178180800d0bef80800f08dc80800c15e68080,0x10ed280a678e0c403c0c08428d6c04ce0c02c14f9c08003df0df6c08001ea42,0x185c5840cc4c404b384842ad6860494f3845ba2c403b9e28406a2c604b9a1c4,0x1db10caa982d70a84eae78d8101cfaeb4ac8105bdd0941eb9e09205bdd68403,0x1e6f0ccd503a785ccf3d510c3da9bbd028e8ed7ebb501f8a0a982df48cad1d2,0x10382c60498b1c40ac880a602cda0c4018dd084108c8032a6c05190c02c0a84,0x19201bee09801fc8604f7968404bbb584049bb48422d68603f8e38403f8e284,0x1df01838dafd2d70bc8aae78d813face3e3b90295ece3e3a905e49094208fd0,0x1c0300bef808003b5410bc8a8a3acd502cff29bd3d507e4abbbbd038fe0a982,0x1b48425978a03b38384019ad284019ad1c407ddc0a60388c0c424c6c0018ca0,0x102e1c196d3a3069d80941cf3e09204c9c68405af8b8679da860498d58405b1,0x1a7bdb101a7a1a7bda107e78ae78d8117c3cdecc30ac6c9818cc145e196d3b3,0x1cd83c89dd501d5e5dc94d706bd88a3acd503d784abbbbd01a9abe282d746a1,0x107ff808001ee1781808003cb4201dab2b784d555e39683dd03d292a4e2dd02,0x18603f6c38403b2f28403b2f1c40a9ef0a603f6c0840abc8032a6c043d0c02a,0x183a305d7f0941fcbd09204dbf68478e5dc0189ea8603d5e58403f6c48432a6,0x18ea2d70bafe9c0ed8108bdc9818cd501dfa9818cd10384c9818cc101f7e98c,0x1f0a6018780c403fab0842e86c03eb0c0280484a59583dd45e387d2df02fd90,0x1fb860289d58403fcd484018bc7862c96860581b3840581b2840581b18410b6,0x101d68eb4ac8105efc5e4d3d50289a8ccd2d10581b0941beb90920581b68410,0x15cc6c03190c027109d8080074101f5a79abd9506b4aae78d8507d9a5b3ecd1,0x184058b948402bff384058b928442b1c404c8d1840fc480a6058b908419ac80,0x1b2e4e2d3d57cc4e2d3c5039dc7cad2d5058b90941ca19092058b968402a4e5,0x108f2aae78d81068dc48dccd501c8a48dccc501e68eb4ac9104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c30 : check b30 d30 = true := by decide +kernel
end

section
private def b31 : Box := ⟨![18284544,0,10158080,36569088,28442624,0,18284544,101580800,130023424],![36569088,54853632,36569088,73138176,54853632,54853632,36569088,105644032,130785280]⟩
private def d31 : Tree := packed [0x111f6808001f2099a808001ee510d8a80800911b8808002ab11b88080029142,0x1b512b4808001f209d8808001ee19d6808003b910fa808003b50d8a8080019d,0x103b90ffe808003b512f2808001f20a96808001ee1998808003b910bc808003,0x186c014189c808003b90fc0808003b513b0808001f20ad4808001ee18da8080,0x19ba284059ba1840fb980a618c0c404e1f0844cb6c03c80c02a13c48c8013c4,0x1059ba0941cfaf092059ba6c402a8c584059ba48412878606c686059ba38405,0x1ceb4acc124879abc912aceb4ac8103f7e798d3d564a798d3d104b5e798d395,0x10189c3cdedd10688c3cded9501adceb4acc506a6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma c31 : check b31 d31 = true := by decide +kernel
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma closeModel {v : Point} (hv : Model v) (hb : InMass initial v) : False := by
  have hN := bounds_sound hv [⟨13,4,false,28442624⟩,⟨8,6,true,36569088⟩] hb (by decide +kernel)
  rcases box_cases_on 6 18284544 hN with hL | hR
  ·
    rcases box_cases_on 0 18284544 hL with hL | hR
    ·
      exact check_sound hv b0 _ (rebox hL (by decide +kernel)) c0
    ·
      have hN := bounds_sound hv [⟨26,5,true,54853632⟩] hR (by decide +kernel)
      rcases box_cases_on 2 18284544 hN with hL | hR
      ·
        have hN := bounds_sound hv [⟨10,1,true,54853632⟩,⟨13,4,false,46727168⟩] hL (by decide +kernel)
        rcases box_cases_on 3 36569088 hN with hL | hR
        ·
          rcases box_cases_on 4 59932672 hL with hL | hR
          ·
            exact check_sound hv b1 _ (rebox hL (by decide +kernel)) c1
          ·
            have hN := bounds_sound hv [⟨24,2,true,13205504⟩,⟨25,6,true,13205504⟩,⟨10,1,true,49774592⟩] hR (by decide +kernel)
            rcases box_cases_on 1 24887296 hN with hL | hR
            ·
              exact check_sound hv b2 _ (rebox hL (by decide +kernel)) c2
            ·
              exact check_sound hv b3 _ (rebox hR (by decide +kernel)) c3
        ·
          exact check_sound hv b4 _ (rebox hR (by decide +kernel)) c4
      ·
        have hN := bounds_sound hv [⟨24,4,true,54853632⟩] hR (by decide +kernel)
        rcases box_cases_on 3 36569088 hN with hL | hR
        ·
          rcases box_cases_on 3 18284544 hL with hL | hR
          ·
            rcases box_cases_on 1 36569088 hL with hL | hR
            ·
              rcases box_cases_on 4 41648128 hL with hL | hR
              ·
                have hN := bounds_sound hv [⟨13,0,false,23363584⟩,⟨13,2,false,23363584⟩,⟨11,5,true,41648128⟩] hL (by decide +kernel)
                rcases box_cases_on 5 20824064 hN with hL | hR
                ·
                  exact check_sound hv b5 _ (rebox hL (by decide +kernel)) c5
                ·
                  rcases box_cases_on 3 9142272 hR with hL | hR
                  ·
                    exact check_sound hv b6 _ (rebox hL (by decide +kernel)) c6
                  ·
                    exact check_sound hv b7 _ (rebox hR (by decide +kernel)) c7
              ·
                have hN := bounds_sound hv [⟨24,2,true,31490048⟩] hR (by decide +kernel)
                rcases box_cases_on 5 27426816 hN with hL | hR
                ·
                  exact check_sound hv b8 _ (rebox hL (by decide +kernel)) c8
                ·
                  rcases box_cases_on 0 27426816 hR with hL | hR
                  ·
                    exact check_sound hv b9 _ (rebox hL (by decide +kernel)) c9
                  ·
                    have hN := bounds_sound hv [⟨26,5,true,45711360⟩] hR (by decide +kernel)
                    rcases box_cases_on 6 9142272 hN with hL | hR
                    ·
                      exact check_sound hv b10 _ (rebox hL (by decide +kernel)) c10
                    ·
                      exact check_sound hv b11 _ (rebox hR (by decide +kernel)) c11
            ·
              exact check_sound hv b12 _ (rebox hR (by decide +kernel)) c12
          ·
            have hN := bounds_sound hv [⟨15,1,true,54853632⟩] hR (by decide +kernel)
            rcases box_cases_on 4 41648128 hN with hL | hR
            ·
              exact check_sound hv b13 _ (rebox hL (by decide +kernel)) c13
            ·
              have hN := bounds_sound hv [⟨24,2,true,31490048⟩] hR (by decide +kernel)
              rcases box_cases_on 1 27426816 hN with hL | hR
              ·
                exact check_sound hv b14 _ (rebox hL (by decide +kernel)) c14
              ·
                exact check_sound hv b15 _ (rebox hR (by decide +kernel)) c15
        ·
          exact check_sound hv b16 _ (rebox hR (by decide +kernel)) c16
  ·
    have hN := bounds_sound hv [⟨8,0,false,18284544⟩,⟨10,1,true,54853632⟩,⟨25,4,true,54853632⟩,⟨13,2,false,10158080⟩,⟨11,5,true,54853632⟩] hR (by decide +kernel)
    rcases box_cases_on 3 36569088 hN with hL | hR
    ·
      rcases box_cases_on 4 41648128 hL with hL | hR
      ·
        have hN := bounds_sound hv [⟨13,0,false,23363584⟩,⟨13,2,false,23363584⟩,⟨11,5,true,41648128⟩] hL (by decide +kernel)
        rcases box_cases_on 3 18284544 hN with hL | hR
        ·
          rcases box_cases_on 1 27426816 hL with hL | hR
          ·
            rcases box_cases_on 1 13713408 hL with hL | hR
            ·
              rcases box_cases_on 5 20824064 hL with hL | hR
              ·
                exact check_sound hv b17 _ (rebox hL (by decide +kernel)) c17
              ·
                rcases box_cases_on 0 29966336 hR with hL | hR
                ·
                  exact check_sound hv b18 _ (rebox hL (by decide +kernel)) c18
                ·
                  exact check_sound hv b19 _ (rebox hR (by decide +kernel)) c19
            ·
              exact check_sound hv b20 _ (rebox hR (by decide +kernel)) c20
          ·
            exact check_sound hv b21 _ (rebox hR (by decide +kernel)) c21
        ·
          exact check_sound hv b22 _ (rebox hR (by decide +kernel)) c22
      ·
        have hN := bounds_sound hv [⟨24,2,true,31490048⟩,⟨25,6,true,31490048⟩,⟨10,1,true,49774592⟩] hR (by decide +kernel)
        rcases box_cases_on 5 27426816 hN with hL | hR
        ·
          rcases box_cases_on 5 13713408 hL with hL | hR
          ·
            rcases box_cases_on 1 24887296 hL with hL | hR
            ·
              exact check_sound hv b23 _ (rebox hL (by decide +kernel)) c23
            ·
              exact check_sound hv b24 _ (rebox hR (by decide +kernel)) c24
          ·
            rcases box_cases_on 1 24887296 hR with hL | hR
            ·
              rcases box_cases_on 0 27426816 hL with hL | hR
              ·
                exact check_sound hv b25 _ (rebox hL (by decide +kernel)) c25
              ·
                rcases box_cases_on 2 20824064 hR with hL | hR
                ·
                  exact check_sound hv b26 _ (rebox hL (by decide +kernel)) c26
                ·
                  have hN := bounds_sound hv [⟨24,4,true,52314112⟩] hR (by decide +kernel)
                  rcases box_cases_on 1 12443648 hN with hL | hR
                  ·
                    exact check_sound hv b27 _ (rebox hL (by decide +kernel)) c27
                  ·
                    exact check_sound hv b28 _ (rebox hR (by decide +kernel)) c28
            ·
              exact check_sound hv b29 _ (rebox hR (by decide +kernel)) c29
        ·
          exact check_sound hv b30 _ (rebox hR (by decide +kernel)) c30
    ·
      exact check_sound hv b31 _ (rebox hR (by decide +kernel)) c31

end CycleMassBox

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  CycleMassBox.fromMass CycleMassBox.closeModel