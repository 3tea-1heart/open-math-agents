import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Normalize the counts and use exact rational combinations of the box bounds and weighted cuts. -/

open scoped BigOperators

namespace H3Cert

abbrev Id := Fin 31
abbrev Point := Id → ℚ
abbrev Lin := List (Id × ℚ)

def ev (f : Lin) (x : Point) : ℚ := (f.map fun (i,c) => c*x i).sum

def coef (f : Lin) (j : Id) : ℚ := (f.map fun (i,c) => if i=j then c else 0).sum

def times (r : ℚ) (f : Lin) : Lin := f.map fun (i,c) => (i,r*c)

def V (i : Id) : Lin := [(i,1)]

@[simp] lemma ev_nil (x : Point) : ev [] x = 0 := rfl
@[simp] lemma ev_cat (f g : Lin) (x : Point) : ev (f++g) x = ev f x+ev g x := by simp [ev]
@[simp] lemma ev_times (r : ℚ) (f : Lin) (x : Point) : ev (times r f) x = r*ev f x := by
  induction f with
  | nil => simp [times]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    simp only [times, List.map_cons, ev, List.sum_cons] at ih ⊢
    rw [ih]
    ring

@[simp] lemma ev_V (i : Id) (x : Point) : ev (V i) x = x i := by simp [ev,V]

lemma ev_eq (f : Lin) (x : Point) : ev f x = ∑ j,coef f j*x j := by
  induction f with
  | nil => simp [coef]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    simp only [ev,List.map_cons,List.sum_cons]
    change c*x i+ev tl x = _
    rw [ih]
    simp only [coef,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    simp [ite_mul]

structure Row where
  f : Lin
  c : ℚ

def Holds (r : Row) (x : Point) : Prop := ev r.f x ≤ r.c

def combine (rows : List (ℕ × Row)) : Row :=
  ⟨rows.flatMap fun (n,r) => times (n:ℚ) r.f, (rows.map fun (n,r) => (n:ℚ)*r.c).sum⟩

lemma combine_sound (rows : List (ℕ × Row)) (x : Point)
    (h : ∀ pr ∈ rows,Holds pr.2 x) : Holds (combine rows) x := by
  induction rows with
  | nil => simp [combine,Holds]
  | cons hd tl ih =>
    rcases hd with ⟨n,r⟩
    have h₁ := mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..)) (Nat.cast_nonneg (α:=ℚ) n)
    have h₂ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    exact (by simpa only [combine,Holds,List.flatMap_cons,List.map_cons,List.sum_cons,ev_cat,ev_times]
      using add_le_add h₁ h₂)

def coeffVec : Lin → Array ℚ
  | [] => Array.replicate 31 0
  | (i,c)::f => (coeffVec f).modify i.val (c+·)

lemma coeffVec_get (f : Lin) (j : Id) : (coeffVec f)[j.val]? = some (coef f j) := by
  induction f with
  | nil => simp [coeffVec,coef,j.isLt]
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    by_cases h : i=j
    · subst j
      simp [coeffVec,Array.getElem?_modify,ih,coef]
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [coeffVec,Array.getElem?_modify,ih,coef,h,h']

def lower (f : Lin) (l u : Point) : ℚ :=
  let cs := coeffVec f
  (List.ofFn fun j : Id => let c := cs[j.val]?.getD 0; c * (if 0 ≤ c then l j else u j)).sum

def upper (f : Lin) (l u : Point) : ℚ := -lower (times (-1) f) l u

def InBox (l u x : Point) : Prop := ∀ i,l i ≤ x i ∧ x i ≤ u i

lemma lower_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    lower f l u ≤ ev f x := by
  rw [ev_eq]
  unfold lower
  simp only [List.sum_ofFn,coeffVec_get,Option.getD_some]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left (h j).1 hc
  · exact mul_le_mul_of_nonpos_left (h j).2 (le_of_not_ge hc)

lemma upper_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    ev f x ≤ upper f l u := by
  have h' := lower_sound h (times (-1) f)
  simp only [ev_times,neg_one_mul] at h'
  exact le_neg.mp h'

def termLower (f : Lin) (l u : Point) : ℚ :=
  (f.map fun (i,c) => c * (if 0≤c then l i else u i)).sum

def termUpper (f : Lin) (l u : Point) : ℚ := -termLower (times (-1) f) l u

lemma termLower_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    termLower f l u ≤ ev f x := by
  induction f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,c⟩
    apply add_le_add _ ih
    change c * (if 0 ≤ c then l i else u i) ≤ c * x i
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (h i).1 hc
    · exact mul_le_mul_of_nonpos_left (h i).2 (le_of_not_ge hc)

lemma termUpper_sound {l u x : Point} (h : InBox l u x) (f : Lin) :
    ev f x ≤ termUpper f l u := by
  have h' := termLower_sound h (times (-1) f)
  simp only [ev_times,neg_one_mul] at h'
  exact le_neg.mp h'

lemma contradiction {l u x : Point} (hb : InBox l u x) (r : Row) (hr : Holds r x)
    (hc : r.c < lower r.f l u) : False :=
  (not_lt_of_ge ((lower_sound hb _).trans hr)) hc

def mi (j : Fin 7) : Id := ⟨j.val,by omega⟩
def ci (j : Fin 7) : Id := ⟨9+j.val,by omega⟩
def li (j : Fin 7) : Id := ⟨16+2*j.val,by omega⟩
def ri (j : Fin 7) : Id := ⟨17+2*j.val,by omega⟩

def A : Lin := V 7
def B : Lin := V 8
def Z : Lin := V 30
def S (j : Fin 7) : Lin := V (mi j)
def C (j : Fin 7) : Lin := V (ci j)
def L (j : Fin 7) : Lin := V (li j)
def R (j : Fin 7) : Lin := V (ri j)
def T (j : Fin 7) : Lin := S j ++ S (j+2) ++ S (j+4)
def QN (j : Fin 7) : Lin := S (j+1) ++ S (j-1)
def ST (e : Fin 7 → Lin) (j : Fin 7) : Lin := e j ++ e (j+2) ++ e (j+4)
def K := T 0
def EL := (List.ofFn L).flatten
def ER := (List.ofFn R).flatten
def EC := (List.ofFn C).flatten
def JJ := EC ++ times (-1) (C 5)
def SM := (List.ofFn S).flatten ++ A ++ B
def TOT := EC ++ EL ++ ER ++ Z

lemma ev_flatFn {k : ℕ} (f : Fin k → Lin) (x : Point) :
    ev (List.ofFn f).flatten x = ∑ j, ev (f j) x := by
  induction k with
  | zero => simp
  | succ k IH =>
    rw [List.ofFn_succ, List.flatten_cons, ev_cat, IH, Fin.sum_univ_succ]

def geom : Nat → Row
  | 0 => ⟨SM,1⟩
  | 1 => ⟨times (-1) SM,-1⟩
  | 2 => ⟨A ++ times (-1) K,0⟩
  | 3 => ⟨K ++ times (-1) B,0⟩
  | 4 => ⟨times (-1) (A++K),-15/31⟩
  | 5 => ⟨A++B,5/8⟩
  | 6 => ⟨times (-1) (A++B),-1/2⟩
  | j => if j<13 then ⟨T (Fin.ofNat 7 (j-6))++times (-1) K,0⟩
    else ⟨QN (Fin.ofNat 7 (j-13))++B,1/2⟩

-- The bound on y is taken from the opposite end of its interval to the bound on x.
def prodRow (l u : Point) (x y e : Lin) (c : ℚ) (side : Bool) : Row :=
  let p := if side then termUpper x l u else termLower x l u
  let q := if side then termLower y l u else termUpper y l u
  ⟨e++times (-p) y++times (-c-q) x,-p*q⟩

lemma prod_sound {l u v : Point} (h : InBox l u v) (x y e : Lin) (c : ℚ) (side : Bool)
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

lemma secant {l u v : ℚ} (hl : l ≤ v) (hu : v ≤ u) :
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
structure Model (v : Point) : Prop where
  geo : ∀ i : Nat, Holds (geom i) v
  cyc : ∀ j, v (ci j) = v (mi j)*v (mi (j+1))
  capL : ∀ j, ev (L j) v ≤ ev (S j) v*(1/2+ev (times (-1) (QN j++B)) v)
  capR : ∀ j, ev (R j) v ≤ ev (S j) v*(1/2+ev (times (-1) (QN j++A)) v)
  capPair : ∀ j k, k=j+1 ∨ k=j+3 →
    ev (L k++R k) v ≤ ev (S k) v*(1/2+ev (times (-1) (T j)) v)
  rootCap : ∀ s : Bool, ev (Z++if s then ER else EL) v ≤ ev A v*(0+ev B v)
  deg : ∀ j, ev (C j++C (j-1)++L j++R j) v ≤ (69/200)*ev (S j) v
  cycleLo : 3/500 ≤ ev EC v
  cycleHi : ev EC v ≤ 11/250
  totalLo : 197/2000 ≤ ev TOT v
  totalHi : ev TOT v ≤ 1/9
  rootA : (1/50)*ev A v ≤ (1/2-ev B v)*ev Z v
  rootB : (1/50)*ev B v ≤ (1/2-ev A v)*ev Z v
  peak : (1/50)*ev K v ≤ (1/2-ev B v)*ev (ST R 0) v
  peakOrder : ev (ST R 0) v ≤ ev (ST L 0) v
  peakCapA : ev (ST L 0++JJ) v ≤ ev K v*(1/2+ev (times (-1) B) v)
  peakCapB : ev (ST R 0++JJ) v ≤ ev K v*(1/2+ev (times (-1) A) v)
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

def cutMass (w : Fin 9 → ℚ) : Lin :=
  (List.ofFn fun j : Fin 7 => times (w (Fin.castLE (by decide : 7≤9) j)) (S j)).flatten ++
    times (w 7) A ++ times (w 8) B

def cutEdges (w : Fin 9 → ℚ) : Lin :=
  let s (j : Fin 7) := w (Fin.castLE (by decide : 7≤9) j)
  (List.ofFn (fun j => times (s j*s (j+1)) (C j))).flatten ++
  (List.ofFn (fun j => times (w 7*s j) (L j))).flatten ++
  (List.ofFn (fun j => times (w 8*s j) (R j))).flatten ++ times (w 7*w 8) Z

lemma complement (w : Fin 9 → ℚ) (v : Point) :
    ev (cutMass w) v + ev (cutMass fun j => 1-w j) v = ev SM v := by
  simp only [cutMass,SM,ev_cat,ev_flatFn,ev_times]
  have heq : (∑ j : Fin 7,w (Fin.castLE (by decide : 7≤9) j)*ev (S j) v) +
      (∑ j : Fin 7,(1-w (Fin.castLE (by decide : 7≤9) j))*ev (S j) v) =
      ∑ j : Fin 7,ev (S j) v := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith only [heq]

def cutLo (l u : Point) (w : Fin 9 → ℚ) : ℚ :=
  max (termLower (cutMass w) l u) (1-termUpper (cutMass fun j => 1-w j) l u)

def cutHi (l u : Point) (w : Fin 9 → ℚ) : ℚ :=
  min (termUpper (cutMass w) l u) (1-termLower (cutMass fun j => 1-w j) l u)

def weightedRow (l u : Point) (w : Fin 9 → ℚ) : Row :=
  let q := cutLo l u w
  let r := cutHi l u w
  let p := if 1/2 ≤ q then 0 else if r ≤ 1/2 then 1 else (1/2-q)/(r-q)
  ⟨times ((69/200)*p) (cutMass w)++times (-1) (cutEdges w),
    -(1/50)+(69/200)*(max 0 (1/2-q)+p*q)⟩

lemma weighted_sound {l u v : Point} (hb : InBox l u v) (hm : Model v)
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
    simpa only [cutMass,cutEdges,ev_cat,ev_flatFn,ev_times,S,C,L,R,A,B,Z,ev_V] using
      hm.wcut (w 7) (w 8) s (hw 7).1 (hw 7).2 (hw 8).1 (hw 8).2 (fun j => hw _)
  have hbound := mul_le_mul_of_nonneg_left hsec (show (0:ℚ)≤69/200 by norm_num)
  simp only [weightedRow,Holds,ev_cat,ev_times]
  nlinarith only [hc,hbound]

def weakerLower (l u : Point) (x y e : Lin) : Row :=
  let p := termLower x l u
  let q := termLower y l u
  ⟨times q x ++ times p y ++ times (-1) e,p*q⟩

def higherLower (l u : Point) (x y e : Lin) : Row :=
  let p := termUpper x l u
  let q := termUpper y l u
  ⟨times q x ++ times p y ++ times (-1) e,p*q⟩

lemma lower_prod_sound {l u v : Point} (hb : InBox l u v) (x y e : Lin)
    (h : ev e v = ev x v * ev y v) :
    Holds (weakerLower l u x y e) v ∧ Holds (higherLower l u x y e) v := by
  have lo := mul_nonneg (sub_nonneg.mpr (termLower_sound hb x)) (sub_nonneg.mpr (termLower_sound hb y))
  have hi := mul_nonneg (sub_nonneg.mpr (termUpper_sound hb x)) (sub_nonneg.mpr (termUpper_sound hb y))
  constructor
  · simp only [weakerLower,Holds,ev_times,ev_cat]; nlinarith only [h,lo]
  · simp only [higherLower,Holds,ev_times,ev_cat]; nlinarith only [h,hi]

def rootCutRow (l u : Point) (m root e : Lin) : Row :=
  ⟨times (1/50) m++times (termLower root l u - 1/2) e,0⟩

lemma rootCut_sound {l u v : Point} (hb : InBox l u v) (m root e : Lin)
    (he : 0 ≤ ev e v) (h : (1/50)*ev m v ≤ (1/2-ev root v)*ev e v) :
    Holds (rootCutRow l u m root e) v := by
  have ht := mul_le_mul_of_nonneg_right (termLower_sound hb root) he
  simp only [rootCutRow,Holds,ev_cat,ev_times]
  nlinarith only [h,ht]

inductive Tag where
  | g (i : Nat)
  | cyc (j : Fin 7) (side : Bool)
  | cycLo (j : Fin 7) (side : Bool)
  | cap (j : Fin 7) (root side : Bool)
  | pair (j : Fin 7) (offset side : Bool)
  | rootCap (root side : Bool)
  | deg (j : Fin 7)
  | elo | ehi | tlo | thi
  | root (root : Bool)
  | peak | peakOrder
  | peakCap (root side : Bool)
  | tri (j : Fin 7) (root : Bool)
  | cut (weights : List Nat)

def weight (w : List Nat) (i : Fin 9) : ℚ := ((w[i.val]?.getD 0 : ℕ) : ℚ)/4096

def tagsRow (l u : Point) : Tag → Row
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
  | .deg j => ⟨C j++C (j-1)++L j++R j++times (-69/200) (S j),0⟩
  | .elo => ⟨times (-1) EC,-3/500⟩
  | .ehi => ⟨EC,11/250⟩
  | .tlo => ⟨times (-1) TOT,-197/2000⟩
  | .thi => ⟨TOT,1/9⟩
  | .root root => if root then rootCutRow l u B A Z else rootCutRow l u A B Z
  | .peak => rootCutRow l u K B (ST R 0)
  | .peakOrder => ⟨ST R 0++times (-1) (ST L 0),0⟩
  | .peakCap root side => if root then prodRow l u K (times (-1) A) (ST R 0++JJ) (1/2) side
    else prodRow l u K (times (-1) B) (ST L 0++JJ) (1/2) side
  | .tri j root => if root then rootCutRow l u B (T j) (ST R j) else rootCutRow l u A (T j) (ST L j)
  | .cut w => weightedRow l u (weight w)

def valid (l u : Point) : Tag → Bool
  | .tri j root => j == 0 || decide ((1/2:ℚ) ≤ termLower ((if root then B else A)++T j) l u)
  | .cut w => w.all (· ≤ 4096)
  | _ => true

lemma tags_sound {l u v : Point} (hb : InBox l u v) (h : Model v) (t : Tag)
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
    cases root
    · exact prod_sound hb _ _ _ _ _ (h.capL j)
    · exact prod_sound hb _ _ _ _ _ (h.capR j)
  | pair j offset side =>
    cases offset
    · exact prod_sound hb _ _ _ _ _ (h.capPair (j-1) j (Or.inl (sub_add_cancel _ _).symm))
    · exact prod_sound hb _ _ _ _ _ (h.capPair (j-3) j (Or.inr (sub_add_cancel _ _).symm))
  | rootCap root side => exact prod_sound hb _ _ _ _ _ (h.rootCap root)
  | deg j =>
    have hd := h.deg j
    simp only [tagsRow,Holds,ev_cat,ev_times] at hd ⊢
    linarith only [hd]
  | elo =>
    simp only [tagsRow,Holds,ev_times]
    linarith only [h.cycleLo]
  | ehi => exact h.cycleHi
  | tlo =>
    simp only [tagsRow,Holds,ev_times]
    linarith only [h.totalLo]
  | thi => exact h.totalHi
  | root root =>
    cases root
    · exact rootCut_sound hb _ _ _ hz h.rootA
    · exact rootCut_sound hb _ _ _ hz h.rootB
  | peak => exact rootCut_sound hb _ _ _ (hn 0).2 h.peak
  | peakOrder =>
    simp only [tagsRow,Holds,ev_cat,ev_times]
    linarith only [h.peakOrder]
  | peakCap root side =>
    cases root
    · exact prod_sound hb _ _ _ _ _ h.peakCapA
    · exact prod_sound hb _ _ _ _ _ h.peakCapB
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


abbrev MId := Fin 9
abbrev Ends := MId → Nat
def denom : Nat := 31 * 200 * 2^16

structure Box where
  l : Ends
  u : Ends

def extend (endpt : Ends) (isUpper : Bool) (i : Id) : ℚ :=
  let m (j : Nat) : ℚ := (endpt (Fin.ofNat 9 j) : ℚ)/denom
  if i.val<9 then m i.val
  else if i.val<16 then m (i.val-9)*m ((i.val-8)%7)
  else if !isUpper then 0
  else if i.val<30 then m ((i.val-16)/2)*m (7+(i.val-16)%2)
  else m 7*m 8

def InMass (b : Box) (v : Point) : Prop :=
  ∀ i : MId, (b.l i : ℚ)/denom ≤ v (Fin.castLE (by decide : 9≤31) i) ∧
    v (Fin.castLE (by decide : 9≤31) i) ≤ (b.u i : ℚ)/denom

lemma extend_sound {b : Box} {v : Point} (hv : Model v) (hm : InMass b v) :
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

def splitAt (b : Box) (i : MId) : Nat := (b.l i+b.u i)/2

def boxLeft (b : Box) (i : MId) : Box := ⟨b.l,fun j => if i=j then splitAt b i else b.u j⟩

def boxRight (b : Box) (i : MId) : Box := ⟨fun j => if i=j then splitAt b i else b.l j,b.u⟩

lemma box_cases {b : Box} {v : Point} (i : MId) (h : InMass b v) :
    InMass (boxLeft b i) v ∨ InMass (boxRight b i) v := by
  rcases le_total (v (Fin.castLE (by decide : 9≤31) i)) ((splitAt b i:ℚ)/denom) with hi | hi
  · left
    intro j
    by_cases hj : i=j
    · subst j
      exact ⟨(h i).1,by simpa only [boxLeft,if_pos rfl,if_true] using hi⟩
    · simpa only [boxLeft,if_neg hj] using h j
  · right
    intro j
    by_cases hj : i=j
    · subst j
      exact ⟨by simpa only [boxRight,if_pos rfl,if_true] using hi,(h i).2⟩
    · simpa only [boxRight,if_neg hj] using h j

inductive Tree
  | leaf (c : List (Nat × Tag))
  | split (i : MId) (left right : Tree)

def leafOK (b : Box) (c : List (Nat × Tag)) : Bool :=
  let l := extend b.l false
  let u := extend b.u true
  let r := combine (c.map fun (n,t) => (n,tagsRow l u t))
  c.all (fun p => valid l u p.2) && decide (r.c < lower r.f l u)

def check (b : Box) : Tree → Bool
  | .leaf c => leafOK b c
  | .split i left right => check (boxLeft b i) left && check (boxRight b i) right

set_option maxHeartbeats 2000000 in
lemma check_sound {v : Point} (hv : Model v) (b : Box) (t : Tree)
    (hb : InMass b v) (hc : check b t = true) : False := by
  induction t generalizing b with
  | leaf c =>
    let l := extend b.l false
    let u := extend b.u true
    let rs := c.map fun (n,t) => (n,tagsRow l u t)
    let r := combine rs
    change ((c.all fun p => valid l u p.2) && decide (r.c < lower r.f l u)) = true at hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hbox := extend_sound hv hb
    have hrows (p : ℕ × Row) (hp : p ∈ rs) : Holds p.2 v := by
      dsimp only [rs] at hp
      obtain ⟨⟨n,t⟩,hm,rfl⟩ := List.mem_map.mp hp
      exact tags_sound hbox hv t (List.all_eq_true.mp hc.1 _ hm)
    have hs : Holds r v := combine_sound rs v hrows
    exact contradiction hbox r hs hc.2
  | split i left right IHl IHr =>
    simp only [check,Bool.and_eq_true] at hc
    rcases box_cases i hb with h|h
    · exact IHl _ h hc.1
    · exact IHr _ h hc.2

def initial : Box := ⟨![0,0,0,0,0,0,0,denom/4,8*denom/25],
  ![69*denom/200,69*denom/200,69*denom/200,69*denom/200,69*denom/200,69*denom/200,69*denom/200,13*denom/50,69*denom/200]⟩

end H3Cert

namespace H3Cert

def initialNarrow : Box := ⟨![28442624,0,0,0,28442624,0,0,101580800,130023424],![73138176,73138176,44695552,73138176,73138176,73138176,73138176,105644032,140181504]⟩

end H3Cert

namespace H3Cert

private def data0 : Tree :=
  .split 5
    (.leaf [(10,.g 1),(3,.g 2),(2,.g 18),(10,.cycLo 0 false),(22,.cycLo 0 true),(22,.cap 0 false true),(32,.cycLo 1 true),(32,.cycLo 2 true),(22,.cap 2 false true),(10,.cycLo 3 false),(22,.cycLo 3 true),(32,.cycLo 4 true),(22,.cap 4 false true),(32,.cycLo 6 true),(32,.thi),(138,.root false),(474,.peak),(54,.peakOrder),(32,.cut [0,4096,0,4096,0,4096,4096,883,4096])])
    (.split 6
      (.leaf [(965,.g 1),(330,.g 2),(213,.g 19),(2915,.cycLo 0 true),(1589,.cap 0 false true),(2915,.cycLo 1 true),(2915,.cycLo 2 true),(1589,.cap 2 false true),(2915,.cycLo 3 true),(2939,.cycLo 4 true),(1589,.cap 4 false true),(657,.cycLo 5 true),(3549,.cycLo 6 true),(3549,.thi),(17290,.root false),(44738,.peak),(5138,.peakOrder),(24,.cut [0,0,0,0,0,4096,0,1606,4096]),(634,.cut [0,0,0,0,0,0,4096,2329,4096]),(25,.cut [0,4096,0,4096,4096,152,4096,0,4096]),(1730,.cut [0,4096,0,4096,1365,4096,4096,0,4096]),(526,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(634,.cut [0,4096,4096,4096,210,4096,4096,0,4096]),(634,.cut [4096,4096,0,4096,0,4096,0,0,4096])])
      (.split 0
        (.leaf [(887,.g 1),(497,.g 2),(206,.g 18),(3341,.cycLo 0 true),(1664,.cap 0 false true),(2646,.cycLo 1 true),(2646,.cycLo 2 true),(1626,.cap 2 false true),(2646,.cycLo 3 true),(108,.cap 3 true true),(82,.cycLo 4 false),(3367,.cycLo 4 true),(718,.cap 4 false false),(908,.cap 4 false true),(803,.cycLo 5 false),(3341,.cycLo 6 true),(3449,.thi),(18953,.root false),(42892,.peak),(5075,.peakOrder),(588,.cut [4096,0,0,0,0,4096,0,261,4096]),(108,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(803,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(108,.cut [4096,0,0,4096,0,4096,4096,0,4096]),(1735,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(803,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.split 2
          (.leaf [(8,.g 1),(5,.g 2),(28,.cycLo 0 true),(26,.cap 0 false true),(28,.cycLo 1 true),(1,.cap 1 true true),(28,.cycLo 2 true),(28,.cycLo 3 true),(1,.cap 3 true true),(29,.cycLo 4 true),(26,.cap 4 false true),(1,.cycLo 5 false),(29,.cycLo 6 true),(26,.deg 2),(29,.thi),(161,.root false),(460,.peak),(55,.peakOrder),(1,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(28,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
          (.split 4
            (.leaf [(832,.g 1),(358,.g 2),(238,.g 19),(1581,.cycLo 0 false),(1097,.cycLo 0 true),(1102,.cap 0 false false),(2678,.cycLo 1 true),(756,.cap 1 true true),(2678,.cycLo 2 true),(1102,.cap 2 false true),(2953,.cycLo 3 true),(480,.cap 3 true true),(3433,.cycLo 4 false),(1102,.cap 4 false true),(1031,.cycLo 5 false),(3478,.cycLo 6 false),(231,.cycLo 6 true),(3709,.thi),(20005,.root false),(41605,.peak),(4811,.peakOrder),(275,.cut [0,0,0,0,0,0,4096,1606,4096]),(1031,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(756,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1371,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1031,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(275,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
            (.leaf [(900,.g 1),(11,.g 18),(11,.g 19),(3040,.cycLo 0 false),(1738,.cap 0 false false),(1606,.cycLo 1 true),(1606,.cycLo 2 true),(1581,.cap 2 false true),(3040,.cycLo 3 false),(3764,.cycLo 4 false),(1738,.cap 4 false false),(1449,.cycLo 5 false),(3764,.cycLo 6 false),(157,.deg 2),(3764,.thi),(20913,.root false),(39491,.peak),(5502,.peakOrder),(709,.cut [4096,0,0,0,4096,0,0,0,4096]),(725,.cut [4096,0,0,0,0,4096,0,0,4096]),(725,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(725,.cut [0,0,0,0,4096,0,4096,0,4096]),(725,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2315,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data0_ok : check ⟨![28442624,0,0,0,28442624,0,0,101580800,130023424],![50790400,18284544,22347776,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data0 = true := by decide +kernel


private def data1 : Tree :=
  .split 6
    (.leaf [(888,.g 1),(154,.g 2),(5131,.cycLo 0 true),(5131,.cycLo 2 true),(5131,.cycLo 3 false),(5131,.cycLo 4 true),(5131,.cycLo 6 true),(3028,.thi),(14680,.root false),(45331,.peak),(5131,.peakOrder),(2103,.peakCap false true),(3028,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
    (.split 0
      (.leaf [(848,.g 1),(307,.g 2),(129,.g 18),(1774,.cycLo 0 false),(2867,.cycLo 0 true),(51,.cap 0 false true),(3233,.cycLo 1 true),(4641,.cycLo 2 true),(4641,.cycLo 3 false),(4641,.cycLo 4 true),(51,.cap 4 false true),(4641,.cycLo 6 true),(51,.deg 2),(3033,.thi),(16850,.root false),(42913,.peak),(4691,.peakOrder),(1608,.peakCap false true),(2982,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(51,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
      (.split 2
        (.leaf [(8,.g 1),(4,.g 2),(19,.cycLo 0 false),(10,.cycLo 0 true),(28,.cap 0 false true),(19,.cycLo 2 true),(9,.cap 2 false true),(10,.cap 2 true true),(19,.cycLo 3 false),(10,.cycLo 3 true),(29,.cycLo 4 true),(28,.cap 4 false true),(29,.cycLo 6 true),(19,.deg 2),(29,.thi),(163,.root false),(479,.peak),(57,.peakOrder),(29,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(738,.g 1),(2659,.cycLo 0 false),(3074,.cap 0 false false),(2750,.cycLo 2 true),(1384,.cap 2 false true),(2750,.cycLo 3 false),(3104,.cycLo 4 true),(3074,.cap 4 false false),(708,.cycLo 5 false),(946,.cycLo 6 false),(2158,.cycLo 6 true),(1690,.deg 2),(2752,.thi),(15288,.root false),(47643,.peak),(6178,.peakOrder),(353,.peakCap false false),(354,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(354,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2044,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data1_ok : check ⟨![28442624,0,0,18284544,28442624,0,0,101580800,130023424],![50790400,18284544,22347776,36569088,50790400,18284544,36569088,105644032,140181504]⟩ data1 = true := by decide +kernel


private def data2 : Tree :=
  .split 6
    (.split 0
      (.leaf [(7,.g 1),(4,.g 2),(27,.cycLo 0 true),(22,.cap 0 false true),(26,.cycLo 1 true),(5,.cap 1 true true),(27,.cycLo 2 true),(22,.cap 2 false true),(32,.cycLo 3 false),(33,.cycLo 4 true),(12,.cap 4 false false),(10,.cap 4 false true),(13,.cycLo 5 true),(38,.cycLo 6 true),(29,.thi),(158,.root false),(432,.peak),(60,.peakOrder),(9,.peakCap false false),(1,.cut [0,0,0,0,0,4096,0,1606,4096]),(11,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(6,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(11,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(5,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
      (.split 2
        (.leaf [(8,.g 1),(4,.g 2),(3,.g 19),(31,.cycLo 0 false),(24,.cap 0 false true),(12,.cycLo 2 true),(12,.cap 2 false true),(19,.cap 2 true true),(31,.cycLo 3 true),(27,.cycLo 4 false),(4,.cycLo 4 true),(21,.cap 4 false false),(2,.cap 4 false true),(31,.cycLo 6 true),(12,.deg 2),(31,.thi),(171,.root false),(473,.peak),(54,.peakOrder),(31,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.split 4
          (.leaf [(1007,.g 1),(88,.g 2),(227,.g 19),(4423,.cycLo 0 false),(3203,.cycLo 1 false),(610,.cycLo 1 true),(4423,.cycLo 2 true),(4423,.cycLo 3 false),(3813,.cycLo 4 false),(610,.cycLo 4 true),(4423,.cycLo 6 true),(3247,.thi),(18040,.root false),(42614,.peak),(4423,.peakOrder),(1176,.peakCap false true),(3247,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
          (.leaf [(1122,.g 1),(214,.g 19),(3598,.cycLo 0 false),(110,.cap 0 false false),(1010,.cap 0 false true),(1851,.cycLo 1 false),(434,.cycLo 1 true),(2767,.cycLo 2 true),(1119,.cap 2 false true),(3311,.cycLo 3 false),(3311,.cycLo 4 false),(1176,.cap 4 false false),(831,.cycLo 5 false),(3598,.cycLo 6 true),(3598,.thi),(19678,.root false),(41584,.peak),(4718,.peakOrder),(2660,.tri 3 true),(256,.cut [0,0,0,0,4096,0,0,904,4096]),(288,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1648,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(831,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(288,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))))
    (.split 0
      (.leaf [(717,.g 1),(343,.g 2),(2934,.cycLo 0 false),(1010,.cap 0 false false),(1533,.cap 0 false true),(2574,.cycLo 2 true),(89,.cap 2 false false),(2291,.cap 2 false true),(2574,.cycLo 3 false),(564,.cap 3 true false),(1235,.cycLo 4 false),(1904,.cycLo 4 true),(2544,.cap 4 false false),(564,.cycLo 5 false),(3138,.cycLo 6 true),(164,.deg 2),(3138,.thi),(17434,.root false),(45866,.peak),(5682,.peakOrder),(564,.cut [4096,0,0,4096,0,4096,0,0,4096]),(564,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1846,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(728,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
      (.leaf [(737,.g 1),(331,.g 2),(172,.g 19),(3632,.cycLo 0 false),(360,.cap 0 false false),(485,.cap 0 false true),(3065,.cycLo 2 true),(846,.cap 2 false true),(3544,.cycLo 3 false),(3544,.cycLo 4 false),(846,.cap 4 false false),(957,.cycLo 5 false),(4022,.cycLo 6 false),(3654,.thi),(20301,.root false),(42027,.peak),(4868,.peakOrder),(368,.peakCap false false),(3064,.tri 3 true),(479,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1261,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(957,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(479,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data2_ok : check ⟨![28442624,0,0,18284544,28442624,18284544,0,101580800,130023424],![50790400,18284544,22347776,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data2 = true := by decide +kernel


private def data3 : Tree :=
  .split 5
    (.split 6
      (.leaf [(888,.g 1),(154,.g 2),(5131,.cycLo 0 false),(5131,.cycLo 1 true),(5131,.cycLo 3 true),(5131,.cycLo 4 true),(5131,.cycLo 6 true),(3028,.thi),(14680,.root false),(45331,.peak),(5131,.peakOrder),(2103,.peakCap false true),(3028,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
      (.split 0
        (.leaf [(874,.g 1),(306,.g 2),(222,.g 18),(3318,.cycLo 0 false),(994,.cap 0 false false),(545,.cap 0 false true),(3318,.cycLo 1 true),(2051,.cycLo 2 true),(1267,.cap 2 false true),(3318,.cycLo 3 false),(3318,.cycLo 4 true),(1539,.cap 4 false true),(2233,.cycLo 6 false),(1085,.cycLo 6 true),(272,.deg 2),(3318,.thi),(18432,.root false),(45416,.peak),(4857,.peakOrder),(3045,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(272,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(806,.g 1),(143,.g 18),(3566,.cycLo 0 false),(2341,.cap 0 false false),(968,.cycLo 1 false),(2598,.cycLo 1 true),(3566,.cycLo 2 true),(3566,.cycLo 3 false),(3566,.cycLo 4 true),(356,.cap 4 false false),(1985,.cap 4 false true),(3566,.cycLo 6 false),(2341,.deg 2),(2341,.thi),(13003,.root false),(45817,.peak),(5907,.peakOrder),(1225,.peakCap false false),(2341,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))
    (.split 6
      (.split 0
        (.leaf [(735,.g 1),(371,.g 2),(2411,.cycLo 0 false),(2409,.cap 0 false true),(2411,.cycLo 1 true),(854,.cycLo 2 true),(2409,.cap 2 false true),(2059,.cycLo 3 false),(352,.cycLo 3 true),(1335,.cycLo 4 false),(1934,.cycLo 4 true),(2409,.cap 4 false true),(881,.cycLo 5 false),(837,.cycLo 5 true),(3270,.cycLo 6 true),(3270,.thi),(18165,.root false),(44940,.peak),(5679,.peakOrder),(859,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(859,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(692,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(859,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(709,.g 1),(64,.g 19),(2576,.cycLo 0 false),(3464,.cap 0 false false),(2576,.cycLo 1 false),(2576,.cycLo 2 true),(887,.cap 2 false true),(2576,.cycLo 3 false),(272,.cycLo 4 false),(2304,.cycLo 4 true),(3464,.cap 4 false false),(1689,.cycLo 6 false),(887,.cycLo 6 true),(2576,.deg 2),(2576,.thi),(14313,.root false),(47870,.peak),(6040,.peakOrder),(2576,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.split 0
        (.leaf [(725,.g 1),(347,.g 2),(115,.g 18),(3280,.cycLo 0 false),(1687,.cap 0 false false),(2546,.cycLo 1 false),(608,.cycLo 1 true),(444,.cycLo 2 true),(1687,.cap 2 false true),(3154,.cycLo 3 false),(1994,.cycLo 4 false),(1412,.cycLo 4 true),(1253,.cap 4 false false),(435,.cap 4 false true),(252,.cycLo 5 false),(3280,.cycLo 6 false),(3406,.thi),(18923,.root false),(45823,.peak),(5094,.peakOrder),(126,.cut [4096,4096,0,0,0,4096,0,0,4096]),(252,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(126,.cut [4096,0,0,0,0,4096,4096,0,4096]),(2777,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(252,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(652,.g 1),(208,.g 2),(2574,.cycLo 0 false),(2684,.cap 0 false false),(1930,.cycLo 1 false),(1930,.cycLo 2 true),(1548,.cap 2 false false),(1137,.cap 2 false true),(3217,.cycLo 3 false),(1203,.cycLo 4 false),(2014,.cycLo 4 true),(2272,.cap 4 false false),(412,.cap 4 false true),(1287,.cycLo 5 false),(2574,.cycLo 6 false),(3217,.thi),(17872,.root false),(43508,.peak),(5901,.peakOrder),(643,.cut [4096,4096,0,0,0,4096,0,0,4096]),(1287,.cut [0,4096,0,0,4096,0,4096,0,4096]),(643,.cut [4096,0,0,0,0,4096,4096,0,4096]),(1287,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data3_ok : check ⟨![28442624,18284544,0,0,28442624,0,0,101580800,130023424],![50790400,36569088,22347776,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data3 = true := by decide +kernel


private def data4 : Tree :=
  .leaf [(669,.g 1),(2189,.cycLo 0 false),(4744,.cap 0 false false),(3436,.cap 2 false false),(1308,.cap 2 false true),(2189,.cap 2 true true),(2189,.cycLo 3 false),(2189,.cycLo 4 true),(4744,.cap 4 false false),(2189,.cycLo 6 true),(2189,.thi),(12162,.root false),(50680,.peak),(6933,.peakOrder),(2189,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data4_ok : check ⟨![28442624,18284544,0,18284544,28442624,0,0,101580800,130023424],![50790400,36569088,22347776,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data4 = true := by decide +kernel


private def data5 : Tree :=
  .split 6
    (.leaf [(1123,.g 1),(104,.g 16),(238,.g 18),(3256,.cycLo 0 true),(1642,.cap 0 false true),(3256,.cycLo 1 true),(3256,.cycLo 2 true),(1259,.cap 2 false true),(3256,.cycLo 3 false),(372,.cycLo 4 false),(3110,.cycLo 4 true),(1642,.cap 4 false false),(226,.cycLo 5 true),(3256,.cycLo 6 true),(383,.deg 2),(3524,.thi),(14394,.root false),(46788,.peak),(5166,.peakOrder),(226,.cut [0,0,0,0,0,4096,0,2329,4096]),(2648,.cut [0,4096,0,4096,0,4096,4096,1245,4096]),(522,.cut [2101,4096,4096,4096,0,4096,4096,0,4096]),(129,.cut [0,4096,4096,4096,1343,4096,4096,0,4096]),(226,.cut [0,4096,0,4096,4096,0,4096,0,4096])])
    (.split 0
      (.leaf [(984,.g 1),(442,.g 18),(4071,.cycLo 0 true),(120,.cap 0 false true),(3724,.cycLo 1 true),(3724,.cycLo 2 true),(4950,.cycLo 3 false),(4319,.cycLo 4 false),(630,.cycLo 4 true),(36,.cap 4 false false),(1226,.cycLo 5 true),(3047,.cycLo 6 false),(1024,.cycLo 6 true),(61,.deg 2),(3391,.thi),(18237,.root false),(39731,.peak),(4986,.peakOrder),(1559,.peakCap false false),(347,.cut [4096,0,0,0,0,4096,0,984,4096]),(1287,.cut [0,4096,4096,4096,0,4096,4096,80,4096]),(1226,.cut [0,4096,0,0,4096,0,4096,0,4096]),(879,.cut [4096,4096,0,4096,0,4096,4096,0,4096])])
      (.leaf [(1302,.g 1),(491,.g 18),(3766,.cycLo 0 true),(232,.cap 0 false true),(1539,.cycLo 1 true),(1539,.cycLo 2 true),(1469,.cap 2 true true),(4059,.cycLo 3 false),(4160,.cycLo 4 false),(116,.cap 4 false false),(1151,.cycLo 5 false),(3766,.cycLo 6 false),(116,.deg 2),(4160,.thi),(22470,.root false),(40470,.peak),(4276,.peakOrder),(171,.cut [4096,0,0,0,0,0,0,904,4096]),(586,.cut [4096,0,0,0,0,4096,0,542,4096]),(2737,.cut [184,4096,4096,4096,0,4096,4096,0,4096]),(1051,.cut [0,4096,0,0,4096,0,4096,0,4096]),(101,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(271,.cut [4096,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data5_ok : check ⟨![28442624,0,0,0,50790400,0,0,101580800,130023424],![50790400,18284544,22347776,18284544,73138176,18284544,36569088,105644032,140181504]⟩ data5 = true := by decide +kernel


private def data6 : Tree :=
  .split 6
    (.split 0
      (.leaf [(941,.g 1),(219,.g 16),(3523,.cycLo 0 true),(1309,.cap 0 false true),(3523,.cycLo 1 true),(1783,.cycLo 2 true),(14,.cap 2 false true),(3523,.cycLo 3 false),(4127,.cycLo 4 false),(1309,.cap 4 false false),(604,.cycLo 5 true),(3523,.cycLo 6 true),(1332,.deg 2),(3144,.thi),(17256,.root false),(44308,.peak),(5435,.peakOrder),(983,.peakCap false false),(1936,.cut [0,4096,4096,4096,0,4096,4096,80,4096]),(604,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(604,.cut [4096,4096,0,4096,0,4096,4096,0,4096])])
      (.split 2
        (.leaf [(1278,.g 1),(234,.g 16),(99,.g 18),(112,.g 19),(3609,.cycLo 0 true),(838,.cap 0 false true),(3359,.cycLo 1 true),(3359,.cycLo 2 true),(250,.cap 2 true true),(3609,.cycLo 3 false),(3609,.cycLo 4 false),(838,.cap 4 false false),(3609,.cycLo 6 true),(924,.deg 2),(3609,.thi),(17848,.root false),(44758,.peak),(4447,.peakOrder),(2435,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1175,.cut [0,4096,4096,4096,0,4096,4096,301,4096])])
        (.leaf [(1496,.g 1),(432,.g 16),(99,.g 19),(3995,.cycLo 0 true),(2608,.cycLo 1 false),(1177,.cycLo 1 true),(1658,.cycLo 2 false),(2128,.cycLo 2 true),(3785,.cycLo 3 false),(3995,.cycLo 4 false),(657,.cycLo 5 true),(3995,.cycLo 6 true),(3995,.thi),(18561,.root false),(43222,.peak),(3995,.peakOrder),(448,.cut [0,0,0,0,0,0,4096,2329,4096]),(3128,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(209,.cut [4096,0,0,0,0,4096,0,0,4096]),(209,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(209,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))
    (.split 0
      (.split 2
        (.leaf [(13,.g 1),(13,.g 18),(10,.cycLo 0 true),(81,.cap 0 false true),(5,.cycLo 1 true),(81,.cap 2 false true),(10,.cycLo 4 false),(81,.cap 4 false false),(5,.cycLo 5 false),(10,.cycLo 6 false),(10,.thi),(51,.root false),(528,.peak),(90,.peakOrder),(5,.cut [4096,0,0,0,0,4096,0,261,4096]),(5,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(5,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1149,.g 1),(33,.g 16),(368,.g 18),(4046,.cycLo 0 true),(3488,.cycLo 1 true),(3488,.cycLo 2 true),(3488,.cycLo 3 false),(4430,.cycLo 4 false),(1115,.cycLo 5 false),(4046,.cycLo 6 false),(3733,.thi),(20737,.root false),(40116,.peak),(4603,.peakOrder),(870,.peakCap false false),(557,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1115,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(557,.cut [4096,0,0,0,0,4096,4096,0,4096]),(946,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1115,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(1321,.g 1),(400,.g 18),(4698,.cycLo 0 true),(2577,.cycLo 1 true),(4698,.cycLo 3 false),(4513,.cycLo 4 false),(4604,.cycLo 6 false),(4240,.thi),(23557,.root false),(37876,.peak),(4698,.peakOrder),(457,.peakCap false false),(157,.cut [0,4096,4096,4096,0,4096,1669,0,4096]),(174,.cut [4096,0,0,0,0,4096,0,0,4096]),(1853,.cut [4096,0,0,4096,0,4096,0,0,4096]),(2120,.cut [0,4096,0,0,4096,0,4096,0,4096]),(93,.cut [4096,0,0,4096,0,4096,4096,0,4096]),(1963,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data6_ok : check ⟨![28442624,0,0,0,50790400,18284544,0,101580800,130023424],![50790400,18284544,22347776,18284544,73138176,36569088,36569088,105644032,140181504]⟩ data6 = true := by decide +kernel


private def data7 : Tree :=
  .split 6
    (.split 0
      (.leaf [(1076,.g 1),(242,.g 16),(3146,.cycLo 0 true),(1901,.cap 0 false true),(3146,.cycLo 1 true),(2564,.cycLo 2 false),(582,.cycLo 2 true),(172,.cap 2 false true),(3164,.cycLo 3 false),(2483,.cycLo 4 false),(699,.cycLo 4 true),(1901,.cap 4 false false),(18,.cycLo 5 true),(3146,.cycLo 6 true),(1764,.deg 2),(3200,.thi),(16667,.root false),(45813,.peak),(5101,.peakOrder),(1290,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1819,.cut [0,4096,4096,4096,0,4096,4096,80,4096]),(18,.cut [0,4096,0,4096,4096,0,0,0,4096]),(18,.cut [0,0,0,4096,4096,0,4096,0,4096]),(54,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(18,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
      (.split 2
        (.leaf [(1242,.g 1),(281,.g 16),(15,.g 18),(3605,.cycLo 0 true),(1237,.cap 0 false true),(3605,.cycLo 2 false),(544,.cap 2 false true),(3605,.cycLo 3 false),(3333,.cycLo 4 false),(272,.cycLo 4 true),(1237,.cap 4 false false),(3605,.cycLo 6 true),(747,.deg 2),(3605,.thi),(17699,.root false),(46924,.peak),(4841,.peakOrder),(2858,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(747,.cut [0,4096,4096,4096,0,4096,4096,301,4096])])
        (.leaf [(15,.g 1),(5,.g 16),(40,.cycLo 0 true),(2,.cap 0 false true),(40,.cycLo 2 false),(2,.cap 2 false false),(40,.cycLo 3 false),(40,.cycLo 4 false),(2,.cap 4 false false),(40,.cycLo 6 true),(40,.thi),(195,.root false),(457,.peak),(42,.peakOrder),(40,.cut [0,4096,0,4096,0,4096,4096,522,4096])])))
    (.split 0
      (.leaf [(854,.g 1),(293,.g 18),(4579,.cycLo 0 true),(64,.cap 0 false true),(4579,.cycLo 1 true),(3900,.cycLo 2 false),(679,.cycLo 2 true),(5436,.cycLo 3 false),(5428,.cycLo 4 false),(64,.cap 4 false false),(849,.cycLo 5 false),(1501,.cycLo 6 false),(3078,.cycLo 6 true),(64,.deg 2),(2634,.thi),(14633,.root false),(40428,.peak),(5500,.peakOrder),(2802,.peakCap false false),(849,.cut [0,4096,0,0,4096,0,4096,0,4096]),(857,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(921,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(7,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
      (.leaf [(13,.g 1),(4,.g 18),(40,.cycLo 0 true),(6,.cap 0 false true),(22,.cycLo 1 true),(22,.cycLo 2 false),(2,.cap 2 true false),(40,.cycLo 3 false),(40,.cycLo 4 false),(6,.cap 4 false false),(17,.cycLo 5 false),(35,.cycLo 6 false),(3,.cycLo 6 true),(6,.deg 2),(40,.thi),(220,.root false),(387,.peak),(45,.peakOrder),(6,.cut [4096,0,0,4096,0,0,0,0,4096]),(9,.cut [4096,0,0,4096,0,4096,0,0,4096]),(1,.cut [4096,0,0,4096,0,0,4096,0,4096]),(15,.cut [0,4096,0,0,4096,0,4096,0,4096]),(23,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data7_ok : check ⟨![28442624,0,0,18284544,50790400,0,0,101580800,130023424],![50790400,18284544,22347776,36569088,73138176,18284544,36569088,105644032,140181504]⟩ data7 = true := by decide +kernel


private def data8 : Tree :=
  .split 6
    (.split 0
      (.leaf [(890,.g 1),(69,.g 16),(1281,.cycLo 0 false),(2895,.cycLo 0 true),(1476,.cap 0 false true),(3143,.cycLo 1 true),(3143,.cycLo 2 false),(1118,.cap 2 false false),(3660,.cycLo 3 false),(3660,.cycLo 4 false),(1476,.cap 4 false false),(1033,.cycLo 5 true),(4176,.cycLo 6 true),(358,.deg 2),(2940,.thi),(16335,.root false),(41999,.peak),(5653,.peakOrder),(1236,.peakCap false false),(1033,.cut [4096,0,0,4096,0,4096,0,0,4096]),(517,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1391,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(517,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
      (.leaf [(1094,.g 1),(109,.g 19),(3724,.cycLo 0 true),(1249,.cap 0 false true),(2447,.cycLo 2 false),(689,.cap 2 false false),(3421,.cycLo 3 false),(3113,.cycLo 4 false),(1270,.cap 4 false false),(1277,.cycLo 5 false),(2089,.cycLo 6 false),(1635,.cycLo 6 true),(560,.deg 2),(3724,.thi),(19899,.root false),(41221,.peak),(4973,.peakOrder),(4085,.tri 3 true),(308,.cut [0,0,0,4096,0,0,0,1606,4096]),(363,.cut [0,0,0,0,4096,0,0,241,4096]),(303,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1837,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(611,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))
    (.leaf [(8,.g 1),(1,.g 2),(21,.cycLo 0 false),(17,.cycLo 0 true),(18,.cap 0 false false),(19,.cycLo 2 false),(18,.cap 2 false false),(38,.cycLo 3 false),(12,.cycLo 4 false),(18,.cap 4 false false),(19,.cycLo 5 false),(38,.cycLo 6 false),(38,.thi),(210,.root false),(413,.peak),(55,.peakOrder),(19,.cut [4096,0,0,4096,0,4096,0,0,4096]),(19,.cut [0,4096,0,0,4096,0,4096,0,4096]),(19,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data8_ok : check ⟨![28442624,0,0,18284544,50790400,18284544,0,101580800,130023424],![50790400,18284544,22347776,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data8 = true := by decide +kernel


private def data9 : Tree :=
  .split 6
    (.split 0
      (.split 2
        (.leaf [(1192,.g 1),(29,.g 2),(136,.g 10),(225,.g 16),(219,.g 18),(3405,.cycLo 0 true),(1534,.cap 0 false true),(1313,.cycLo 1 true),(1313,.cycLo 2 true),(3626,.cap 2 false true),(606,.cap 2 true true),(3405,.cycLo 3 false),(633,.cycLo 4 false),(2772,.cycLo 4 true),(1534,.cap 4 false false),(1486,.cyc 5 true),(3405,.cycLo 6 true),(3405,.thi),(13571,.root false),(46358,.peak),(4939,.peakOrder),(2092,.cut [0,4096,4096,4096,0,4096,4096,4096,1186]),(2800,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(1299,.g 1),(37,.g 2),(34,.g 10),(272,.g 16),(209,.g 18),(3640,.cycLo 0 true),(763,.cap 0 false true),(460,.cycLo 1 false),(3180,.cycLo 1 true),(3640,.cycLo 2 false),(763,.cap 2 false false),(3640,.cycLo 3 false),(1439,.cycLo 4 false),(2202,.cycLo 4 true),(763,.cap 4 false false),(3640,.cycLo 6 true),(3640,.thi),(17647,.root false),(44687,.peak),(4403,.peakOrder),(3640,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
      (.split 2
        (.leaf [(1287,.g 1),(297,.g 16),(151,.g 18),(3712,.cycLo 0 true),(792,.cap 0 false true),(691,.cycLo 1 false),(374,.cycLo 1 true),(374,.cycLo 2 true),(2648,.cap 2 true true),(3712,.cycLo 3 false),(2201,.cycLo 4 false),(1511,.cycLo 4 true),(792,.cap 4 false false),(2481,.cycLo 6 false),(1232,.cycLo 6 true),(1064,.deg 2),(3712,.thi),(19108,.root false),(45645,.peak),(4504,.peakOrder),(3712,.cut [0,4096,4096,4096,0,4096,4096,301,4096])])
        (.leaf [(1545,.g 1),(497,.g 16),(97,.g 18),(139,.cycLo 0 false),(3783,.cycLo 0 true),(3922,.cycLo 1 false),(3783,.cycLo 2 false),(3922,.cycLo 3 false),(2157,.cycLo 4 false),(1765,.cycLo 4 true),(155,.cycLo 5 true),(3922,.cycLo 6 true),(3922,.thi),(19122,.root false),(43579,.peak),(3922,.peakOrder),(3768,.cut [0,4096,0,4096,0,4096,4096,522,4096])])))
    (.split 0
      (.split 2
        (.leaf [(13,.g 1),(1,.g 2),(21,.g 18),(101,.cap 0 false true),(101,.cap 2 false true),(101,.cap 4 false false),(561,.peak),(101,.peakOrder)])
        (.leaf [(1329,.g 1),(132,.g 16),(361,.g 18),(3612,.cycLo 0 true),(29,.cap 0 false false),(3490,.cycLo 1 true),(3490,.cycLo 2 false),(3918,.cycLo 3 false),(3628,.cycLo 4 false),(291,.cycLo 4 true),(429,.cycLo 5 false),(3612,.cycLo 6 false),(3918,.thi),(21569,.root false),(41157,.peak),(3918,.peakOrder),(1504,.tri 4 true),(122,.cut [4096,0,0,0,0,4096,0,984,4096]),(168,.cut [0,4096,0,0,0,4096,4096,161,4096]),(2586,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(307,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(429,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(1373,.g 1),(585,.g 18),(3309,.cycLo 0 false),(816,.cycLo 0 true),(257,.cap 0 false false),(1199,.cycLo 1 true),(760,.cap 2 true false),(725,.cap 2 true true),(4125,.cycLo 3 false),(4125,.cycLo 4 false),(886,.cycLo 5 false),(4125,.cycLo 6 false),(313,.deg 2),(4125,.thi),(21295,.root false),(39370,.peak),(4125,.peakOrder),(4083,.tri 4 true),(313,.cut [0,4096,4096,4096,0,4096,4096,4096,462]),(1164,.cut [4096,0,0,0,0,0,0,904,4096]),(2926,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data9_ok : check ⟨![28442624,18284544,0,0,50790400,0,0,101580800,130023424],![50790400,36569088,22347776,18284544,73138176,18284544,36569088,105644032,140181504]⟩ data9 = true := by decide +kernel


private def data10 : Tree :=
  .split 6
    (.split 0
      (.split 2
        (.leaf [(1049,.g 1),(16,.g 16),(246,.g 18),(4917,.cycLo 0 true),(1808,.cycLo 1 true),(3108,.cap 2 true true),(4233,.cycLo 3 false),(4917,.cycLo 4 false),(4012,.cycLo 6 false),(904,.cycLo 6 true),(3108,.thi),(17267,.root false),(44581,.peak),(4917,.peakOrder),(1808,.peakCap false false),(3108,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1354,.g 1),(352,.g 16),(18,.g 18),(3581,.cycLo 0 true),(327,.cap 0 false true),(3581,.cycLo 1 false),(3581,.cycLo 2 false),(327,.cap 2 false false),(3581,.cycLo 3 false),(3790,.cycLo 4 false),(327,.cap 4 false false),(419,.cycLo 5 true),(3790,.cycLo 6 true),(3790,.thi),(20296,.root false),(42767,.peak),(4117,.peakOrder),(210,.cut [0,0,0,0,0,0,4096,2329,4096]),(456,.cut [0,4096,0,0,0,4096,4096,161,4096]),(210,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(210,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2705,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(210,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.split 2
        (.split 4
          (.leaf [(1204,.g 1),(272,.g 16),(3721,.cycLo 0 false),(1010,.cap 0 false true),(1476,.cycLo 1 true),(1669,.cap 2 true false),(468,.cap 2 true true),(3298,.cycLo 3 false),(3721,.cycLo 4 false),(1010,.cap 4 false false),(108,.cycLo 5 false),(3362,.cycLo 6 true),(1010,.deg 2),(3721,.thi),(20670,.root false),(44364,.peak),(4731,.peakOrder),(358,.cut [0,4096,0,0,4096,0,0,0,4096]),(108,.cut [4096,0,0,0,0,4096,0,0,4096]),(108,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(358,.cut [4096,0,4096,4096,0,4096,4096,0,4096]),(3255,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
          (.leaf [(13,.g 1),(3,.g 18),(41,.cycLo 0 true),(27,.cycLo 1 false),(14,.cap 2 true false),(39,.cycLo 3 false),(2,.cycLo 3 true),(42,.cycLo 4 false),(14,.cycLo 5 false),(28,.cycLo 6 false),(42,.thi),(221,.root false),(386,.peak),(42,.peakOrder),(45,.tri 4 true),(13,.cut [0,4096,0,0,0,4096,0,522,4096]),(13,.cut [4096,0,4096,4096,0,4096,4096,0,4096]),(15,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
        (.leaf [(9,.g 1),(1,.g 16),(30,.cycLo 0 false),(10,.cycLo 0 true),(10,.cap 0 false false),(5,.cap 0 false true),(40,.cycLo 1 false),(15,.cap 2 false false),(40,.cycLo 3 false),(40,.cycLo 4 false),(15,.cap 4 false false),(40,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(222,.root false),(307,.peak),(55,.peakOrder),(40,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(40,.cut [0,4096,0,0,4096,0,4096,0,4096])])))
    (.leaf [(1047,.g 1),(300,.g 2),(325,.g 18),(4084,.cycLo 0 false),(4084,.cycLo 1 true),(2954,.cycLo 3 false),(4084,.cycLo 4 false),(4084,.cycLo 6 false),(4084,.thi),(22691,.root false),(41882,.peak),(4084,.peakOrder),(2210,.tri 4 true),(630,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(3454,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data10_ok : check ⟨![28442624,18284544,0,0,50790400,18284544,0,101580800,130023424],![50790400,36569088,22347776,18284544,73138176,36569088,36569088,105644032,140181504]⟩ data10 = true := by decide +kernel


private def data11 : Tree :=
  .split 5
    (.split 6
      (.split 0
        (.leaf [(1014,.g 1),(379,.g 16),(158,.g 18),(4977,.cycLo 0 true),(784,.cap 0 false true),(2881,.cycLo 1 true),(2881,.cycLo 2 false),(784,.cap 2 false false),(2096,.cap 2 true false),(4982,.cycLo 3 false),(4977,.cycLo 4 false),(784,.cap 4 false false),(4977,.cycLo 6 true),(2111,.thi),(11727,.root false),(43736,.peak),(5767,.peakOrder),(2871,.peakCap false false),(5,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(2101,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(5,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
        (.split 2
          (.split 4
            (.leaf [(1251,.g 1),(261,.g 16),(40,.g 18),(563,.cycLo 0 false),(3787,.cycLo 0 true),(234,.cycLo 1 false),(563,.cycLo 1 true),(797,.cycLo 2 false),(3553,.cap 2 true false),(4350,.cycLo 3 false),(4350,.cycLo 4 false),(1456,.cycLo 6 false),(2894,.cycLo 6 true),(3553,.thi),(19739,.root false),(43907,.peak),(4350,.peakOrder),(797,.peakCap false true),(3553,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
            (.leaf [(13,.g 1),(4,.g 18),(42,.cycLo 0 true),(21,.cycLo 1 false),(15,.cap 2 true false),(42,.cycLo 3 false),(42,.cycLo 4 false),(28,.cycLo 6 false),(1,.cycLo 6 true),(42,.thi),(226,.root false),(394,.peak),(42,.peakOrder),(45,.tri 4 true),(13,.cut [0,4096,0,4096,0,0,0,522,4096]),(13,.cut [4096,0,4096,4096,0,4096,4096,0,4096]),(15,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
          (.leaf [(12,.g 1),(3,.g 16),(43,.cycLo 0 false),(8,.cap 0 false true),(34,.cycLo 1 false),(8,.cap 2 false false),(43,.cycLo 3 false),(43,.cycLo 4 false),(8,.cap 4 false false),(43,.cycLo 6 true),(43,.thi),(236,.root false),(353,.peak),(51,.peakOrder),(30,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(30,.cut [0,4096,0,0,4096,0,4096,0,4096]),(13,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
      (.leaf [(11,.g 1),(3,.g 18),(5,.cycLo 0 false),(26,.cycLo 0 true),(21,.cap 0 false false),(5,.cycLo 1 false),(26,.cycLo 1 true),(31,.cycLo 2 false),(21,.cap 2 false false),(31,.cycLo 3 false),(31,.cycLo 4 false),(21,.cap 4 false false),(31,.cycLo 6 false),(31,.thi),(171,.root false),(456,.peak),(51,.peakOrder),(31,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(9,.g 1),(9,.cycLo 0 false),(19,.cycLo 0 true),(29,.cap 0 false false),(28,.cycLo 1 false),(28,.cycLo 2 false),(29,.cap 2 false false),(28,.cycLo 3 false),(28,.cycLo 4 false),(29,.cap 4 false false),(9,.cycLo 6 false),(19,.cycLo 6 true),(28,.thi),(155,.root false),(469,.peak),(57,.peakOrder),(28,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data11_ok : check ⟨![28442624,18284544,0,18284544,50790400,0,0,101580800,130023424],![50790400,36569088,22347776,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data11 = true := by decide +kernel


private def data12 : Tree :=
  .split 0
    (.leaf [(13,.g 1),(2,.g 14),(2,.g 16),(31,.cycLo 0 true),(25,.cap 0 false true),(31,.cycLo 1 true),(28,.cycLo 2 false),(3,.cycLo 2 true),(4,.cap 2 false false),(21,.cap 2 false true),(31,.cycLo 3 true),(31,.cycLo 4 true),(25,.cap 4 false true),(31,.cycLo 6 true),(31,.thi),(121,.root false),(484,.peak),(56,.peakOrder),(31,.cut [0,4096,0,4096,0,4096,4096,1245,4096])])
    (.split 2
      (.leaf [(10,.g 1),(3,.g 14),(35,.cycLo 0 false),(18,.cap 0 false false),(35,.cycLo 1 true),(35,.cycLo 2 false),(18,.cap 2 false false),(9,.cycLo 3 false),(26,.cycLo 3 true),(35,.cycLo 4 true),(18,.cap 4 false true),(35,.cycLo 6 true),(32,.thi),(123,.root false),(475,.peak),(54,.peakOrder),(4,.peakCap false false),(32,.cut [0,4096,0,4096,0,4096,4096,1245,4096])])
      (.leaf [(12,.g 1),(7,.g 14),(41,.cycLo 0 false),(41,.cycLo 1 false),(41,.cycLo 2 false),(20,.cycLo 3 false),(20,.cycLo 3 true),(41,.cycLo 4 true),(41,.cycLo 6 false),(41,.thi),(158,.root false),(454,.peak),(41,.peakOrder),(41,.cut [0,4096,0,4096,0,4096,4096,1245,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data12_ok : check ⟨![28442624,0,22347776,0,28442624,0,0,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,18284544,18284544,105644032,140181504]⟩ data12 = true := by decide +kernel


private def data13 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(8,.g 1),(5,.g 2),(2,.g 14),(4,.g 18),(36,.cycLo 0 false),(8,.cap 0 false true),(36,.cycLo 1 true),(36,.cycLo 2 true),(8,.cap 2 false true),(36,.cycLo 3 false),(36,.cycLo 4 true),(8,.cap 4 false true),(22,.cyc 5 true),(36,.cycLo 6 true),(36,.thi),(123,.root false),(452,.peak),(45,.peakOrder),(33,.cut [0,4096,0,4096,0,4096,4096,4096,1355]),(25,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(1116,.g 1),(286,.g 2),(383,.g 16),(261,.g 18),(3925,.cycLo 0 true),(2289,.cycLo 1 false),(1635,.cycLo 1 true),(2289,.cycLo 2 false),(1635,.cycLo 2 true),(3925,.cycLo 3 false),(3925,.cycLo 4 true),(3925,.cycLo 6 true),(3925,.thi),(19025,.root false),(43607,.peak),(3925,.peakOrder),(3925,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
      (.split 4
        (.leaf [(1071,.g 1),(304,.g 2),(121,.g 8),(271,.g 14),(232,.g 16),(95,.g 18),(3923,.cycLo 0 false),(3923,.cycLo 1 false),(3923,.cycLo 2 false),(3923,.cycLo 3 false),(3923,.cycLo 4 true),(3923,.cycLo 6 true),(3923,.thi),(19016,.root false),(43586,.peak),(3923,.peakOrder),(3923,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(16,.g 1),(2,.g 14),(5,.g 16),(3,.g 18),(39,.cycLo 0 true),(39,.cycLo 1 false),(39,.cycLo 2 false),(39,.cycLo 3 false),(39,.cycLo 4 false),(39,.cycLo 6 true),(39,.thi),(189,.root false),(434,.peak),(39,.peakOrder),(39,.cut [0,4096,0,4096,0,4096,4096,522,4096])])))
    (.split 2
      (.split 4
        (.leaf [(1073,.g 1),(277,.g 2),(383,.g 14),(216,.g 18),(3929,.cycLo 0 false),(3929,.cycLo 1 false),(1855,.cycLo 2 false),(2073,.cycLo 2 true),(2073,.cycLo 3 false),(1855,.cycLo 3 true),(3929,.cycLo 4 true),(3929,.cycLo 6 false),(3929,.thi),(19044,.root false),(43651,.peak),(3929,.peakOrder),(3929,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(1270,.g 1),(268,.g 14),(135,.g 16),(144,.g 18),(4259,.cycLo 0 false),(13,.cap 0 false false),(2703,.cycLo 1 false),(2902,.cycLo 2 false),(4160,.cycLo 3 false),(4259,.cycLo 4 true),(99,.cycLo 5 true),(4259,.cycLo 6 false),(4259,.thi),(21606,.root false),(39785,.peak),(4259,.peakOrder),(99,.cut [4096,0,0,0,0,4096,0,542,4096]),(2803,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1258,.cut [4096,0,0,0,4096,0,0,0,4096]),(99,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1358,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(1600,.g 1),(544,.g 14),(327,.g 16),(217,.g 18),(3952,.cycLo 0 false),(2634,.cycLo 1 false),(3952,.cycLo 2 false),(3952,.cycLo 3 false),(3952,.cycLo 4 true),(3952,.cycLo 6 false),(3952,.thi),(19156,.root false),(43908,.peak),(3952,.peakOrder),(3952,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data13_ok : check ⟨![28442624,0,22347776,0,28442624,0,18284544,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,18284544,36569088,105644032,140181504]⟩ data13 = true := by decide +kernel


private def data14 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(8,.g 1),(5,.g 2),(2,.g 16),(4,.g 19),(36,.cycLo 0 false),(8,.cap 0 false true),(36,.cycLo 1 true),(36,.cycLo 2 true),(8,.cap 2 false true),(36,.cycLo 3 false),(36,.cycLo 4 true),(8,.cap 4 false true),(22,.cyc 5 false),(36,.cycLo 6 true),(36,.thi),(123,.root false),(452,.peak),(45,.peakOrder),(33,.cut [0,4096,0,4096,0,4096,4096,4096,1355]),(25,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(1073,.g 1),(277,.g 2),(383,.g 16),(216,.g 19),(2073,.cycLo 0 false),(1855,.cycLo 0 true),(1855,.cycLo 1 false),(2073,.cycLo 1 true),(3929,.cycLo 2 false),(3929,.cycLo 3 false),(3929,.cycLo 4 false),(3929,.cycLo 6 true),(3929,.thi),(19044,.root false),(43651,.peak),(3929,.peakOrder),(3929,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
      (.split 4
        (.leaf [(1071,.g 1),(304,.g 2),(121,.g 11),(232,.g 14),(271,.g 16),(95,.g 19),(3923,.cycLo 0 false),(3923,.cycLo 1 false),(3923,.cycLo 2 false),(3923,.cycLo 3 false),(3923,.cycLo 4 true),(3923,.cycLo 6 true),(3923,.thi),(19016,.root false),(43586,.peak),(3923,.peakOrder),(3923,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(16,.g 1),(7,.g 16),(3,.g 19),(39,.cycLo 0 true),(39,.cycLo 1 false),(39,.cycLo 2 false),(39,.cycLo 3 false),(39,.cycLo 4 false),(39,.cycLo 6 true),(39,.thi),(189,.root false),(434,.peak),(39,.peakOrder),(39,.cut [0,4096,0,4096,0,4096,4096,522,4096])])))
    (.split 2
      (.split 4
        (.leaf [(1116,.g 1),(286,.g 2),(383,.g 14),(261,.g 19),(3925,.cycLo 0 false),(2289,.cycLo 1 false),(1635,.cycLo 1 true),(2289,.cycLo 2 false),(1635,.cycLo 2 true),(3925,.cycLo 3 true),(3925,.cycLo 4 true),(3925,.cycLo 6 true),(3925,.thi),(19025,.root false),(43607,.peak),(3925,.peakOrder),(3925,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
        (.leaf [(1270,.g 1),(135,.g 14),(268,.g 16),(144,.g 19),(4160,.cycLo 0 false),(2902,.cycLo 1 false),(2703,.cycLo 2 false),(4259,.cycLo 3 false),(4259,.cycLo 4 false),(13,.cap 4 false false),(99,.cycLo 5 true),(4259,.cycLo 6 true),(4259,.thi),(21606,.root false),(39785,.peak),(4259,.peakOrder),(99,.cut [0,0,0,0,4096,0,4096,542,4096]),(2803,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1258,.cut [4096,0,0,0,4096,0,0,0,4096]),(99,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1358,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(1603,.g 1),(436,.g 14),(367,.g 16),(109,.g 19),(3959,.cycLo 0 false),(2639,.cycLo 1 false),(3959,.cycLo 2 false),(3959,.cycLo 3 false),(3959,.cycLo 4 true),(3959,.cycLo 6 true),(3959,.thi),(19190,.root false),(43986,.peak),(3959,.peakOrder),(3959,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data14_ok : check ⟨![28442624,0,22347776,0,28442624,18284544,0,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,36569088,18284544,105644032,140181504]⟩ data14 = true := by decide +kernel


private def data15 : Tree :=
  .split 8
    (.split 1
      (.leaf [(974,.g 1),(416,.g 2),(132,.g 14),(111,.g 16),(3000,.cycLo 0 false),(960,.cycLo 0 true),(3960,.cycLo 1 true),(3960,.cycLo 2 true),(3000,.cycLo 3 false),(960,.cycLo 3 true),(3960,.cycLo 4 true),(1123,.cycLo 5 false),(3960,.cycLo 6 true),(3960,.thi),(16489,.root false),(43995,.peak),(3960,.peakOrder),(1123,.cut [0,0,0,0,0,4096,0,1707,4096]),(1123,.cut [0,0,0,0,0,0,4096,1707,4096]),(2836,.cut [0,4096,0,4096,0,4096,4096,80,4096])])
      (.split 3
        (.split 5
          (.leaf [(9,.g 1),(4,.g 2),(2,.g 16),(38,.cycLo 0 false),(6,.cycLo 1 false),(32,.cycLo 1 true),(38,.cycLo 2 true),(27,.cycLo 3 true),(31,.cycLo 4 false),(12,.cycLo 4 true),(28,.cycLo 5 false),(43,.cycLo 6 true),(43,.thi),(190,.root false),(386,.peak),(43,.peakOrder),(12,.cut [0,0,0,0,0,4096,0,1887,4096]),(4,.cut [0,0,0,0,0,0,4096,1707,4096]),(1,.cut [0,4096,0,0,0,0,4096,1165,4096]),(4,.cut [0,4096,0,4096,0,0,4096,984,4096]),(14,.cut [0,4096,298,4096,0,4096,4096,0,4096]),(11,.cut [4096,0,4096,0,0,4096,0,0,4096]),(5,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(3,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(16,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1,.cut [0,0,4096,4096,0,4096,4096,0,4096])])
          (.leaf [(868,.g 1),(377,.g 2),(134,.g 14),(3373,.cycLo 0 false),(2701,.cycLo 1 false),(1573,.cycLo 1 true),(3373,.cycLo 2 true),(3373,.cycLo 3 false),(1188,.cycLo 4 false),(3086,.cycLo 4 true),(1803,.cycLo 5 false),(4273,.cycLo 6 false),(4025,.thi),(18401,.root false),(41101,.peak),(4273,.peakOrder),(248,.peakCap false true),(903,.cut [0,0,0,0,0,4096,0,1526,4096]),(903,.cut [0,0,0,0,0,0,4096,1707,4096]),(900,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(900,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1322,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(900,.cut [0,0,4096,4096,0,4096,4096,0,4096])]))
        (.leaf [(8,.g 1),(2,.g 2),(33,.cycLo 0 false),(15,.cap 0 false false),(24,.cycLo 1 false),(9,.cycLo 1 true),(33,.cycLo 2 false),(15,.cap 2 false true),(33,.cycLo 3 false),(33,.cycLo 4 false),(15,.cap 4 false false),(33,.cycLo 6 false),(33,.thi),(183,.root false),(450,.peak),(48,.peakOrder),(33,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
    (.leaf [(9,.g 1),(5,.g 2),(2,.g 14),(2,.g 16),(37,.cycLo 0 false),(23,.cycLo 1 false),(14,.cycLo 1 true),(23,.cycLo 2 false),(14,.cycLo 2 true),(37,.cycLo 3 false),(37,.cycLo 4 true),(5,.cycLo 5 true),(37,.cycLo 6 true),(37,.thi),(197,.root false),(441,.peak),(37,.peakOrder),(5,.cut [0,0,0,0,0,4096,0,1506,4096]),(5,.cut [0,0,0,0,0,0,4096,1506,4096]),(32,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data15_ok : check ⟨![28442624,0,22347776,0,28442624,18284544,18284544,101580800,130023424],![39616512,18284544,33521664,18284544,39616512,36569088,36569088,105644032,140181504]⟩ data15 = true := by decide +kernel


private def data16 : Tree :=
  .split 8
    (.split 1
      (.split 3
        (.leaf [(1212,.g 1),(129,.g 2),(270,.g 16),(4004,.cycLo 0 true),(4004,.cycLo 1 true),(4004,.cycLo 2 true),(4004,.cycLo 3 false),(4004,.cycLo 4 false),(277,.cycLo 5 false),(1029,.cycLo 5 true),(4004,.cycLo 6 true),(4004,.thi),(15241,.root false),(44494,.peak),(4004,.peakOrder),(1307,.cut [0,0,0,0,0,4096,0,1707,4096]),(1307,.cut [0,0,0,0,0,0,4096,1707,4096]),(2698,.cut [0,4096,0,4096,0,4096,4096,261,4096])])
        (.split 5
          (.leaf [(1167,.g 1),(48,.g 2),(125,.g 16),(4220,.cycLo 0 false),(4220,.cycLo 1 true),(2200,.cycLo 2 false),(2021,.cycLo 2 true),(2865,.cycLo 3 false),(4268,.cycLo 4 false),(3615,.cycLo 5 false),(458,.cycLo 6 false),(3810,.cycLo 6 true),(4268,.thi),(14937,.root false),(39628,.peak),(4268,.peakOrder),(2213,.cut [0,0,0,0,0,4096,0,1887,4096]),(47,.cut [0,0,0,0,0,0,4096,1707,4096]),(444,.cut [0,0,0,4096,0,0,4096,1165,4096]),(1721,.cut [0,4096,0,4096,0,0,4096,984,4096]),(653,.cut [0,4096,298,4096,0,4096,4096,0,4096]),(1355,.cut [4096,0,4096,0,0,4096,0,0,4096]),(47,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1402,.cut [0,4096,0,4096,4096,0,4096,0,4096])])
          (.leaf [(9,.g 1),(2,.g 2),(1,.g 16),(14,.cycLo 0 false),(7,.cycLo 1 false),(29,.cycLo 1 true),(44,.cycLo 2 false),(31,.cycLo 3 false),(32,.cycLo 4 false),(37,.cycLo 5 false),(44,.cycLo 6 false),(44,.thi),(230,.root false),(317,.peak),(44,.peakOrder),(51,.tri 2 true),(7,.cut [0,0,0,0,0,4096,0,1526,4096]),(9,.cut [0,4096,4096,0,966,0,4096,0,4096]),(30,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(8,.cut [0,0,0,4096,4096,0,4096,0,4096]),(5,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(7,.cut [0,0,4096,0,0,4096,4096,0,4096])])))
      (.leaf [(790,.g 1),(176,.g 2),(201,.g 16),(4754,.cycLo 0 false),(4754,.cycLo 1 false),(2376,.cycLo 2 false),(2378,.cycLo 2 true),(4754,.cycLo 3 false),(4754,.cycLo 4 false),(4020,.cycLo 5 false),(2654,.cycLo 6 false),(2100,.cycLo 6 true),(4020,.thi),(22331,.root false),(26411,.peak),(4754,.peakOrder),(734,.peakCap false true),(4020,.cut [4096,0,4096,0,0,4096,0,0,4096]),(4020,.cut [0,4096,0,0,4096,0,4096,0,4096])]))
    (.leaf [(8,.g 1),(4,.g 2),(8,.g 16),(13,.cycLo 0 false),(20,.cycLo 0 true),(31,.cap 0 false true),(6,.cycLo 1 false),(31,.cap 2 false false),(33,.cycLo 3 false),(33,.cycLo 4 false),(31,.cap 4 false false),(6,.cycLo 5 true),(33,.cycLo 6 true),(33,.thi),(167,.root false),(416,.peak),(63,.peakOrder),(6,.cut [0,0,0,0,0,4096,0,1506,4096]),(6,.cut [0,0,0,0,0,0,4096,1506,4096]),(26,.cut [4096,0,0,0,4096,0,0,0,4096]),(26,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data16_ok : check ⟨![28442624,0,22347776,0,39616512,18284544,18284544,101580800,130023424],![39616512,18284544,33521664,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data16 = true := by decide +kernel


private def data17 : Tree :=
  .split 3
    (.split 5
      (.leaf [(1100,.g 1),(231,.g 2),(66,.g 14),(183,.g 16),(4035,.cycLo 0 false),(18,.cycLo 0 true),(4053,.cycLo 1 true),(4053,.cycLo 2 true),(4035,.cycLo 3 false),(18,.cycLo 3 true),(1158,.cycLo 4 false),(2895,.cycLo 4 true),(1396,.cycLo 5 true),(4053,.cycLo 6 true),(4053,.thi),(14119,.root false),(45033,.peak),(4053,.peakOrder),(1396,.cut [0,0,0,0,0,4096,0,1887,4096]),(1396,.cut [0,0,0,0,0,0,4096,1707,4096]),(2657,.cut [0,4096,0,4096,0,4096,4096,442,4096])])
      (.split 6
        (.leaf [(13,.g 1),(1,.g 11),(1,.g 14),(1,.g 16),(42,.cycLo 0 true),(42,.cycLo 1 true),(42,.cycLo 2 true),(42,.cycLo 3 true),(42,.cycLo 4 false),(42,.cycLo 5 false),(42,.cycLo 6 false),(42,.thi),(51,.root false),(469,.peak),(42,.peakOrder),(38,.cut [0,0,0,0,0,4096,0,1526,4096]),(4,.cut [0,4096,0,4096,0,4096,0,1165,4096]),(21,.cut [0,4096,0,0,0,0,4096,1707,4096]),(21,.cut [0,0,0,4096,0,0,4096,1707,4096])])
        (.leaf [(1020,.g 1),(337,.g 2),(98,.g 14),(98,.g 16),(4344,.cycLo 0 false),(4344,.cycLo 1 true),(4344,.cycLo 2 true),(4344,.cycLo 3 false),(4344,.cycLo 4 false),(4344,.cycLo 6 false),(4344,.thi),(6742,.root false),(48266,.peak),(4344,.peakOrder),(3137,.cut [0,0,0,0,0,4096,0,1526,4096]),(1207,.cut [0,4096,0,4096,0,4096,0,1165,4096]),(4344,.cut [0,0,0,0,0,0,4096,1526,4096])])))
    (.split 5
      (.split 6
        (.leaf [(1514,.g 1),(191,.g 14),(191,.g 16),(4239,.cycLo 0 true),(4239,.cycLo 1 true),(4239,.cycLo 2 false),(4239,.cycLo 3 false),(4239,.cycLo 4 true),(3014,.cycLo 5 true),(4239,.cycLo 6 true),(4239,.thi),(5041,.root false),(47096,.peak),(4239,.peakOrder),(1225,.cut [0,4096,0,4096,0,4096,4096,4096,1099]),(2478,.cut [0,0,0,0,0,4096,0,1887,4096]),(1432,.cut [0,4096,0,4096,0,4096,0,1165,4096]),(1601,.cut [0,0,0,0,0,0,4096,1887,4096]),(1351,.cut [0,0,0,4096,0,0,4096,1345,4096]),(958,.cut [0,4096,0,4096,0,0,4096,1165,4096])])
        (.leaf [(13,.g 1),(2,.g 14),(1,.g 16),(40,.cycLo 0 false),(43,.cycLo 1 true),(40,.cycLo 2 false),(27,.cycLo 3 false),(43,.cycLo 4 false),(27,.cycLo 5 false),(43,.cycLo 6 false),(43,.thi),(124,.root false),(387,.peak),(43,.peakOrder),(43,.tri 5 true),(15,.cut [0,4096,0,4096,0,4096,4096,4096,816]),(24,.cut [0,0,0,0,0,4096,0,1887,4096]),(9,.cut [0,0,0,0,0,0,4096,1526,4096]),(13,.cut [0,0,0,4096,0,0,4096,984,4096]),(3,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(3,.cut [0,0,4096,4096,0,0,4096,0,4096]),(16,.cut [0,4096,0,4096,4096,0,4096,0,4096])]))
      (.leaf [(937,.g 1),(437,.g 2),(292,.g 14),(277,.g 16),(1102,.cycLo 0 false),(3885,.cycLo 1 false),(4033,.cycLo 2 false),(3507,.cycLo 3 false),(4247,.cycLo 4 false),(4247,.cycLo 5 false),(4247,.cycLo 6 false),(4247,.thi),(21071,.root false),(28897,.peak),(4247,.peakOrder),(8364,.tri 2 true),(740,.cut [0,0,0,0,0,4096,0,1526,4096]),(428,.cut [0,0,0,0,0,0,4096,1707,4096]),(186,.cut [0,0,4096,0,489,0,4096,0,4096]),(148,.cut [4096,0,0,4096,0,4096,0,0,4096]),(3145,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(214,.cut [0,0,4096,4096,0,4096,0,0,4096]),(362,.cut [0,4096,4096,0,0,0,4096,0,4096]),(740,.cut [0,4096,0,4096,4096,0,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data17_ok : check ⟨![28442624,0,33521664,0,28442624,18284544,18284544,101580800,130023424],![39616512,9142272,44695552,18284544,39616512,36569088,36569088,105644032,135102464]⟩ data17 = true := by decide +kernel


private def data18 : Tree :=
  .split 3
    (.split 5
      (.split 6
        (.leaf [(1514,.g 1),(191,.g 14),(191,.g 16),(4239,.cycLo 0 false),(4239,.cycLo 1 false),(4239,.cycLo 2 true),(4239,.cycLo 3 true),(4239,.cycLo 4 true),(3014,.cycLo 5 true),(4239,.cycLo 6 true),(4239,.thi),(5041,.root false),(47096,.peak),(4239,.peakOrder),(1225,.cut [0,4096,0,4096,0,4096,4096,4096,1099]),(1601,.cut [0,0,0,0,0,4096,0,1887,4096]),(1351,.cut [0,4096,0,0,0,4096,0,1345,4096]),(958,.cut [0,4096,0,4096,0,4096,0,1165,4096]),(2478,.cut [0,0,0,0,0,0,4096,1887,4096]),(1432,.cut [0,4096,0,4096,0,0,4096,1165,4096])])
        (.leaf [(10,.g 1),(4,.g 2),(3,.g 14),(3,.g 16),(38,.cycLo 0 false),(38,.cycLo 1 false),(43,.cycLo 2 true),(15,.cycLo 3 false),(43,.cycLo 4 false),(41,.cycLo 5 false),(43,.cycLo 6 false),(43,.thi),(176,.root false),(322,.peak),(43,.peakOrder),(74,.tri 5 true),(1,.cut [0,4096,0,4096,0,4096,4096,4096,816]),(15,.cut [0,0,0,0,0,4096,0,1887,4096]),(10,.cut [0,0,0,0,0,0,4096,1526,4096]),(5,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(5,.cut [0,4096,4096,0,0,0,4096,0,4096]),(27,.cut [0,4096,0,4096,4096,0,4096,0,4096])]))
      (.leaf [(1050,.g 1),(328,.g 2),(237,.g 14),(270,.g 16),(2148,.cycLo 0 false),(3636,.cycLo 1 false),(3636,.cycLo 2 false),(3636,.cycLo 3 false),(4212,.cycLo 4 false),(3744,.cycLo 5 false),(4212,.cycLo 6 false),(4212,.thi),(17752,.root false),(35329,.peak),(4212,.peakOrder),(4921,.tri 2 true),(1680,.cut [0,0,0,0,0,4096,0,1526,4096]),(576,.cut [0,0,0,0,0,0,4096,1707,4096]),(529,.cut [0,4096,0,0,0,0,4096,1165,4096]),(2064,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(576,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(576,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(468,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(9,.g 1),(4,.g 2),(1,.g 14),(1,.g 16),(29,.cycLo 0 false),(41,.cycLo 1 false),(41,.cycLo 2 false),(29,.cycLo 3 false),(41,.cycLo 4 false),(12,.cycLo 5 false),(41,.cycLo 6 false),(41,.thi),(227,.root false),(389,.peak),(41,.peakOrder),(12,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(12,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(12,.cut [0,0,4096,0,0,4096,4096,0,4096]),(17,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data18_ok : check ⟨![28442624,9142272,33521664,0,28442624,18284544,18284544,101580800,130023424],![39616512,18284544,44695552,18284544,39616512,36569088,36569088,105644032,135102464]⟩ data18 = true := by decide +kernel


private def data19 : Tree :=
  .leaf [(1254,.g 1),(789,.g 2),(845,.g 14),(845,.g 16),(3645,.cycLo 0 false),(3645,.cycLo 1 false),(3645,.cycLo 2 false),(3645,.cycLo 3 false),(3645,.cycLo 4 true),(764,.cycLo 5 true),(3645,.cycLo 6 true),(3645,.thi),(18408,.root false),(43524,.peak),(3645,.peakOrder),(764,.cut [0,0,0,0,0,4096,0,1506,4096]),(764,.cut [0,0,0,0,0,0,4096,1506,4096]),(2881,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data19_ok : check ⟨![28442624,0,33521664,0,28442624,18284544,18284544,101580800,135102464],![39616512,18284544,44695552,18284544,39616512,36569088,36569088,105644032,140181504]⟩ data19 = true := by decide +kernel


private def data20 : Tree :=
  .leaf [(1423,.g 1),(605,.g 16),(3635,.cycLo 0 true),(3635,.cycLo 1 false),(3635,.cycLo 2 false),(3387,.cycLo 3 false),(3973,.cycLo 4 false),(585,.cycLo 5 true),(3973,.cycLo 6 true),(3973,.thi),(21183,.root false),(40891,.peak),(3973,.peakOrder),(819,.tri 5 true),(1231,.cut [0,0,0,0,0,4096,4096,522,4096]),(79,.cut [0,0,0,4096,0,4096,4096,161,4096]),(338,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(585,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1741,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(338,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data20_ok : check ⟨![28442624,0,33521664,0,39616512,18284544,18284544,101580800,130023424],![39616512,18284544,44695552,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data20 = true := by decide +kernel


private def data21 : Tree :=
  .split 4
    (.split 8
      (.split 1
        (.split 3
          (.leaf [(1212,.g 1),(129,.g 2),(270,.g 14),(4004,.cycLo 0 false),(4004,.cycLo 1 true),(4004,.cycLo 2 true),(4004,.cycLo 3 true),(4004,.cycLo 4 true),(277,.cycLo 5 false),(1029,.cycLo 5 true),(4004,.cycLo 6 false),(4004,.thi),(15241,.root false),(44494,.peak),(4004,.peakOrder),(1307,.cut [0,0,0,0,0,4096,0,1707,4096]),(1307,.cut [0,0,0,0,0,0,4096,1707,4096]),(2698,.cut [0,4096,0,4096,0,4096,4096,261,4096])])
          (.leaf [(800,.g 1),(230,.g 2),(269,.g 14),(4643,.cycLo 0 false),(1668,.cycLo 1 false),(2893,.cycLo 1 true),(4574,.cycLo 2 false),(4643,.cycLo 3 false),(2204,.cycLo 4 false),(2439,.cycLo 4 true),(4100,.cycLo 5 false),(4643,.cycLo 6 false),(4169,.thi),(23161,.root false),(26179,.peak),(4643,.peakOrder),(474,.peakCap false true),(83,.cut [0,4096,670,0,4096,0,4096,0,4096]),(4100,.cut [4096,0,0,4096,0,4096,0,0,4096]),(4017,.cut [0,0,4096,0,4096,0,4096,0,4096]),(69,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
        (.split 3
          (.split 5
            (.leaf [(13,.g 1),(2,.g 14),(37,.cycLo 0 false),(37,.cycLo 1 true),(41,.cycLo 2 true),(37,.cycLo 3 true),(42,.cycLo 4 true),(29,.cycLo 5 true),(42,.cycLo 6 false),(42,.thi),(132,.root false),(435,.peak),(42,.peakOrder),(24,.cut [0,0,0,0,0,4096,0,1887,4096]),(5,.cut [0,0,0,0,0,0,4096,1707,4096]),(2,.cut [0,4096,0,0,0,0,4096,1165,4096]),(17,.cut [0,4096,0,4096,0,0,4096,984,4096]),(8,.cut [0,4096,298,4096,0,4096,4096,0,4096]),(5,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(5,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(5,.cut [0,4096,4096,0,0,4096,4096,0,4096])])
            (.leaf [(9,.g 1),(4,.g 2),(2,.g 14),(2,.g 19),(17,.cycLo 0 false),(45,.cycLo 1 true),(34,.cycLo 2 true),(34,.cycLo 3 false),(45,.cycLo 4 false),(29,.cycLo 5 false),(32,.cycLo 6 false),(45,.thi),(242,.root false),(342,.peak),(45,.peakOrder),(3,.cut [0,4096,0,0,0,4096,0,4096,1664]),(9,.cut [4096,4096,0,0,0,4096,0,0,4096]),(18,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(17,.cut [0,0,4096,0,4096,0,4096,0,4096]),(11,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(5,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(11,.cut [0,0,4096,4096,0,4096,4096,0,4096])]))
          (.leaf [(808,.g 1),(339,.g 2),(157,.g 14),(1578,.cycLo 0 false),(420,.cap 0 false false),(2752,.cycLo 1 false),(4221,.cycLo 2 false),(420,.cap 2 false false),(2752,.cycLo 3 false),(4221,.cycLo 4 false),(420,.cap 4 false false),(1764,.cycLo 5 false),(2410,.cycLo 6 false),(4221,.thi),(23451,.root false),(39438,.peak),(4642,.peakOrder),(1470,.cut [4096,0,0,4096,0,4096,0,0,4096]),(294,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(294,.cut [0,0,4096,0,4096,0,4096,0,4096]),(1470,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1470,.cut [0,4096,4096,0,0,4096,4096,0,4096]),(988,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
      (.leaf [(8,.g 1),(4,.g 2),(8,.g 14),(33,.cycLo 0 false),(31,.cap 0 false false),(6,.cycLo 2 false),(31,.cap 2 false false),(13,.cycLo 3 false),(20,.cycLo 3 true),(33,.cycLo 4 true),(31,.cap 4 false true),(6,.cycLo 5 true),(33,.cycLo 6 false),(33,.thi),(167,.root false),(416,.peak),(63,.peakOrder),(6,.cut [0,0,0,0,0,4096,0,1506,4096]),(6,.cut [0,0,0,0,0,0,4096,1506,4096]),(26,.cut [4096,0,0,0,4096,0,0,0,4096]),(26,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(1228,.g 1),(185,.g 14),(185,.g 16),(3739,.cycLo 0 false),(2521,.cycLo 1 false),(2521,.cycLo 2 false),(3739,.cycLo 3 false),(4338,.cycLo 4 false),(468,.cycLo 5 false),(131,.cycLo 5 true),(4338,.cycLo 6 false),(4338,.thi),(23675,.root false),(38103,.peak),(4338,.peakOrder),(599,.cut [0,0,0,0,0,4096,4096,522,4096]),(1218,.cut [4096,0,0,0,4096,0,0,0,4096]),(599,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(599,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1323,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1817,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data21_ok : check ⟨![39616512,0,22347776,0,28442624,18284544,18284544,101580800,130023424],![50790400,18284544,33521664,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data21 = true := by decide +kernel


private def data22 : Tree :=
  .leaf [(1395,.g 1),(578,.g 14),(3147,.cycLo 0 false),(4042,.cycLo 1 false),(4042,.cycLo 2 false),(3079,.cycLo 3 false),(4042,.cycLo 4 true),(962,.cycLo 5 true),(4042,.cycLo 6 false),(4042,.thi),(21845,.root false),(39561,.peak),(4042,.peakOrder),(245,.tri 5 true),(768,.cut [0,0,0,0,0,4096,4096,522,4096]),(297,.cut [0,0,0,4096,0,4096,4096,161,4096]),(895,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(962,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(895,.cut [0,0,4096,0,0,4096,4096,0,4096]),(1119,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data22_ok : check ⟨![39616512,0,33521664,0,28442624,18284544,18284544,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data22 = true := by decide +kernel


private def data23 : Tree :=
  .split 0
    (.leaf [(987,.g 1),(218,.g 14),(21,.g 16),(4257,.cycLo 0 false),(476,.cycLo 0 true),(4733,.cycLo 1 false),(4733,.cycLo 2 false),(4733,.cycLo 3 false),(4803,.cycLo 4 true),(146,.cycLo 5 true),(4733,.cycLo 6 true),(2998,.thi),(14607,.root false),(42950,.peak),(4803,.peakOrder),(1805,.peakCap false false),(76,.cut [0,0,0,4096,0,0,4096,1245,4096]),(2713,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(70,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(70,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(70,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
    (.split 2
      (.leaf [(1162,.g 1),(239,.g 14),(4200,.cycLo 0 false),(284,.cap 0 false false),(2240,.cycLo 1 false),(27,.cap 1 true false),(4200,.cycLo 2 false),(284,.cap 2 false false),(4227,.cycLo 3 false),(4250,.cycLo 4 true),(284,.cap 4 false true),(101,.cycLo 5 true),(4278,.cycLo 6 true),(3548,.thi),(17109,.root false),(44624,.peak),(4563,.peakOrder),(730,.peakCap false true),(23,.cut [0,0,0,0,0,4096,0,2329,4096]),(51,.cut [0,0,0,0,0,0,4096,2329,4096]),(3340,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(28,.cut [0,4096,0,152,4096,4096,4096,0,4096]),(78,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(50,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(78,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
      (.leaf [(16,.g 1),(5,.g 14),(4,.g 16),(40,.cycLo 0 false),(26,.cycLo 1 false),(40,.cycLo 2 false),(40,.cycLo 3 false),(40,.cycLo 4 true),(40,.cycLo 6 true),(40,.thi),(192,.root false),(440,.peak),(40,.peakOrder),(40,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data23_ok : check ⟨![28442624,0,22347776,18284544,28442624,0,0,101580800,130023424],![50790400,18284544,44695552,36569088,50790400,18284544,18284544,105644032,140181504]⟩ data23 = true := by decide +kernel


private def data24 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(9,.g 1),(1,.g 2),(10,.cycLo 0 false),(48,.cycLo 1 true),(48,.cycLo 2 false),(48,.cycLo 3 false),(48,.cycLo 4 true),(48,.cycLo 6 true),(31,.thi),(173,.root false),(439,.peak),(48,.peakOrder),(17,.peakCap false true),(31,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1338,.g 1),(321,.g 16),(1425,.cycLo 0 false),(2412,.cycLo 0 true),(347,.cap 0 false true),(365,.cycLo 1 false),(3837,.cycLo 2 false),(347,.cap 2 false false),(3837,.cycLo 3 false),(3837,.cycLo 4 false),(347,.cap 4 false false),(3837,.cycLo 6 true),(3837,.thi),(21319,.root false),(44568,.peak),(4185,.peakOrder),(3837,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(1332,.g 1),(63,.g 2),(181,.g 14),(181,.g 16),(860,.cycLo 0 false),(4014,.cycLo 1 false),(4014,.cycLo 2 false),(4014,.cycLo 3 false),(4014,.cycLo 4 true),(4014,.cycLo 6 true),(3879,.thi),(21551,.root false),(43853,.peak),(4014,.peakOrder),(135,.peakCap false false),(3879,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(26,.g 1),(1,.g 14),(17,.g 16),(16,.cycLo 0 true),(22,.cap 0 false true),(38,.cycLo 1 false),(23,.cycLo 3 false),(38,.cycLo 4 false),(34,.cyc 5 true),(16,.cycLo 6 true),(38,.thi),(190,.root false),(428,.peak),(38,.peakOrder),(16,.cut [0,0,0,4096,0,4096,4096,4096,1078]),(22,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(34,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(1346,.g 1),(323,.g 14),(3662,.cycLo 0 false),(349,.cap 0 false false),(3859,.cycLo 2 false),(349,.cap 2 false false),(3859,.cycLo 3 false),(3859,.cycLo 4 true),(349,.cap 4 false true),(3859,.cycLo 6 false),(3859,.thi),(21439,.root false),(44819,.peak),(4208,.peakOrder),(3859,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1270,.g 1),(172,.g 14),(97,.g 16),(75,.g 18),(3339,.cycLo 0 false),(3132,.cycLo 1 false),(3132,.cycLo 2 false),(3927,.cycLo 3 false),(3719,.cycLo 4 false),(794,.cycLo 5 false),(3927,.cycLo 6 false),(4134,.thi),(22855,.root false),(40366,.peak),(4134,.peakOrder),(501,.cut [0,0,0,4096,0,4096,4096,161,4096]),(794,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(207,.cut [4096,0,0,4096,0,0,4096,0,4096]),(380,.cut [0,4096,0,0,4096,0,4096,0,4096]),(86,.cut [0,0,0,4096,4096,0,4096,0,4096]),(121,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1422,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1001,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(414,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))
      (.leaf [(1997,.g 1),(970,.g 14),(770,.g 16),(3841,.cycLo 0 false),(3841,.cycLo 1 false),(1280,.cycLo 2 false),(3611,.cycLo 3 false),(3611,.cycLo 4 true),(230,.cap 4 false false),(1033,.cyc 5 false),(3841,.cycLo 6 false),(3841,.thi),(19743,.root false),(42676,.peak),(3841,.peakOrder),(1091,.cut [0,0,0,4096,0,4096,4096,4096,1078]),(230,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(3554,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data24_ok : check ⟨![28442624,0,22347776,18284544,28442624,0,18284544,101580800,130023424],![50790400,18284544,44695552,36569088,50790400,18284544,36569088,105644032,140181504]⟩ data24 = true := by decide +kernel


private def data25 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(924,.g 1),(461,.g 2),(356,.g 14),(3956,.cycLo 0 false),(1978,.cycLo 1 false),(3956,.cycLo 2 false),(3956,.cycLo 3 false),(3956,.cycLo 4 true),(3956,.cycLo 6 true),(3849,.thi),(21383,.root false),(43359,.peak),(3956,.peakOrder),(107,.peakCap false true),(3849,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1379,.g 1),(85,.g 14),(246,.g 16),(3751,.cycLo 0 true),(358,.cap 0 false true),(3953,.cycLo 2 false),(358,.cap 2 false false),(1521,.cycLo 3 false),(3953,.cycLo 4 false),(358,.cap 4 false false),(3953,.cycLo 6 true),(3953,.thi),(21961,.root false),(45909,.peak),(4311,.peakOrder),(3953,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(1332,.g 1),(63,.g 2),(361,.g 14),(860,.cycLo 0 false),(4014,.cycLo 1 false),(4014,.cycLo 2 false),(4014,.cycLo 3 false),(4014,.cycLo 4 true),(4014,.cycLo 6 true),(3879,.thi),(21551,.root false),(43853,.peak),(4014,.peakOrder),(135,.peakCap false false),(3879,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(22,.g 1),(1,.g 14),(15,.g 16),(39,.cap 0 false true),(52,.cycLo 1 false),(17,.cycLo 3 false),(17,.cycLo 4 false),(13,.cycLo 6 true),(52,.thi),(268,.root false),(305,.peak),(52,.peakOrder),(13,.cut [0,0,0,4096,0,4096,4096,4096,1078]),(39,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(36,.cut [4096,0,0,4096,0,4096,0,0,4096]),(13,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(48,.cut [0,0,4096,0,4096,0,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(1392,.g 1),(361,.g 14),(69,.g 19),(3985,.cycLo 0 false),(1276,.cycLo 1 false),(3972,.cycLo 2 false),(3985,.cycLo 3 false),(3985,.cycLo 4 true),(3,.cap 4 false false),(13,.cycLo 5 true),(1555,.cycLo 6 false),(2430,.cycLo 6 true),(3873,.thi),(21501,.root false),(43587,.peak),(3985,.peakOrder),(112,.peakCap false false),(41,.tri 3 true),(13,.cut [0,0,0,0,4096,0,4096,984,4096]),(3848,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(13,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1255,.g 1),(269,.g 14),(171,.g 19),(4058,.cycLo 0 false),(2334,.cycLo 1 false),(3106,.cycLo 2 false),(3582,.cycLo 3 false),(3582,.cycLo 4 false),(803,.cycLo 5 false),(3515,.cycLo 6 false),(543,.cycLo 6 true),(4058,.thi),(22154,.root false),(39538,.peak),(4058,.peakOrder),(3197,.tri 3 true),(266,.cut [0,0,0,4096,0,4096,4096,4096,1078]),(47,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(476,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1561,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(952,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(476,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))
      (.leaf [(24,.g 1),(17,.g 14),(7,.g 16),(40,.cycLo 0 false),(25,.cycLo 1 false),(9,.cycLo 2 false),(14,.cycLo 3 false),(14,.cycLo 4 true),(26,.cap 4 false false),(21,.cyc 5 true),(40,.cycLo 6 false),(40,.thi),(201,.root false),(360,.peak),(40,.peakOrder),(48,.tri 3 true),(14,.cut [0,0,0,4096,0,4096,4096,4096,1078]),(26,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(15,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(21,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data25_ok : check ⟨![28442624,0,22347776,18284544,28442624,18284544,0,101580800,130023424],![50790400,18284544,44695552,36569088,50790400,36569088,18284544,105644032,140181504]⟩ data25 = true := by decide +kernel


private def data26 : Tree :=
  .leaf [(9,.g 1),(3,.g 2),(2,.g 14),(34,.cycLo 0 false),(6,.cap 0 false false),(38,.cycLo 2 false),(6,.cap 2 false false),(38,.cycLo 3 false),(38,.cycLo 4 false),(6,.cap 4 false false),(38,.cycLo 6 false),(38,.thi),(211,.root false),(453,.peak),(44,.peakOrder),(38,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data26_ok : check ⟨![28442624,0,22347776,18284544,28442624,18284544,18284544,101580800,130023424],![50790400,18284544,44695552,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data26 = true := by decide +kernel


private def data27 : Tree :=
  .split 0
    (.leaf [(990,.g 1),(16,.g 14),(232,.g 16),(4319,.cycLo 0 false),(414,.cycLo 0 true),(4733,.cycLo 1 false),(4733,.cycLo 2 false),(4526,.cycLo 3 false),(207,.cycLo 3 true),(4815,.cycLo 4 true),(82,.cycLo 5 true),(4733,.cycLo 6 true),(2991,.thi),(14671,.root false),(42908,.peak),(4815,.peakOrder),(1825,.peakCap false false),(2744,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(82,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(82,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(82,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
    (.split 2
      (.leaf [(1144,.g 1),(53,.g 14),(179,.g 16),(3846,.cycLo 0 false),(586,.cap 0 false false),(3846,.cycLo 1 false),(3846,.cycLo 2 false),(586,.cap 2 false false),(3846,.cycLo 3 false),(3931,.cycLo 4 true),(586,.cap 4 false true),(228,.cycLo 5 true),(3989,.cycLo 6 true),(3530,.thi),(16777,.root false),(44234,.peak),(4575,.peakOrder),(459,.peakCap false true),(85,.cut [0,0,0,0,0,4096,0,2329,4096]),(143,.cut [0,0,0,0,0,0,4096,2329,4096]),(174,.cut [0,4096,0,4096,1365,4096,4096,0,4096]),(2984,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(143,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(85,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(143,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
      (.leaf [(17,.g 1),(5,.g 14),(4,.g 16),(43,.cycLo 0 false),(16,.cycLo 1 false),(43,.cycLo 2 false),(28,.cycLo 3 false),(28,.cycLo 4 true),(43,.cycLo 6 true),(43,.thi),(237,.root false),(395,.peak),(43,.peakOrder),(43,.cut [0,4096,0,4096,1365,4096,4096,0,4096]),(14,.cut [4096,0,4096,0,0,0,0,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data27_ok : check ⟨![28442624,18284544,22347776,0,28442624,0,0,101580800,130023424],![50790400,36569088,44695552,18284544,50790400,18284544,18284544,105644032,140181504]⟩ data27 = true := by decide +kernel


private def data28 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(924,.g 1),(461,.g 2),(356,.g 16),(3956,.cycLo 0 false),(3956,.cycLo 1 false),(1978,.cycLo 2 false),(3956,.cycLo 3 false),(3956,.cycLo 4 true),(3956,.cycLo 6 true),(3849,.thi),(21383,.root false),(43359,.peak),(3956,.peakOrder),(107,.peakCap false true),(3849,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1392,.g 1),(361,.g 16),(69,.g 18),(3985,.cycLo 0 false),(3,.cap 0 false false),(3972,.cycLo 1 false),(1276,.cycLo 2 false),(3985,.cycLo 3 false),(1555,.cycLo 4 false),(2430,.cycLo 4 true),(13,.cycLo 5 true),(3985,.cycLo 6 true),(3873,.thi),(21501,.root false),(43587,.peak),(3985,.peakOrder),(112,.peakCap false false),(41,.tri 4 true),(13,.cut [4096,0,0,0,0,4096,0,984,4096]),(3848,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(13,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(1332,.g 1),(63,.g 2),(361,.g 16),(4014,.cycLo 0 false),(4014,.cycLo 1 false),(4014,.cycLo 2 false),(860,.cycLo 3 false),(4014,.cycLo 4 true),(4014,.cycLo 6 true),(3879,.thi),(21551,.root false),(43853,.peak),(4014,.peakOrder),(135,.peakCap false false),(3879,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(24,.g 1),(17,.g 16),(13,.cycLo 0 true),(28,.cap 0 false true),(24,.cycLo 2 false),(41,.cycLo 3 false),(41,.cycLo 4 false),(20,.cyc 5 false),(13,.cycLo 6 true),(41,.thi),(208,.root false),(357,.peak),(41,.peakOrder),(55,.tri 4 true),(13,.cut [0,4096,0,0,0,4096,4096,4096,1078]),(28,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(17,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(20,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(1379,.g 1),(246,.g 14),(85,.g 16),(1521,.cycLo 0 false),(358,.cap 0 false false),(3953,.cycLo 1 false),(358,.cap 2 false false),(3751,.cycLo 3 true),(3953,.cycLo 4 true),(358,.cap 4 false true),(3953,.cycLo 6 false),(3953,.thi),(21961,.root false),(45909,.peak),(4311,.peakOrder),(3953,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1255,.g 1),(269,.g 16),(171,.g 18),(3582,.cycLo 0 false),(3106,.cycLo 1 false),(2334,.cycLo 2 false),(4058,.cycLo 3 false),(3515,.cycLo 4 false),(543,.cycLo 4 true),(803,.cycLo 5 false),(3582,.cycLo 6 false),(4058,.thi),(22154,.root false),(39538,.peak),(4058,.peakOrder),(3197,.tri 4 true),(266,.cut [0,4096,0,0,0,4096,4096,4096,1078]),(476,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(47,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(476,.cut [4096,0,0,4096,0,4096,4096,0,4096]),(1561,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(952,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(11,.g 1),(5,.g 14),(47,.cycLo 0 false),(47,.cycLo 2 false),(9,.cycLo 3 false),(46,.cycLo 4 true),(1,.cap 4 false false),(35,.cycLo 5 false),(47,.cycLo 6 false),(47,.thi),(259,.root false),(315,.peak),(47,.peakOrder),(1,.cut [0,4096,0,4096,0,4096,4096,4096,801]),(1,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(37,.cut [4096,0,4096,0,0,4096,0,0,4096]),(37,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(10,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data28_ok : check ⟨![28442624,18284544,22347776,0,28442624,0,18284544,101580800,130023424],![50790400,36569088,44695552,18284544,50790400,18284544,36569088,105644032,140181504]⟩ data28 = true := by decide +kernel


private def data29 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(9,.g 1),(1,.g 2),(48,.cycLo 0 false),(48,.cycLo 1 false),(48,.cycLo 2 true),(10,.cycLo 3 false),(48,.cycLo 4 true),(48,.cycLo 6 true),(31,.thi),(173,.root false),(439,.peak),(48,.peakOrder),(17,.peakCap false true),(31,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1346,.g 1),(323,.g 16),(3859,.cycLo 0 false),(349,.cap 0 false true),(3859,.cycLo 1 false),(349,.cap 2 false false),(3662,.cycLo 3 false),(3859,.cycLo 4 false),(349,.cap 4 false false),(3859,.cycLo 6 true),(3859,.thi),(21439,.root false),(44819,.peak),(4208,.peakOrder),(3859,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(1332,.g 1),(63,.g 2),(181,.g 14),(181,.g 16),(4014,.cycLo 0 false),(4014,.cycLo 1 false),(4014,.cycLo 2 false),(860,.cycLo 3 false),(4014,.cycLo 4 true),(4014,.cycLo 6 true),(3879,.thi),(21551,.root false),(43853,.peak),(4014,.peakOrder),(135,.peakCap false false),(3879,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(19,.g 1),(2,.g 14),(9,.g 16),(39,.cycLo 0 true),(39,.cycLo 2 false),(39,.cycLo 3 false),(39,.cycLo 4 false),(9,.cyc 5 false),(39,.cycLo 6 true),(39,.thi),(200,.root false),(437,.peak),(39,.peakOrder),(13,.cut [0,4096,0,0,0,4096,4096,4096,1078]),(36,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(1338,.g 1),(321,.g 14),(3837,.cycLo 0 false),(347,.cap 0 false false),(3837,.cycLo 1 false),(365,.cycLo 2 false),(347,.cap 2 false false),(1425,.cycLo 3 false),(2412,.cycLo 3 true),(3837,.cycLo 4 true),(347,.cap 4 false true),(3837,.cycLo 6 false),(3837,.thi),(21319,.root false),(44568,.peak),(4185,.peakOrder),(3837,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(1270,.g 1),(97,.g 14),(172,.g 16),(75,.g 19),(3927,.cycLo 0 false),(3132,.cycLo 1 false),(3132,.cycLo 2 false),(3339,.cycLo 3 false),(3927,.cycLo 4 false),(794,.cycLo 5 false),(3719,.cycLo 6 false),(4134,.thi),(22855,.root false),(40366,.peak),(4134,.peakOrder),(501,.cut [0,4096,0,0,0,4096,4096,161,4096]),(207,.cut [4096,4096,0,0,0,4096,0,0,4096]),(380,.cut [4096,0,0,4096,0,4096,0,0,4096]),(207,.cut [0,4096,0,0,4096,4096,0,0,4096]),(794,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(414,.cut [4096,0,0,4096,0,4096,4096,0,4096]),(1422,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1001,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(2458,.g 1),(1494,.g 14),(1035,.g 16),(2551,.cycLo 0 false),(3825,.cycLo 2 false),(1913,.cycLo 3 false),(1913,.cycLo 4 true),(1913,.cap 4 false false),(2762,.cyc 5 false),(3825,.cycLo 6 false),(3825,.thi),(19568,.root false),(42505,.peak),(3825,.peakOrder),(1152,.cut [0,4096,0,0,0,4096,4096,4096,1078]),(1913,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(3522,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data29_ok : check ⟨![28442624,18284544,22347776,0,28442624,18284544,0,101580800,130023424],![50790400,36569088,44695552,18284544,50790400,36569088,18284544,105644032,140181504]⟩ data29 = true := by decide +kernel


private def data30 : Tree :=
  .leaf [(9,.g 1),(3,.g 2),(2,.g 16),(38,.cycLo 0 false),(6,.cap 0 false false),(38,.cycLo 1 false),(6,.cap 2 false false),(34,.cycLo 3 false),(38,.cycLo 4 false),(6,.cap 4 false false),(38,.cycLo 6 false),(38,.thi),(211,.root false),(453,.peak),(44,.peakOrder),(38,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data30_ok : check ⟨![28442624,18284544,22347776,0,28442624,18284544,18284544,101580800,130023424],![50790400,36569088,44695552,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data30 = true := by decide +kernel


private def data31 : Tree :=
  .leaf [(501,.g 1),(2108,.cycLo 0 false),(4340,.cap 0 false false),(748,.cycLo 1 false),(748,.cycLo 2 false),(4340,.cap 2 false false),(1360,.cap 2 true false),(2108,.cycLo 3 false),(2108,.cycLo 4 false),(4340,.cap 4 false false),(2108,.cycLo 6 false),(2482,.thi),(13790,.root false),(49613,.peak),(6822,.peakOrder),(374,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(1734,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(374,.cut [0,4096,0,4096,4096,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data31_ok : check ⟨![28442624,18284544,22347776,18284544,28442624,0,0,101580800,130023424],![50790400,36569088,44695552,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data31 = true := by decide +kernel


private def data32 : Tree :=
  .split 1
    (.split 3
      (.leaf [(1533,.g 1),(723,.g 16),(130,.g 18),(101,.cycLo 0 false),(3022,.cycLo 0 true),(4166,.cycLo 1 false),(1694,.cycLo 2 false),(4166,.cycLo 3 false),(4166,.cycLo 4 false),(1035,.cycLo 5 true),(3123,.cycLo 6 true),(4166,.thi),(23144,.root false),(40491,.peak),(4166,.peakOrder),(3131,.cut [1365,4096,0,4096,0,4096,4096,0,4096]),(8,.cut [0,0,4096,0,4096,0,0,0,4096]),(1035,.cut [0,0,4096,0,4096,0,4096,0,4096])])
      (.leaf [(1267,.g 1),(507,.g 16),(4057,.cycLo 0 false),(4057,.cycLo 1 false),(4057,.cycLo 3 false),(4057,.cycLo 4 false),(4057,.cycLo 6 true),(4057,.thi),(22541,.root false),(45082,.peak),(4057,.peakOrder),(2202,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(1577,.g 1),(687,.g 16),(50,.g 18),(1315,.cycLo 0 false),(2601,.cycLo 0 true),(3474,.cycLo 1 false),(3474,.cycLo 2 false),(3975,.cycLo 3 false),(3975,.cycLo 4 false),(3474,.cycLo 6 true),(3975,.thi),(22086,.root false),(41386,.peak),(3975,.peakOrder),(585,.cut [420,4096,0,0,0,4096,4096,0,4096]),(501,.cut [0,4096,0,0,4096,0,4096,0,4096]),(441,.cut [4096,0,0,4096,0,4096,4096,0,4096]),(1946,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(501,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data32_ok : check ⟨![28442624,0,22347776,0,50790400,0,0,101580800,130023424],![50790400,36569088,44695552,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data32 = true := by decide +kernel


private def data33 : Tree :=
  .split 6
    (.leaf [(1123,.g 1),(104,.g 14),(238,.g 19),(3256,.cycLo 0 false),(1642,.cap 0 false false),(3256,.cycLo 1 true),(3256,.cycLo 2 true),(1259,.cap 2 false true),(3256,.cycLo 3 true),(3256,.cycLo 4 true),(1642,.cap 4 false true),(226,.cycLo 5 true),(372,.cycLo 6 false),(3110,.cycLo 6 true),(383,.deg 2),(3524,.thi),(14394,.root false),(46788,.peak),(5166,.peakOrder),(226,.cut [0,0,0,0,0,0,4096,2329,4096]),(2648,.cut [0,4096,0,4096,0,4096,4096,1245,4096]),(129,.cut [1343,4096,4096,4096,0,4096,4096,0,4096]),(522,.cut [0,4096,4096,4096,2101,4096,4096,0,4096]),(226,.cut [4096,4096,0,4096,0,4096,0,0,4096])])
    (.split 0
      (.split 2
        (.leaf [(1069,.g 1),(8,.g 14),(8,.g 18),(130,.g 19),(2975,.cycLo 0 false),(2075,.cap 0 false false),(198,.cap 0 false true),(2975,.cycLo 1 true),(29,.cap 1 true true),(2975,.cycLo 2 true),(2273,.cap 2 false true),(3005,.cycLo 3 true),(3005,.cycLo 4 true),(2273,.cap 4 false true),(159,.cycLo 5 true),(3134,.cycLo 6 true),(3134,.thi),(15305,.root false),(46569,.peak),(5407,.peakOrder),(130,.cut [0,0,0,0,0,0,4096,1606,4096]),(209,.cut [0,4096,0,4096,1365,4096,4096,0,4096]),(2578,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(159,.cut [0,4096,4096,4096,788,4096,4096,0,4096]),(159,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(29,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(29,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
        (.leaf [(1217,.g 1),(369,.g 14),(32,.g 18),(3595,.cycLo 0 false),(472,.cap 0 false false),(3595,.cycLo 1 false),(3198,.cycLo 2 false),(397,.cycLo 2 true),(472,.cap 2 false false),(199,.cycLo 3 false),(3397,.cycLo 3 true),(3851,.cycLo 4 true),(472,.cap 4 false true),(510,.cycLo 5 true),(3851,.cycLo 6 false),(3851,.thi),(17846,.root false),(43991,.peak),(4323,.peakOrder),(255,.cut [0,0,0,0,0,4096,0,2329,4096]),(255,.cut [0,0,0,0,0,0,4096,1606,4096]),(3085,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(255,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(255,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(255,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(1155,.g 1),(274,.g 14),(65,.g 19),(3475,.cycLo 0 false),(1475,.cap 0 false false),(2571,.cycLo 2 true),(210,.cap 2 true false),(3383,.cycLo 3 true),(3383,.cycLo 4 true),(1475,.cap 4 false true),(1699,.cycLo 5 false),(3475,.cycLo 6 false),(1475,.deg 2),(3475,.thi),(19303,.root false),(46292,.peak),(4949,.peakOrder),(1776,.cut [0,4096,4096,4096,210,4096,4096,0,4096]),(91,.cut [4096,0,0,4096,0,4096,0,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data33_ok : check ⟨![50790400,0,0,0,28442624,0,0,101580800,130023424],![73138176,18284544,22347776,18284544,50790400,18284544,36569088,105644032,140181504]⟩ data33 = true := by decide +kernel


private def data34 : Tree :=
  .split 6
    (.split 0
      (.leaf [(1042,.g 1),(464,.g 19),(4534,.cycLo 0 false),(3487,.cycLo 1 true),(3487,.cycLo 2 true),(4225,.cycLo 3 true),(4014,.cycLo 4 false),(1331,.cycLo 5 true),(4818,.cycLo 6 false),(3599,.thi),(19256,.root false),(39366,.peak),(4818,.peakOrder),(1220,.peakCap false false),(211,.cut [0,0,0,4096,0,0,4096,1968,4096]),(527,.cut [0,4096,372,4096,4096,0,4096,0,4096]),(245,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1284,.cut [0,4096,4096,4096,210,4096,4096,0,4096]),(1047,.cut [4096,0,0,4096,0,4096,0,0,4096]),(285,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(738,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
      (.leaf [(1,.g 19)]))
    (.split 0
      (.split 2
        (.leaf [(10,.g 1),(3,.g 19),(39,.cycLo 0 false),(10,.cap 0 false false),(34,.cycLo 1 true),(34,.cycLo 2 true),(38,.cycLo 3 true),(39,.cycLo 4 false),(10,.cap 4 false true),(9,.cycLo 5 false),(43,.cycLo 6 false),(10,.deg 2),(32,.thi),(175,.root false),(416,.peak),(52,.peakOrder),(11,.peakCap false false),(1,.cut [4096,0,0,0,0,4096,0,0,4096]),(4,.cut [4096,0,0,4096,0,4096,0,0,4096]),(4,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(5,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(19,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(4,.cut [0,4096,0,0,4096,4096,4096,0,4096])])
        (.leaf [(1280,.g 1),(161,.g 14),(374,.g 19),(4152,.cycLo 0 false),(2264,.cycLo 1 false),(665,.cycLo 1 true),(2930,.cycLo 2 true),(3252,.cycLo 3 true),(3829,.cycLo 4 false),(1222,.cycLo 5 false),(4152,.cycLo 6 false),(4152,.thi),(23024,.root false),(39340,.peak),(4152,.peakOrder),(186,.cut [0,0,0,4096,0,4096,4096,161,4096]),(577,.cut [4096,0,0,0,0,4096,0,0,4096]),(645,.cut [4096,0,0,4096,0,4096,0,0,4096]),(899,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1199,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1222,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(323,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))
      (.leaf [(1,.g 19)]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data34_ok : check ⟨![50790400,0,0,0,28442624,18284544,0,101580800,130023424],![73138176,18284544,22347776,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data34 = true := by decide +kernel


private def data35 : Tree :=
  .split 0
    (.split 2
      (.leaf [(11,.g 1),(2,.g 2),(3,.g 19),(29,.cycLo 0 false),(5,.cycLo 0 true),(17,.cap 0 false true),(12,.cycLo 1 true),(34,.cycLo 2 true),(17,.cap 2 false true),(34,.cycLo 3 true),(22,.cycLo 4 false),(12,.cycLo 4 true),(17,.cap 4 false true),(34,.cycLo 6 true),(34,.thi),(164,.root false),(470,.peak),(51,.peakOrder),(34,.cut [0,4096,0,4096,0,4096,4096,522,4096])])
      (.leaf [(1238,.g 1),(317,.g 14),(92,.g 19),(4487,.cycLo 0 false),(3346,.cycLo 1 false),(3583,.cycLo 2 false),(904,.cycLo 2 true),(1022,.cycLo 3 false),(3464,.cycLo 3 true),(4487,.cycLo 4 true),(1141,.cycLo 6 false),(3346,.cycLo 6 true),(3391,.thi),(16440,.root false),(43768,.peak),(4487,.peakOrder),(1095,.peakCap false false),(3391,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
    (.split 2
      (.leaf [(1312,.g 1),(221,.g 14),(270,.g 19),(3869,.cycLo 0 false),(555,.cap 0 false false),(3316,.cycLo 2 true),(553,.cap 2 true false),(3869,.cycLo 3 true),(2689,.cycLo 4 false),(1181,.cycLo 4 true),(555,.cap 4 false true),(3869,.cycLo 6 false),(643,.deg 2),(3869,.thi),(18856,.root false),(46078,.peak),(4425,.peakOrder),(177,.cut [0,0,0,4096,0,0,0,1606,4096]),(2497,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1196,.cut [0,4096,4096,4096,0,4096,4096,301,4096])])
      (.leaf [(15,.g 1),(4,.g 14),(2,.g 19),(42,.cycLo 0 false),(40,.cycLo 2 false),(40,.cycLo 3 true),(36,.cycLo 4 true),(42,.cycLo 6 false),(42,.thi),(204,.root false),(430,.peak),(42,.peakOrder),(20,.tri 3 true),(5,.cut [0,0,0,4096,0,0,0,1606,4096]),(4,.cut [0,4096,0,4096,1365,4096,4096,0,4096]),(25,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(5,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data35_ok : check ⟨![50790400,0,0,18284544,28442624,0,0,101580800,130023424],![73138176,18284544,22347776,36569088,50790400,18284544,18284544,105644032,140181504]⟩ data35 = true := by decide +kernel


private def data36 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(8,.g 1),(3,.g 2),(1,.g 14),(1,.g 19),(23,.cycLo 0 false),(16,.cap 0 false false),(16,.cap 2 false true),(34,.cap 2 true true),(34,.cycLo 3 true),(34,.cycLo 4 true),(16,.cap 4 false false),(34,.cycLo 6 false),(34,.thi),(190,.root false),(469,.peak),(50,.peakOrder),(34,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1204,.g 1),(272,.g 14),(3298,.cycLo 0 false),(1010,.cap 0 false false),(1476,.cycLo 2 true),(1669,.cap 2 true false),(468,.cap 2 true true),(3721,.cycLo 3 false),(3362,.cycLo 4 true),(1010,.cap 4 false true),(108,.cycLo 5 false),(3721,.cycLo 6 false),(1010,.deg 2),(3721,.thi),(20670,.root false),(44364,.peak),(4731,.peakOrder),(358,.cut [4096,0,0,4096,0,0,0,0,4096]),(108,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(108,.cut [0,0,0,0,4096,0,4096,0,4096]),(3255,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(358,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(12,.g 1),(3,.g 14),(35,.cycLo 0 false),(11,.cap 0 false false),(36,.cycLo 2 true),(1,.cap 2 false false),(28,.cycLo 3 false),(8,.cycLo 3 true),(36,.cycLo 4 true),(11,.cap 4 false true),(36,.cycLo 6 false),(10,.deg 2),(36,.thi),(198,.root false),(458,.peak),(47,.peakOrder),(25,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(10,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(9,.g 1),(1,.g 14),(40,.cycLo 0 false),(15,.cap 0 false false),(40,.cycLo 2 false),(15,.cap 2 false false),(30,.cycLo 3 false),(10,.cycLo 3 true),(40,.cycLo 4 false),(10,.cap 4 false false),(5,.cap 4 false true),(40,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(222,.root false),(307,.peak),(55,.peakOrder),(40,.cut [4096,0,0,4096,0,4096,0,0,4096]),(40,.cut [0,4096,4096,0,4096,0,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(14,.g 1),(4,.g 14),(1,.g 19),(22,.cycLo 0 false),(9,.cap 0 false false),(10,.cycLo 2 true),(13,.cap 2 true false),(10,.cap 2 true true),(37,.cycLo 3 true),(37,.cycLo 4 true),(9,.cap 4 false true),(5,.cyc 5 true),(37,.cycLo 6 false),(15,.deg 2),(37,.thi),(199,.root false),(457,.peak),(46,.peakOrder),(6,.cut [0,4096,4096,4096,0,4096,4096,4096,631]),(36,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(13,.g 1),(3,.g 19),(39,.cycLo 0 false),(2,.cycLo 0 true),(27,.cycLo 2 false),(14,.cap 2 true false),(41,.cycLo 3 true),(28,.cycLo 4 false),(14,.cycLo 5 false),(42,.cycLo 6 false),(42,.thi),(221,.root false),(386,.peak),(42,.peakOrder),(45,.tri 3 true),(13,.cut [0,0,0,4096,0,0,4096,522,4096]),(15,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(13,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))
      (.leaf [(14,.g 1),(5,.g 14),(42,.cycLo 0 false),(35,.cycLo 2 false),(37,.cycLo 3 true),(37,.cycLo 4 true),(9,.cycLo 5 false),(31,.cycLo 6 false),(42,.thi),(230,.root false),(410,.peak),(42,.peakOrder),(31,.tri 3 true),(5,.cut [0,0,0,4096,0,4096,4096,161,4096]),(5,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(15,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(7,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(2,.cut [0,4096,0,0,4096,4096,4096,0,4096]),(2,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data36_ok : check ⟨![50790400,0,0,18284544,28442624,0,18284544,101580800,130023424],![73138176,18284544,22347776,36569088,50790400,18284544,36569088,105644032,140181504]⟩ data36 = true := by decide +kernel


private def data37 : Tree :=
  .split 6
    (.split 0
      (.split 2
        (.leaf [(1149,.g 1),(445,.g 19),(4945,.cycLo 0 false),(2120,.cycLo 1 true),(2120,.cycLo 2 true),(2824,.cap 2 true true),(4945,.cycLo 3 true),(4945,.cycLo 4 false),(4945,.cycLo 6 true),(2824,.thi),(15690,.root false),(43160,.peak),(4945,.peakOrder),(2120,.peakCap false false),(2824,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1151,.g 1),(388,.g 19),(4061,.cycLo 0 false),(2992,.cycLo 1 false),(3781,.cycLo 2 true),(3524,.cycLo 3 false),(256,.cycLo 3 true),(3272,.cycLo 4 false),(1069,.cycLo 5 false),(4061,.cycLo 6 false),(3990,.thi),(21069,.root false),(38792,.peak),(4061,.peakOrder),(71,.peakCap false false),(3751,.tri 3 true),(448,.cut [0,0,0,4096,0,0,0,1606,4096]),(61,.cut [0,0,0,4096,0,0,4096,1245,4096]),(101,.cut [0,0,0,4096,0,4096,4096,161,4096]),(280,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1752,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(280,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(789,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))
      (.leaf [(1,.g 19)]))
    (.leaf [(1047,.g 1),(300,.g 2),(325,.g 19),(2954,.cycLo 0 false),(4084,.cycLo 2 true),(4084,.cycLo 3 false),(4084,.cycLo 4 false),(4084,.cycLo 6 false),(4084,.thi),(22691,.root false),(41882,.peak),(4084,.peakOrder),(2210,.tri 3 true),(630,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(3454,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data37_ok : check ⟨![50790400,0,0,18284544,28442624,18284544,0,101580800,130023424],![73138176,18284544,22347776,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data37 = true := by decide +kernel


private def data38 : Tree :=
  .split 5
    (.split 6
      (.split 0
        (.leaf [(1031,.g 1),(184,.g 14),(3057,.cycLo 0 false),(1867,.cap 0 false false),(1300,.cycLo 1 false),(1484,.cycLo 1 true),(2783,.cycLo 2 true),(662,.cycLo 3 false),(2121,.cycLo 3 true),(3198,.cycLo 4 true),(1861,.cap 4 false true),(679,.cycLo 5 true),(2666,.cycLo 6 false),(656,.cycLo 6 true),(1861,.deg 2),(3321,.thi),(18242,.root false),(44251,.peak),(5182,.peakOrder),(274,.cut [4096,0,0,0,0,4096,0,100,4096]),(244,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(2399,.cut [0,4096,4096,4096,210,4096,4096,0,4096]),(264,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(415,.cut [0,4096,0,4096,4096,0,4096,0,4096])])
        (.leaf [(1241,.g 1),(223,.g 14),(145,.g 19),(3498,.cycLo 0 false),(1232,.cap 0 false false),(2425,.cycLo 1 false),(2425,.cycLo 2 true),(955,.cap 2 true false),(3379,.cycLo 3 true),(3379,.cycLo 4 true),(1232,.cap 4 false true),(3498,.cycLo 6 false),(1232,.deg 2),(3498,.thi),(19432,.root false),(45053,.peak),(4730,.peakOrder),(2306,.cut [0,4096,4096,4096,210,4096,4096,0,4096]),(118,.cut [4096,0,0,4096,0,0,0,0,4096])]))
      (.split 0
        (.leaf [(977,.g 1),(143,.g 14),(3089,.cycLo 0 false),(1853,.cap 0 false false),(2763,.cycLo 1 false),(2077,.cycLo 2 true),(69,.cap 2 false true),(1336,.cycLo 3 false),(1427,.cycLo 3 true),(2978,.cycLo 4 true),(1853,.cap 4 false true),(542,.cycLo 5 false),(3089,.cycLo 6 false),(1785,.deg 2),(3415,.thi),(18974,.root false),(44620,.peak),(5269,.peakOrder),(326,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(326,.cut [4096,0,0,0,0,0,4096,0,4096]),(215,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2437,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(437,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])
        (.leaf [(1283,.g 1),(93,.g 14),(108,.g 18),(3925,.cycLo 0 false),(1148,.cap 0 false false),(1962,.cycLo 1 false),(1148,.cap 2 false false),(3925,.cycLo 3 true),(3925,.cycLo 4 true),(1148,.cap 4 false true),(1962,.cycLo 5 false),(3607,.cycLo 6 false),(3925,.thi),(21803,.root false),(39081,.peak),(5072,.peakOrder),(907,.cut [4096,0,0,4096,0,0,0,0,4096]),(1055,.cut [4096,0,0,4096,0,4096,0,0,4096]),(1962,.cut [0,4096,0,0,4096,0,4096,0,4096]),(1962,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))
    (.split 6
      (.split 0
        (.leaf [(1008,.g 1),(392,.g 19),(3939,.cycLo 0 false),(971,.cap 0 false false),(2112,.cycLo 1 false),(822,.cycLo 1 true),(2934,.cycLo 2 true),(3346,.cycLo 3 true),(3346,.cycLo 4 false),(971,.cap 4 false false),(1005,.cycLo 5 false),(3939,.cycLo 6 false),(971,.deg 2),(3574,.thi),(19857,.root false),(41553,.peak),(4910,.peakOrder),(365,.peakCap false false),(1005,.cut [4096,0,0,4096,0,4096,0,0,4096]),(412,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1976,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(412,.cut [0,4096,0,0,4096,4096,4096,0,4096]),(181,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])
        (.leaf [(1,.g 19)]))
      (.leaf [(8,.g 1),(1,.g 2),(16,.cycLo 0 false),(18,.cap 0 false false),(19,.cycLo 1 false),(18,.cap 2 false false),(21,.cycLo 3 false),(17,.cycLo 3 true),(38,.cycLo 4 false),(18,.cap 4 false false),(19,.cycLo 5 false),(34,.cycLo 6 false),(38,.thi),(210,.root false),(413,.peak),(55,.peakOrder),(19,.cut [4096,0,0,4096,0,4096,0,0,4096]),(19,.cut [0,4096,0,0,4096,0,4096,0,4096]),(19,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data38_ok : check ⟨![50790400,18284544,0,0,28442624,0,0,101580800,130023424],![73138176,36569088,22347776,18284544,50790400,36569088,36569088,105644032,140181504]⟩ data38 = true := by decide +kernel


private def data39 : Tree :=
  .split 5
    (.split 6
      (.split 0
        (.leaf [(864,.g 1),(70,.g 14),(78,.g 19),(5225,.cycLo 0 false),(2014,.cycLo 1 false),(3256,.cycLo 2 true),(1969,.cap 2 true false),(5225,.cycLo 3 false),(3983,.cycLo 4 true),(4606,.cycLo 6 false),(3211,.thi),(17839,.root false),(39967,.peak),(5225,.peakOrder),(2014,.peakCap false false),(1242,.cut [4096,0,0,4096,0,0,0,0,4096]),(1969,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(1242,.cut [0,4096,4096,0,4096,4096,4096,0,4096])])
        (.leaf [(1334,.g 1),(124,.g 14),(216,.g 19),(3975,.cycLo 0 false),(344,.cap 0 false false),(542,.cycLo 1 false),(1084,.cycLo 2 false),(344,.cap 2 false false),(2890,.cap 2 true false),(3975,.cycLo 3 true),(2232,.cycLo 4 false),(1200,.cycLo 4 true),(344,.cap 4 false true),(3364,.cycLo 6 false),(3975,.thi),(20902,.root false),(43066,.peak),(4319,.peakOrder),(1793,.tri 3 true),(542,.cut [0,0,0,4096,0,0,0,1606,4096]),(2890,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(542,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))
      (.leaf [(10,.g 1),(30,.cycLo 0 false),(24,.cap 0 false false),(30,.cycLo 1 false),(30,.cycLo 2 false),(24,.cap 2 false false),(12,.cycLo 3 false),(18,.cycLo 3 true),(12,.cycLo 4 false),(18,.cycLo 4 true),(17,.cap 4 false false),(7,.cap 4 false true),(30,.cycLo 6 false),(30,.thi),(164,.root false),(463,.peak),(54,.peakOrder),(30,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(11,.g 1),(3,.g 19),(31,.cycLo 0 false),(21,.cap 0 false false),(31,.cycLo 1 false),(5,.cycLo 2 false),(26,.cycLo 2 true),(21,.cap 2 false false),(5,.cycLo 3 false),(26,.cycLo 3 true),(31,.cycLo 4 false),(21,.cap 4 false false),(31,.cycLo 6 false),(31,.thi),(171,.root false),(456,.peak),(51,.peakOrder),(31,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data39_ok : check ⟨![50790400,18284544,0,18284544,28442624,0,0,101580800,130023424],![73138176,36569088,22347776,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data39 = true := by decide +kernel


private def data40 : Tree :=
  .split 5
    (.split 6
      (.split 0
        (.split 2
          (.leaf [(1259,.g 1),(198,.g 18),(163,.g 19),(1495,.cycLo 0 false),(2858,.cycLo 0 true),(3886,.cycLo 1 true),(3886,.cycLo 2 true),(467,.cap 2 true true),(2924,.cycLo 3 false),(1429,.cycLo 3 true),(3710,.cycLo 4 false),(643,.cycLo 4 true),(4353,.cycLo 6 false),(156,.deg 2),(4353,.thi),(8938,.root false),(48364,.peak),(4353,.peakOrder),(2214,.cut [0,0,0,0,0,0,0,2691,4096]),(3730,.cut [0,4096,0,4096,0,4096,4096,1245,4096]),(623,.cut [0,4096,4096,4096,0,4096,4096,1024,4096])])
          (.leaf [(15,.g 1),(3,.g 14),(3,.g 16),(1,.g 18),(11,.cycLo 0 false),(29,.cycLo 0 true),(41,.cycLo 1 false),(41,.cycLo 2 false),(26,.cycLo 3 false),(15,.cycLo 3 true),(6,.cycLo 4 false),(35,.cycLo 4 true),(41,.cycLo 6 true),(41,.thi),(158,.root false),(453,.peak),(41,.peakOrder),(41,.cut [0,4096,0,4096,0,4096,4096,1245,4096])]))
        (.leaf [(1385,.g 1),(249,.g 14),(146,.g 16),(111,.g 18),(223,.g 19),(4164,.cycLo 0 false),(1719,.cycLo 1 true),(2049,.cap 2 true false),(4053,.cycLo 3 true),(4053,.cycLo 4 false),(4053,.cycLo 6 false),(417,.deg 2),(4164,.thi),(20818,.root false),(45654,.peak),(4164,.peakOrder),(338,.cut [0,4096,4096,4096,1343,4096,4096,0,4096]),(2127,.cut [0,4096,4096,4096,0,4096,4096,803,4096]),(111,.cut [4096,0,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(14,.g 1),(6,.g 18),(42,.cycLo 0 true),(14,.cycLo 2 true),(4,.cap 2 true true),(43,.cycLo 3 false),(43,.cycLo 4 false),(26,.cycLo 5 false),(42,.cycLo 6 false),(43,.thi),(237,.root false),(400,.peak),(43,.peakOrder),(1,.cut [0,4096,0,4096,0,0,4096,883,4096]),(17,.cut [134,4096,4096,4096,0,4096,4096,0,4096]),(13,.cut [4096,0,0,4096,0,4096,0,0,4096]),(14,.cut [0,4096,0,0,4096,0,4096,0,4096])]))
    (.leaf [(14,.g 1),(6,.g 19),(43,.cycLo 0 false),(14,.cycLo 1 true),(2,.cap 2 true true),(43,.cycLo 3 true),(43,.cycLo 4 false),(27,.cycLo 5 false),(43,.cycLo 6 false),(43,.thi),(236,.root false),(399,.peak),(43,.peakOrder),(2,.cut [0,4096,0,4096,0,4096,0,883,4096]),(14,.cut [4096,0,0,4096,0,4096,0,0,4096]),(14,.cut [0,4096,0,0,4096,0,4096,0,4096]),(16,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data40_ok : check ⟨![50790400,0,0,0,50790400,0,0,101580800,130023424],![73138176,18284544,22347776,18284544,73138176,36569088,36569088,105644032,140181504]⟩ data40 = true := by decide +kernel


private def data41 : Tree :=
  .split 5
    (.split 6
      (.split 0
        (.split 2
          (.leaf [(1171,.g 1),(166,.g 16),(17,.g 18),(317,.g 19),(3972,.cycLo 0 false),(628,.cycLo 0 true),(2749,.cycLo 2 false),(1851,.cap 2 true false),(4599,.cycLo 3 false),(1540,.cycLo 4 false),(458,.cycLo 4 true),(4599,.cycLo 6 false),(147,.deg 2),(4599,.thi),(24737,.root false),(36651,.peak),(4599,.peakOrder),(1998,.cut [0,4096,4096,4096,0,4096,4096,301,4096]),(2602,.cut [4096,0,0,4096,0,0,0,0,4096]),(2602,.cut [0,4096,4096,0,4096,4096,4096,0,4096])])
          (.leaf [(1356,.g 1),(192,.g 14),(301,.g 16),(109,.g 19),(3948,.cycLo 0 false),(3948,.cycLo 1 false),(3948,.cycLo 2 false),(3948,.cycLo 3 false),(3948,.cycLo 4 false),(3948,.cycLo 6 true),(3948,.thi),(20319,.root false),(43864,.peak),(3948,.peakOrder),(2278,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
        (.leaf [(12,.g 1),(3,.g 19),(37,.cycLo 0 false),(7,.cycLo 0 true),(44,.cycLo 2 false),(44,.cycLo 3 false),(31,.cycLo 4 false),(37,.cycLo 6 false),(7,.cycLo 6 true),(44,.thi),(197,.root false),(413,.peak),(44,.peakOrder),(42,.tri 3 true),(17,.cut [0,0,0,4096,0,0,0,1606,4096]),(10,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(13,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))
      (.leaf [(10,.g 1),(5,.g 18),(50,.cycLo 0 false),(5,.cycLo 2 false),(50,.cycLo 3 false),(50,.cycLo 4 false),(50,.cycLo 6 false),(50,.thi),(276,.root false),(313,.peak),(50,.peakOrder),(43,.cut [4096,0,0,4096,0,4096,0,0,4096]),(7,.cut [0,4096,0,0,4096,0,4096,0,4096]),(37,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(7,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(1479,.g 1),(717,.g 19),(4239,.cycLo 0 false),(2192,.cycLo 2 false),(426,.cap 2 true false),(1607,.cycLo 3 false),(2632,.cycLo 3 true),(3668,.cycLo 4 false),(4239,.cycLo 6 false),(4239,.thi),(22305,.root false),(38092,.peak),(4239,.peakOrder),(5687,.tri 3 true),(571,.cut [0,0,0,4096,0,0,0,1606,4096]),(1050,.cut [0,4096,0,0,4096,0,4096,0,4096]),(2047,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(571,.cut [0,4096,0,0,4096,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data41_ok : check ⟨![50790400,0,0,18284544,50790400,0,0,101580800,130023424],![73138176,18284544,22347776,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data41 = true := by decide +kernel


private def data42 : Tree :=
  .split 3
    (.split 5
      (.split 6
        (.split 0
          (.split 2
            (.split 4
              (.leaf [(1292,.g 1),(103,.g 14),(135,.g 16),(145,.g 18),(4517,.cycLo 0 false),(4517,.cycLo 1 false),(3144,.cycLo 3 false),(1373,.cycLo 3 true),(3144,.cycLo 4 false),(1373,.cycLo 4 true),(3003,.cycLo 6 true),(4517,.thi),(19439,.root false),(41779,.peak),(4517,.peakOrder),(968,.cut [0,0,0,0,0,0,0,2691,4096]),(3003,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(1515,.cut [0,4096,0,0,4096,0,0,0,4096]),(1515,.cut [4096,0,4096,4096,0,4096,4096,0,4096])])
              (.leaf [(12,.g 1),(3,.g 18),(44,.cycLo 0 false),(44,.cycLo 1 false),(37,.cycLo 3 false),(7,.cycLo 3 true),(37,.cycLo 4 false),(7,.cycLo 4 true),(31,.cycLo 6 false),(44,.thi),(197,.root false),(413,.peak),(44,.peakOrder),(42,.tri 4 true),(17,.cut [0,4096,0,0,0,0,0,1606,4096]),(10,.cut [0,4096,0,4096,0,4096,4096,522,4096]),(13,.cut [4096,0,4096,4096,0,4096,4096,0,4096])]))
            (.leaf [(1356,.g 1),(15,.g 14),(479,.g 16),(109,.g 19),(3948,.cycLo 0 false),(3948,.cycLo 1 false),(3948,.cycLo 2 false),(3948,.cycLo 3 false),(3948,.cycLo 4 false),(3948,.cycLo 6 true),(3948,.thi),(20319,.root false),(43864,.peak),(3948,.peakOrder),(2278,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
          (.leaf [(1419,.g 1),(94,.g 14),(217,.g 16),(103,.g 18),(217,.g 19),(4143,.cycLo 0 false),(4143,.cycLo 1 false),(195,.cycLo 3 false),(3948,.cycLo 3 true),(4143,.cycLo 4 false),(4143,.cycLo 6 false),(4143,.thi),(20252,.root false),(46033,.peak),(4143,.peakOrder),(598,.cut [0,4096,0,0,0,0,0,1606,4096]),(2065,.cut [0,4096,0,4096,0,4096,4096,522,4096])]))
        (.leaf [(1479,.g 1),(717,.g 18),(1607,.cycLo 0 false),(2632,.cycLo 0 true),(2192,.cycLo 1 false),(426,.cap 2 true false),(4239,.cycLo 3 false),(4239,.cycLo 4 false),(3668,.cycLo 6 false),(4239,.thi),(22305,.root false),(38092,.peak),(4239,.peakOrder),(5687,.tri 4 true),(571,.cut [0,4096,0,0,0,0,0,1606,4096]),(1050,.cut [4096,0,0,4096,0,4096,0,0,4096]),(571,.cut [4096,0,0,4096,0,4096,4096,0,4096]),(2047,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(10,.g 1),(5,.g 19),(50,.cycLo 0 false),(5,.cycLo 1 false),(50,.cycLo 3 false),(50,.cycLo 4 false),(50,.cycLo 6 false),(50,.thi),(276,.root false),(313,.peak),(50,.peakOrder),(7,.cut [4096,0,0,4096,0,4096,0,0,4096]),(37,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(43,.cut [0,4096,0,0,4096,0,4096,0,4096]),(7,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(9,.g 1),(47,.cycLo 0 false),(10,.cap 0 false false),(37,.cycLo 1 false),(10,.cap 2 false false),(47,.cycLo 3 false),(47,.cycLo 4 false),(10,.cap 4 false false),(47,.cycLo 6 false),(47,.thi),(202,.root false),(317,.peak),(57,.peakOrder),(17,.cut [0,0,0,0,0,0,0,2691,4096]),(47,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(47,.cut [0,4096,0,0,4096,0,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data42_ok : check ⟨![50790400,18284544,0,0,50790400,0,0,101580800,130023424],![73138176,36569088,22347776,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data42 = true := by decide +kernel


private def data43 : Tree :=
  .split 4
    (.split 1
      (.split 3
        (.leaf [(1533,.g 1),(723,.g 14),(130,.g 19),(4166,.cycLo 0 false),(1694,.cycLo 1 false),(4166,.cycLo 2 false),(101,.cycLo 3 false),(3022,.cycLo 3 true),(3123,.cycLo 4 true),(1035,.cycLo 5 true),(4166,.cycLo 6 false),(4166,.thi),(23144,.root false),(40491,.peak),(4166,.peakOrder),(3131,.cut [0,4096,0,4096,1365,4096,4096,0,4096]),(1043,.cut [4096,0,4096,0,0,0,0,0,4096])])
        (.leaf [(1577,.g 1),(687,.g 14),(50,.g 19),(3975,.cycLo 0 false),(3474,.cycLo 1 false),(3474,.cycLo 2 false),(1315,.cycLo 3 false),(2601,.cycLo 3 true),(3474,.cycLo 4 true),(3975,.cycLo 6 false),(3975,.thi),(22086,.root false),(41386,.peak),(3975,.peakOrder),(585,.cut [0,0,0,4096,420,4096,4096,0,4096]),(501,.cut [4096,0,0,4096,0,4096,0,0,4096]),(1946,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(501,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(441,.cut [0,4096,0,0,4096,4096,4096,0,4096])]))
      (.leaf [(1267,.g 1),(507,.g 14),(4057,.cycLo 0 false),(4057,.cycLo 2 false),(4057,.cycLo 3 false),(4057,.cycLo 4 true),(4057,.cycLo 6 false),(4057,.thi),(22541,.root false),(45082,.peak),(4057,.peakOrder),(2202,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(1802,.g 1),(929,.g 14),(929,.g 16),(3927,.cycLo 0 false),(752,.cycLo 1 false),(752,.cycLo 2 false),(3174,.cap 2 true false),(3927,.cycLo 3 false),(3927,.cycLo 4 false),(3927,.cycLo 6 false),(3927,.thi),(20544,.root false),(43629,.peak),(3927,.peakOrder),(752,.cut [0,0,0,0,0,4096,4096,1245,4096]),(3174,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data43_ok : check ⟨![50790400,0,22347776,0,28442624,0,0,101580800,130023424],![73138176,36569088,44695552,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data43 = true := by decide +kernel


private def data44 : Tree :=
  .split 3
    (.split 5
      (.split 6
        (.split 0
          (.leaf [(500,.g 2),(500,.g 18)])
          (.leaf [(735,.g 1),(348,.g 2),(300,.g 18),(3461,.cycLo 0 false),(1647,.cap 0 false false),(2681,.cycLo 1 true),(2681,.cycLo 2 true),(2681,.cycLo 3 true),(1462,.cycLo 4 false),(1999,.cycLo 4 true),(1609,.cap 4 false false),(1072,.cycLo 5 false),(3169,.cycLo 6 false),(1609,.deg 2),(3461,.thi),(19012,.root false),(43057,.peak),(5069,.peakOrder),(196,.cut [4096,0,0,0,0,4096,0,542,4096]),(292,.cut [4096,0,0,4096,0,4096,0,181,4096]),(292,.cut [4096,0,0,0,0,0,4096,0,4096]),(780,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2389,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
        (.leaf [(1,.g 8)]))
      (.split 6
        (.split 0
          (.leaf [(500,.g 2),(500,.g 18)])
          (.leaf [(793,.g 1),(412,.g 2),(317,.g 18),(2873,.cycLo 0 false),(1220,.cap 0 false false),(1918,.cycLo 1 true),(1918,.cycLo 2 true),(1220,.cap 2 false true),(3835,.cycLo 3 false),(3835,.cycLo 4 false),(1220,.cap 4 false false),(1918,.cycLo 5 false),(3835,.cycLo 6 false),(3835,.thi),(21306,.root false),(38738,.peak),(5055,.peakOrder),(956,.cut [4096,0,0,4096,0,4096,0,0,4096]),(962,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(962,.cut [0,0,0,0,4096,0,4096,0,4096]),(956,.cut [0,4096,0,0,4096,0,4096,0,4096]),(1918,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
        (.leaf [(1,.g 8)])))
    (.leaf [(719,.g 1),(338,.g 18),(5590,.cap 0 false false),(1924,.cycLo 2 false),(3142,.cap 2 false false),(2448,.cap 2 false true),(1924,.cycLo 3 false),(1924,.cycLo 4 false),(5590,.cap 4 false false),(1924,.cycLo 6 false),(1924,.thi),(10687,.root false),(52430,.peak),(7514,.peakOrder),(1924,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data44_ok : check ⟨![28442624,0,0,0,28442624,0,36569088,101580800,130023424],![50790400,18284544,22347776,36569088,50790400,36569088,73138176,105644032,140181504]⟩ data44 = true := by decide +kernel


private def data45 : Tree :=
  .leaf [(7,.g 1),(14,.g 18),(2,.cycLo 0 false),(97,.cap 0 false false),(2,.cycLo 1 true),(42,.cap 2 false false),(55,.cap 2 false true),(4,.cycLo 4 false),(95,.cap 4 false false),(2,.cycLo 5 false),(2,.cycLo 6 false),(2,.deg 4),(2,.thi),(11,.root false),(559,.peak),(99,.peakOrder),(6,.tri 4 true)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data45_ok : check ⟨![28442624,18284544,0,0,28442624,0,36569088,101580800,130023424],![50790400,36569088,22347776,36569088,50790400,36569088,73138176,105644032,140181504]⟩ data45 = true := by decide +kernel


private def data46 : Tree :=
  .leaf [(1,.g 18)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data46_ok : check ⟨![28442624,0,0,0,50790400,0,36569088,101580800,130023424],![50790400,36569088,22347776,36569088,73138176,36569088,73138176,105644032,140181504]⟩ data46 = true := by decide +kernel


private def data47 : Tree :=
  .split 2
    (.split 4
      (.leaf [(985,.g 1),(503,.g 2),(487,.g 18),(353,.cycLo 0 false),(3037,.cycLo 0 true),(70,.cap 0 false false),(3097,.cycLo 1 true),(653,.cap 1 true true),(3750,.cycLo 2 true),(2518,.cycLo 3 false),(579,.cycLo 3 true),(4042,.cycLo 4 true),(1083,.cycLo 5 false),(4042,.cycLo 6 false),(4042,.thi),(22066,.root false),(39663,.peak),(4042,.peakOrder),(293,.cut [4096,0,0,0,0,4096,0,984,4096]),(653,.cut [4096,4096,968,4096,0,4096,0,0,4096]),(138,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(945,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(653,.cut [0,4096,4096,0,0,4096,4096,0,4096]),(2306,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
      (.leaf [(1,.g 18)]))
    (.leaf [(1275,.g 1),(782,.g 8),(227,.g 14),(298,.g 16),(69,.g 18),(1936,.cycLo 0 true),(4260,.cycLo 1 false),(4260,.cycLo 2 false),(968,.cycLo 3 false),(968,.cycLo 3 true),(3555,.cycLo 4 false),(3943,.cycLo 5 false),(4260,.cycLo 6 false),(4260,.thi),(23668,.root false),(34425,.peak),(4260,.peakOrder),(2324,.cut [4096,4096,0,4096,683,4096,0,0,4096]),(2324,.cut [0,0,4096,0,0,0,4096,0,4096]),(1619,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(317,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data47_ok : check ⟨![28442624,0,22347776,0,28442624,0,36569088,101580800,130023424],![39616512,18284544,44695552,18284544,50790400,18284544,54853632,105644032,140181504]⟩ data47 = true := by decide +kernel


private def data48 : Tree :=
  .split 2
    (.split 4
      (.split 8
        (.split 1
          (.split 3
            (.leaf [(1281,.g 1),(42,.g 2),(216,.g 14),(198,.g 18),(3471,.cycLo 0 false),(3471,.cycLo 1 true),(3471,.cycLo 2 true),(3471,.cycLo 3 true),(4085,.cycLo 4 true),(467,.cycLo 5 false),(760,.cycLo 5 true),(4085,.cycLo 6 false),(4085,.thi),(19526,.root false),(41976,.peak),(4085,.peakOrder),(614,.cut [0,0,0,0,0,4096,0,2429,4096]),(614,.cut [4096,4096,1043,4096,0,4096,0,0,4096]),(614,.cut [0,0,0,0,0,0,4096,984,4096]),(1935,.cut [0,4096,968,4096,0,4096,4096,0,4096]),(922,.cut [0,4096,0,4096,0,4096,4096,261,4096]),(614,.cut [0,4096,0,4096,4096,0,4096,0,4096])])
            (.leaf [(1288,.g 1),(227,.g 14),(228,.g 18),(3446,.cycLo 0 false),(3303,.cycLo 1 false),(77,.cycLo 1 true),(3879,.cycLo 2 true),(3244,.cycLo 3 false),(4014,.cycLo 4 true),(1024,.cycLo 5 false),(4014,.cycLo 6 false),(4014,.thi),(22121,.root false),(40323,.peak),(4014,.peakOrder),(203,.cut [4096,0,372,4096,0,4096,0,0,4096]),(136,.cut [0,0,0,0,0,0,4096,984,4096]),(568,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(117,.cut [0,0,4096,4096,0,0,4096,0,4096]),(315,.cut [0,0,0,4096,4096,0,4096,0,4096]),(456,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(635,.cut [0,4096,4096,0,0,4096,4096,0,4096]),(2356,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
          (.leaf [(1132,.g 1),(350,.g 18),(4068,.cycLo 0 false),(4025,.cycLo 1 true),(1718,.cycLo 2 true),(1188,.cycLo 3 false),(2880,.cycLo 3 true),(3867,.cycLo 4 false),(201,.cycLo 4 true),(2393,.cycLo 5 false),(3958,.cycLo 6 false),(4068,.thi),(22469,.root false),(32144,.peak),(4068,.peakOrder),(7403,.tri 4 true),(43,.cut [0,4096,0,0,0,0,0,2249,4096]),(2307,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(43,.cut [4096,0,0,0,0,0,4096,0,4096]),(1632,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(43,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
        (.leaf [(333,.g 2),(333,.g 14),(333,.g 18)]))
      (.leaf [(1,.g 18)]))
    (.leaf [(2265,.g 1),(1457,.g 14),(1172,.g 18),(2455,.cycLo 0 false),(4333,.cycLo 1 false),(4333,.cycLo 2 false),(2517,.cycLo 3 false),(4333,.cycLo 4 true),(1459,.cycLo 5 false),(4333,.thi),(20728,.root false),(37714,.peak),(4333,.peakOrder),(234,.cut [0,0,0,4096,0,4096,4096,4096,1078]),(2641,.cut [0,4096,0,4096,0,4096,4096,4096,801]),(62,.cut [0,4096,0,4096,0,4096,0,1606,4096]),(1878,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1878,.cut [0,0,4096,0,0,0,4096,0,4096]),(62,.cut [0,4096,0,0,4096,0,4096,0,4096]),(1816,.cut [0,4096,0,4096,4096,0,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data48_ok : check ⟨![39616512,0,22347776,0,28442624,0,36569088,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,18284544,54853632,105644032,140181504]⟩ data48 = true := by decide +kernel


private def data49 : Tree :=
  .leaf [(1,.g 8)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data49_ok : check ⟨![28442624,0,22347776,0,28442624,0,54853632,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,18284544,73138176,105644032,140181504]⟩ data49 = true := by decide +kernel


private def data50 : Tree :=
  .split 2
    (.split 4
      (.split 8
        (.split 1
          (.split 3
            (.split 5
              (.leaf [(9,.g 1),(4,.g 2),(4,.g 8),(2,.g 14),(3,.g 18),(43,.cycLo 0 true),(1,.cap 0 false false),(43,.cycLo 1 true),(43,.cycLo 2 true),(16,.cycLo 3 true),(43,.cycLo 4 false),(27,.cycLo 5 false),(43,.cycLo 6 false),(43,.thi),(232,.root false),(329,.peak),(43,.peakOrder),(16,.cut [4096,0,0,4096,0,4096,0,361,4096]),(11,.cut [4096,0,4096,0,0,4096,0,0,4096]),(27,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(16,.cut [0,0,4096,0,0,4096,4096,0,4096])])
              (.leaf [(9,.g 1),(4,.g 2),(2,.g 8),(19,.cycLo 0 false),(32,.cycLo 1 true),(32,.cycLo 2 true),(19,.cycLo 3 false),(46,.cycLo 4 false),(46,.cycLo 6 false),(46,.thi),(227,.root false),(364,.peak),(46,.peakOrder),(32,.tri 5 true),(14,.cut [0,0,0,0,0,4096,0,1526,4096]),(17,.cut [4096,0,670,0,0,4096,0,0,4096]),(14,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(27,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(5,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
            (.leaf [(8,.g 1),(3,.g 2),(1,.g 8),(1,.g 14),(2,.g 18),(28,.cycLo 0 false),(6,.cap 0 false false),(28,.cycLo 1 true),(40,.cycLo 2 true),(6,.cap 2 false true),(21,.cycLo 3 false),(40,.cycLo 4 false),(6,.cap 4 false false),(19,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(223,.root false),(378,.peak),(47,.peakOrder),(7,.cut [4096,0,4096,0,0,4096,0,0,4096]),(12,.cut [4096,4096,4096,0,0,4096,0,0,4096]),(12,.cut [0,0,0,4096,4096,0,4096,0,4096]),(7,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(21,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
          (.leaf [(5,.g 1),(3,.g 2),(4,.g 8),(1,.g 18),(45,.cycLo 0 false),(45,.cycLo 1 false),(45,.cycLo 3 false),(45,.cycLo 4 false),(45,.cycLo 6 false),(45,.thi),(252,.root false),(252,.peak),(45,.peakOrder),(109,.tri 4 true),(45,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(11,.cut [0,4096,0,0,4096,0,4096,0,4096])]))
        (.leaf [(333,.g 2),(333,.g 14),(333,.g 18)]))
      (.leaf [(1,.g 18)]))
    (.leaf [(11,.g 1),(7,.g 8),(4,.g 14),(13,.cycLo 0 false),(41,.cycLo 1 false),(41,.cycLo 2 false),(13,.cycLo 3 false),(43,.cycLo 4 false),(43,.cycLo 5 false),(43,.cycLo 6 false),(43,.thi),(237,.root false),(311,.peak),(43,.peakOrder),(52,.tri 5 true),(1,.cut [4096,0,692,0,0,4096,0,0,4096]),(12,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(12,.cut [0,0,4096,0,0,0,4096,0,4096]),(1,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(29,.cut [0,4096,0,4096,4096,0,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data50_ok : check ⟨![28442624,0,22347776,0,28442624,18284544,36569088,101580800,130023424],![39616512,18284544,44695552,18284544,50790400,36569088,54853632,105644032,140181504]⟩ data50 = true := by decide +kernel


private def data51 : Tree :=
  .leaf [(8,.g 1),(3,.g 2),(5,.g 14),(33,.cycLo 0 false),(34,.cycLo 2 false),(9,.cycLo 2 true),(6,.cycLo 3 false),(46,.cycLo 4 false),(46,.cycLo 5 false),(18,.cycLo 6 false),(46,.thi),(253,.root false),(261,.peak),(46,.peakOrder),(137,.tri 5 true),(3,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1,.cut [0,4096,4096,4096,0,4096,0,0,4096]),(1,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(4,.cut [0,4096,0,0,4096,0,4096,0,4096]),(4,.cut [0,0,0,4096,4096,0,4096,0,4096]),(36,.cut [0,4096,0,4096,4096,0,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data51_ok : check ⟨![39616512,0,22347776,0,28442624,18284544,36569088,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,36569088,54853632,105644032,140181504]⟩ data51 = true := by decide +kernel


private def data52 : Tree :=
  .leaf [(1,.g 8)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data52_ok : check ⟨![28442624,0,22347776,0,28442624,18284544,54853632,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,36569088,73138176,105644032,140181504]⟩ data52 = true := by decide +kernel


private def data53 : Tree :=
  .leaf [(898,.g 1),(307,.g 2),(179,.g 8),(140,.g 14),(140,.g 18),(3987,.cycLo 0 false),(3987,.cycLo 2 false),(3987,.cycLo 3 false),(3987,.cycLo 4 false),(3987,.cycLo 6 false),(3987,.thi),(22148,.root false),(44296,.peak),(3987,.peakOrder),(3987,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data53_ok : check ⟨![28442624,0,22347776,18284544,28442624,0,36569088,101580800,130023424],![50790400,18284544,44695552,36569088,50790400,36569088,73138176,105644032,140181504]⟩ data53 = true := by decide +kernel


private def data54 : Tree :=
  .leaf [(10,.g 1),(1,.g 2),(4,.g 8),(3,.g 18),(40,.cycLo 0 false),(40,.cycLo 1 false),(13,.cycLo 2 false),(40,.cycLo 3 false),(40,.cycLo 4 false),(8,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(220,.root false),(397,.peak),(40,.peakOrder),(26,.tri 4 true),(8,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(32,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data54_ok : check ⟨![28442624,18284544,22347776,0,28442624,0,36569088,101580800,130023424],![50790400,36569088,44695552,36569088,50790400,36569088,73138176,105644032,140181504]⟩ data54 = true := by decide +kernel


private def data55 : Tree :=
  .leaf [(1,.g 18)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data55_ok : check ⟨![28442624,0,22347776,0,50790400,0,36569088,101580800,130023424],![50790400,36569088,44695552,36569088,73138176,36569088,73138176,105644032,140181504]⟩ data55 = true := by decide +kernel


private def data56 : Tree :=
  .split 1
    (.split 3
      (.split 5
        (.split 6
          (.split 0
            (.split 2
              (.leaf [(1019,.g 1),(281,.g 18),(2328,.cycLo 0 false),(2643,.cap 0 false false),(2864,.cycLo 2 true),(2864,.cycLo 3 true),(3067,.cycLo 4 true),(2638,.cap 4 false false),(203,.cycLo 5 false),(3067,.cycLo 6 false),(2638,.deg 2),(3045,.thi),(16887,.root false),(47481,.peak),(5705,.peakOrder),(22,.peakCap false false),(203,.cut [4096,0,0,0,0,4096,0,100,4096]),(203,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2841,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
              (.leaf [(1174,.g 1),(321,.g 18),(4236,.cycLo 0 false),(184,.cap 0 false false),(959,.cycLo 1 false),(1421,.cycLo 1 true),(2380,.cycLo 2 true),(184,.cap 2 false true),(3763,.cycLo 3 false),(473,.cycLo 3 true),(4236,.cycLo 4 false),(184,.cap 4 false false),(1856,.cycLo 5 false),(2581,.cycLo 6 false),(4236,.thi),(23531,.root false),(37773,.peak),(4419,.peakOrder),(1856,.cut [4096,0,0,4096,0,4096,0,0,4096]),(1856,.cut [0,4096,0,0,4096,0,4096,0,4096]),(524,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1856,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
            (.leaf [(1354,.g 1),(7,.g 14),(342,.g 18),(135,.g 19),(4353,.cycLo 0 false),(140,.cap 0 false false),(2247,.cycLo 2 true),(703,.cycLo 3 false),(3650,.cycLo 3 true),(4353,.cycLo 4 false),(140,.cap 4 false false),(2107,.cycLo 5 false),(3392,.cycLo 6 false),(140,.deg 2),(4353,.thi),(24185,.root false),(37445,.peak),(4493,.peakOrder),(2107,.cut [4096,0,0,4096,0,4096,0,0,4096]),(2107,.cut [0,4096,0,0,4096,0,4096,0,4096]),(2247,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
          (.leaf [(1,.g 18)]))
        (.leaf [(973,.g 1),(334,.g 2),(172,.g 18),(79,.g 19),(3322,.cycLo 0 false),(2089,.cycLo 2 true),(4411,.cycLo 3 false),(4411,.cycLo 4 false),(1476,.cycLo 5 false),(4530,.cycLo 6 false),(4530,.thi),(25168,.root false),(36771,.peak),(4530,.peakOrder),(233,.cut [0,0,4096,4096,2101,4096,0,0,4096]),(353,.cut [4096,0,0,0,0,4096,0,0,4096]),(2089,.cut [4096,0,0,4096,0,4096,0,0,4096]),(353,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(2322,.cut [0,4096,0,0,4096,0,4096,0,4096]),(1855,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(912,.g 1),(220,.g 2),(173,.g 18),(2435,.cycLo 0 false),(1027,.cap 0 false false),(2460,.cycLo 2 true),(1027,.cap 2 false false),(3963,.cycLo 3 false),(3963,.cycLo 4 false),(1027,.cap 4 false false),(1503,.cycLo 5 false),(3963,.cycLo 6 false),(3922,.thi),(21790,.root false),(41161,.peak),(4990,.peakOrder),(40,.peakCap false false),(1503,.cut [4096,0,0,4096,0,4096,0,0,4096]),(1503,.cut [0,4096,0,0,4096,0,4096,0,4096]),(916,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1503,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(8,.g 1),(8,.g 18),(2,.cycLo 0 false),(50,.cap 0 false false),(11,.cycLo 1 false),(11,.cap 1 true false),(32,.cap 2 false false),(18,.cap 2 false true),(23,.cycLo 3 false),(23,.cycLo 4 false),(50,.cap 4 false false),(11,.cycLo 5 false),(2,.cycLo 6 false),(23,.thi),(125,.root false),(468,.peak),(73,.peakOrder),(38,.tri 4 true),(11,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(11,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data56_ok : check ⟨![50790400,0,0,0,28442624,0,36569088,101580800,130023424],![73138176,36569088,22347776,36569088,50790400,36569088,73138176,105644032,140181504]⟩ data56 = true := by decide +kernel


private def data57 : Tree :=
  .leaf [(1,.g 18)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data57_ok : check ⟨![50790400,0,0,0,50790400,0,36569088,101580800,130023424],![73138176,36569088,22347776,36569088,73138176,36569088,73138176,105644032,140181504]⟩ data57 = true := by decide +kernel


private def data58 : Tree :=
  .leaf [(1716,.g 1),(1224,.g 14),(838,.g 18),(1590,.cycLo 0 false),(4429,.cycLo 1 false),(4429,.cycLo 2 false),(1235,.cycLo 3 false),(2825,.cycLo 4 false),(1605,.cap 4 false false),(2825,.cycLo 5 false),(1626,.cycLo 6 false),(4429,.thi),(24607,.root false),(24607,.peak),(4429,.peakOrder),(9962,.tri 2 true),(1605,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(1590,.cut [4096,0,4096,0,0,0,0,0,4096]),(2839,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1590,.cut [0,4096,0,4096,4096,0,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data58_ok : check ⟨![50790400,0,22347776,0,28442624,0,36569088,101580800,130023424],![73138176,36569088,44695552,36569088,73138176,36569088,73138176,105644032,140181504]⟩ data58 = true := by decide +kernel


private def data59 : Tree :=
  .split 1
    (.split 3
      (.split 5
        (.split 6
          (.split 0
            (.leaf [(8,.g 1),(4,.g 2),(2,.g 19),(32,.cycLo 0 true),(9,.cap 0 false true),(32,.cycLo 1 true),(32,.cycLo 2 true),(9,.cap 2 false true),(11,.cycLo 3 false),(20,.cycLo 3 true),(36,.cycLo 4 false),(3,.cycLo 4 true),(9,.cap 4 false false),(16,.cycLo 5 false),(40,.cycLo 6 true),(35,.thi),(184,.root false),(420,.peak),(49,.peakOrder),(5,.peakCap false false),(8,.cut [0,0,0,0,0,4096,0,883,4096]),(8,.cut [0,4096,372,4096,4096,0,4096,0,4096]),(8,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(11,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(7,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
            (.leaf [(1,.g 19)]))
          (.split 0
            (.leaf [(800,.g 1),(421,.g 2),(336,.g 19),(3877,.cycLo 0 false),(1649,.cap 0 false false),(2171,.cycLo 1 true),(2171,.cycLo 2 true),(1649,.cap 2 false true),(2171,.cycLo 3 true),(3877,.cycLo 4 false),(1649,.cap 4 false false),(1706,.cycLo 5 false),(1820,.cycLo 6 false),(2057,.cycLo 6 true),(3412,.thi),(18953,.root false),(40174,.peak),(5525,.peakOrder),(465,.peakCap false false),(1706,.cut [4096,0,0,0,0,4096,0,0,4096]),(1706,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1706,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
            (.leaf [(1,.g 19)])))
        (.leaf [(1,.g 11)]))
      (.leaf [(7,.g 1),(14,.g 19),(95,.cap 0 false false),(2,.cycLo 2 true),(20,.cap 2 false false),(77,.cap 2 false true),(2,.cycLo 3 false),(2,.cycLo 4 false),(97,.cap 4 false false),(2,.cycLo 5 false),(4,.cycLo 6 false),(2,.deg 0),(2,.thi),(11,.root false),(559,.peak),(99,.peakOrder),(6,.tri 3 true)]))
    (.leaf [(7,.g 1),(3,.g 19),(19,.cycLo 0 false),(56,.cap 0 false false),(19,.cycLo 1 false),(35,.cap 2 false false),(21,.cap 2 false true),(3,.cycLo 3 false),(19,.cycLo 4 false),(56,.cap 4 false false),(19,.cycLo 6 false),(19,.thi),(107,.root false),(523,.peak),(75,.peakOrder),(19,.cut [0,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data59_ok : check ⟨![28442624,0,0,0,28442624,36569088,0,101580800,130023424],![50790400,36569088,22347776,36569088,50790400,73138176,36569088,105644032,140181504]⟩ data59 = true := by decide +kernel


private def data60 : Tree :=
  .split 1
    (.split 3
      (.split 5
        (.split 6
          (.split 0
            (.leaf [(1088,.g 1),(114,.g 16),(58,.g 19),(1396,.cycLo 0 false),(2803,.cycLo 0 true),(915,.cap 0 false true),(2767,.cycLo 1 true),(2767,.cycLo 2 true),(275,.cap 2 false true),(2767,.cycLo 3 false),(4200,.cycLo 4 false),(915,.cap 4 false false),(1433,.cycLo 5 false),(4200,.cycLo 6 true),(640,.deg 2),(3505,.thi),(19474,.root false),(39933,.peak),(5115,.peakOrder),(694,.peakCap false false),(1433,.cut [4096,0,0,0,0,4096,0,0,4096]),(1433,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2073,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
            (.leaf [(1,.g 19)]))
          (.leaf [(10,.g 1),(3,.g 2),(1,.g 18),(2,.g 19),(45,.cycLo 0 false),(21,.cycLo 1 true),(37,.cycLo 3 false),(45,.cycLo 4 false),(11,.cycLo 5 false),(45,.cycLo 6 false),(45,.thi),(250,.root false),(369,.peak),(45,.peakOrder),(4,.cut [0,4096,4096,0,0,1820,4096,0,4096]),(24,.cut [4096,0,0,4096,0,4096,0,0,4096]),(2,.cut [0,4096,4096,4096,0,4096,0,0,4096]),(2,.cut [0,0,0,0,4096,0,4096,0,4096]),(20,.cut [0,4096,0,0,4096,0,4096,0,4096]),(2,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(18,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
        (.leaf [(1,.g 19)]))
      (.leaf [(8,.g 1),(7,.g 19),(25,.cycLo 0 false),(45,.cap 0 false false),(12,.cycLo 2 false),(25,.cap 2 false false),(20,.cap 2 false true),(6,.cycLo 3 false),(12,.cap 3 true false),(45,.cap 4 false false),(12,.cycLo 5 false),(25,.cycLo 6 false),(25,.thi),(137,.root false),(458,.peak),(70,.peakOrder),(42,.tri 3 true),(12,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(12,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(912,.g 1),(220,.g 2),(173,.g 19),(3963,.cycLo 0 false),(1027,.cap 0 false false),(2460,.cycLo 1 true),(1027,.cap 2 false false),(2435,.cycLo 3 false),(3963,.cycLo 4 false),(1027,.cap 4 false false),(1503,.cycLo 5 false),(3963,.cycLo 6 false),(3922,.thi),(21790,.root false),(41161,.peak),(4990,.peakOrder),(40,.peakCap false false),(1503,.cut [4096,0,0,4096,0,4096,0,0,4096]),(1503,.cut [0,4096,0,0,4096,0,4096,0,4096]),(916,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1503,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data60_ok : check ⟨![28442624,0,0,0,50790400,36569088,0,101580800,130023424],![50790400,36569088,22347776,36569088,73138176,73138176,36569088,105644032,140181504]⟩ data60 = true := by decide +kernel


private def data61 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(985,.g 1),(503,.g 2),(487,.g 19),(2518,.cycLo 0 false),(579,.cycLo 0 true),(3750,.cycLo 1 true),(3097,.cycLo 2 true),(353,.cycLo 3 false),(3037,.cycLo 3 true),(653,.cap 3 true true),(4042,.cycLo 4 false),(70,.cap 4 false false),(1083,.cycLo 5 false),(4042,.cycLo 6 true),(4042,.thi),(22066,.root false),(39663,.peak),(4042,.peakOrder),(293,.cut [0,0,0,0,4096,0,4096,984,4096]),(653,.cut [0,4096,968,4096,4096,0,4096,0,4096]),(945,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(138,.cut [0,4096,4096,4096,0,4096,0,0,4096]),(2306,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(653,.cut [0,0,4096,4096,0,4096,4096,0,4096])])
        (.split 8
          (.split 1
            (.leaf [(1324,.g 1),(164,.g 16),(188,.g 19),(3723,.cycLo 0 true),(3818,.cycLo 1 true),(3723,.cycLo 2 true),(3973,.cycLo 3 false),(3882,.cycLo 4 false),(13,.cap 4 false false),(1231,.cycLo 5 false),(4018,.cycLo 6 true),(4018,.thi),(17654,.root false),(43004,.peak),(4018,.peakOrder),(799,.cut [0,0,0,0,0,4096,0,984,4096]),(1072,.cut [0,0,0,0,0,0,4096,2429,4096]),(114,.cut [0,4096,0,0,4096,0,4096,462,4096]),(45,.cut [0,4096,372,4096,4096,0,4096,0,4096]),(2691,.cut [0,4096,298,4096,0,4096,4096,0,4096]),(296,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(137,.cut [0,4096,0,0,4096,4096,0,0,4096]),(96,.cut [0,0,4096,4096,0,4096,4096,0,4096])])
            (.leaf [(1282,.g 1),(2,.g 2),(230,.g 16),(222,.g 19),(3256,.cycLo 0 false),(3839,.cycLo 1 true),(3428,.cycLo 2 false),(3427,.cycLo 3 false),(4011,.cycLo 4 false),(1083,.cycLo 5 false),(4011,.cycLo 6 true),(4011,.thi),(22053,.root false),(40371,.peak),(4011,.peakOrder),(172,.cut [0,0,0,0,0,4096,0,984,4096]),(171,.cut [0,4096,372,0,4096,0,4096,0,4096]),(755,.cut [4096,4096,0,0,0,4096,0,0,4096]),(156,.cut [0,4096,4096,0,0,4096,0,0,4096]),(584,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(2345,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(583,.cut [0,0,4096,4096,0,4096,4096,0,4096])]))
          (.leaf [(333,.g 2),(333,.g 16),(333,.g 19)])))
      (.leaf [(1350,.g 1),(872,.g 11),(195,.g 14),(414,.g 16),(38,.g 19),(244,.cycLo 0 false),(3406,.cycLo 0 true),(4131,.cycLo 1 false),(4131,.cycLo 2 false),(2034,.cycLo 3 true),(4131,.cycLo 4 false),(3712,.cycLo 5 false),(3650,.cycLo 6 true),(4131,.thi),(22950,.root false),(34252,.peak),(4131,.peakOrder),(2097,.cut [122,4096,0,4096,4096,0,4096,0,4096]),(2097,.cut [0,0,4096,0,0,4096,0,0,4096]),(1616,.cut [4096,0,0,4096,0,4096,0,0,4096]),(419,.cut [4096,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(1,.g 19)])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data61_ok : check ⟨![28442624,0,22347776,0,28442624,36569088,0,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,54853632,18284544,105644032,140181504]⟩ data61 = true := by decide +kernel


private def data62 : Tree :=
  .split 2
    (.split 4
      (.split 8
        (.split 1
          (.split 3
            (.split 5
              (.leaf [(833,.g 1),(316,.g 2),(208,.g 11),(140,.cycLo 0 false),(3859,.cycLo 0 true),(3764,.cycLo 1 true),(3764,.cycLo 2 true),(3764,.cycLo 3 true),(3999,.cycLo 4 false),(3665,.cycLo 5 false),(3999,.cycLo 6 false),(3999,.thi),(15634,.root false),(43127,.peak),(3999,.peakOrder),(193,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(3429,.cut [0,0,0,0,0,4096,0,1165,4096]),(503,.cut [0,0,0,0,0,0,4096,1707,4096]),(236,.cut [0,4096,4096,4096,734,0,4096,0,4096]),(236,.cut [4096,0,0,4096,0,4096,0,0,4096]),(334,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
              (.leaf [(1,.g 11)]))
            (.leaf [(5,.g 1),(2,.g 2),(4,.g 11),(1,.g 19),(32,.cycLo 0 false),(12,.cycLo 0 true),(3,.cycLo 1 true),(44,.cycLo 2 false),(44,.cycLo 3 false),(44,.cycLo 4 false),(5,.cycLo 5 false),(44,.cycLo 6 false),(44,.thi),(244,.root false),(244,.peak),(44,.peakOrder),(139,.tri 3 true),(3,.cut [0,0,4096,0,4096,0,4096,0,4096]),(41,.cut [0,4096,4096,0,4096,0,4096,0,4096])]))
          (.leaf [(8,.g 1),(4,.g 2),(1,.g 16),(3,.g 19),(21,.cycLo 0 false),(8,.cap 0 false false),(40,.cycLo 1 true),(27,.cycLo 2 true),(8,.cap 2 false true),(27,.cycLo 3 false),(40,.cycLo 4 false),(8,.cap 4 false false),(19,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(221,.root false),(379,.peak),(48,.peakOrder),(19,.cut [4096,4096,0,0,0,4096,0,0,4096]),(7,.cut [0,0,4096,0,4096,0,4096,0,4096]),(12,.cut [0,0,4096,4096,4096,0,4096,0,4096]),(21,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
        (.leaf [(333,.g 2),(333,.g 16),(333,.g 19)]))
      (.leaf [(8,.g 1),(3,.g 2),(4,.g 16),(5,.cycLo 0 false),(35,.cycLo 1 true),(37,.cycLo 3 false),(20,.cycLo 4 false),(46,.cycLo 5 false),(46,.cycLo 6 false),(46,.thi),(254,.root false),(262,.peak),(46,.peakOrder),(138,.tri 2 true),(1,.cut [0,4096,4096,0,322,0,4096,0,4096]),(3,.cut [4096,0,0,0,0,4096,0,0,4096]),(1,.cut [4096,0,0,4096,0,4096,0,0,4096]),(40,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(1,.cut [0,4096,4096,4096,0,4096,0,0,4096]),(3,.cut [0,4096,0,4096,4096,0,4096,0,4096])]))
    (.leaf [(11,.g 1),(8,.g 11),(4,.g 16),(7,.cycLo 0 false),(43,.cycLo 1 false),(43,.cycLo 2 false),(7,.cycLo 3 false),(43,.cycLo 4 false),(43,.cycLo 5 false),(43,.cycLo 6 false),(43,.thi),(239,.root false),(313,.peak),(43,.peakOrder),(54,.tri 2 true),(13,.cut [0,0,4096,0,0,4096,0,0,4096]),(30,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(13,.cut [0,4096,0,4096,4096,0,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data62_ok : check ⟨![28442624,0,22347776,0,28442624,36569088,18284544,101580800,130023424],![39616512,18284544,44695552,18284544,50790400,54853632,36569088,105644032,140181504]⟩ data62 = true := by decide +kernel


private def data63 : Tree :=
  .leaf [(1,.g 19)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data63_ok : check ⟨![39616512,0,22347776,0,28442624,36569088,18284544,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,54853632,36569088,105644032,140181504]⟩ data63 = true := by decide +kernel


private def data64 : Tree :=
  .leaf [(1,.g 11)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data64_ok : check ⟨![28442624,0,22347776,0,28442624,54853632,0,101580800,130023424],![50790400,18284544,44695552,18284544,50790400,73138176,36569088,105644032,140181504]⟩ data64 = true := by decide +kernel


private def data65 : Tree :=
  .leaf [(10,.g 1),(1,.g 2),(4,.g 11),(3,.g 19),(40,.cycLo 0 false),(13,.cycLo 1 false),(40,.cycLo 2 false),(40,.cycLo 3 false),(40,.cycLo 4 false),(8,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(220,.root false),(397,.peak),(40,.peakOrder),(26,.tri 3 true),(8,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(32,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data65_ok : check ⟨![28442624,0,22347776,18284544,28442624,36569088,0,101580800,130023424],![50790400,18284544,44695552,36569088,50790400,73138176,36569088,105644032,140181504]⟩ data65 = true := by decide +kernel


private def data66 : Tree :=
  .leaf [(898,.g 1),(307,.g 2),(179,.g 11),(140,.g 16),(140,.g 19),(3987,.cycLo 0 false),(3987,.cycLo 1 false),(3987,.cycLo 3 false),(3987,.cycLo 4 false),(3987,.cycLo 6 false),(3987,.thi),(22148,.root false),(44296,.peak),(3987,.peakOrder),(3987,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data66_ok : check ⟨![28442624,18284544,22347776,0,28442624,36569088,0,101580800,130023424],![50790400,36569088,44695552,36569088,50790400,73138176,36569088,105644032,140181504]⟩ data66 = true := by decide +kernel


private def data67 : Tree :=
  .leaf [(17,.g 1),(12,.g 16),(8,.g 19),(12,.cycLo 0 false),(16,.cap 0 false false),(44,.cycLo 1 false),(44,.cycLo 2 false),(16,.cycLo 3 false),(16,.cycLo 4 false),(28,.cycLo 5 false),(28,.cycLo 6 false),(44,.thi),(246,.root false),(246,.peak),(44,.peakOrder),(100,.tri 5 true),(16,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(16,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(16,.cut [0,0,4096,0,4096,0,4096,0,4096]),(28,.cut [0,4096,0,4096,4096,0,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data67_ok : check ⟨![28442624,0,22347776,0,50790400,36569088,0,101580800,130023424],![50790400,36569088,44695552,36569088,73138176,73138176,36569088,105644032,140181504]⟩ data67 = true := by decide +kernel


private def data68 : Tree :=
  .leaf [(1,.g 19)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data68_ok : check ⟨![50790400,0,0,0,28442624,36569088,0,101580800,130023424],![73138176,36569088,44695552,36569088,73138176,73138176,36569088,105644032,140181504]⟩ data68 = true := by decide +kernel


private def data69 : Tree :=
  .leaf [(10,.g 2),(4,.g 8),(4,.g 11),(45,.cycLo 4 false),(45,.cycLo 6 false),(45,.thi),(252,.root false),(503,.peak),(45,.peakOrder),(45,.cut [0,0,0,0,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data69_ok : check ⟨![28442624,0,0,0,28442624,36569088,36569088,101580800,130023424],![73138176,36569088,44695552,36569088,73138176,73138176,73138176,105644032,140181504]⟩ data69 = true := by decide +kernel


private def data70 : Tree :=
  .split 4
    (.split 1
      (.split 3
        (.split 5
          (.leaf [(845,.g 1),(106,.g 14),(2345,.cycLo 0 false),(4080,.cycLo 0 true),(903,.cycLo 1 true),(4983,.cycLo 2 true),(1442,.cap 2 true true),(6426,.cycLo 3 false),(6426,.cycLo 4 true),(6426,.cycLo 6 true),(1442,.thi),(8013,.root false),(43711,.peak),(6426,.peakOrder),(4983,.peakCap false false),(1442,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
          (.leaf [(943,.g 1),(252,.g 9),(2758,.cycLo 0 false),(1224,.cap 0 false false),(1943,.cap 0 false true),(520,.cycLo 1 true),(2758,.cycLo 2 false),(1052,.cap 2 false false),(2115,.cap 2 false true),(2758,.cycLo 3 false),(2758,.cycLo 4 false),(3167,.cap 4 false false),(123,.cycLo 6 false),(2635,.cycLo 6 true),(2758,.thi),(15321,.root false),(48235,.peak),(5924,.peakOrder),(2758,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
        (.leaf [(8,.g 1),(3,.g 9),(20,.cycLo 0 true),(25,.cap 0 false false),(30,.cap 0 false true),(20,.cycLo 2 false),(55,.cap 2 false false),(20,.cycLo 3 false),(20,.cycLo 4 false),(55,.cap 4 false false),(20,.cycLo 6 true),(20,.thi),(78,.root false),(522,.peak),(74,.peakOrder),(19,.cut [0,0,0,4096,0,0,0,4096,1078]),(15,.cut [0,0,0,4096,0,0,0,161,4096])]))
      (.leaf [(6,.g 1),(16,.cycLo 0 false),(41,.cap 0 false false),(22,.cap 0 false true),(64,.cap 2 false false),(16,.cap 2 true false),(16,.cycLo 3 false),(16,.cycLo 4 false),(64,.cap 4 false false),(16,.thi),(90,.root false),(535,.peak),(80,.peakOrder),(16,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.split 1
      (.split 3
        (.leaf [(735,.g 1),(4984,.cycLo 0 true),(605,.cap 0 false false),(6097,.cycLo 2 false),(605,.cap 2 false false),(6097,.cycLo 3 false),(4718,.cycLo 4 false),(605,.cap 4 false false),(4984,.cycLo 6 true),(2224,.thi),(11025,.root false),(43410,.peak),(6702,.peakOrder),(3872,.peakCap false false),(1112,.cut [0,0,0,4096,0,0,0,883,4096]),(1112,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(1112,.cut [0,4096,4096,0,4096,4096,4096,0,4096])])
        (.leaf [(11,.g 1),(21,.cycLo 0 true),(8,.cap 0 false false),(42,.cap 0 false true),(21,.cycLo 2 false),(50,.cap 2 false false),(21,.cycLo 3 false),(18,.cycLo 4 false),(50,.cap 4 false false),(21,.cycLo 6 true),(21,.thi),(88,.root false),(517,.peak),(72,.peakOrder),(21,.cut [0,0,0,4096,0,0,0,4096,1078]),(16,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.leaf [(10,.g 1),(10,.cycLo 0 false),(20,.cycLo 0 true),(30,.cap 0 false false),(15,.cycLo 2 false),(30,.cap 2 false false),(30,.cycLo 3 false),(12,.cycLo 4 false),(30,.cap 4 false false),(10,.cycLo 6 false),(20,.cycLo 6 true),(30,.thi),(165,.root false),(499,.peak),(60,.peakOrder),(30,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data70_ok : check ⟨![28442624,0,0,36569088,28442624,0,0,101580800,130023424],![50790400,36569088,22347776,73138176,73138176,36569088,36569088,105644032,140181504]⟩ data70 = true := by decide +kernel


private def data71 : Tree :=
  .split 4
    (.split 1
      (.split 3
        (.split 5
          (.leaf [(748,.g 1),(263,.g 14),(5854,.cycLo 0 false),(5790,.cycLo 1 false),(5790,.cycLo 2 false),(64,.cap 2 true false),(5854,.cycLo 3 false),(5854,.cycLo 4 true),(5854,.cycLo 6 true),(1544,.thi),(8580,.root false),(41105,.peak),(6348,.peakOrder),(4803,.peakCap false false),(493,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(558,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(493,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])
          (.leaf [(10,.g 1),(1,.g 2),(2,.g 9),(2,.g 14),(34,.cycLo 0 false),(15,.cap 0 false false),(15,.cycLo 1 false),(34,.cycLo 2 false),(15,.cap 2 false false),(34,.cycLo 3 false),(34,.cycLo 4 false),(15,.cap 4 false false),(4,.cycLo 6 false),(30,.cycLo 6 true),(34,.thi),(187,.root false),(455,.peak),(48,.peakOrder),(34,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
        (.leaf [(10,.g 1),(2,.g 9),(15,.cycLo 0 true),(16,.cap 0 false false),(16,.cap 0 false true),(29,.cycLo 2 false),(32,.cap 2 false false),(29,.cycLo 3 false),(29,.cycLo 4 false),(32,.cap 4 false false),(29,.cycLo 6 true),(29,.thi),(119,.root false),(501,.peak),(61,.peakOrder),(29,.cut [0,0,0,4096,0,0,0,4096,1078]),(21,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.leaf [(6,.g 1),(14,.cycLo 0 false),(52,.cap 0 false false),(18,.cap 0 false true),(69,.cap 2 false false),(14,.cap 2 true false),(14,.cycLo 3 false),(14,.cycLo 4 false),(69,.cap 4 false false),(14,.thi),(78,.root false),(541,.peak),(83,.peakOrder),(14,.cut [0,4096,4096,4096,0,0,4096,0,4096])]))
    (.leaf [(1555,.g 1),(833,.g 16),(2619,.cap 0 false false),(250,.cycLo 3 false),(640,.cycLo 4 false),(5862,.thi),(32569,.root false),(36102,.peak),(5862,.peakOrder),(2619,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(3244,.cut [0,0,4096,0,4096,0,0,0,4096]),(1983,.cut [0,4096,4096,0,4096,0,0,0,4096]),(1983,.cut [4096,0,0,4096,0,4096,0,0,4096]),(636,.cut [4096,4096,0,4096,0,0,4096,0,4096]),(636,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(2608,.cut [4096,4096,0,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data71_ok : check ⟨![28442624,0,22347776,36569088,28442624,0,0,101580800,130023424],![50790400,36569088,44695552,73138176,73138176,36569088,36569088,105644032,140181504]⟩ data71 = true := by decide +kernel


private def data72 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(9,.g 1),(2,.g 2),(2,.g 9),(3,.g 14),(41,.cycLo 0 false),(8,.cap 0 false false),(8,.cycLo 2 true),(8,.cap 2 false true),(33,.cap 2 true true),(41,.cycLo 3 false),(41,.cycLo 4 true),(8,.cap 4 false true),(41,.cycLo 6 true),(33,.thi),(182,.root false),(452,.peak),(49,.peakOrder),(8,.peakCap false true),(33,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(12,.g 1),(2,.g 14),(1,.g 19),(34,.cycLo 0 false),(9,.cycLo 0 true),(11,.cycLo 2 false),(32,.cap 2 true false),(43,.cycLo 3 false),(43,.cycLo 4 false),(34,.cycLo 6 false),(9,.cycLo 6 true),(38,.thi),(195,.root false),(448,.peak),(43,.peakOrder),(5,.peakCap false true),(5,.cut [0,0,0,4096,0,0,0,4096,1632]),(4,.cut [0,0,0,4096,0,0,0,883,4096]),(32,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(1245,.g 1),(100,.g 9),(484,.g 14),(3855,.cycLo 0 false),(2859,.cycLo 2 false),(1468,.cap 2 true false),(4327,.cycLo 3 false),(4327,.cycLo 4 true),(414,.cyc 5 true),(4327,.cycLo 6 false),(3637,.thi),(19647,.root false),(44244,.peak),(4327,.peakOrder),(690,.peakCap false false),(515,.cut [0,4096,0,4096,0,4096,4096,4096,801]),(2069,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1468,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(14,.g 1),(5,.g 14),(40,.cycLo 0 false),(10,.cycLo 2 false),(29,.cap 2 true false),(40,.cycLo 3 false),(40,.cycLo 4 true),(31,.cycLo 6 false),(9,.cycLo 6 true),(40,.thi),(220,.root false),(442,.peak),(40,.peakOrder),(1,.cut [0,0,0,4096,0,4096,0,522,4096]),(2,.cut [0,0,0,4096,0,4096,4096,161,4096]),(8,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(29,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(14,.g 1),(2,.g 9),(6,.g 14),(39,.cycLo 0 false),(1,.cap 0 false false),(1,.cap 2 false false),(39,.cap 2 true false),(39,.cycLo 3 true),(39,.cycLo 4 true),(1,.cap 4 false true),(39,.cycLo 6 false),(39,.thi),(218,.root false),(442,.peak),(40,.peakOrder),(39,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1384,.g 1),(300,.g 19),(2133,.cycLo 0 false),(2053,.cycLo 0 true),(834,.cycLo 2 false),(1749,.cap 2 true false),(4186,.cycLo 3 false),(3425,.cycLo 4 false),(484,.cycLo 4 true),(2133,.cycLo 6 false),(2053,.cycLo 6 true),(4186,.thi),(20665,.root false),(44975,.peak),(4186,.peakOrder),(1071,.tri 3 true),(2161,.cut [0,0,0,4096,0,0,0,883,4096]),(1749,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(276,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))
      (.leaf [(20,.g 1),(12,.g 14),(42,.cycLo 0 false),(42,.cycLo 2 false),(12,.cycLo 3 false),(30,.cap 4 false false),(42,.cycLo 6 false),(42,.thi),(204,.root false),(396,.peak),(42,.peakOrder),(46,.tri 3 true),(12,.cut [0,0,0,4096,0,0,0,883,4096]),(18,.cut [0,0,0,4096,0,4096,0,522,4096]),(30,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(12,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data72_ok : check ⟨![50790400,0,0,36569088,28442624,0,0,101580800,130023424],![73138176,18284544,22347776,54853632,50790400,18284544,18284544,105644032,140181504]⟩ data72 = true := by decide +kernel


private def data73 : Tree :=
  .leaf [(1008,.g 1),(107,.g 9),(128,.g 19),(2012,.cycLo 0 false),(1766,.cap 0 false false),(3452,.cycLo 2 false),(1766,.cap 2 false false),(3452,.cycLo 3 false),(1626,.cycLo 4 false),(1766,.cap 4 false false),(3452,.cycLo 6 false),(3452,.thi),(19178,.root false),(48166,.peak),(5218,.peakOrder),(3452,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data73_ok : check ⟨![50790400,0,0,36569088,28442624,0,18284544,101580800,130023424],![73138176,18284544,22347776,54853632,50790400,18284544,36569088,105644032,140181504]⟩ data73 = true := by decide +kernel


private def data74 : Tree :=
  .leaf [(12,.g 1),(4,.g 9),(2,.g 14),(2,.g 19),(35,.cycLo 0 false),(40,.cycLo 2 false),(40,.cycLo 3 false),(40,.cycLo 4 false),(7,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(221,.root false),(405,.peak),(40,.peakOrder),(30,.tri 3 true),(3,.cut [0,4096,4096,0,4096,0,0,321,4096]),(4,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(33,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data74_ok : check ⟨![50790400,0,0,36569088,28442624,18284544,0,101580800,130023424],![73138176,18284544,22347776,54853632,50790400,36569088,36569088,105644032,140181504]⟩ data74 = true := by decide +kernel


private def data75 : Tree :=
  .leaf [(9,.g 1),(8,.g 9),(43,.cycLo 0 false),(43,.cycLo 2 false),(43,.cycLo 3 false),(43,.cycLo 6 false),(43,.thi),(175,.root false),(447,.peak),(43,.peakOrder),(26,.tri 3 true),(43,.cut [0,0,0,4096,0,0,0,4096,1078]),(17,.cut [0,0,0,4096,0,0,0,161,4096]),(9,.cut [0,4096,0,4096,0,0,4096,0,4096]),(6,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data75_ok : check ⟨![50790400,0,0,54853632,28442624,0,0,101580800,130023424],![73138176,18284544,22347776,73138176,50790400,36569088,36569088,105644032,140181504]⟩ data75 = true := by decide +kernel


private def data76 : Tree :=
  .leaf [(10,.g 1),(1,.g 9),(1,.g 19),(35,.cycLo 0 false),(18,.cap 0 false false),(26,.cycLo 2 false),(18,.cap 2 false false),(35,.cycLo 3 false),(16,.cycLo 4 false),(18,.cap 4 false false),(20,.cycLo 6 false),(35,.thi),(193,.root false),(486,.peak),(53,.peakOrder),(35,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data76_ok : check ⟨![50790400,18284544,0,36569088,28442624,0,0,101580800,130023424],![73138176,36569088,22347776,73138176,50790400,36569088,36569088,105644032,140181504]⟩ data76 = true := by decide +kernel


private def data77 : Tree :=
  .split 1
    (.split 3
      (.leaf [(1009,.g 1),(4541,.cycLo 0 false),(37,.cycLo 3 false),(4541,.cycLo 4 false),(4541,.cycLo 6 false),(4541,.thi),(21225,.root false),(50456,.peak),(4541,.peakOrder),(27,.cut [0,0,0,0,0,0,0,2691,4096]),(3261,.cut [0,0,0,4096,0,0,0,883,4096]),(1280,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
      (.leaf [(966,.g 1),(587,.g 9),(4345,.cycLo 0 false),(2259,.cycLo 2 false),(1225,.cap 2 true false),(4345,.cycLo 3 false),(4345,.cycLo 6 false),(4345,.thi),(17466,.root false),(48282,.peak),(4345,.peakOrder),(4267,.cut [0,0,0,4096,0,0,0,4096,1078]),(1998,.cut [0,0,0,4096,0,0,0,161,4096]),(126,.cut [0,4096,4096,4096,0,0,4096,0,4096]),(1099,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(8,.g 1),(46,.cycLo 0 false),(2,.cap 0 false false),(46,.cycLo 3 false),(46,.cycLo 4 false),(19,.cycLo 6 false),(46,.thi),(258,.root false),(287,.peak),(46,.peakOrder),(145,.tri 3 true),(2,.cut [4096,0,0,4096,0,4096,4096,4096,0]),(34,.cut [0,4096,0,0,4096,0,4096,0,4096]),(7,.cut [0,4096,4096,0,4096,0,4096,0,4096]),(5,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data77_ok : check ⟨![50790400,0,0,36569088,50790400,0,0,101580800,130023424],![73138176,36569088,22347776,73138176,73138176,36569088,36569088,105644032,140181504]⟩ data77 = true := by decide +kernel


private def data78 : Tree :=
  .leaf [(17,.g 1),(9,.g 14),(16,.cycLo 0 false),(46,.cycLo 2 false),(42,.cycLo 3 false),(24,.cycLo 4 false),(4,.cap 4 false false),(22,.cycLo 6 false),(46,.thi),(254,.root false),(409,.peak),(46,.peakOrder),(4,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(18,.cut [4096,0,0,4096,0,0,0,0,4096]),(4,.cut [0,4096,4096,0,4096,4096,0,0,4096]),(28,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(14,.cut [0,4096,4096,0,4096,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data78_ok : check ⟨![50790400,0,22347776,36569088,28442624,0,0,101580800,130023424],![73138176,36569088,44695552,73138176,73138176,36569088,36569088,105644032,140181504]⟩ data78 = true := by decide +kernel


private def data79 : Tree :=
  .leaf [(13,.g 2),(7,.g 18),(41,.cycLo 2 false),(41,.cap 4 false false),(41,.cycLo 6 false),(41,.thi),(230,.root false),(460,.peak),(41,.peakOrder),(41,.cut [0,0,0,4096,4096,0,4096,4096,0]),(41,.cut [0,0,0,4096,0,0,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data79_ok : check ⟨![28442624,0,0,36569088,28442624,0,36569088,101580800,130023424],![73138176,36569088,44695552,73138176,73138176,36569088,73138176,105644032,140181504]⟩ data79 = true := by decide +kernel


private def data80 : Tree :=
  .leaf [(3,.g 0),(49,.g 9),(4,.g 11),(48,.cap 0 false false),(48,.cycLo 2 false),(48,.cycLo 3 false),(97,.cap 3 true false),(48,.cycLo 4 false),(48,.thi),(268,.root false),(48,.peakOrder),(48,.cut [4096,0,0,4096,0,4096,0,4096,0]),(48,.cut [4096,0,0,4096,0,0,0,0,4096]),(97,.cut [0,0,4096,0,4096,0,0,0,4096]),(48,.cut [0,0,0,4096,0,4096,0,0,4096]),(48,.cut [4096,0,0,4096,0,0,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data80_ok : check ⟨![28442624,0,0,36569088,28442624,36569088,0,101580800,130023424],![73138176,36569088,44695552,73138176,73138176,73138176,73138176,105644032,140181504]⟩ data80 = true := by decide +kernel


private def data81 : Tree :=
  .split 1
    (.split 3
      (.split 5
        (.split 6
          (.leaf [(879,.g 1),(9,.g 16),(5108,.cycLo 0 false),(1169,.cap 0 false false),(4265,.cycLo 1 true),(1169,.cap 2 false true),(843,.cap 2 true true),(4737,.cycLo 3 true),(5329,.cycLo 4 true),(1169,.cap 4 false true),(814,.cycLo 5 true),(5329,.cycLo 6 true),(1879,.thi),(10173,.root false),(45305,.peak),(6497,.peakOrder),(3450,.peakCap false false),(373,.cut [0,4096,0,0,0,0,4096,522,4096]),(221,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(221,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(1064,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
          (.leaf [(992,.g 1),(245,.g 10),(56,.g 18),(2973,.cycLo 0 false),(2656,.cap 0 false false),(2973,.cycLo 1 false),(454,.cap 2 false false),(2203,.cap 2 false true),(2365,.cycLo 3 false),(607,.cycLo 3 true),(163,.cycLo 4 false),(2810,.cycLo 4 true),(2656,.cap 4 false true),(2973,.cycLo 6 false),(2973,.thi),(16515,.root false),(47786,.peak),(5629,.peakOrder),(2973,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
        (.leaf [(7,.g 1),(19,.cycLo 0 false),(56,.cap 0 false false),(19,.cycLo 1 false),(56,.cap 2 false false),(19,.cycLo 4 false),(32,.cap 4 false false),(25,.cap 4 false true),(19,.cycLo 6 false),(19,.thi),(107,.root false),(526,.peak),(75,.peakOrder),(19,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.leaf [(6,.g 1),(16,.cycLo 0 false),(64,.cap 0 false false),(64,.cap 2 false false),(16,.cap 2 true false),(10,.cycLo 3 false),(6,.cycLo 3 true),(43,.cap 4 false false),(21,.cap 4 false true),(16,.cycLo 6 false),(16,.thi),(90,.root false),(535,.peak),(80,.peakOrder),(16,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
    (.leaf [(8,.g 1),(2,.g 10),(17,.cycLo 0 false),(61,.cap 0 false false),(17,.cycLo 1 false),(61,.cap 2 false false),(17,.cycLo 3 true),(17,.cycLo 4 true),(36,.cap 4 false false),(25,.cap 4 false true),(17,.cycLo 6 false),(17,.thi),(68,.root false),(529,.peak),(78,.peakOrder),(17,.cut [0,4096,0,0,0,0,0,4096,1078]),(13,.cut [0,4096,0,0,0,0,0,161,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data81_ok : check ⟨![28442624,36569088,0,0,28442624,0,0,101580800,130023424],![50790400,73138176,22347776,36569088,50790400,36569088,36569088,105644032,140181504]⟩ data81 = true := by decide +kernel


private def data82 : Tree :=
  .split 0
    (.split 2
      (.split 4
        (.leaf [(9,.g 1),(2,.g 2),(2,.g 10),(3,.g 16),(41,.cycLo 0 false),(8,.cap 0 false true),(8,.cycLo 1 true),(8,.cap 2 false true),(33,.cap 2 true true),(41,.cycLo 3 false),(41,.cycLo 4 true),(8,.cap 4 false false),(41,.cycLo 6 true),(33,.thi),(182,.root false),(452,.peak),(49,.peakOrder),(8,.peakCap false true),(33,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(14,.g 1),(2,.g 10),(6,.g 16),(39,.cycLo 0 true),(1,.cap 0 false true),(1,.cap 2 false false),(39,.cap 2 true false),(39,.cycLo 3 false),(39,.cycLo 4 false),(1,.cap 4 false false),(39,.cycLo 6 true),(39,.thi),(218,.root false),(442,.peak),(40,.peakOrder),(39,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.split 4
        (.leaf [(1245,.g 1),(100,.g 10),(484,.g 16),(4327,.cycLo 0 false),(2859,.cycLo 1 false),(1468,.cap 2 true false),(3855,.cycLo 3 false),(4327,.cycLo 4 false),(414,.cyc 5 false),(4327,.cycLo 6 true),(3637,.thi),(19647,.root false),(44244,.peak),(4327,.peakOrder),(690,.peakCap false false),(515,.cut [0,4096,0,4096,0,4096,4096,4096,801]),(2069,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1468,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(2992,.g 1),(31,.g 10),(2123,.g 16),(14,.g 18),(573,.cycLo 0 true),(3275,.cap 0 false true),(503,.cycLo 1 false),(3847,.cycLo 3 false),(3847,.cycLo 4 false),(3697,.cyc 5 false),(573,.cycLo 6 true),(3847,.thi),(20537,.root false),(42749,.peak),(3847,.peakOrder),(573,.cut [0,4096,0,0,0,4096,4096,4096,1078]),(3275,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(3697,.cut [0,4096,0,4096,0,4096,4096,0,4096])])))
    (.split 2
      (.split 4
        (.leaf [(12,.g 1),(2,.g 16),(1,.g 18),(43,.cycLo 0 false),(11,.cycLo 1 false),(32,.cap 2 true false),(34,.cycLo 3 false),(9,.cycLo 3 true),(34,.cycLo 4 false),(9,.cycLo 4 true),(43,.cycLo 6 false),(38,.thi),(195,.root false),(448,.peak),(43,.peakOrder),(5,.peakCap false true),(5,.cut [0,4096,0,0,0,0,0,4096,1632]),(4,.cut [0,4096,0,0,0,0,0,883,4096]),(32,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])
        (.leaf [(1384,.g 1),(300,.g 18),(4186,.cycLo 0 false),(834,.cycLo 1 false),(1749,.cap 2 true false),(2133,.cycLo 3 false),(2053,.cycLo 3 true),(2133,.cycLo 4 false),(2053,.cycLo 4 true),(3425,.cycLo 6 false),(484,.cycLo 6 true),(4186,.thi),(20665,.root false),(44975,.peak),(4186,.peakOrder),(1071,.tri 4 true),(2161,.cut [0,4096,0,0,0,0,0,883,4096]),(276,.cut [4096,0,4096,4096,0,4096,4096,0,4096]),(1749,.cut [0,4096,4096,4096,0,4096,4096,0,4096])]))
      (.leaf [(1443,.g 1),(545,.g 16),(4039,.cycLo 0 false),(4039,.cycLo 2 false),(4039,.cycLo 3 false),(4039,.cycLo 4 false),(4039,.cycLo 6 true),(4039,.thi),(20825,.root false),(44876,.peak),(4039,.peakOrder),(1281,.cut [0,4096,0,0,0,0,0,883,4096]),(361,.cut [0,4096,0,0,0,4096,4096,161,4096]),(2397,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data82_ok : check ⟨![28442624,36569088,0,0,50790400,0,0,101580800,130023424],![50790400,54853632,22347776,18284544,73138176,18284544,18284544,105644032,140181504]⟩ data82 = true := by decide +kernel


private def data83 : Tree :=
  .leaf [(12,.g 1),(4,.g 10),(2,.g 16),(2,.g 18),(40,.cycLo 0 false),(40,.cycLo 1 false),(40,.cycLo 3 false),(40,.cycLo 4 false),(7,.cycLo 5 false),(40,.cycLo 6 false),(40,.thi),(220,.root false),(403,.peak),(40,.peakOrder),(30,.tri 4 true),(3,.cut [4096,0,4096,4096,0,0,0,321,4096]),(2,.cut [4096,0,4096,0,0,4096,0,321,4096]),(3,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(33,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data83_ok : check ⟨![28442624,36569088,0,0,50790400,0,18284544,101580800,130023424],![50790400,54853632,22347776,18284544,73138176,18284544,36569088,105644032,140181504]⟩ data83 = true := by decide +kernel


private def data84 : Tree :=
  .leaf [(1008,.g 1),(107,.g 10),(128,.g 18),(3452,.cycLo 0 false),(1766,.cap 0 false false),(3452,.cycLo 1 false),(1766,.cap 2 false false),(2012,.cycLo 3 false),(3452,.cycLo 4 false),(1766,.cap 4 false false),(1626,.cycLo 6 false),(3452,.thi),(19178,.root false),(48166,.peak),(5218,.peakOrder),(3452,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data84_ok : check ⟨![28442624,36569088,0,0,50790400,18284544,0,101580800,130023424],![50790400,54853632,22347776,18284544,73138176,36569088,36569088,105644032,140181504]⟩ data84 = true := by decide +kernel


private def data85 : Tree :=
  .leaf [(10,.g 1),(1,.g 10),(1,.g 18),(35,.cycLo 0 false),(18,.cap 0 false false),(26,.cycLo 1 false),(18,.cap 2 false false),(35,.cycLo 3 false),(20,.cycLo 4 false),(18,.cap 4 false false),(16,.cycLo 6 false),(35,.thi),(193,.root false),(486,.peak),(53,.peakOrder),(35,.cut [0,4096,0,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data85_ok : check ⟨![28442624,36569088,0,18284544,50790400,0,0,101580800,130023424],![50790400,54853632,22347776,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data85 = true := by decide +kernel


private def data86 : Tree :=
  .leaf [(9,.g 1),(8,.g 10),(43,.cycLo 0 false),(43,.cycLo 1 false),(43,.cycLo 3 false),(43,.cycLo 4 false),(43,.thi),(175,.root false),(447,.peak),(43,.peakOrder),(26,.tri 4 true),(43,.cut [0,4096,0,0,0,0,0,4096,1078]),(17,.cut [0,4096,0,0,0,0,0,161,4096]),(9,.cut [0,4096,0,4096,0,4096,0,0,4096]),(4,.cut [4096,0,4096,4096,0,4096,0,0,4096]),(3,.cut [4096,0,4096,4096,0,4096,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data86_ok : check ⟨![28442624,54853632,0,0,50790400,0,0,101580800,130023424],![50790400,73138176,22347776,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data86 = true := by decide +kernel


private def data87 : Tree :=
  .split 4
    (.split 1
      (.split 3
        (.split 5
          (.split 6
            (.leaf [(802,.g 1),(550,.g 16),(6116,.cycLo 0 false),(4866,.cycLo 1 false),(4866,.cycLo 2 false),(1250,.cap 2 true false),(6116,.cycLo 3 false),(6116,.cycLo 4 true),(6116,.cycLo 6 true),(1395,.thi),(7752,.root false),(41728,.peak),(6164,.peakOrder),(4769,.peakCap false false),(48,.cut [4096,4096,0,4096,0,4096,4096,0,4096]),(1299,.cut [0,4096,4096,4096,0,4096,4096,0,4096]),(48,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])
            (.leaf [(1073,.g 1),(216,.g 10),(222,.g 16),(3322,.cycLo 0 false),(1548,.cap 0 false false),(3293,.cycLo 1 false),(1774,.cycLo 2 false),(1548,.cap 2 false false),(3322,.cycLo 3 false),(3322,.cycLo 4 true),(939,.cap 4 false false),(609,.cap 4 false true),(3322,.cycLo 6 false),(3322,.thi),(18457,.root false),(45515,.peak),(4870,.peakOrder),(3322,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
          (.leaf [(9,.g 1),(2,.g 16),(25,.cycLo 0 false),(44,.cap 0 false false),(44,.cap 2 false false),(25,.cycLo 4 false),(44,.cap 4 false false),(25,.cycLo 6 false),(25,.thi),(139,.root false),(523,.peak),(69,.peakOrder),(4,.cut [0,4096,0,0,0,4096,4096,0,4096]),(20,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
        (.leaf [(6,.g 1),(14,.cycLo 0 false),(69,.cap 0 false false),(69,.cap 2 false false),(14,.cap 2 true false),(14,.cycLo 3 false),(46,.cap 4 false false),(23,.cap 4 false true),(14,.cycLo 6 false),(14,.thi),(78,.root false),(541,.peak),(83,.peakOrder),(14,.cut [0,4096,4096,4096,0,0,0,0,4096])]))
      (.leaf [(10,.g 1),(2,.g 10),(29,.cycLo 0 false),(32,.cap 0 false false),(29,.cycLo 1 false),(32,.cap 2 false false),(26,.cycLo 3 false),(29,.cycLo 4 true),(16,.cap 4 false false),(15,.cap 4 false true),(29,.cycLo 6 false),(29,.thi),(118,.root false),(495,.peak),(60,.peakOrder),(29,.cut [0,4096,0,0,0,0,0,4096,1078]),(21,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
    (.leaf [(1560,.g 1),(709,.g 16),(3830,.cycLo 0 false),(3830,.cycLo 1 false),(3339,.cycLo 3 false),(3339,.cycLo 4 false),(710,.cycLo 6 false),(3120,.cycLo 6 true),(4121,.thi),(22894,.root false),(42555,.peak),(4121,.peakOrder),(2042,.tri 4 true),(291,.cut [4096,4096,0,4096,0,4096,0,0,4096]),(2957,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(291,.cut [4096,0,4096,4096,0,4096,4096,0,4096]),(291,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data87_ok : check ⟨![28442624,36569088,22347776,0,28442624,0,0,101580800,130023424],![50790400,73138176,44695552,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data87 = true := by decide +kernel


private def data88 : Tree :=
  .split 2
    (.split 4
      (.split 1
        (.split 3
          (.leaf [(735,.g 1),(6097,.cycLo 0 false),(605,.cap 0 false false),(6097,.cycLo 1 false),(605,.cap 2 false false),(4984,.cycLo 3 true),(4984,.cycLo 4 true),(605,.cap 4 false false),(4718,.cycLo 6 false),(2224,.thi),(11025,.root false),(43410,.peak),(6702,.peakOrder),(3872,.peakCap false false),(1112,.cut [0,4096,0,0,0,0,0,883,4096]),(1112,.cut [4096,0,4096,4096,0,4096,4096,0,4096]),(1112,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])
          (.leaf [(10,.g 1),(30,.cycLo 0 false),(30,.cap 0 false false),(15,.cycLo 1 false),(30,.cap 2 false false),(10,.cycLo 3 false),(20,.cycLo 3 true),(10,.cycLo 4 false),(20,.cycLo 4 true),(30,.cap 4 false false),(12,.cycLo 6 false),(30,.thi),(165,.root false),(499,.peak),(60,.peakOrder),(30,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
        (.leaf [(10,.g 1),(18,.cycLo 0 false),(59,.cap 0 false false),(18,.cycLo 1 false),(59,.cap 2 false false),(18,.cycLo 3 true),(18,.cycLo 4 true),(24,.cap 4 false false),(35,.cap 4 false true),(8,.cycLo 6 false),(18,.thi),(75,.root false),(530,.peak),(77,.peakOrder),(18,.cut [0,4096,0,0,0,0,0,4096,1078]),(13,.cut [0,4096,0,4096,0,4096,4096,0,4096])]))
      (.split 1
        (.leaf [(1009,.g 1),(37,.cycLo 0 false),(4541,.cycLo 3 false),(4541,.cycLo 4 false),(4541,.cycLo 6 false),(4541,.thi),(21225,.root false),(50456,.peak),(4541,.peakOrder),(27,.cut [0,0,0,0,0,0,0,2691,4096]),(3261,.cut [0,4096,0,0,0,0,0,883,4096]),(1280,.cut [0,4096,0,4096,0,4096,4096,0,4096])])
        (.leaf [(966,.g 1),(587,.g 10),(4345,.cycLo 0 false),(2259,.cycLo 1 false),(1225,.cap 2 true false),(4345,.cycLo 3 false),(4345,.cycLo 4 false),(4345,.thi),(17466,.root false),(48282,.peak),(4345,.peakOrder),(4267,.cut [0,4096,0,0,0,0,0,4096,1078]),(1998,.cut [0,4096,0,0,0,0,0,161,4096]),(126,.cut [0,4096,4096,4096,0,4096,0,0,4096]),(1099,.cut [0,4096,4096,4096,0,4096,4096,0,4096])])))
    (.leaf [(1555,.g 1),(833,.g 14),(250,.cycLo 0 false),(2619,.cap 4 false false),(640,.cycLo 6 false),(5862,.thi),(32569,.root false),(36102,.peak),(5862,.peakOrder),(2619,.cut [0,4096,0,4096,4096,4096,4096,4096,0]),(3244,.cut [4096,0,4096,0,0,0,0,0,4096]),(1983,.cut [4096,0,4096,0,0,4096,0,0,4096]),(636,.cut [0,4096,0,0,4096,4096,0,0,4096]),(1983,.cut [0,4096,0,4096,4096,0,4096,0,4096]),(636,.cut [0,4096,0,4096,0,4096,4096,0,4096]),(1347,.cut [0,4096,0,0,4096,4096,4096,0,4096]),(1261,.cut [0,4096,0,4096,4096,4096,4096,0,4096])])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data88_ok : check ⟨![50790400,36569088,0,0,28442624,0,0,101580800,130023424],![73138176,73138176,44695552,36569088,73138176,36569088,36569088,105644032,140181504]⟩ data88 = true := by decide +kernel


private def data89 : Tree :=
  .leaf [(3,.g 0),(4,.g 8),(49,.g 10),(48,.cycLo 0 false),(48,.cycLo 1 false),(97,.cap 1 true false),(48,.cap 4 false false),(48,.cycLo 6 false),(48,.thi),(268,.root false),(48,.peakOrder),(48,.cut [0,4096,0,0,4096,0,4096,4096,0]),(48,.cut [4096,0,4096,0,0,0,0,0,4096]),(97,.cut [0,4096,0,0,4096,0,0,0,4096]),(48,.cut [4096,0,4096,0,0,4096,0,0,4096]),(48,.cut [0,4096,0,4096,0,0,4096,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data89_ok : check ⟨![28442624,36569088,0,0,28442624,0,36569088,101580800,130023424],![73138176,73138176,44695552,36569088,73138176,36569088,73138176,105644032,140181504]⟩ data89 = true := by decide +kernel


private def data90 : Tree :=
  .leaf [(13,.g 2),(7,.g 19),(41,.cap 0 false false),(41,.cycLo 1 false),(41,.cycLo 4 false),(41,.thi),(230,.root false),(460,.peak),(41,.peakOrder),(41,.cut [4096,4096,0,4096,0,4096,4096,4096,0]),(41,.cut [0,4096,0,4096,0,4096,0,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data90_ok : check ⟨![28442624,36569088,0,0,28442624,36569088,0,101580800,130023424],![73138176,73138176,44695552,36569088,73138176,73138176,73138176,105644032,140181504]⟩ data90 = true := by decide +kernel


private def data91 : Tree :=
  .leaf [(14,.g 2),(44,.cycLo 0 false),(44,.cycLo 2 false),(44,.cycLo 3 false),(44,.thi),(242,.root false),(484,.peak),(44,.peakOrder),(44,.cut [0,4096,0,4096,0,4096,0,0,4096])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma data91_ok : check ⟨![28442624,36569088,0,36569088,28442624,0,0,101580800,130023424],![73138176,73138176,44695552,73138176,73138176,73138176,73138176,105644032,140181504]⟩ data91 = true := by decide +kernel


set_option maxHeartbeats 6000000 in
lemma closeModel {v : Point} (hv : Model v) (hb : InMass initialNarrow v) : False := by
  rcases box_cases 1 hb with hL | hR
  ·
    rcases box_cases 3 hL with hL | hR
    ·
      rcases box_cases 5 hL with hL | hR
      ·
        rcases box_cases 6 hL with hL | hR
        ·
          rcases box_cases 0 hL with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    refine check_sound hv _ _ ?_ data0_ok
                    intro i
                    fin_cases i
                    · exact hL 0
                    · exact hL 1
                    · exact hL 2
                    · exact hL 3
                    · exact hL 4
                    · exact hL 5
                    · exact hL 6
                    · exact hL 7
                    · exact hL 8
                  ·
                    rcases box_cases 5 hR with hL | hR
                    ·
                      refine check_sound hv _ _ ?_ data1_ok
                      intro i
                      fin_cases i
                      · exact hL 0
                      · exact hL 1
                      · exact hL 2
                      · exact hL 3
                      · exact hL 4
                      · exact hL 5
                      · exact hL 6
                      · exact hL 7
                      · exact hL 8
                    ·
                      refine check_sound hv _ _ ?_ data2_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                ·
                  rcases box_cases 3 hR with hL | hR
                  ·
                    refine check_sound hv _ _ ?_ data3_ok
                    intro i
                    fin_cases i
                    · exact hL 0
                    · exact hL 1
                    · exact hL 2
                    · exact hL 3
                    · exact hL 4
                    · exact hL 5
                    · exact hL 6
                    · exact hL 7
                    · exact hL 8
                  ·
                    refine check_sound hv _ _ ?_ data4_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
              ·
                rcases box_cases 1 hR with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      refine check_sound hv _ _ ?_ data5_ok
                      intro i
                      fin_cases i
                      · exact hL 0
                      · exact hL 1
                      · exact hL 2
                      · exact hL 3
                      · exact hL 4
                      · exact hL 5
                      · exact hL 6
                      · exact hL 7
                      · exact hL 8
                    ·
                      refine check_sound hv _ _ ?_ data6_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                  ·
                    rcases box_cases 5 hR with hL | hR
                    ·
                      refine check_sound hv _ _ ?_ data7_ok
                      intro i
                      fin_cases i
                      · exact hL 0
                      · exact hL 1
                      · exact hL 2
                      · exact hL 3
                      · exact hL 4
                      · exact hL 5
                      · exact hL 6
                      · exact hL 7
                      · exact hL 8
                    ·
                      refine check_sound hv _ _ ?_ data8_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                ·
                  rcases box_cases 3 hR with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      refine check_sound hv _ _ ?_ data9_ok
                      intro i
                      fin_cases i
                      · exact hL 0
                      · exact hL 1
                      · exact hL 2
                      · exact hL 3
                      · exact hL 4
                      · exact hL 5
                      · exact hL 6
                      · exact hL 7
                      · exact hL 8
                    ·
                      refine check_sound hv _ _ ?_ data10_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                  ·
                    refine check_sound hv _ _ ?_ data11_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
            ·
              rcases box_cases 4 hR with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data12_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data13_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      rcases box_cases 6 hR with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data14_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        rcases box_cases 0 hR with hL | hR
                        ·
                          rcases box_cases 2 hL with hL | hR
                          ·
                            rcases box_cases 4 hL with hL | hR
                            ·
                              refine check_sound hv _ _ ?_ data15_ok
                              intro i
                              fin_cases i
                              · exact hL 0
                              · exact hL 1
                              · exact hL 2
                              · exact hL 3
                              · exact hL 4
                              · exact hL 5
                              · exact hL 6
                              · exact hL 7
                              · exact hL 8
                            ·
                              refine check_sound hv _ _ ?_ data16_ok
                              intro i
                              fin_cases i
                              · exact hR 0
                              · exact hR 1
                              · exact hR 2
                              · exact hR 3
                              · exact hR 4
                              · exact hR 5
                              · exact hR 6
                              · exact hR 7
                              · exact hR 8
                          ·
                            rcases box_cases 4 hR with hL | hR
                            ·
                              rcases box_cases 8 hL with hL | hR
                              ·
                                rcases box_cases 1 hL with hL | hR
                                ·
                                  refine check_sound hv _ _ ?_ data17_ok
                                  intro i
                                  fin_cases i
                                  · exact hL 0
                                  · exact hL 1
                                  · exact hL 2
                                  · exact hL 3
                                  · exact hL 4
                                  · exact hL 5
                                  · exact hL 6
                                  · exact hL 7
                                  · exact hL 8
                                ·
                                  refine check_sound hv _ _ ?_ data18_ok
                                  intro i
                                  fin_cases i
                                  · exact hR 0
                                  · exact hR 1
                                  · exact hR 2
                                  · exact hR 3
                                  · exact hR 4
                                  · exact hR 5
                                  · exact hR 6
                                  · exact hR 7
                                  · exact hR 8
                              ·
                                refine check_sound hv _ _ ?_ data19_ok
                                intro i
                                fin_cases i
                                · exact hR 0
                                · exact hR 1
                                · exact hR 2
                                · exact hR 3
                                · exact hR 4
                                · exact hR 5
                                · exact hR 6
                                · exact hR 7
                                · exact hR 8
                            ·
                              refine check_sound hv _ _ ?_ data20_ok
                              intro i
                              fin_cases i
                              · exact hR 0
                              · exact hR 1
                              · exact hR 2
                              · exact hR 3
                              · exact hR 4
                              · exact hR 5
                              · exact hR 6
                              · exact hR 7
                              · exact hR 8
                        ·
                          rcases box_cases 2 hR with hL | hR
                          ·
                            refine check_sound hv _ _ ?_ data21_ok
                            intro i
                            fin_cases i
                            · exact hL 0
                            · exact hL 1
                            · exact hL 2
                            · exact hL 3
                            · exact hL 4
                            · exact hL 5
                            · exact hL 6
                            · exact hL 7
                            · exact hL 8
                          ·
                            refine check_sound hv _ _ ?_ data22_ok
                            intro i
                            fin_cases i
                            · exact hR 0
                            · exact hR 1
                            · exact hR 2
                            · exact hR 3
                            · exact hR 4
                            · exact hR 5
                            · exact hR 6
                            · exact hR 7
                            · exact hR 8
                  ·
                    rcases box_cases 5 hR with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data23_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data24_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      rcases box_cases 6 hR with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data25_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data26_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                ·
                  rcases box_cases 3 hR with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data27_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data28_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      rcases box_cases 6 hR with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data29_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data30_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                  ·
                    refine check_sound hv _ _ ?_ data31_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
              ·
                refine check_sound hv _ _ ?_ data32_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
          ·
            rcases box_cases 2 hR with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      refine check_sound hv _ _ ?_ data33_ok
                      intro i
                      fin_cases i
                      · exact hL 0
                      · exact hL 1
                      · exact hL 2
                      · exact hL 3
                      · exact hL 4
                      · exact hL 5
                      · exact hL 6
                      · exact hL 7
                      · exact hL 8
                    ·
                      refine check_sound hv _ _ ?_ data34_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                  ·
                    rcases box_cases 5 hR with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data35_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data36_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      refine check_sound hv _ _ ?_ data37_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                ·
                  rcases box_cases 3 hR with hL | hR
                  ·
                    refine check_sound hv _ _ ?_ data38_ok
                    intro i
                    fin_cases i
                    · exact hL 0
                    · exact hL 1
                    · exact hL 2
                    · exact hL 3
                    · exact hL 4
                    · exact hL 5
                    · exact hL 6
                    · exact hL 7
                    · exact hL 8
                  ·
                    refine check_sound hv _ _ ?_ data39_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
              ·
                rcases box_cases 1 hR with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    refine check_sound hv _ _ ?_ data40_ok
                    intro i
                    fin_cases i
                    · exact hL 0
                    · exact hL 1
                    · exact hL 2
                    · exact hL 3
                    · exact hL 4
                    · exact hL 5
                    · exact hL 6
                    · exact hL 7
                    · exact hL 8
                  ·
                    refine check_sound hv _ _ ?_ data41_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
                ·
                  refine check_sound hv _ _ ?_ data42_ok
                  intro i
                  fin_cases i
                  · exact hR 0
                  · exact hR 1
                  · exact hR 2
                  · exact hR 3
                  · exact hR 4
                  · exact hR 5
                  · exact hR 6
                  · exact hR 7
                  · exact hR 8
            ·
              refine check_sound hv _ _ ?_ data43_ok
              intro i
              fin_cases i
              · exact hR 0
              · exact hR 1
              · exact hR 2
              · exact hR 3
              · exact hR 4
              · exact hR 5
              · exact hR 6
              · exact hR 7
              · exact hR 8
        ·
          rcases box_cases 0 hR with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  refine check_sound hv _ _ ?_ data44_ok
                  intro i
                  fin_cases i
                  · exact hL 0
                  · exact hL 1
                  · exact hL 2
                  · exact hL 3
                  · exact hL 4
                  · exact hL 5
                  · exact hL 6
                  · exact hL 7
                  · exact hL 8
                ·
                  refine check_sound hv _ _ ?_ data45_ok
                  intro i
                  fin_cases i
                  · exact hR 0
                  · exact hR 1
                  · exact hR 2
                  · exact hR 3
                  · exact hR 4
                  · exact hR 5
                  · exact hR 6
                  · exact hR 7
                  · exact hR 8
              ·
                refine check_sound hv _ _ ?_ data46_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
            ·
              rcases box_cases 4 hR with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        rcases box_cases 0 hL with hL | hR
                        ·
                          refine check_sound hv _ _ ?_ data47_ok
                          intro i
                          fin_cases i
                          · exact hL 0
                          · exact hL 1
                          · exact hL 2
                          · exact hL 3
                          · exact hL 4
                          · exact hL 5
                          · exact hL 6
                          · exact hL 7
                          · exact hL 8
                        ·
                          refine check_sound hv _ _ ?_ data48_ok
                          intro i
                          fin_cases i
                          · exact hR 0
                          · exact hR 1
                          · exact hR 2
                          · exact hR 3
                          · exact hR 4
                          · exact hR 5
                          · exact hR 6
                          · exact hR 7
                          · exact hR 8
                      ·
                        refine check_sound hv _ _ ?_ data49_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      rcases box_cases 6 hR with hL | hR
                      ·
                        rcases box_cases 0 hL with hL | hR
                        ·
                          refine check_sound hv _ _ ?_ data50_ok
                          intro i
                          fin_cases i
                          · exact hL 0
                          · exact hL 1
                          · exact hL 2
                          · exact hL 3
                          · exact hL 4
                          · exact hL 5
                          · exact hL 6
                          · exact hL 7
                          · exact hL 8
                        ·
                          refine check_sound hv _ _ ?_ data51_ok
                          intro i
                          fin_cases i
                          · exact hR 0
                          · exact hR 1
                          · exact hR 2
                          · exact hR 3
                          · exact hR 4
                          · exact hR 5
                          · exact hR 6
                          · exact hR 7
                          · exact hR 8
                      ·
                        refine check_sound hv _ _ ?_ data52_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                  ·
                    refine check_sound hv _ _ ?_ data53_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
                ·
                  refine check_sound hv _ _ ?_ data54_ok
                  intro i
                  fin_cases i
                  · exact hR 0
                  · exact hR 1
                  · exact hR 2
                  · exact hR 3
                  · exact hR 4
                  · exact hR 5
                  · exact hR 6
                  · exact hR 7
                  · exact hR 8
              ·
                refine check_sound hv _ _ ?_ data55_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
          ·
            rcases box_cases 2 hR with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                refine check_sound hv _ _ ?_ data56_ok
                intro i
                fin_cases i
                · exact hL 0
                · exact hL 1
                · exact hL 2
                · exact hL 3
                · exact hL 4
                · exact hL 5
                · exact hL 6
                · exact hL 7
                · exact hL 8
              ·
                refine check_sound hv _ _ ?_ data57_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
            ·
              refine check_sound hv _ _ ?_ data58_ok
              intro i
              fin_cases i
              · exact hR 0
              · exact hR 1
              · exact hR 2
              · exact hR 3
              · exact hR 4
              · exact hR 5
              · exact hR 6
              · exact hR 7
              · exact hR 8
      ·
        rcases box_cases 6 hR with hL | hR
        ·
          rcases box_cases 0 hL with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                refine check_sound hv _ _ ?_ data59_ok
                intro i
                fin_cases i
                · exact hL 0
                · exact hL 1
                · exact hL 2
                · exact hL 3
                · exact hL 4
                · exact hL 5
                · exact hL 6
                · exact hL 7
                · exact hL 8
              ·
                refine check_sound hv _ _ ?_ data60_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
            ·
              rcases box_cases 4 hR with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data61_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        rcases box_cases 0 hR with hL | hR
                        ·
                          refine check_sound hv _ _ ?_ data62_ok
                          intro i
                          fin_cases i
                          · exact hL 0
                          · exact hL 1
                          · exact hL 2
                          · exact hL 3
                          · exact hL 4
                          · exact hL 5
                          · exact hL 6
                          · exact hL 7
                          · exact hL 8
                        ·
                          refine check_sound hv _ _ ?_ data63_ok
                          intro i
                          fin_cases i
                          · exact hR 0
                          · exact hR 1
                          · exact hR 2
                          · exact hR 3
                          · exact hR 4
                          · exact hR 5
                          · exact hR 6
                          · exact hR 7
                          · exact hR 8
                    ·
                      refine check_sound hv _ _ ?_ data64_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                  ·
                    refine check_sound hv _ _ ?_ data65_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
                ·
                  refine check_sound hv _ _ ?_ data66_ok
                  intro i
                  fin_cases i
                  · exact hR 0
                  · exact hR 1
                  · exact hR 2
                  · exact hR 3
                  · exact hR 4
                  · exact hR 5
                  · exact hR 6
                  · exact hR 7
                  · exact hR 8
              ·
                refine check_sound hv _ _ ?_ data67_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
          ·
            refine check_sound hv _ _ ?_ data68_ok
            intro i
            fin_cases i
            · exact hR 0
            · exact hR 1
            · exact hR 2
            · exact hR 3
            · exact hR 4
            · exact hR 5
            · exact hR 6
            · exact hR 7
            · exact hR 8
        ·
          refine check_sound hv _ _ ?_ data69_ok
          intro i
          fin_cases i
          · exact hR 0
          · exact hR 1
          · exact hR 2
          · exact hR 3
          · exact hR 4
          · exact hR 5
          · exact hR 6
          · exact hR 7
          · exact hR 8
    ·
      rcases box_cases 5 hR with hL | hR
      ·
        rcases box_cases 6 hL with hL | hR
        ·
          rcases box_cases 0 hL with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              refine check_sound hv _ _ ?_ data70_ok
              intro i
              fin_cases i
              · exact hL 0
              · exact hL 1
              · exact hL 2
              · exact hL 3
              · exact hL 4
              · exact hL 5
              · exact hL 6
              · exact hL 7
              · exact hL 8
            ·
              refine check_sound hv _ _ ?_ data71_ok
              intro i
              fin_cases i
              · exact hR 0
              · exact hR 1
              · exact hR 2
              · exact hR 3
              · exact hR 4
              · exact hR 5
              · exact hR 6
              · exact hR 7
              · exact hR 8
          ·
            rcases box_cases 2 hR with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                rcases box_cases 1 hL with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data72_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data73_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      refine check_sound hv _ _ ?_ data74_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                  ·
                    refine check_sound hv _ _ ?_ data75_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
                ·
                  refine check_sound hv _ _ ?_ data76_ok
                  intro i
                  fin_cases i
                  · exact hR 0
                  · exact hR 1
                  · exact hR 2
                  · exact hR 3
                  · exact hR 4
                  · exact hR 5
                  · exact hR 6
                  · exact hR 7
                  · exact hR 8
              ·
                refine check_sound hv _ _ ?_ data77_ok
                intro i
                fin_cases i
                · exact hR 0
                · exact hR 1
                · exact hR 2
                · exact hR 3
                · exact hR 4
                · exact hR 5
                · exact hR 6
                · exact hR 7
                · exact hR 8
            ·
              refine check_sound hv _ _ ?_ data78_ok
              intro i
              fin_cases i
              · exact hR 0
              · exact hR 1
              · exact hR 2
              · exact hR 3
              · exact hR 4
              · exact hR 5
              · exact hR 6
              · exact hR 7
              · exact hR 8
        ·
          refine check_sound hv _ _ ?_ data79_ok
          intro i
          fin_cases i
          · exact hR 0
          · exact hR 1
          · exact hR 2
          · exact hR 3
          · exact hR 4
          · exact hR 5
          · exact hR 6
          · exact hR 7
          · exact hR 8
      ·
        refine check_sound hv _ _ ?_ data80_ok
        intro i
        fin_cases i
        · exact hR 0
        · exact hR 1
        · exact hR 2
        · exact hR 3
        · exact hR 4
        · exact hR 5
        · exact hR 6
        · exact hR 7
        · exact hR 8
  ·
    rcases box_cases 3 hR with hL | hR
    ·
      rcases box_cases 5 hL with hL | hR
      ·
        rcases box_cases 6 hL with hL | hR
        ·
          rcases box_cases 0 hL with hL | hR
          ·
            rcases box_cases 2 hL with hL | hR
            ·
              rcases box_cases 4 hL with hL | hR
              ·
                refine check_sound hv _ _ ?_ data81_ok
                intro i
                fin_cases i
                · exact hL 0
                · exact hL 1
                · exact hL 2
                · exact hL 3
                · exact hL 4
                · exact hL 5
                · exact hL 6
                · exact hL 7
                · exact hL 8
              ·
                rcases box_cases 1 hR with hL | hR
                ·
                  rcases box_cases 3 hL with hL | hR
                  ·
                    rcases box_cases 5 hL with hL | hR
                    ·
                      rcases box_cases 6 hL with hL | hR
                      ·
                        refine check_sound hv _ _ ?_ data82_ok
                        intro i
                        fin_cases i
                        · exact hL 0
                        · exact hL 1
                        · exact hL 2
                        · exact hL 3
                        · exact hL 4
                        · exact hL 5
                        · exact hL 6
                        · exact hL 7
                        · exact hL 8
                      ·
                        refine check_sound hv _ _ ?_ data83_ok
                        intro i
                        fin_cases i
                        · exact hR 0
                        · exact hR 1
                        · exact hR 2
                        · exact hR 3
                        · exact hR 4
                        · exact hR 5
                        · exact hR 6
                        · exact hR 7
                        · exact hR 8
                    ·
                      refine check_sound hv _ _ ?_ data84_ok
                      intro i
                      fin_cases i
                      · exact hR 0
                      · exact hR 1
                      · exact hR 2
                      · exact hR 3
                      · exact hR 4
                      · exact hR 5
                      · exact hR 6
                      · exact hR 7
                      · exact hR 8
                  ·
                    refine check_sound hv _ _ ?_ data85_ok
                    intro i
                    fin_cases i
                    · exact hR 0
                    · exact hR 1
                    · exact hR 2
                    · exact hR 3
                    · exact hR 4
                    · exact hR 5
                    · exact hR 6
                    · exact hR 7
                    · exact hR 8
                ·
                  refine check_sound hv _ _ ?_ data86_ok
                  intro i
                  fin_cases i
                  · exact hR 0
                  · exact hR 1
                  · exact hR 2
                  · exact hR 3
                  · exact hR 4
                  · exact hR 5
                  · exact hR 6
                  · exact hR 7
                  · exact hR 8
            ·
              refine check_sound hv _ _ ?_ data87_ok
              intro i
              fin_cases i
              · exact hR 0
              · exact hR 1
              · exact hR 2
              · exact hR 3
              · exact hR 4
              · exact hR 5
              · exact hR 6
              · exact hR 7
              · exact hR 8
          ·
            refine check_sound hv _ _ ?_ data88_ok
            intro i
            fin_cases i
            · exact hR 0
            · exact hR 1
            · exact hR 2
            · exact hR 3
            · exact hR 4
            · exact hR 5
            · exact hR 6
            · exact hR 7
            · exact hR 8
        ·
          refine check_sound hv _ _ ?_ data89_ok
          intro i
          fin_cases i
          · exact hR 0
          · exact hR 1
          · exact hR 2
          · exact hR 3
          · exact hR 4
          · exact hR 5
          · exact hR 6
          · exact hR 7
          · exact hR 8
      ·
        refine check_sound hv _ _ ?_ data90_ok
        intro i
        fin_cases i
        · exact hR 0
        · exact hR 1
        · exact hR 2
        · exact hR 3
        · exact hR 4
        · exact hR 5
        · exact hR 6
        · exact hR 7
        · exact hR 8
    ·
      refine check_sound hv _ _ ?_ data91_ok
      intro i
      fin_cases i
      · exact hR 0
      · exact hR 1
      · exact hR 2
      · exact hR 3
      · exact hR 4
      · exact hR 5
      · exact hR 6
      · exact hR 7
      · exact hR 8

end H3Cert

open scoped BigOperators

namespace H3Cert

set_option maxHeartbeats 1500000 in
lemma fromMass (closeModel : ∀ {v : Point}, Model v → InMass initialNarrow v → False) :
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 8/25 < b → b < 69/200 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S R 0 < S L 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False := by
  intro a b z s L R
  dsimp only
  intro aLo aHi bLo bHi hsum ak kb cover top sp qB rLo rHi totalLo totalHi zn za zb nn
    hcap hd hp _adj haZ hbZ hpeak horder hpeakA hpeakB tA tB cut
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
  have el (j : Fin 7) : ev (H3Cert.L j) v = L j := by simpa only [H3Cert.L,ev_V] using vl j
  have er (j : Fin 7) : ev (H3Cert.R j) v = R j := by simpa only [H3Cert.R,ev_V] using vr j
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
  have eJ : ev JJ v = (∑ j,s j*s (j+1))-s 5*s 6 := by
    simp only [JJ,ev_cat,ev_times,eC,ec,show (5:Fin 7)+1=6 by rfl,neg_one_mul,sub_eq_add_neg]
  have ePL (j : Fin 7) : ev (ST H3Cert.L j) v = L j+L (j+2)+L (j+4) := by
    simp only [ST,ev_cat,el]
  have ePR (j : Fin 7) : ev (ST H3Cert.R j) v = R j+R (j+2)+R (j+4) := by
    simp only [ST,ev_cat,er]
  have eqN (j : Fin 7) : ev (QN j) v = s (j+1)+s (j-1) := by simp only [QN,ev_cat,es]
  have hgeo (i : Nat) : Holds (geom i) v := by
    by_cases hi : i<13
    · interval_cases i
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; norm_num
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [ak]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [kb]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [cover]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [aHi,bHi]
      · simp only [geom,Holds,ev_cat,ev_times,em,ea,eb,ek]; linarith only [aLo,bLo]
      · have ht := top (Fin.ofNat 7 (7-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 7<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (8-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 8<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (9-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 9<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (10-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 10<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (11-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 11<13)]; linarith only [ht]
      · have ht := top (Fin.ofNat 7 (12-6)); simp only [geom,Holds,ev_cat,ev_times,ek,et,if_pos (by decide : 12<13)]; linarith only [ht]
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i=j+13 := ⟨i-13,by omega⟩
      simp only [geom,show ¬j+13<13 by omega,if_false,Holds,ev_cat,eqN,eb]
      linarith only [qB (Fin.ofNat 7 (j+13-13))]
  have hall (i : Id) : 0 ≤ v i := by
    have sa : 0 ≤ a := by linarith only [aLo]
    have sb : 0 ≤ b := by linarith only [bLo]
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
    refine ⟨hgeo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hall,?_,?_,?_,?_⟩
    · intro j; simp only [vc,vs]
    · intro j; simp only [el,es,ev_times,ev_cat,eqN,eb]; nlinarith only [(hcap j).1]
    · intro j; simp only [er,es,ev_times,ev_cat,eqN,ea]; nlinarith only [(hcap j).2]
    · intro j k h
      simp only [ev_cat,el,er,es,ev_times,et]
      rcases h with rfl|rfl <;> first | nlinarith only [(hp j).1] | nlinarith only [(hp j).2]
    · intro b
      cases b
      · simpa only [Bool.false_eq_true,if_false,ev_cat,eL,ez,ea,eb,zero_add] using za
      · simpa only [↓reduceIte,ev_cat,eR,ez,ea,eb,zero_add] using zb
    · intro j
      simp only [ev_cat,ec,el,er,es,sub_add_cancel]
      nlinarith only [hd j]
    · simpa only [eC] using rLo.le
    · simpa only [eC] using rHi.le
    · simpa only [eT] using totalLo.le
    · simpa only [eT] using totalHi
    · simp only [ea,eb,ez]; nlinarith only [haZ]
    · simp only [ea,eb,ez]; nlinarith only [hbZ]
    · simp only [ek,eb,ePR]; nlinarith only [hpeak]
    · simpa only [ePR,ePL] using horder.le
    · simp only [ev_cat,ePL,eJ,ek,ev_times,eb]; nlinarith only [hpeakA]
    · simp only [ev_cat,ePR,eJ,ek,ev_times,ea]; nlinarith only [hpeakB]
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
    · intro j
      rw [vl,va,vs]
      have h := mul_nonneg (sp j).le (show 0 ≤ a-(1/2-b-(s (j+1)+s (j-1))) by linarith only [aLo,bLo,(sp (j+1)).le,(sp (j-1)).le])
      nlinarith only [(hcap j).1,h]
    · intro j
      rw [vr,vb,vs]
      have h := mul_nonneg (sp j).le (show 0 ≤ b-(1/2-a-(s (j+1)+s (j-1))) by linarith only [aLo,bLo,(sp (j+1)).le,(sp (j-1)).le])
      nlinarith only [(hcap j).2,h]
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
  have slim (j : Fin 7) : s j ≤ 9/50 := by
    have h := qB (j-1)
    rw [sub_add_cancel] at h
    linarith only [h,bLo,(sp ((j-1)-1)).le]
  have a04 : 7/100 ≤ s 0 ∧ 7/100 ≤ s 4 := by
    have ak' : a < s 0+s 2+s 4 := ak
    have h1 : b+(s 2+s 0) < 1/2 := qB 1
    have h3 : b+(s 4+s 2) < 1/2 := qB 3
    constructor
    · linarith only [aLo,ak',bLo,h3]
    · linarith only [aLo,ak',bLo,h1]
  have h2 : s 2 ≤ 11/100 := by
    have h1 : b+(s 2+s 0) < 1/2 := qB 1
    linarith only [h1,bLo,a04.1]
  apply closeModel hv
  intro i
  fin_cases i
  · change ((28442624:ℕ):ℚ)/denom ≤ s 0 ∧ s 0 ≤ ((73138176:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨a04.1,slim 0⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 1 ∧ s 1 ≤ ((73138176:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 1).le,slim 1⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 2 ∧ s 2 ≤ ((44695552:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 2).le,h2⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 3 ∧ s 3 ≤ ((73138176:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 3).le,slim 3⟩
  · change ((28442624:ℕ):ℚ)/denom ≤ s 4 ∧ s 4 ≤ ((73138176:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨a04.2,slim 4⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 5 ∧ s 5 ≤ ((73138176:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 5).le,slim 5⟩
  · change ((0:ℕ):ℚ)/denom ≤ s 6 ∧ s 6 ≤ ((73138176:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨(sp 6).le,slim 6⟩
  · change ((101580800:ℕ):ℚ)/denom ≤ a ∧ a ≤ ((105644032:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨aLo.le,aHi⟩
  · change ((130023424:ℕ):ℚ)/denom ≤ b ∧ b ≤ ((140181504:ℕ):ℚ)/denom
    norm_num [denom]
    exact ⟨bLo.le,bHi.le⟩

end H3Cert

open scoped BigOperators

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n e m B
  dsimp only
  intro hn ha hband helo hehi hmass hpos ha4 _hroot _hrootHi hb hrlo hrhi hcover hk hmax
    hsym hdiag hcycle hedge hdeg hrootCap hcap _hpair hadj hP hPlt hP0 hP1 _hJ hrootCuts htripleCuts hpad
  let N : ℚ := n
  let a₀ : ℕ := m (.inl 0)
  let b₀ : ℕ := m (.inl 1)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl 0) (.inl 1)
  let U (j : Fin 7) : ℕ := B (.inl 0) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl 1) (.inr j)
  let a : ℚ := a₀/N
  let b : ℚ := b₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := Z/N^2
  let L (j : Fin 7) : ℚ := U j/N^2
  let R (j : Fin 7) : ℚ := V j/N^2
  have Np : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have N₂ : 0<N^2 := pow_pos Np 2
  have a4 : (1/4 : ℚ)<a := by
    have h : N < 4*(a₀ : ℚ) := by dsimp only [N]; exact_mod_cast ha4
    exact (lt_div_iff₀ Np).2 (by linarith only [h])
  have mass : a+b+(∑ j,s j)=1 := by
    have h : a₀+b₀+(∑ j,s₀ j)=n := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two] using hmass
    have h' : (a₀ : ℚ)+(b₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp only [N]; exact_mod_cast h
    simp only [a,b,s,←Finset.sum_div,←add_div,h',div_self Np.ne']
  have spos (j : Fin 7) : 0<s j := div_pos (by exact_mod_cast hpos j) Np
  have PosZ : 0 ≤ z := div_nonneg (Nat.cast_nonneg Z) N₂.le
  have Pos (j : Fin 7) : 0 ≤ L j ∧ 0 ≤ R j :=
    ⟨div_nonneg (Nat.cast_nonneg (U j)) N₂.le, div_nonneg (Nat.cast_nonneg (V j)) N₂.le⟩
  have tr (j : Fin 7) : s j+s (j+2)+s (j+4)=((s₀ j+s₀ (j+2)+s₀ (j+4) : ℕ) : ℚ)/N := by
    simp only [s,Nat.cast_add,add_div]
  have ktop (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ s 0+s (0+2)+s (0+4) := by
    rw [tr,tr,div_le_div_iff_of_pos_right Np]
    exact_mod_cast hmax j
  have ecyc : (∑ j,s j*s (j+1)) = ((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)/N^2 := by
    simp only [Nat.cast_sum,Nat.cast_mul,s,div_mul_div_comm,pow_two,Finset.sum_div]
  have elo : (3/500 : ℚ)<∑ j,s j*s (j+1) := by
    have h : (3:ℚ)*N^2<500*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ) := by dsimp only [N]; exact_mod_cast hrlo
    rw [ecyc,lt_div_iff₀ N₂]
    linarith only [h]
  have ehi : (∑ j,s j*s (j+1))<(11/250 : ℚ) := by
    have h : (250:ℚ)*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)<11*N^2 := by dsimp only [N]; exact_mod_cast hrhi
    rw [ecyc,div_lt_iff₀ N₂]
    linarith only [h]
  have sym (x y : Fin 2 ⊕ Fin 7) : B x y=B y x := (hsym x y).1
  have symZ : B (.inl 1) (.inl 0)=Z := sym _ _
  have symU (j : Fin 7) : B (.inr j) (.inl 0)=U j := sym _ _
  have symV (j : Fin 7) : B (.inr j) (.inl 1)=V j := sym _ _
  have capA : z+(∑ j,L j) ≤ a*b := by
    have h : Z+(∑ j,U j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,zero_add] using (hrootCap 0)
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [L,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have capB : z+(∑ j,R j) ≤ a*b := by
    have h : Z+(∑ j,V j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,add_zero,symZ] using (hrootCap 1)
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [R,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have adj (j k : Fin 7) : k+1=j ↔ k=j-1 := by
    rw [eq_sub_iff_add_eq]
  have distinct : ∀ j : Fin 7, j+1 ≠ j-1 := by decide
  have cycleSplit (j k : Fin 7) :
      B (.inr j) (.inr k) =
        (if k=j+1 then s₀ j*s₀ k else 0)+(if k=j-1 then s₀ j*s₀ k else 0) := by
    simp only [hcycle, adj j k]
    by_cases h : k=j+1
    · simp [h,distinct j,s₀]
    · simp [h,Ne.symm h,s₀]
  have cycrow (j : Fin 7) : (∑ k : Fin 7,B (.inr j) (.inr k)) =
      s₀ j*(s₀ (j-1)+s₀ (j+1)) := by
    simp only [cycleSplit,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  have cycleQuad (w : Fin 7 → ℚ) :
      (∑ j,∑ k,(B (.inr j) (.inr k) : ℚ)*w j*w k) =
        2*(∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    let f (j k : Fin 7) := (s₀ j : ℚ)*(s₀ k : ℚ)*w j*w k
    have entry (j k : Fin 7) : (B (.inr j) (.inr k) : ℚ)*w j*w k =
        (if k=j+1 then f j k else 0)+(if k=j-1 then f j k else 0) := by
      rw [cycleSplit]
      split_ifs <;> simp [f,add_mul]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have shift : (∑ j,f j (j-1))=∑ j,f j (j+1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => f j (j-1))]
      apply Finset.sum_congr rfl
      intro j _
      change f (j+1) ((j+1)-1) = f j (j+1)
      simp only [add_sub_cancel_right,f]
      ring
    rw [shift, two_mul]
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one,hdiag,symZ,symU,symV,
      Nat.cast_zero,zero_mul,zero_add,add_zero]
    simp only [Finset.sum_add_distrib,cycleQuad]
    have fA (j : Fin 7) : (B (.inl 0) (.inr j) : ℚ)*u*w j = (U j : ℚ)*w j*u := by
      dsimp only [U]
      ring
    have fB (j : Fin 7) : (B (.inl 1) (.inr j) : ℚ)*v*w j = (V j : ℚ)*w j*v := by
      dsimp only [V]
      ring
    simp only [fA,fB,←Finset.sum_mul]
    dsimp only [Z]
    ring
  have lifted (u v : ℚ) (w : Fin 7 → ℚ) :
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) =
        ((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
    have cyc (j : Fin 7) :
        s j*s (j+1)*w j*w (j+1) =
          ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
      dsimp only [s]
      field_simp
    simp only [cyc,z,L,R,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  have total : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1))=(e : ℚ)/N^2 := by
    have W : (Sum.elim ![(1:ℚ),1] (fun _ : Fin 7 => 1) : Fin 2 ⊕ Fin 7 → ℚ) = fun _ => 1 := by
      funext x
      cases x with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    have hh := qform 1 1 (fun _ => 1)
    dsimp only at hh
    simp only [W,mul_one] at hh
    have h : (∑ x,∑ y,(B x y : ℚ))=2*(e : ℚ) := by exact_mod_cast hedge
    rw [h] at hh
    simpa only [mul_one] using (lifted 1 1 (fun _ => 1)).trans
      (congrArg (fun t : ℚ => t/N^2) (show _=(e : ℚ) by simp only [mul_one]; linarith only [hh]))
  have denlo : (197/2000 : ℚ)<z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
    have h : (197:ℚ)*N^2<2000*(e : ℚ) := by dsimp only [N]; exact_mod_cast helo
    rw [total,lt_div_iff₀ N₂]
    linarith only [h]
  have denhi : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ (1/9 : ℚ) := by
    have h : (9:ℚ)*(e : ℚ) ≤ N^2 := by dsimp only [N]; exact_mod_cast hehi
    rw [total,div_le_iff₀ N₂]
    linarith only [h]
  have hNhalf : (↑(n/2) : ℚ) ≤ N/2 := by
    have h : 2*(n/2) ≤ n := by omega
    have hr : 2*(↑(n/2):ℚ) ≤ N := by dsimp only [N]; exact_mod_cast h
    linarith
  have amin : a ≤ (13/50 : ℚ) := by
    have h : (50:ℚ)*(a₀:ℚ) ≤ 13*N := by dsimp only [N]; exact_mod_cast ha
    exact (div_le_iff₀ Np).2 (by linarith)
  have blo : (8/25:ℚ) < b := by
    have h : (8:ℚ)*N < 25*(b₀:ℚ) := by dsimp only [N]; exact_mod_cast hband
    exact (lt_div_iff₀ Np).2 (by linarith)
  have bmax : b < (69/200 : ℚ) := by
    have h : (200 : ℚ)*(b₀ : ℚ)<69*N := by dsimp only [N]; exact_mod_cast hb
    exact (div_lt_iff₀ Np).2 (by linarith)
  have kmin : a < s 0+s (0+2)+s (0+4) := by
    rw [tr]
    exact div_lt_div_of_pos_right (by exact_mod_cast hk.1) Np
  have kmax : s 0+s (0+2)+s (0+4) ≤ b := by
    rw [tr]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk.2) Np.le
  have kc : (15/31:ℚ) ≤ a+(s 0+s (0+2)+s (0+4)) := by
    have h₁ : 15*n ≤ 31*(n/2) := by omega
    have h₂ : (15:ℚ)*N ≤ 31*(↑(n/2):ℚ) := by dsimp only [N]; exact_mod_cast h₁
    have h₃ : (↑(n/2):ℚ) ≤ (a₀ : ℚ)+(s₀ 0+s₀ (0+2)+s₀ (0+4) : ℕ) := by exact_mod_cast hcover
    rw [tr]
    simp only [a, ←add_div,le_div_iff₀ Np]
    linarith only [h₂,h₃]
  have bq (j : Fin 7) : b+(s (j+1)+s (j-1)) < (1/2 : ℚ) := by
    let q₀ := b₀+(s₀ (j+1)+s₀ (j-1))
    have h : 2*((s₀ j)*q₀) ≤ s₀ j*(n-1) := by
      have h' := (hcap j).1
      change 2*B (.inr j) (.inl 0)+2*s₀ j*q₀ ≤ s₀ j*(n-1) at h'
      rw [Nat.mul_assoc 2] at h'
      omega
    have h' : 2*q₀ ≤ n-1 := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_assoc,Nat.mul_left_comm 2] using h) (hpos j)
    have ht : 2*q₀ < n := by omega
    have hq : (2:ℚ)*(q₀:ℚ) < N := by dsimp only [N]; exact_mod_cast ht
    simp only [b,s,←add_div,div_lt_iff₀ Np] at ⊢
    simp only [q₀,Nat.cast_add] at hq
    linarith
  have cap (j : Fin 7) :
      L j ≤ s j*(1/2-b-(s (j+1)+s (j-1))) ∧
      R j ≤ s j*(1/2-a-(s (j+1)+s (j-1))) := by
    have one (r p : ℕ)
        (h : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ s₀ j*(n-1)) :
        (p : ℚ)/N^2 ≤ s j*(1/2-(r : ℚ)/N-(s (j+1)+s (j-1))) := by
      have h' : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ s₀ j*n :=
        h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hr : (2:ℚ)*p+2*(s₀ j:ℚ)*((r:ℚ)+((s₀ (j+1):ℚ)+s₀ (j-1))) ≤ (s₀ j:ℚ)*N := by
        dsimp only [N]; exact_mod_cast h'
      simp only [s]
      field_simp
      nlinarith only [hr]
    exact ⟨one b₀ (U j) (by simpa only [symU] using (hcap j).1),
      one a₀ (V j) (by simpa only [symV] using (hcap j).2)⟩
  have deg (j : Fin 7) : L j+R j+s j*(s (j+1)+s (j-1)) ≤ (69/200 : ℚ)*s j := by
    have H : 200*(U j+V j+s₀ j*(s₀ (j-1)+s₀ (j+1))) ≤ 69*n*s₀ j := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,cycrow,symU,symV] using hdeg (.inr j)
    have Hr : (200:ℚ)*((U j : ℚ)+(V j : ℚ)+(s₀ j : ℚ)*((s₀ (j-1):ℚ)+(s₀ (j+1):ℚ))) ≤ 69*N*(s₀ j : ℚ) := by dsimp only [N]; exact_mod_cast H
    simp only [L,R,s,←add_div,div_mul_div_comm,←pow_two]
    field_simp
    nlinarith only [Hr]
  have pair (j k : Fin 7) (hk : k=j+1 ∨ k=j+3) :
      L k+R k ≤ s k*(1/2-(s j+s (j+2)+s (j+4))) := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    have h := (_hpair j k hk).trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
    have hr : (2:ℚ)*((U k:ℚ)+V k)+2*(s₀ k:ℚ)*(t:ℚ) ≤ (s₀ k:ℚ)*N := by
      have h' : 2*(U k+V k)+2*s₀ k*t ≤ s₀ k*n := by
        simpa only [t,Fintype.sum_sum_type,Fin.sum_univ_two,symU,symV] using h
      dsimp only [N]
      exact_mod_cast h'
    rw [tr]
    simp only [L,R,s]
    field_simp
    nlinarith only [hr]
  have link (j : Fin 7) :
      s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧
      s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1) := by
    have one (p : ℕ) (F : Fin 7 → ℕ)
        (h : s₀ (j+1)*F j+s₀ j*F (j+1) ≤ p*s₀ j*s₀ (j+1)) :
        s (j+1)*((F j : ℚ)/N^2)+s j*((F (j+1):ℚ)/N^2) ≤ ((p:ℚ)/N)*s j*s (j+1) := by
      have hr : (s₀ (j+1):ℚ)*F j+(s₀ j:ℚ)*F (j+1) ≤ (p:ℚ)*s₀ j*s₀ (j+1) := by exact_mod_cast h
      simp only [s]
      field_simp
      nlinarith only [hr]
    exact ⟨one a₀ U (hadj 0 j),one b₀ V (hadj 1 j)⟩
  have rootA : a < 50*(1/2-b)*z := by
    have h := hrootCuts 0
    have h' : N^2*(a₀:ℚ) < 50*((↑(n/2):ℚ)-(b₀:ℚ))*(Z:ℚ) := h
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) Z)
    simp only [a,b,z]
    field_simp
    nlinarith only [h',ht]
  have rootB : b < 50*(1/2-a)*z := by
    have h := hrootCuts 1
    have h' : N^2*(b₀:ℚ) < 50*((↑(n/2):ℚ)-(a₀:ℚ))*(Z:ℚ) := by
      simpa only [show (1:Fin 2)-1=0 by decide,symZ] using h
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) Z)
    simp only [a,b,z]
    field_simp
    nlinarith only [h',ht]
  let S (F : Fin 7 → ℚ) (j : Fin 7) := F j + F (j+2) + F (j+4)
  let S₀ (F : Fin 7 → ℕ) (j : Fin 7) := F j + F (j+2) + F (j+4)
  let K := s₀ 0+s₀ (0+2)+s₀ (0+4)
  let k := s 0+s (0+2)+s (0+4)
  have trU (j : Fin 7) : S L j = (S₀ U j : ℚ)/N^2 := by
    simp only [S,S₀,L,Nat.cast_add,add_div]
  have trV (j : Fin 7) : S R j = (S₀ V j : ℚ)/N^2 := by
    simp only [S,S₀,R,Nat.cast_add,add_div]
  have pcut : k < 50*(1/2-b)*S R 0 := by
    have hp : N^2*(K:ℚ) < 50*(S₀ V 0:ℚ)*((↑(n/2):ℚ)-(b₀:ℚ)) := by
      have le : b₀ ≤ n/2 := by dsimp only [b₀]; omega
      have hh₀ : n^2*K < 50*(S₀ V 0)*(n/2-b₀) := hP 1
      have hh := Nat.cast_lt (α:=ℚ).mpr hh₀
      push_cast [Nat.cast_sub le] at hh
      exact hh
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) (S₀ V 0))
    rw [trV]
    change (s 0+s (0+2)+s (0+4)) < _
    rw [tr]
    simp only [b]
    field_simp
    nlinarith only [hp,ht]
  have pord : S R 0 < S L 0 := by
    rw [trU,trV]
    exact div_lt_div_of_pos_right (by exact_mod_cast hPlt) N₂
  let J₀ := s₀ 0*(s₀ (0+1)+s₀ (0-1))+s₀ 2*(s₀ (2+1)+s₀ (2-1))+s₀ 4*(s₀ (4+1)+s₀ (4-1))
  have jeq : (∑ j,s j*s (j+1))-s 5*s 6 = (J₀:ℚ)/N^2 := by
    rw [ecyc]
    simp only [J₀,Fin.sum_univ_succ,Nat.cast_add,Nat.cast_mul,s]
    field_simp
    change (s₀ 0:ℚ)*s₀ 1+((s₀ 1:ℚ)*s₀ 2+((s₀ 2:ℚ)*s₀ 3+
      ((s₀ 3:ℚ)*s₀ 4+((s₀ 4:ℚ)*s₀ 5+((s₀ 5:ℚ)*s₀ 6+((s₀ 6:ℚ)*s₀ 0+0))))))-
      (s₀ 5:ℚ)*s₀ 6 = (s₀ 0:ℚ)*(s₀ 1+s₀ 6)+(s₀ 2:ℚ)*(s₀ 3+s₀ 1)+(s₀ 4:ℚ)*(s₀ 5+s₀ 3)
    ring
  have pcap (r p : ℕ) (h : p+J₀ ≤ K*((n-1)/2-r)) :
      (p:ℚ)/N^2 + ((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-(r:ℚ)/N) := by
    have hn' : ((n-1)/2:ℕ) ≤ n/2 := by omega
    have hn'' : (↑((n-1)/2):ℚ) ≤ N/2 := (Nat.cast_le.mpr hn').trans hNhalf
    have hp : (p:ℚ)+(J₀:ℚ) ≤ (K:ℚ)*(N/2-(r:ℚ)) := by
      have hr : r ≤ (n-1)/2 := by
        by_contra! hh
        rw [Nat.sub_eq_zero_of_le hh.le,mul_zero] at h
        have hk0 : 0 < K := by dsimp only [K]; have h0 := hpos 0; change 0 < s₀ 0 at h0; omega
        have hJ0 : 2*K ≤ J₀ := _hJ
        have hj : 0 < J₀ := by omega
        exact (not_le_of_gt hj) (by omega)
      have hh := Nat.cast_le (α:=ℚ).mpr h
      push_cast [Nat.cast_sub hr] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hn'' _) (Nat.cast_nonneg _))
    rw [jeq]
    change _ ≤ (s 0+s (0+2)+s (0+4)) * _
    rw [tr]
    field_simp
    change _ ≤ _ at hp
    nlinarith only [hp]
  have pcA : S L 0+((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-b) := by
    rw [trU]; exact pcap b₀ (S₀ U 0) hP0
  have pcB : S R 0+((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-a) := by
    rw [trV]; exact pcap a₀ (S₀ V 0) hP1
  have tc (x : Fin 2) (j : Fin 7) (h : j=0 ∨ 1/2 ≤ (m (.inl x):ℚ)/N+(s j+s (j+2)+s (j+4))) :
      (m (.inl x):ℚ)/N < 50*(1/2-(s j+s (j+2)+s (j+4))) *
        ((B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4)) : ℕ):ℚ)/N^2 := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    let X := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
    have hh : n/2 ≤ m (.inl x)+t := by
      rcases h with rfl|h
      · have hab : a₀ ≤ b₀ := hk.1.le.trans hk.2
        fin_cases x
        · exact hcover
        · exact hcover.trans (Nat.add_le_add_right hab _)
      · rw [tr,←add_div,le_div_iff₀ Np] at h
        change (1/2:ℚ)*N ≤ (m (.inl x):ℚ)+(t:ℚ) at h
        have h' : (↑(n/2):ℚ) ≤ (m (.inl x):ℚ)+(t:ℚ) := by linarith only [h,hNhalf]
        exact_mod_cast h'
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) X)
    have hh' := htripleCuts x j hh
    rw [tr]
    change _ < 50*(1/2-(t:ℚ)/N)*(X:ℚ)/N^2
    field_simp
    dsimp only [t,X,N] at ht hh' ⊢
    nlinarith only [ht,hh']
  have tcA (j : Fin 7) (h : j=0 ∨ 1/2 ≤ a+(s j+s (j+2)+s (j+4))) :
      a < 50*(1/2-(s j+s (j+2)+s (j+4)))*S L j := by
    rw [trU,←mul_div_assoc]
    exact tc 0 j h
  have tcB (j : Fin 7) (h : j=0 ∨ 1/2 ≤ b+(s j+s (j+2)+s (j+4))) :
      b < 50*(1/2-(s j+s (j+2)+s (j+4)))*S R j := by
    rw [trV,←mul_div_assoc]
    exact tc 1 j h
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
        +(69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := by
      intro x
      cases x with
      | inl j => fin_cases j; exact ⟨hu0,hu1⟩; exact ⟨hv0,hv1⟩
      | inr j => exact hw j
    have weight : (∑ x,(m x:ℚ)*W x) = N*(a*u+b*v+∑ j,s j*w j) := by
      have entry (t : ℕ) (w : ℚ) : N*((t:ℚ)/N*w) = (t:ℚ)*w := by
        rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ Np.ne']
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one,a,b,s, mul_add,Finset.mul_sum,entry]
      rfl
    have h := hpad W hW
    change N^2 < 25*(∑ x,∑ y,(B x y:ℚ)*W x*W y)
      +(69/4)*N*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*W x) at h
    have hp : max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*W x) ≤
        N*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
      rw [mul_max_of_nonneg _ _ Np.le, mul_zero, weight]
      apply max_le_max_left
      linarith only [hNhalf]
    rw [lifted]
    rw [qform u v w, show (∑ x,(m x:ℚ)*W x) = N*(a*u+b*v+∑ j,s j*w j) from weight] at h
    have hpp := mul_le_mul_of_nonneg_left hp (show 0 ≤ (69/4)*N by positivity)
    rw [weight] at hpp
    set slack := max 0 (1/2-(a*u+b*v+∑ j,s j*w j))
    field_simp
    nlinarith only [h,hpp]
  exact H3Cert.fromMass H3Cert.closeModel a b z s L R a4 amin blo bmax mass kmin kmax kc ktop spos bq elo ehi denlo denhi PosZ capA capB Pos cap deg (fun j => ⟨pair j (j+1) (Or.inl rfl),pair j (j+3) (Or.inr rfl)⟩) link rootA rootB pcut pord pcA pcB tcA tcB bad
